/-
The factors of a stage with its ends at zero, for all states of its crossings at once.
-/
import Canon.Lemmas.FoamCategories.Comparison.GluedTotal
import Canon.Lemmas.FoamCategories.Comparison.MappedStates
import Canon.Lemmas.FoamCategories.Comparison.StagePotential

/-!
# The family of a stage

The pieces of a stage, with the variables of the two ends at zero, are arcs and vertices, which
have one state, and crossings with all their states.  Their tuples of states are those of the
layers, and at such a tuple the factors are those of the glued web with the ends at zero.  The
potentials of the ends go with their variables, so the family has potential zero.

* `FoamCat.TokenLayer.piecePlace`: a piece of a layer.
* `FoamCat.stagePlaces`, `FoamCat.stageStateEquiv`: the family and its tuples of states.
* `FoamCat.mappedResolution_stage`: **at a tuple it is the glued web, with the ends at zero**.
* `FoamCat.isTotalComplex_stage`: **its complex has potential zero**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

/-- Distinct marks have distinct variables in the glued web. -/
theorem IsGluing.markVar_injective {E I : Type} {colE : E → ℕ} {colI : I → ℕ} {m : ℕ}
    {B : Fin m → Type} {col : ∀ i, B i → ℕ} {W : ∀ i, MarkedWeb (B i) (col i)}
    {φ : ∀ i, B i → E ⊕ I} [Fintype I] (h : IsGluing colE colI W φ) :
    Function.Injective h.markVar :=
  fun _ _ e => Sum.inl_injective (h.varEquiv.injective e)

/-- The power sum at a segment has no constant term. -/
theorem constantCoeff_boundaryPower (k : Type) [CommRing k] {B : Type} (col : B → ℕ) (N : ℕ)
    (b : B) : constantCoeff (boundaryPower k col N b) = 0 := by
  rw [boundaryPower, show aeval (fun j : Fin (col b) => (X ⟨b, j⟩ :
      MvPolynomial (Σ b, Fin (col b)) k)) = rename (fun j => (⟨b, j⟩ : Σ b, Fin (col b))) from
    algHom_ext fun j => by simp, constantCoeff_rename, constantCoeff_eq]
  exact coeff_zero_powerSumInElementary k _ N

namespace TokenLayer

variable {n : ℕ} {k P τ : Type} [CommRing k] {colP : P → ℕ}

/-- The degree of a state of a layer in the complex of its crossing. -/
def crossingDegree : ∀ l : TokenLayer n, State l → ℤ
  | (_, .inr (.inr (.inr (x, y, over))), _), t =>
    stateDegree (decide (strandCrossingSign x y over = 1)) t
  | (_, .inr (.inl _), _), _ => 0
  | (_, .inr (.inr (.inl _)), _), _ => 0
  | (_, .inl f, _), _ => f.elim

/-- The shift of parity of the crossing of a layer. -/
def crossingParity : TokenLayer n → ZMod 2
  | (_, .inr (.inr (.inr (x, y, _))), _) => commonColour y.colour x.colour
  | (_, .inr (.inl _), _) => 0
  | (_, .inr (.inr (.inl _)), _) => 0
  | (_, .inl f, _) => f.elim

/-- The shift of the quantum degree of a state of a layer. -/
def crossingQShift (N : ℕ) : ∀ l : TokenLayer n, State l → ℤ
  | (_, .inr (.inr (.inr (x, y, over))), _), t =>
    signOf (decide (strandCrossingSign x y over = 1)) *
      ((commonColour y.colour x.colour : ℤ) * (N + 1 - commonColour y.colour x.colour) -
        ((x.colour : ℤ) - (t.1 : ℕ)))
  | (_, .inr (.inl _), _), _ => 0
  | (_, .inr (.inr (.inl _)), _), _ => 0
  | (_, .inl f, _), _ => f.elim

variable (N : ℕ) (ψ : MvPolynomial (Σ p, Fin (colP p)) k →+* MvPolynomial τ k)

/-- The factor of a fixed web, carried along `ψ`. -/
abbrev fixedPlace {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (φ : B → P)
    (hφ : ∀ b, colP (φ b) = col b) : MappedPlace k τ colP :=
  .inl ⟨(Factor.ofWeb k N W φ hφ).map ψ, fun _ => rfl⟩

/-- A piece of a layer between marks: an arc, a vertex or a crossing. -/
def piecePlace : ∀ (l : TokenLayer n) (j : Index l) (φ : Fin (pieceEnds l j) → P),
    (∀ b, colP (φ b) = pieceColour l j b) → MappedPlace k τ colP
  | l, .inl i, φ, hφ => fixedPlace N ψ (B := Fin 2) (arcWeb (tokenLabel l.1[i])) φ hφ
  | l, .inr (.inl i), φ, hφ => fixedPlace N ψ (B := Fin 2) (arcWeb (tokenLabel l.2.2[i])) φ hφ
  | (_, .inl f, _), .inr (.inr _), _, _ => f.elim
  | (_, .inr (.inl z), _), .inr (.inr _), φ, hφ =>
    fixedPlace N ψ (B := Fin 3) (vertexWeb z.reverse.label z.label false) φ hφ
  | (_, .inr (.inr (.inl z)), _), .inr (.inr _), φ, hφ =>
    fixedPlace N ψ (B := Fin 3) (vertexWeb z.label z.reverse.label true) φ hφ
  | (_, .inr (.inr (.inr (x, y, over))), _), .inr (.inr _), φ, hφ =>
    .inr ⟨y.colour, x.colour, decide (strandCrossingSign x y over = 1), φ, hφ⟩

/-- The state of a piece at a state of its layer. -/
def pieceState : ∀ (l : TokenLayer n) (j : Index l) (φ : Fin (pieceEnds l j) → P)
    (hφ : ∀ b, colP (φ b) = pieceColour l j b), State l → (piecePlace N ψ l j φ hφ).State
  | _, .inl _, _, _, _ => ()
  | _, .inr (.inl _), _, _, _ => ()
  | (_, .inl f, _), .inr (.inr _), _, _, _ => f.elim
  | (_, .inr (.inl _), _), .inr (.inr _), _, _, _ => ()
  | (_, .inr (.inr (.inl _)), _), .inr (.inr _), _, _, _ => ()
  | (_, .inr (.inr (.inr _)), _), .inr (.inr _), _, _, t => t

/-- The factor of a piece at a state is that of its web. -/
theorem web_piecePlace : ∀ (l : TokenLayer n) (j : Index l) (φ : Fin (pieceEnds l j) → P)
    (hφ : ∀ b, colP (φ b) = pieceColour l j b) (t : State l),
    MappedPlace.web N ψ (piecePlace N ψ l j φ hφ) (pieceState N ψ l j φ hφ t) =
      (Factor.ofWeb k N (pieceWeb l t j) φ hφ).map ψ
  | _, .inl _, _, _, _ => rfl
  | _, .inr (.inl _), _, _, _ => rfl
  | (_, .inl f, _), .inr (.inr _), _, _, _ => f.elim
  | (_, .inr (.inl _), _), .inr (.inr _), _, _, _ => rfl
  | (_, .inr (.inr (.inl _)), _), .inr (.inr _), _, _, _ => rfl
  | (_, .inr (.inr (.inr _)), _), .inr (.inr _), _, _, _ => rfl

variable (l : TokenLayer n) (φ : ∀ j : Index l, Fin (pieceEnds l j) → P)
  (hφ : ∀ j b, colP (φ j b) = pieceColour l j b)

/-- The state of a layer from that of its middle. -/
def coreState : ∀ (l : TokenLayer n) (φ : Fin (pieceEnds l (.inr (.inr ()))) → P)
    (hφ : ∀ b, colP (φ b) = pieceColour l (.inr (.inr ())) b),
    (piecePlace N ψ l (.inr (.inr ())) φ hφ).State → State l
  | (_, .inl f, _), _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, _, _ => ()
  | (_, .inr (.inr (.inl _)), _), _, _, _ => ()
  | (_, .inr (.inr (.inr _)), _), _, _, t => t

/-- The states of the pieces of a layer are those of the layer. -/
def pieceStatesEquiv : State l ≃ ∀ j, (piecePlace N ψ l j (φ j) (hφ j)).State where
  toFun t j := pieceState N ψ l j (φ j) (hφ j) t
  invFun s := coreState N ψ l (φ _) (hφ _) (s (.inr (.inr ())))
  left_inv t := by
    obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    all_goals rfl
  right_inv s := funext fun j => by
    obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    all_goals rcases j with i | i | u <;> rfl

/-- The degrees of the pieces of a layer add up to that of its state. -/
theorem sum_degree_piecePlace (t : State l) :
    ∑ j, (piecePlace N ψ l j (φ j) (hφ j)).degree (pieceState N ψ l j (φ j) (hφ j) t) =
      crossingDegree l t := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [piecePlace, pieceState, MappedPlace.degree, crossingDegree, Place.degree]

/-- The shifts of parity of the pieces of a layer add up to that of the layer. -/
theorem sum_parityShift_piecePlace :
    ∑ j, (piecePlace N ψ l j (φ j) (hφ j)).parityShift = crossingParity l := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [piecePlace, MappedPlace.parityShift, crossingParity, Place.parityShift]

/-- The shifts of the quantum degree of the pieces of a layer add up to that of its state. -/
theorem sum_qShift_piecePlace (t : State l) :
    ∑ j, (piecePlace N ψ l j (φ j) (hφ j)).qShift N (pieceState N ψ l j (φ j) (hφ j) t) =
      crossingQShift N l t := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [piecePlace, pieceState, MappedPlace.qShift, crossingQShift, Place.qShift]

omit l φ hφ in
/-- A fixed piece is a web: `δ` is zero and `d` flips the parity. -/
theorem delta_and_parity_piecePlace : ∀ (l : TokenLayer n) (j : Index l)
    (φ : Fin (pieceEnds l j) → P) (hφ : ∀ b, colP (φ b) = pieceColour l j b) G,
    piecePlace N ψ l j φ hφ = .inl G →
      (∀ g, G.1.δ g = 0) ∧ ∀ g h, G.1.d g h ≠ 0 → G.1.parity h = G.1.parity g + 1 := by
  have fixed : ∀ {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (φ : B → P)
      (hφ : ∀ b, colP (φ b) = col b) G, fixedPlace N ψ W φ hφ = .inl G →
      (∀ g, G.1.δ g = 0) ∧ ∀ g h, G.1.d g h ≠ 0 → G.1.parity h = G.1.parity g + 1 := by
    intro B col W φ hφ G e
    obtain rfl := Sum.inl.inj e
    exact ⟨fun g => Finsupp.mapRange_zero (hf := map_zero ψ), fun g h hne =>
      not_imp_comm.1 (expand_differential_mem (k := k) (φ := φ) (hφ := hφ) N g h).1 fun e =>
        hne ((congrArg ψ e).trans (map_zero ψ))⟩
  rintro l (i | i | ⟨⟩) φ hφ G e
  · exact fixed _ φ hφ G e
  · exact fixed _ φ hφ G e
  · obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    · exact fixed _ φ hφ G e
    · exact fixed _ φ hφ G e
    · simp [piecePlace] at e

/-- The potential of a piece: its places at the top minus those at the bottom. -/
def piecePotential (k : Type) [CommRing k] (N : ℕ) (l : TokenLayer n) (j : Index l) :
    MvPolynomial (Σ b, Fin (pieceColour l j b)) k :=
  (∑ b with (pieceEnd l j b).isRight = true, boundaryPower k (pieceColour l j) N b) -
    ∑ b with ¬(pieceEnd l j b).isRight = true, boundaryPower k (pieceColour l j) N b

section

variable {K : Type} [Field K] [CharZero K]

/-- The rows of the web of a piece at any state have its potential. -/
theorem sum_rowLeft_mul_rowRight_pieceWeb (l : TokenLayer n) (t : State l) (j : Index l) :
    ∑ r, (pieceWeb l t j).rowLeft K N r * (pieceWeb l t j).rowRight K r =
      (pieceWeb l t j).boundaryInclusion K (piecePotential K N l j) := by
  have : Finite (pieceWeb l t j).Inner := by
    rcases j with i | i | ⟨⟩
    · exact inferInstanceAs (Finite Empty)
    · exact inferInstanceAs (Finite Empty)
    · obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
      · exact f.elim
      · exact inferInstanceAs (Finite Empty)
      · exact inferInstanceAs (Finite Empty)
      · exact inferInstanceAs (Finite (Fin 4))
  have := Fintype.ofFinite (pieceWeb l t j).Inner
  exact MarkedWeb.sum_rowLeft_mul_rowRight_eq_boundary _ K N _ fun b => (inl_mem_iff l t j b).1

/-- A piece is morphic with its potential at its marks. -/
theorem isMorphic_piecePlace {wt : τ → ℤ}
    {ψ : MvPolynomial (Σ p, Fin (colP p)) K →+* MvPolynomial τ K}
    (hψ : ∀ p e, IsWeightedHomogeneous MarkedWeb.varDegree p e →
      IsWeightedHomogeneous wt (ψ p) e)
    {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K}
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism N (χ a b positive t t') 1) :
    ∀ (l : TokenLayer n) (_ : State l) (j : Index l) (φ : Fin (pieceEnds l j) → P)
      (hφ : ∀ b, colP (φ b) = pieceColour l j b),
      ((piecePlace N ψ l j φ hφ).factor N χ ψ).IsMorphic wt ((N : ℤ) + 1)
        (ψ (boundaryAt K φ hφ (piecePotential K N l j)))
  | l, t, .inl i, _, _ =>
    (Factor.isMorphic_ofWeb (sum_rowLeft_mul_rowRight_pieceWeb N l t (.inl i))).map hψ
  | l, t, .inr (.inl i), _, _ =>
    (Factor.isMorphic_ofWeb (sum_rowLeft_mul_rowRight_pieceWeb N l t (.inr (.inl i)))).map hψ
  | (_, .inl f, _), _, .inr (.inr _), _, _ => f.elim
  | (p, .inr (.inl z), q), t, .inr (.inr u), _, _ =>
    (Factor.isMorphic_ofWeb
      (sum_rowLeft_mul_rowRight_pieceWeb N (p, .inr (.inl z), q) t (.inr (.inr u)))).map hψ
  | (p, .inr (.inr (.inl z)), q), t, .inr (.inr u), _, _ =>
    (Factor.isMorphic_ofWeb
      (sum_rowLeft_mul_rowRight_pieceWeb N (p, .inr (.inr (.inl z)), q) t (.inr (.inr u)))).map hψ
  | (p, .inr (.inr (.inr (x, y, o))), q), _, .inr (.inr u), _, _ =>
    (Factor.isMorphic_ofCrossing
      (fun t => sum_rowLeft_mul_rowRight_pieceWeb N (p, .inr (.inr (.inr (x, y, o))), q) t
        (.inr (.inr u))) (hχ _ _ _)).map hψ

end

end TokenLayer

variable {n : ℕ} {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
  (h : IsTokenPath u ls v) (hL : 0 < ls.length) (hf : ∀ i : Fin ls.length,
    ∃ t : TokenLayer.State ls[(i : ℕ)], TokenLayer.Fitting _ t)

/-- The mark of a place at the border of a piece. -/
abbrev pieceMark (x : StagePieceIndex ls) (b : Fin (TokenLayer.pieceEnds _ x.2)) :
    StageEnd u v ⊕ InnerMark u ls :=
  markEquiv h hL (layerMark h x.1 (TokenLayer.pieceEnd _ x.2 b))

include hf in
/-- The marks of a piece have its colours, the crossings having both strands forwards. -/
theorem colour_pieceMark (x : StagePieceIndex ls) (b : Fin (TokenLayer.pieceEnds _ x.2)) :
    Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)
      (pieceMark h hL x b) = TokenLayer.pieceColour _ x.2 b := by
  obtain ⟨t, ht⟩ := hf x.1
  rw [pieceMark, colour_markEquiv, getElem_layerMark]
  exact TokenLayer.tokenLabel_pieceEnd _ t ht _ b

variable (k : Type) [CommRing k] (N : ℕ)

/-- A piece of a stage with the ends at zero. -/
abbrev stagePieceAt (x : StagePieceIndex ls) :
    MappedPlace k (Σ s, Fin (innerColour u ls s))
      (Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)) :=
  TokenLayer.piecePlace N
    (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
    ls[(x.1 : ℕ)] x.2 (pieceMark h hL x) (colour_pieceMark h hL hf x)

/-- The family of the pieces of a stage with the ends at zero. -/
abbrev stagePlaces (j : Fin (pieceCount ls)) :
    MappedPlace k (Σ s, Fin (innerColour u ls s))
      (Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)) :=
  stagePieceAt h hL hf k N (stagePieceEquiv ls j)

/-- The states of the pieces of a stage are those of its layers. -/
def stageStateEquiv : StageStates ls ≃ ∀ j, (stagePlaces h hL hf k N j).State :=
  ((Equiv.piCongrRight fun i : Fin ls.length =>
      TokenLayer.pieceStatesEquiv N _ ls[(i : ℕ)] (fun j => pieceMark h hL ⟨i, j⟩)
        fun j => colour_pieceMark h hL hf ⟨i, j⟩).trans
    (Equiv.piCurry fun i j => (stagePieceAt h hL hf k N ⟨i, j⟩).State).symm).trans
    (Equiv.piCongrLeft' (fun x => (stagePieceAt h hL hf k N x).State) (stagePieceEquiv ls).symm)

/-- The state of a piece at a tuple of states of the layers. -/
theorem stageStateEquiv_apply (τ : StageStates ls) (j : Fin (pieceCount ls)) :
    stageStateEquiv h hL hf k N τ j = TokenLayer.pieceState N _ _ (stagePieceEquiv ls j).2
      (pieceMark h hL _) (colour_pieceMark h hL hf _) (τ (stagePieceEquiv ls j).1) :=
  rfl

/-- **At a tuple of states the family is the glued web with the ends at zero.** -/
theorem mappedResolution_stage (τ : StageStates ls) (hτ : ∀ i, TokenLayer.Fitting _ (τ i)) :
    mappedResolution N
        (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
        (stagePlaces h hL hf k N) (stageStateEquiv h hL hf k N τ) =
      (isGluing_stagePieces h hL τ hτ).reducedFactors k N :=
  funext fun j => TokenLayer.web_piecePlace N _ _ (stagePieceEquiv ls j).2 (pieceMark h hL _)
    (colour_pieceMark h hL hf _) (τ (stagePieceEquiv ls j).1)

/-- A sum over the pieces is one over the layers and their pieces. -/
theorem sum_stagePieces {M : Type*} [AddCommMonoid M] (f : StagePieceIndex ls → M) :
    ∑ j, f (stagePieceEquiv ls j) = ∑ i, ∑ idx, f ⟨i, idx⟩ :=
  ((stagePieceEquiv ls).sum_comp f).trans (Fintype.sum_sigma f)

/-- The degree of a tuple of states is the sum of those of the layers. -/
theorem sum_degree_stagePlaces (τ : StageStates ls) :
    ∑ j, (stagePlaces h hL hf k N j).degree (stageStateEquiv h hL hf k N τ j) =
      ∑ i, TokenLayer.crossingDegree _ (τ i) := by
  refine (sum_stagePieces fun x : StagePieceIndex ls => (stagePieceAt h hL hf k N x).degree
    (TokenLayer.pieceState N _ _ x.2 (pieceMark h hL x) (colour_pieceMark h hL hf x)
      (τ x.1))).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact TokenLayer.sum_degree_piecePlace N _ _ (fun j => pieceMark h hL ⟨i, j⟩)
    (fun j => colour_pieceMark h hL hf ⟨i, j⟩) (τ i)

/-- The shift of parity of the family is the sum of those of the layers. -/
theorem sum_parityShift_stagePlaces :
    ∑ j, (stagePlaces h hL hf k N j).parityShift =
      ∑ i : Fin ls.length, TokenLayer.crossingParity ls[(i : ℕ)] := by
  refine (sum_stagePieces fun x : StagePieceIndex ls =>
    (stagePieceAt h hL hf k N x).parityShift).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact TokenLayer.sum_parityShift_piecePlace N _ _ (fun j => pieceMark h hL ⟨i, j⟩)
    fun j => colour_pieceMark h hL hf ⟨i, j⟩

/-- The shift of the quantum degree of a tuple of states is the sum of those of the layers. -/
theorem sum_qShift_stagePlaces (τ : StageStates ls) :
    ∑ j, (stagePlaces h hL hf k N j).qShift N (stageStateEquiv h hL hf k N τ j) =
      ∑ i, TokenLayer.crossingQShift N _ (τ i) := by
  refine (sum_stagePieces fun x : StagePieceIndex ls => (stagePieceAt h hL hf k N x).qShift N
    (TokenLayer.pieceState N _ _ x.2 (pieceMark h hL x) (colour_pieceMark h hL hf x)
      (τ x.1))).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact TokenLayer.sum_qShift_piecePlace N _ _ (fun j => pieceMark h hL ⟨i, j⟩)
    (fun j => colour_pieceMark h hL hf ⟨i, j⟩) (τ i)

/-- `d` flips the parity in the fixed factors of a stage. -/
theorem parity_d_stagePlaces (j : Fin (pieceCount ls))
    (G : {G : Factor k (Σ s, Fin (innerColour u ls s)) // ∀ g, G.homDegree g = 0})
    (hG : stagePlaces h hL hf k N j = .inl G) :
    ∀ g g', G.1.d g g' ≠ 0 → G.1.parity g' = G.1.parity g + 1 :=
  (TokenLayer.delta_and_parity_piecePlace N _ _ (stagePieceEquiv ls j).2 _ _ G hG).2

variable {k N} {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
  (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}

/-- The family of a stage is graded. -/
theorem isDeltaGraded_stage (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism N (χ a b positive t t') 1) (j : Fin (pieceCount ls)) :
    (mappedFamily N χ
      (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf k N) j).IsDeltaGraded MarkedWeb.varDegree :=
  isDeltaGraded_mappedFamily (fun _ _ => isWeightedHomogeneous_killEnds) hχ
    (fun j' G hG => (TokenLayer.delta_and_parity_piecePlace N _ _ (stagePieceEquiv ls j').2 _ _ G
      hG).1) j

/-- **The complex of the family of a stage has potential zero**, its two differentials commute
and that of the factorizations has degree `N + 1`. -/
theorem isTotalComplex_stage {K : Type} [Field K] [CharZero K]
    {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K}
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism N (χ a b positive t t') 1) :
    IsTotalComplex (mappedFamily N χ
      (killEnds K (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf K N)) MarkedWeb.varDegree ((N : ℤ) + 1) := by
  classical
  choose τ hτ using id hf
  have hg := isGluing_stagePieces h hL τ hτ
  let u' := fun j : Fin (pieceCount ls) =>
    TokenLayer.piecePotential K N _ (stagePieceEquiv ls j).2
  refine isTotalComplex_of_potential (w := fun j => killEnds K _ _
    (boundaryAt K (stageMarks h hL j) (hg.colour_eq j) (u' j))) (fun j => ?_) ?_
  · exact TokenLayer.isMorphic_piecePlace N (fun _ _ => isWeightedHomogeneous_killEnds) hχ _
      (τ _) (stagePieceEquiv ls j).2 (pieceMark h hL _) _
  · have hsum : ∑ j, boundaryAt K (stageMarks h hL j) (hg.colour_eq j) (u' j) =
        rename (fun x => ⟨Sum.inl x.1, x.2⟩)
          (endPotential K (u.map tokenLabel) (v.map tokenLabel) N) :=
      rename_injective _ hg.markVar_injective
        (((hg.sum_rowLeft_mul_rowRight_eq_markHom K N u' fun j =>
          TokenLayer.sum_rowLeft_mul_rowRight_pieceWeb N _ _ _).symm.trans
            (sum_rowLeft_mul_rowRight_stage h hL τ hτ K N)).trans
              (hg.boundaryInclusion_web K _))
    rw [← map_sum, hsum, killEnds_rename_inl]
    simp [endPotential, constantCoeff_boundaryPower]

end FoamCat

end
