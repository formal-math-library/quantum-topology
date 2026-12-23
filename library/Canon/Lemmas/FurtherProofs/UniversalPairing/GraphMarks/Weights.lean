/-
Numbers of extensions to pieces, from the moments of the weights of the pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.MultisetMoments
import Canon.Lemmas.FurtherProofs.UniversalPairing.NaturalPoints
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Action.Sigma

/-!
# Pieces and their weights

A group `X` acts on a coloured set of points and on sets of pieces of several kinds.  Each piece
carries elements of `X` and points.  A homomorphism of `X` to a finite group `G` with an equivariant
map of the points has a weight: the sum, over the orbits of pieces, of a function of the images of
their elements and points.  If the moments of all these weights, over all extensions of all data on
the boundary, agree for `X` and `Y`, then all data have as many extensions to the points and pieces
of `X` as to those of `Y`.

## Main definitions

* `UniversalPairing.PieceMarking`: points and pieces, and `UniversalPairing.PieceMarking.total`: all
  of them as one marked set.
* `UniversalPairing.PieceMarking.weight`: the weights.

## Main results

* `UniversalPairing.PieceMarking.sameExtensions`: equal moments give equal numbers of extensions.
-/

open Function MulAction

namespace UniversalPairing

section Equivariant

variable {X P G E : Type*} [Group X] [MulAction X P] [Group G] [MulAction G E]

/-- Every point is in the orbit of the chosen point of its orbit. -/
theorem exists_smul_out_eq (p : P) : ∃ x : X, x • (Quotient.mk (orbitRel X P) p).out = p :=
  orbitRel_apply.1 ((orbitRel X P).symm (Quotient.mk_out p))

/-- The equivariant maps with values in given sets are the choices of one value for every orbit. -/
noncomputable def equivariantEquiv (ρ : X →* G) (R : P → Set E)
    (hR : ∀ x p, ∀ e ∈ R p, ρ x • e ∈ R (x • p))
    (hstab : ∀ p, ∀ e ∈ R p, ∀ x : X, x • p = p → ρ x • e = e) :
    {ψ : P → E // (∀ x p, ψ (x • p) = ρ x • ψ p) ∧ ∀ p, ψ p ∈ R p} ≃
      ∀ c : orbitRel.Quotient X P, R c.out where
  toFun ψ c := ⟨ψ.1 c.out, ψ.2.2 _⟩
  invFun g := ⟨fun p => ρ (exists_smul_out_eq (X := X) p).choose • (g (Quotient.mk _ p) : E), by
    have key : ∀ (x y : X) (c : orbitRel.Quotient X P), x • c.out = y • c.out →
        ρ x • (g c : E) = ρ y • (g c : E) := fun x y c h => by
      have h' := hstab _ _ (g c).2 (y⁻¹ * x) (by rw [mul_smul, h, inv_smul_smul])
      rwa [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at h'
    refine ⟨fun x p => ?_, fun p => ?_⟩
    · have hc : (Quotient.mk (orbitRel X P) (x • p)) = Quotient.mk _ p :=
        Quotient.sound (orbitRel_apply.2 ⟨x, rfl⟩)
      have h1 := (exists_smul_out_eq (X := X) (x • p)).choose_spec
      have h2 := (exists_smul_out_eq (X := X) p).choose_spec
      have h3 : (g (Quotient.mk _ (x • p)) : E) = g (Quotient.mk _ p) :=
        congrArg (fun c => (g c : E)) hc
      change ρ (exists_smul_out_eq (X := X) (x • p)).choose • (g (Quotient.mk _ (x • p)) : E) = _
      rw [h3, smul_smul, ← map_mul]
      refine key _ _ _ ?_
      rw [mul_smul, h2]
      exact (congrArg (fun c : orbitRel.Quotient X P =>
        (exists_smul_out_eq (X := X) (x • p)).choose • c.out) hc).symm.trans h1
    · have h := hR (exists_smul_out_eq (X := X) p).choose _ _ (g (Quotient.mk _ p)).2
      rwa [(exists_smul_out_eq (X := X) p).choose_spec] at h⟩
  left_inv ψ := Subtype.ext (funext fun p => by
    change ρ _ • ψ.1 _ = ψ.1 p
    rw [← ψ.2.1, (exists_smul_out_eq (X := X) p).choose_spec])
  right_inv g := funext fun c => Subtype.ext (by
    have hc : Quotient.mk (orbitRel X P) c.out = c := Quotient.out_eq c
    have h1 := (exists_smul_out_eq (X := X) c.out).choose_spec
    change ρ (exists_smul_out_eq (X := X) c.out).choose • (g (Quotient.mk _ c.out) : E) = g c
    rw [congrArg (fun c => (g c : E)) hc]
    refine hstab _ _ (g c).2 _ ?_
    exact (congrArg (fun c' : orbitRel.Quotient X P =>
        (exists_smul_out_eq (X := X) c.out).choose • c'.out) hc).symm.trans h1)

end Equivariant

/-- Sets of pieces of several kinds over a coloured set `W` of points: each piece carries elements
of the group and points. -/
structure PieceMarking {Λ : Type*} (O Q : Λ → Type*) (C X W : Type*) (P : Λ → Type*) [Group X]
    [MulAction X W] [∀ l, MulAction X (P l)] where
  /-- The colour of a point. -/
  col : W → C
  /-- The points at a piece. -/
  op (l : Λ) : O l → P l → W
  /-- The elements of the group that belong to a piece. -/
  val (l : Λ) : Q l → P l → X
  col_smul (x : X) (w : W) : col (x • w) = col w
  op_smul (l : Λ) (o : O l) (x : X) (p : P l) : op l o (x • p) = x • op l o p
  val_smul (l : Λ) (q : Q l) (x : X) (p : P l) : val l q (x • p) = x * val l q p * x⁻¹

namespace PieceMarking

variable {Λ : Type*} {O Q : Λ → Type*} {C X W : Type*} {P : Λ → Type*} [Group X] [MulAction X W]
  [∀ l, MulAction X (P l)] (A : PieceMarking O Q C X W P)

/-- The points as a marked set, with trivial operations and elements of the group. -/
def points : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) X W where
  op _ w := w
  val _ _ := 1
  col w := .inl (A.col w)
  op_smul _ _ _ := rfl
  val_smul _ _ _ := by group
  col_smul _ _ := congrArg _ (A.col_smul _ _)

open Classical in
/-- **The points and pieces as one marked set.**  The operations and elements of the pieces of one
kind are trivial on all other points. -/
noncomputable def total : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) X (W ⊕ Σ l, P l) where
  op o := Sum.elim .inl fun p => if h : p.1 = o.1 then .inl (A.op o.1 o.2 (h ▸ p.2)) else .inr p
  val q := Sum.elim (fun _ => 1) fun p => if h : p.1 = q.1 then A.val q.1 q.2 (h ▸ p.2) else 1
  col := Sum.map A.col Sigma.fst
  op_smul := by
    rintro ⟨l, o⟩ x (w | ⟨l', p⟩)
    · rfl
    · by_cases h : l' = l
      · subst h
        simp [Sigma.smul_mk, A.op_smul]
      · simp [Sigma.smul_mk, h]
  val_smul := by
    rintro ⟨l, q⟩ x (w | ⟨l', p⟩)
    · simp
    · by_cases h : l' = l
      · subst h
        simp [Sigma.smul_mk, A.val_smul]
      · simp [Sigma.smul_mk, h]
  col_smul := by
    rintro x (w | ⟨l, p⟩)
    · exact congrArg Sum.inl (A.col_smul x w)
    · rfl

@[simp]
theorem total_op_inl (o : Σ l, O l) (w : W) : A.total.op o (.inl w) = .inl w :=
  rfl

@[simp]
theorem total_op_inr {l : Λ} (o : O l) (p : P l) :
    A.total.op ⟨l, o⟩ (.inr ⟨l, p⟩) = .inl (A.op l o p) :=
  dif_pos rfl

theorem total_op_of_ne {o : Σ l, O l} {p : Σ l, P l} (h : p.1 ≠ o.1) :
    A.total.op o (.inr p) = .inr p :=
  dif_neg h

@[simp]
theorem total_val_inl (q : Σ l, Q l) (w : W) : A.total.val q (.inl w) = 1 :=
  rfl

@[simp]
theorem total_val_inr {l : Λ} (q : Q l) (p : P l) :
    A.total.val ⟨l, q⟩ (.inr ⟨l, p⟩) = A.val l q p :=
  dif_pos rfl

theorem total_val_of_ne {q : Σ l, Q l} {p : Σ l, P l} (h : p.1 ≠ q.1) :
    A.total.val q (.inr p) = 1 :=
  dif_neg h

section Values

variable {G E : Type*} [Group G] [MulAction G E] {D : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) G E}

/-- The points of a marked set that can be the value of a piece, when the images `φ` of its elements
and `ψ` of its points are given.  The elements in `R` fix the piece. -/
def pieceValues (R : ∀ l, Set (Q l)) (D : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) G E) (l : Λ)
    (φ : Q l → G) (ψ : O l → E) : Set E :=
  {e | D.col e = .inr l ∧ (∀ o, D.op ⟨l, o⟩ e = ψ o) ∧ (∀ q, D.val ⟨l, q⟩ e = φ q) ∧
    (∀ o : Σ l, O l, l ≠ o.1 → D.op o e = e) ∧ (∀ q : Σ l, Q l, l ≠ q.1 → D.val q e = 1) ∧
      ∀ q ∈ R l, φ q • e = e}

theorem smul_mem_pieceValues {R : ∀ l, Set (Q l)} {l : Λ} {φ : Q l → G} {ψ : O l → E} {e : E}
    (h : e ∈ pieceValues R D l φ ψ) (g : G) :
    g • e ∈ pieceValues R D l (fun q => g * φ q * g⁻¹) fun o => g • ψ o := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨(D.col_smul _ _).trans h1, fun o => (D.op_smul _ _ _).trans (congrArg _ (h2 o)),
    fun q => (D.val_smul _ _ _).trans (by rw [h3]), fun o ho => (D.op_smul _ _ _).trans
      (congrArg _ (h4 o ho)), fun q hq => (D.val_smul _ _ _).trans (by rw [h5 q hq]; group),
    fun q hq => ?_⟩
  rw [mul_smul, mul_smul, inv_smul_smul, h6 q hq]

/-- The number of values is invariant under conjugation. -/
theorem card_pieceValues_conj (R : ∀ l, Set (Q l)) (l : Λ) (φ : Q l → G) (ψ : O l → E) (g : G) :
    Nat.card (pieceValues R D l (fun q => g * φ q * g⁻¹) fun o => g • ψ o) =
      Nat.card (pieceValues R D l φ ψ) := by
  have hmem : ∀ e ∈ pieceValues R D l (fun q => g * φ q * g⁻¹) fun o => g • ψ o,
      g⁻¹ • e ∈ pieceValues R D l φ ψ := fun e he => by
    have h := smul_mem_pieceValues he g⁻¹
    simp only [inv_smul_smul] at h
    convert h using 2
    group
  exact (Nat.card_congr
    { toFun := fun e => ⟨g • (e : E), smul_mem_pieceValues e.2 g⟩
      invFun := fun e => ⟨g⁻¹ • (e : E), hmem _ e.2⟩
      left_inv := fun e => Subtype.ext (inv_smul_smul g (e : E))
      right_inv := fun e => Subtype.ext (smul_inv_smul g (e : E)) }).symm

variable {ι : Type*} {L M : ι → Type*} [∀ i, Group (L i)] {a : ∀ i, L i →* X} {m : ∀ i, M i → W}
  {σ : ∀ i, L i →* G} {μ : ∀ i, M i → E} {R : ∀ l, Set (Q l)}

/-- An extension to the points and pieces is an extension to the points with equivariant maps of the
pieces of each kind. -/
def totalEquiv (hR : ∀ l, ∀ q ∈ R l, ∀ p, A.val l q p • p = p) :
    MarkedExtensions A.total a (fun i t => .inl (m i t)) D σ μ ≃
      Σ f : MarkedExtensions A.points a m D σ μ, ∀ l, {ψ : P l → E //
        (∀ x p, ψ (x • p) = f.1.1 x • ψ p) ∧ ∀ p, ψ p ∈ pieceValues R D l
          (fun q => f.1.1 (A.val l q p)) fun o => f.1.2.2 (A.op l o p)} where
  toFun f := ⟨⟨(f.1.1, f.1.2.1, f.1.2.2 ∘ .inl),
      { map_smul x w := f.2.map_smul x (.inl w)
        map_op o w := f.2.map_op o (.inl w)
        map_val q w := f.2.map_val q (.inl w)
        map_col w := f.2.map_col (.inl w)
        map_hom := f.2.map_hom
        map_mark := f.2.map_mark }⟩, fun l => ⟨fun p => f.1.2.2 (.inr ⟨l, p⟩),
      fun x p => f.2.map_smul x (.inr ⟨l, p⟩), fun p =>
        ⟨f.2.map_col (.inr ⟨l, p⟩), fun o => by
          rw [← f.2.map_op, total_op_inr]
          rfl, fun q => by rw [← f.2.map_val, total_val_inr], fun o ho => by
          rw [← f.2.map_op, total_op_of_ne A (p := ⟨l, p⟩) ho], fun q hq => by
          rw [← f.2.map_val, total_val_of_ne A (p := ⟨l, p⟩) hq, map_one], fun q hq => by
          have h := f.2.map_smul (A.val l q p) (.inr ⟨l, p⟩)
          rw [← h, Sum.smul_inr, Sigma.smul_mk, hR l q hq]⟩⟩⟩
  invFun f := ⟨(f.1.1.1, f.1.1.2.1, Sum.elim f.1.1.2.2 fun p => (f.2 p.1).1 p.2),
    { map_smul x := by
        rintro (w | ⟨l, p⟩)
        · exact f.1.2.map_smul x w
        · exact (f.2 l).2.1 x p
      map_op o := by
        rintro (w | ⟨l, p⟩)
        · exact f.1.2.map_op o w
        · obtain ⟨l', o⟩ := o
          by_cases h : l = l'
          · subst h
            rw [total_op_inr]
            exact (((f.2 l).2.2 p).2.1 o).symm
          · rw [total_op_of_ne A (p := ⟨l, p⟩) h]
            exact (((f.2 l).2.2 p).2.2.2.1 ⟨l', o⟩ h).symm
      map_val q := by
        rintro (w | ⟨l, p⟩)
        · exact f.1.2.map_val q w
        · obtain ⟨l', q⟩ := q
          by_cases h : l = l'
          · subst h
            rw [total_val_inr]
            exact (((f.2 l).2.2 p).2.2.1 q).symm
          · rw [total_val_of_ne A (p := ⟨l, p⟩) h, map_one]
            exact (((f.2 l).2.2 p).2.2.2.2.1 ⟨l', q⟩ h).symm
      map_col := by
        rintro (w | ⟨l, p⟩)
        · exact f.1.2.map_col w
        · exact ((f.2 l).2.2 p).1
      map_hom := f.1.2.map_hom
      map_mark := f.1.2.map_mark }⟩
  left_inv f := Subtype.ext (Prod.ext rfl (Prod.ext rfl (funext (by rintro (w | p) <;> rfl))))
  right_inv f := rfl

end Values

section Moments

variable {Λ ι : Type} [Fintype Λ] {O Q : Λ → Type} {C X W Y V G E : Type} {P P' : Λ → Type}
  {L M : ι → Type*} [∀ i, Group (L i)] [Group X] [MulAction X W] [∀ l, MulAction X (P l)]
  [Group Y] [MulAction Y V] [∀ l, MulAction Y (P' l)] [Group G] [MulAction G E]
  {a : ∀ i, L i →* X} {m : ∀ i, M i → W} {b : ∀ i, L i →* Y} {n : ∀ i, M i → V}
  (A : PieceMarking O Q C X W P) (B : PieceMarking O Q C Y V P')

/-- **The weight of a homomorphism and an equivariant map of the points**: the sum of a function of
the images of the elements and points of a piece, over the orbits of pieces of all kinds. -/
noncomputable def weight (u : ∀ l, PieceWeight G E (O l) (Q l)) (ρ : X →* G) (f : W → E) : ℝ :=
  ∑ l, ∑ᶠ c : orbitRel.Quotient X (P l),
    (u l).toFun (fun q => ρ (A.val l q c.out)) fun o => f (A.op l o c.out)

/-- The images of the elements and points of a piece, up to conjugation. -/
def imageSetoid (G E O Q : Type) [Group G] [MulAction G E] : Setoid ((Q → G) × (O → E)) where
  r s t := ∃ g : G, (fun q => g * s.1 q * g⁻¹) = t.1 ∧ (fun o => g • s.2 o) = t.2
  iseqv :=
    { refl := fun s => ⟨1, by simp, by simp⟩
      symm := fun {s t} ⟨g, h, h'⟩ => ⟨g⁻¹, by
        rw [← h]
        funext q
        group, by
        rw [← h']
        funext o
        exact inv_smul_smul _ _⟩
      trans := fun {s t r} ⟨g, h, h'⟩ ⟨k, e, e'⟩ => ⟨k * g, by
        rw [← e, ← h]
        funext q
        group, by
        rw [← e', ← h']
        funext o
        exact mul_smul _ _ _⟩ }

/-- The images of all pieces, up to conjugation, as a multiset. -/
noncomputable def images [∀ l, Fintype (orbitRel.Quotient X (P l))] (ρ : X →* G) (f : W → E) :
    Multiset (Σ l, Quotient (imageSetoid G E (O l) (Q l))) :=
  (Finset.univ : Finset (Σ l, orbitRel.Quotient X (P l))).val.map fun c =>
    ⟨c.1, Quotient.mk _ (fun q => ρ (A.val c.1 q c.2.out), fun o => f (A.op c.1 o c.2.out))⟩

/-- A function of the images of pieces of all kinds gives weights of the pieces of each kind. -/
def classWeight (u : (Σ l, Quotient (imageSetoid G E (O l) (Q l))) → ℝ) (l : Λ) :
    PieceWeight G E (O l) (Q l) where
  toFun φ ψ := u ⟨l, Quotient.mk _ (φ, ψ)⟩
  conj g φ ψ := congrArg (fun t => u ⟨l, t⟩) (Quotient.sound ⟨g⁻¹, by
    funext q
    group, by
    funext o
    exact inv_smul_smul _ _⟩)

/-- The sum of a function over the images of the pieces is a weight. -/
theorem sum_map_images [∀ l, Fintype (orbitRel.Quotient X (P l))] (ρ : X →* G) (f : W → E)
    (u : (Σ l, Quotient (imageSetoid G E (O l) (Q l))) → ℝ) :
    ((A.images ρ f).map u).sum = A.weight (classWeight u) ρ f := by
  rw [images, Multiset.map_map, weight]
  simp only [finsum_eq_sum_of_fintype]
  exact Fintype.sum_sigma _

variable {D : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) G E} {σ : ∀ i, L i →* G} {μ : ∀ i, M i → E}
  {R : ∀ l, Set (Q l)}

/-- The number of values of a piece as a function of its image. -/
noncomputable def valueNumber (R : ∀ l, Set (Q l))
    (D : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) G E) :
    (Σ l, Quotient (imageSetoid G E (O l) (Q l))) → ℝ := fun t =>
  Quotient.lift (fun s => (Nat.card (pieceValues R D t.1 s.1 s.2) : ℝ)) (by
    rintro ⟨φ, ψ⟩ ⟨φ', ψ'⟩ ⟨g, h, h'⟩
    dsimp only at h h' ⊢
    rw [← h, ← h', card_pieceValues_conj]) t.2

/-- **The number of extensions to the points and pieces** is a sum over the extensions to the points
of a function of the images of the pieces. -/
theorem card_total_eq [∀ l, Fintype (orbitRel.Quotient X (P l))] [Finite E]
    [Fintype (MarkedExtensions A.points a m D σ μ)]
    (hR : ∀ l, ∀ q ∈ R l, ∀ p, A.val l q p • p = p)
    (hstab : ∀ l p, stabilizer X p ≤ Subgroup.closure ((fun q => A.val l q p) '' R l)) :
    (Nat.card (MarkedExtensions A.total a (fun i t => .inl (m i t)) D σ μ) : ℝ) =
      ∑ f : MarkedExtensions A.points a m D σ μ,
        ((A.images f.1.1 f.1.2.2).map (valueNumber R D)).prod := by
  have e : ∀ (f : MarkedExtensions A.points a m D σ μ) (l : Λ), {ψ : P l → E //
        (∀ x p, ψ (x • p) = f.1.1 x • ψ p) ∧ ∀ p, ψ p ∈ pieceValues R D l
          (fun q => f.1.1 (A.val l q p)) fun o => f.1.2.2 (A.op l o p)} ≃
      ∀ c : orbitRel.Quotient X (P l), pieceValues R D l (fun q => f.1.1 (A.val l q c.out))
        fun o => f.1.2.2 (A.op l o c.out) := fun f l =>
    equivariantEquiv f.1.1 (fun p => pieceValues R D l (fun q => f.1.1 (A.val l q p))
      fun o => f.1.2.2 (A.op l o p)) (fun x p e he => by
        have h := smul_mem_pieceValues he (f.1.1 x)
        simpa only [A.val_smul, A.op_smul, map_mul, map_inv, ← f.2.map_smul] using h)
      fun p e he x hx => by
        have h : stabilizer X p ≤ (stabilizer G e).comap f.1.1 := (hstab l p).trans <| by
          rw [Subgroup.closure_le]
          rintro _ ⟨q, hq, rfl⟩
          exact he.2.2.2.2.2 q hq
        exact h hx
  have : ∀ (f : MarkedExtensions A.points a m D σ μ) (l : Λ), Finite {ψ : P l → E //
        (∀ x p, ψ (x • p) = f.1.1 x • ψ p) ∧ ∀ p, ψ p ∈ pieceValues R D l
          (fun q => f.1.1 (A.val l q p)) fun o => f.1.2.2 (A.op l o p)} :=
    fun f l => .of_equiv _ (e f l).symm
  rw [Nat.card_congr (A.totalEquiv hR), Nat.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Nat.card_pi, Nat.cast_prod, images, Multiset.map_map]
  refine Eq.trans (Finset.prod_congr rfl fun l _ => ?_) (Fintype.prod_sigma _).symm
  rw [Nat.card_congr (e f l), Nat.card_pi, Nat.cast_prod]
  rfl

/-- **Equal moments of all weights give equal numbers of extensions.**  If the moments of the
weights agree for the extensions of all data to the points of `X` and of `Y`, then all data have as
many extensions to the points and pieces of `X` as to those of `Y`. -/
theorem sameExtensions [Finite ι] [Group.FG X] [Group.FG Y] [Finite (orbitRel.Quotient X W)]
    [Finite (orbitRel.Quotient Y V)] [∀ l, Finite (orbitRel.Quotient X (P l))]
    [∀ l, Finite (orbitRel.Quotient Y (P' l))]
    (hR : ∀ l, ∀ q ∈ R l, ∀ p, A.val l q p • p = p)
    (hstab : ∀ l p, stabilizer X p ≤ Subgroup.closure ((fun q => A.val l q p) '' R l))
    (hR' : ∀ l, ∀ q ∈ R l, ∀ p, B.val l q p • p = p)
    (hstab' : ∀ l p, stabilizer Y p ≤ Subgroup.closure ((fun q => B.val l q p) '' R l))
    (h : ∀ (G E : Type) [Group G] [Finite G] [MulAction G E] [Finite E]
      (D : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) G E) (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E)
      (u : ∀ l, PieceWeight G E (O l) (Q l)) (d : ℕ),
        ∑ᶠ f : MarkedExtensions A.points a m D σ μ, A.weight u f.1.1 f.1.2.2 ^ d =
          ∑ᶠ f : MarkedExtensions B.points b n D σ μ, B.weight u f.1.1 f.1.2.2 ^ d) :
    SameExtensions A.total a (fun i t => .inl (m i t)) B.total b fun i t => .inl (n i t) := by
  intro G E _ _ _ _ D σ μ
  have := finite_monoidHom X G
  have := finite_monoidHom Y G
  have := finite_markedExtensions (a := a) (m := m) (B := D) (σ := σ) (μ := μ) A.points
  have := finite_markedExtensions (a := b) (m := n) (B := D) (σ := σ) (μ := μ) B.points
  let _ := Fintype.ofFinite (MarkedExtensions A.points a m D σ μ)
  let _ := Fintype.ofFinite (MarkedExtensions B.points b n D σ μ)
  let _ := fun l => Fintype.ofFinite (orbitRel.Quotient X (P l))
  let _ := fun l => Fintype.ofFinite (orbitRel.Quotient Y (P' l))
  refine Nat.cast_injective (R := ℝ) ?_
  rw [A.card_total_eq hR hstab, B.card_total_eq hR' hstab', ← sub_eq_zero]
  have key := sum_mul_eq_zero_of_moments
    (Ω := MarkedExtensions A.points a m D σ μ ⊕ MarkedExtensions B.points b n D σ μ)
    (Sum.elim 1 (-1)) (Sum.elim (fun f => A.images f.1.1 f.1.2.2) fun f => B.images f.1.1 f.1.2.2)
    (fun u d => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply, one_mul, neg_mul,
        Finset.sum_neg_distrib, sum_map_images]
      have h' := h G E D σ μ (classWeight u) d
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h'
      rw [h', add_neg_cancel]) fun N => (N.map (valueNumber R D)).prod
  rw [Fintype.sum_sum_type] at key
  simpa only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply, one_mul, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg] using key

end Moments

end PieceMarking

end UniversalPairing
