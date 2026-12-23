/-
The value of a stage at a tuple of states.
-/
import Canon.Lemmas.FoamCategories.Comparison.GluedMaps
import Canon.Lemmas.FoamCategories.Comparison.GradedBimodules
import Canon.Lemmas.FoamCategories.Comparison.SegmentMap
import Canon.Lemmas.FoamCategories.Comparison.StagePotential
import Canon.Lemmas.FoamCategories.Comparison.StageWords

/-!
# The value of a stage at a tuple of states

At a tuple of states the word of a stage is, up to marks, the web glued from the pieces of its
layers, and the two have one shift.  So the pieces of the homology of the word modulo the
augmentation of the ends are the homology of the factors of the pieces with the ends at zero, in
the same parity and degree, and a map of modules that the equivalence takes to one lifted by a
product of morphisms of the pieces is that product on representatives.

* `FoamCat.MarkedWeb.SegmentEquiv.homologyPieceEquiv`: the pieces of equivalent webs.
* `FoamCat.wordAct_webAct_mono`: words lead on under a greater bound of the labels.
* `FoamCat.shift_stage`: **the glued web of a stage has the shift of its word.**
* `FoamCat.stageValue`: **the value of a tuple of states.**
* `FoamCat.IsGluing.segmentValue_homologyMap`: **its maps on representatives.**
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory Diagram.Layered

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col} {k : Type} [Field k] [CharZero k]
  {N : ℕ} {w : MvPolynomial (Σ b, Fin (col b)) k}
  {hexact : Koszul.IsExact (W.rowRight k)}
  {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w}
  {hexact' : Koszul.IsExact (W'.rowRight k)}
  {hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w}

/-- **Webs with the same vertices up to marks have the same pieces**, moved by the difference of
their shifts. -/
def SegmentEquiv.homologyPieceEquiv (e : SegmentEquiv W W')
    (J : Ideal (MvPolynomial W.BoundaryVar k)) (ε : ZMod 2) {j j' : ℤ}
    (hj : j + (W'.shift - W.shift) = j') :
    W.homologyPiece N w hexact hW J ε j ≃ₗ[k] W'.homologyPiece N w hexact' hW' J ε j' where
  toFun q := ⟨Koszul.Stabilisation.homologyMap J
    (e.toMap.quotMap : _ →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Quot) q.1,
    hj ▸ e.toMap.homologyMap_quotMap_mem_homologyPiece q.2⟩
  invFun q := ⟨Koszul.Stabilisation.homologyMap J
    (e.invMap.quotMap : _ →ₗ[MvPolynomial W.BoundaryVar k]
      (W.stabilisation N w hexact hW).Quot) q.1, by
    have := e.invMap.homologyMap_quotMap_mem_homologyPiece (hexact' := hexact) (hW' := hW) q.2
    rwa [show j' + (W.shift - W'.shift) = j by rw [← hj]; ring] at this⟩
  left_inv q := Subtype.ext ((e.homologyEquiv J).symm_apply_apply q.1)
  right_inv q := Subtype.ext ((e.homologyEquiv J).apply_symm_apply q.1)
  map_add' q q' := Subtype.ext (map_add (Koszul.Stabilisation.homologyMap J _) q.1 q'.1)
  map_smul' c q := Subtype.ext (map_smul (Koszul.Stabilisation.homologyMap J _)
    (C c : MvPolynomial W.BoundaryVar k) q.1)

end MarkedWeb

namespace IsGluing

variable {E I : Type} {colE : E → ℕ} {colI : I → ℕ} [Fintype I] {m : ℕ} {B : Fin m → Type}
  {col : ∀ i, B i → ℕ} {P P' : ∀ i, MarkedWeb (B i) (col i)} {μ : ∀ i, B i → E ⊕ I}
  (G : IsGluing colE colI P μ) {k : Type} [Field k] [CharZero k] (N : ℕ)
  {w : MvPolynomial (Σ b, Fin (colE b)) k} {W : MarkedWeb E colE}
  {hexact : Koszul.IsExact (W.rowRight k)}
  {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w}
  {hexactG : Koszul.IsExact (G.web.rowRight k)}
  {hwG : ∑ r, G.web.rowLeft k N r * G.web.rowRight k r = G.web.boundaryInclusion k w}
  (e : MarkedWeb.SegmentEquiv W G.web) (ε : ZMod 2) {j : ℤ}
  (hs : j + (G.web.shift - W.shift) = j)

/-- The pieces of a web that is a glued web up to marks, of the same shift, are the homology of
the factors of the pieces with the ends at zero. -/
def segmentValue : W.homologyPiece N w hexact hW (RingHom.ker constantCoeff) ε j ≃ₗ[k]
    ColouredKR.homologyPart (G.reducedFactors k N) MarkedWeb.varDegree ε 0 j :=
  (e.homologyPieceEquiv (hexact' := hexactG) (hW' := hwG) _ ε hs).trans
    (G.homologyEquiv _ _ ε j)

variable {ε} (G' : IsGluing colE colI P' μ) {W' : MarkedWeb E colE}
  {hexact₁ : Koszul.IsExact (W'.rowRight k)}
  {hW₁ : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w}
  {hexactG' : Koszul.IsExact (G'.web.rowRight k)}
  {hwG' : ∑ r, G'.web.rowLeft k N r * G'.web.rowRight k r = G'.web.boundaryInclusion k w}
  (e' : MarkedWeb.SegmentEquiv W' G'.web) {f : ∀ i, (P i).Space k →ₗ[k] (P' i).Space k}
  {d : Fin m → ℤ}

omit [CharZero k] in
/-- **The maps of values on representatives.**  If the equivalences take a map of modules to one
that a product of morphisms of the pieces lifts, then the map of values is the product with the
ends at zero. -/
theorem segmentValue_homologyMap (hf : ∀ i, MarkedWeb.IsMorphism N (f i) (d i))
    {φ : (W.stabilisation N w hexact hW).Quot →ₗ[MvPolynomial (Σ b, Fin (colE b)) k]
      (W'.stabilisation N w hexact₁ hW₁).Quot}
    {ψ : (G.web.stabilisation N w hexactG hwG).Quot →ₗ[MvPolynomial (Σ b, Fin (colE b)) k]
      (G'.web.stabilisation N w hexactG' hwG').Quot}
    (hψ : e'.toMap.quotMap ∘ₗ φ = ψ ∘ₗ e.toMap.quotMap)
    {F : (G.web.stabilisation N w hexactG hwG).Space →ₗ[MvPolynomial (Σ b, Fin (colE b)) k]
      (G'.web.stabilisation N w hexactG' hwG').Space}
    (hF : Koszul.Stabilisation.IsLift ψ F) (hFx : ∀ x, F x = G.glueMap G' f x)
    {j' : ℤ} (hj : j + ∑ i, d i = j') (hs' : j' + (G'.web.shift - W'.shift) = j')
    (q : W.homologyPiece N w hexact hW (RingHom.ker constantCoeff) ε j)
    (q' : W'.homologyPiece N w hexact₁ hW₁ (RingHom.ker constantCoeff) ε j')
    (hq' : q'.1 = Koszul.Stabilisation.homologyMap
      (RingHom.ker (constantCoeff (R := k) (σ := Σ b, Fin (colE b)))) φ q.1)
    {y : IsGluing.ReducedTensors k colI P}
    (hy : y ∈ ColouredKR.totalPiece (G.reducedFactors k N) MarkedWeb.varDegree ε 0 j)
    (hy0 : ColouredKR.totalD (G.reducedFactors k N) y = 0)
    (hqy : (G.segmentValue N (hexactG := hexactG) (hwG := hwG) e ε hs q).1 =
      Submodule.Quotient.mk y) :
    (G'.segmentValue N (hexactG := hexactG') (hwG := hwG') e' ε hs' q').1 = Submodule.Quotient.mk
      (Finsupp.linearCombination (MvPolynomial (Σ s, Fin (colI s)) k)
        (fun g : IsGluing.Gens P =>
          G'.reduce k (G'.tensor k fun i => f i (ColouredKR.basisElement k (P i) (g i)))) y) := by
  subst hj
  let x : G.cycleLifts (K := k) ε j N := ⟨G.lift k y, G.lift_mem_piece hy, LinearMap.mem_ker.2
    ((G.reduce_differential N _).trans
      ((congrArg (ColouredKR.totalD (G.reducedFactors k N)) (G.reduce_lift y)).trans hy0))⟩
  have hxr : (G.classReduce ε j x).1 = Submodule.Quotient.mk y :=
    congrArg (ColouredKR.boundaryPart (G.reducedFactors k N)).mkQ (G.reduce_lift y)
  have hx : (e.homologyPieceEquiv (hexact' := hexactG) (hW' := hwG) _ ε hs q).1 =
      (G.classLift hexactG hwG ε j x).1 :=
    congrArg Subtype.val ((G.homologyEquiv hexactG hwG ε j).injective (Subtype.ext
      (hqy.trans (hxr.symm.trans
        (congrArg Subtype.val (G.homologyEquiv_apply hexactG hwG ε j x)).symm))))
  obtain ⟨z, hz, hz'⟩ := G.homologyEquiv_homologyMap G' hf hF hFx ε j x
  have hq₂ : e'.homologyPieceEquiv (hexact' := hexactG') (hW' := hwG') _ ε hs' q' =
      G'.classLift hexactG' hwG' ε (j + ∑ i, d i) z := by
    refine Subtype.ext (Eq.trans ?_ hz)
    refine Eq.trans ?_ (congrArg (Koszul.Stabilisation.homologyMap _ ψ) hx)
    refine (congrArg (Koszul.Stabilisation.homologyMap _ _) hq').trans ?_
    exact ((LinearMap.congr_fun (Koszul.Stabilisation.homologyMap_comp _ φ
        e'.toMap.quotMap) q.1).symm.trans
      (congrArg (fun χ => Koszul.Stabilisation.homologyMap _ χ q.1) hψ)).trans
      (LinearMap.congr_fun (Koszul.Stabilisation.homologyMap_comp _ e.toMap.quotMap ψ) q.1)
  refine (congrArg (fun v => (G'.homologyEquiv hexactG' hwG' ε _ v).1) hq₂).trans ?_
  exact hz'.trans (congrArg (fun u => Submodule.Quotient.mk
    (Finsupp.linearCombination _ _ u)) (G.reduce_lift y))

end IsGluing

/-- A merge allowed under a bound is allowed under a greater one. -/
theorem WebStep.mergeLabels_mono {N M : ℕ} (hNM : N ≤ M) : ∀ {p : ℕ} {l l' : List ℕ},
    WebStep.mergeLabels N p l = some l' → WebStep.mergeLabels M p l = some l'
  | 0, a :: b :: r, l', h => by
    simp only [WebStep.mergeLabels] at h ⊢
    split_ifs at h with hc
    rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.trans hNM⟩, h]
  | p + 1, a :: r, l', h => by
    simp only [WebStep.mergeLabels, Option.map_eq_some_iff] at h ⊢
    obtain ⟨r', hr, rfl⟩ := h
    exact ⟨r', WebStep.mergeLabels_mono hNM hr, rfl⟩
  | 0, [], l', h => by simp [WebStep.mergeLabels] at h
  | 0, [_], l', h => by simp [WebStep.mergeLabels] at h
  | _ + 1, [], l', h => by simp [WebStep.mergeLabels] at h

/-- **Words lead on under a greater bound of the labels.** -/
theorem wordAct_webAct_mono {N M : ℕ} (hNM : N ≤ M) {o : Option (List ℕ)} :
    ∀ {w : List WebStep} {l' : List ℕ}, wordAct (webAct N) w o = some l' →
      wordAct (webAct M) w o = some l'
  | [], _, h => h
  | s :: w, l', h => by
    change webAct N s (wordAct (webAct N) w o) = some l' at h
    change webAct M s (wordAct (webAct M) w o) = some l'
    obtain ⟨L, hL, hs⟩ := Option.bind_eq_some_iff.1 h
    refine Option.bind_eq_some_iff.2 ⟨L, wordAct_webAct_mono hNM hL, ?_⟩
    cases s with
    | merge p => exact WebStep.mergeLabels_mono hNM hs
    | split p a => exact hs

/-- The shift of the web of a vertex. -/
theorem shift_vertexWeb (a c : ℕ) (split : Bool) :
    (vertexWeb a c split).shift = if split then -((a : ℤ) * c) else 0 := by
  show -∑ v : Fin 1, ((MarkedWeb.pairProductSum (((vertexWeb a c split).outs v).map
    (vertexWeb a c split).colour) : ℕ) : ℤ) = _
  rw [Fin.sum_univ_one]
  cases split <;> simp [MarkedWeb.pairProductSum, MarkedWeb.colour]

variable {n M : ℕ}

/-- The cost of a split word. -/
theorem splitCost_splitWord (L R : List ℕ) (c d : ℕ) :
    SymModel.splitCost M (splitWord L c d) (some (eraseZeros (L ++ [c + d] ++ R))) = c * d := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [splitWord, SymModel.splitCost]
  rcases eq_or_ne d 0 with rfl | hd
  · simp [splitWord, SymModel.splitCost]
  simp [splitWord, hc, hd, SymModel.splitCost, SymModel.stepCost, wordAct, eraseZeros_append,
    eraseZeros_cons (show c + d ≠ 0 by omega), List.getD_eq_getElem?_getD]

/-- Merges cost nothing. -/
theorem splitCost_mergeWord (L : List ℕ) (c d : ℕ) (o : Option (List ℕ)) :
    SymModel.splitCost M (mergeWord L c d) o = 0 := by
  unfold mergeWord
  split_ifs <;> simp [SymModel.splitCost, SymModel.stepCost]

namespace TokenLayer

/-- **The middle of a layer has the shift of its word.** -/
theorem shift_coreWeb (hn : 0 < n) (hM : n ≤ M) : ∀ (l : TokenLayer n) (t : State l),
    Fitting l t → SymModel.splitCost M (word l t) (some ((dom l).map tokenLabel)) =
      -(coreWeb l t).shift
  | (_, .inl f, _), _, _ => f.elim
  | (p, .inr (.inl z), q), _, _ => by
    show _ = -(vertexWeb z.reverse.label z.label false).shift
    rw [shift_vertexWeb]
    simp [word, SymModel.splitCost, SymModel.stepCost]
  | (p, .inr (.inr (.inl z)), q), _, _ => by
    show _ = -(vertexWeb z.label z.reverse.label true).shift
    have h : (n : ℤ) = z.label + z.reverse.label :=
      (congrArg (Nat.cast : ℕ → ℤ) (label_add_label_reverse z)).symm.trans (by push_cast; rfl)
    rw [shift_vertexWeb]
    simp [word, SymModel.splitCost, SymModel.stepCost, wordAct, dom, tokensIn, tokenLabel,
      List.getD_eq_getElem?_getD]
    rw [h]
    exact Or.inl (by ring)
  | (p, .inr (.inr (.inr (x, y, over))), q), t, ⟨hx, hy, ht⟩ => by
    have h₁ : (t.1 : ℕ) ≤ x.colour := Nat.lt_succ_iff.mp t.1.isLt
    have h₂ := t.2
    have hd : (dom (p, Piece.cross x y over, q)).map tokenLabel =
        eraseZeros (p.map tokenLabel ++ [x.colour - t.1 + t.1] ++
          (y.colour :: q.map tokenLabel)) := by
      refine (eraseZeros_map_tokenLabel hn _).symm.trans (congrArg eraseZeros ?_)
      simp [dom, tokensIn, Piece.cross, tokenLabel, Strand.label, hx, hy, Nat.sub_add_cancel h₁]
    have e := wordAct_fRung (n := M) (p.map tokenLabel) (x.colour - t.1) y.colour t.1
      (q.map tokenLabel) (by omega)
    rw [fRung, show p.map tokenLabel ++ [x.colour - (t.1 : ℕ) + t.1, y.colour] ++ q.map tokenLabel =
        p.map tokenLabel ++ [x.colour - (t.1 : ℕ) + t.1] ++ (y.colour :: q.map tokenLabel) by simp,
      show p.map tokenLabel ++ [x.colour - (t.1 : ℕ), t.1 + y.colour] ++ q.map tokenLabel =
        p.map tokenLabel ++ [x.colour - (t.1 : ℕ)] ++ [y.colour + t.1 - x.colour + x.colour] ++
          q.map tokenLabel by
        rw [show y.colour + t.1 - x.colour + x.colour = t.1 + y.colour by omega]
        simp] at e
    show SymModel.splitCost M (eRung _ _ _ _ ++ fRung _ _ _ _) _ =
      -(crossingWeb y.colour x.colour t).shift
    rw [SymModel.splitCost_append, eRung, SymModel.splitCost_append, splitCost_mergeWord, fRung,
      SymModel.splitCost_append, splitCost_mergeWord, show
        (dom ((p, Sum.inr (Sum.inr (Sum.inr (x, y, over))), q) : TokenLayer n)).map tokenLabel =
          _ from hd, splitCost_splitWord, e, splitCost_splitWord, shift_crossingWeb,
      zero_add, zero_add]
    push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂]
    ring

/-- The shifts of the pieces of a layer add up to that of its middle. -/
theorem sum_shift_pieceWeb (l : TokenLayer n) (t : State l) :
    ∑ j, (pieceWeb l t j).shift = (coreWeb l t).shift := by
  have harc : ∀ c, (ColouredKR.arcWeb c).shift = 0 := fun c => by
    simp [ColouredKR.arcWeb, MarkedWeb.shift, MarkedWeb.pairProductSum]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => harc _)
    (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => harc _)
      (Fintype.sum_unique fun a : Unit => (coreWeb l t).shift))).trans
    ((zero_add _).trans (zero_add _))

end TokenLayer

/-- The cost of the word of a stage is minus the sum of the shifts of its middles. -/
theorem splitCost_stageWord (hn : 0 < n) (hM : n ≤ M) :
    ∀ {ls : List (TokenLayer n)} {u v : List (Option (Strand n))}, IsTokenPath u ls v →
      ∀ τ : StageStates ls, (∀ i, TokenLayer.Fitting _ (τ i)) →
        SymModel.splitCost M (stageWord ls τ) (some (u.map tokenLabel)) =
          -∑ i, (TokenLayer.coreWeb _ (τ i)).shift
  | [], _, _, _, τ, _ => by simp [stageWord, SymModel.splitCost]
  | l :: ls, u, v, h, τ, hτ => by
    obtain ⟨rfl, h⟩ := h
    rw [stageWord, SymModel.splitCost_append, TokenLayer.shift_coreWeb hn hM l _
      (hτ ⟨0, Nat.succ_pos _⟩), wordAct_webAct_mono hM
        (TokenLayer.wordAct_word hn l _ (hτ ⟨0, Nat.succ_pos _⟩)),
      splitCost_stageWord hn hM h _ (fun i => hτ i.succ), ← neg_add, add_comm]
    exact congrArg Neg.neg (Fin.sum_univ_succ
      fun i : Fin (ls.length + 1) => (TokenLayer.coreWeb _ (τ i)).shift).symm

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)} (h : IsTokenPath u ls v)
  (hL : 0 < ls.length) {τ : StageStates ls} (hτ : ∀ i, TokenLayer.Fitting _ (τ i))

/-- **The glued web of a stage has the shift of its word.** -/
theorem shift_stage (hn : 0 < n) (hM : n ≤ M)
    (hW : wordAct (webAct M) (stageWord ls τ) (some (u.map tokenLabel)) =
      some (v.map tokenLabel)) :
    (isGluing_stagePieces h hL τ hτ).web.shift = (wordWeb hW).shift := by
  rw [shift_wordWeb, splitCost_stageWord hn hM h τ hτ, neg_neg]
  refine (IsGluing.shift_web _).trans ?_
  have e₁ : ∀ g : StagePieceIndex ls → ℤ, ∑ j, g (stagePieceEquiv ls j) = ∑ i, ∑ y, g ⟨i, y⟩ :=
    fun g => ((stagePieceEquiv ls).sum_comp g).trans (Fintype.sum_sigma g)
  refine (e₁ fun x => (TokenLayer.pieceWeb _ (τ x.1) x.2).shift).trans ?_
  exact Finset.sum_congr rfl fun i _ => TokenLayer.sum_shift_pieceWeb _ (τ i)

section Value

variable (hn : 0 < n) (hM : n ≤ M) {k : Type} [Field k] [CharZero k] (N : ℕ)
  {W : List WebStep} (hWτ : W = stageWord ls τ)
  (hW : wordAct (webAct M) W (some (u.map tokenLabel)) = some (v.map tokenLabel))
  (e : MarkedWeb.SegmentEquiv (wordWeb hW) (isGluing_stagePieces h hL τ hτ).web)

include hn hM hWτ in
/-- The shifts of the word and of the glued web agree. -/
theorem add_shift_stage_sub (j : ℤ) :
    j + ((isGluing_stagePieces h hL τ hτ).web.shift - (wordWeb hW).shift) = j := by
  subst hWτ
  rw [shift_stage h hL hτ hn hM hW, sub_self, add_zero]

/-- **The value of a tuple of states**: the pieces of the homology of its word modulo the
augmentation of the ends are the homology of the factors of its pieces with the ends at zero. -/
def stageValue (ε : ZMod 2) (j : ℤ) :
    (wordWeb hW).homologyPiece N (endPotential k _ _ N) (isExact_rowRight_wordWeb hW)
        (sum_rowLeft_mul_rowRight_wordWeb hW N) (RingHom.ker constantCoeff) ε j ≃ₗ[k]
      ColouredKR.homologyPart ((isGluing_stagePieces h hL τ hτ).reducedFactors k N)
        MarkedWeb.varDegree ε 0 j :=
  (isGluing_stagePieces h hL τ hτ).segmentValue N
    (hexactG := isExact_rowRight_stage h hL τ hτ k)
    (hwG := sum_rowLeft_mul_rowRight_stage h hL τ hτ k N) e ε
    (add_shift_stage_sub h hL hτ hn hM hWτ hW j)

end Value

end FoamCat

end
