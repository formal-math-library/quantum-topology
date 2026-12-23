import Canon.Lemmas.FloerLinks.Webster.CompletionBasis
import Canon.Lemmas.FloerLinks.Webster.CupCapClass
import Canon.Lemmas.FloerLinks.Webster.CupCapCorner
import Canon.Lemmas.FloerLinks.Webster.CupCapValue
import Canon.Lemmas.FloerLinks.Webster.EndLines
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxTriples
import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Positive
import Canon.FoamCategories.Webster.Proofs.CrossingClasses.WeightSplit
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.Weights

/-!
# The classes of the module of the box

The graded dimensions of a triple of two red strands are values of a functional at the vectors of
the other triples.  At the triples between the red strands all these vectors are multiples of one
line, so the graded dimensions of the module of the box are determined by the form of a cap there
and by the vector of a cup, up to the factor of its shift (Webster, Proposition 7.5).

## Main results

* `FloerLinks.Webster.pieceSeries_boxObj_eq_capForm`: the values are those of the cap.
* `FloerLinks.Webster.exists_boxObj_class_cupVector`: their class is that of the cup.
-/

noncomputable section

universe u v

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [hQ : Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w)

section Module

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The coefficient of an element of `V ⊗ V*` along a functional. -/
theorem lid_rTensor_dual_apply (ε : Module.Dual R V) (z : V ⊗[R] Module.Dual R V) (y : V) :
    TensorProduct.lid R (Module.Dual R V) (ε.rTensor (Module.Dual R V) z) y =
      ε (dualTensorHom R V V (TensorProduct.comm R V (Module.Dual R V) z) y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x f => simp [mul_comm]
  | add z z' hz hz' => simp [hz, hz']

/-- The coefficient of an element of `V* ⊗ V` at a vector. -/
theorem lid_rTensor_eval (v : V) (z : Module.Dual R V ⊗[R] V) :
    TensorProduct.lid R V ((Module.Dual.eval R V v).rTensor V z) = dualTensorHom R V V z v := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => simp
  | add z z' hz hz' => simp [hz, hz']

end Module

omit [Fintype I] [DecidableEq I] in
/-- With every black strand between two red ones the group on their right is empty. -/
theorem blacksAfter_between {ls : Fin 2 → I → ℕ} {ν : Multiset I} (t : StendhalTriple ls ν)
    (h0 : (t.kappa 0 : ℕ) = 0) (h1 : (t.kappa 1 : ℕ) = Multiset.card ν) :
    blacksAfter t 1 = [] ∧ blacksAfter t 0 = List.ofFn t.seq.1 := by
  constructor
  · simp [blacksAfter, kappaOrCard, h1]
  · simp [blacksAfter, kappaOrCard, h0, h1]

omit [Fintype I] [DecidableEq I] in
/-- The map from the Laurent polynomials to the series is injective. -/
theorem algebraMap_qSeries_injective : Function.Injective (algebraMap ℤ[T;T⁻¹] QSeries) :=
  (injective_iff_map_eq_zero _).2 fun p hp =>
    LaurentPolynomial.invert.injective ((shiftHom_injective (a₁ := LaurentPolynomial.invert p)
      (a₂ := 0) (by
        show algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.invert (LaurentPolynomial.invert p)) = _
        rw [LaurentPolynomial.involutive_invert p, hp]
        exact (map_zero shiftHom).symm)).trans (map_zero _).symm)

section Row

variable {n : ℕ} {r : Fin n → (I → ℕ) × Bool} {ls : Fin n → I → ℕ} {ν : Multiset I}

/-- **The graded dimensions with a triple are values of a functional.** -/
theorem exists_gram_eq_rowFun [NeZero D] (hn : 0 < n) (hls : labels C w r = ls)
    (hD : (D : ℤ) = C.index) (s : StendhalTriple ls ν) :
    ∃ c : ℤ[T;T⁻¹], (kappaOrCard s 0 ≠ 0 → c = 0) ∧
      ∀ t : StendhalTriple ls ν, gram C Q D ls s t = algebraMap ℤ[T;T⁻¹] QSeries
      (c * if kappaOrCard t 0 = 0 then rowFun col (endTop col) (endList r)
        (List.ofFn fun m : Fin n => blacksAfter s m.rev)
          (rowVec col (endList r) (List.ofFn fun m : Fin n => blacksAfter t m.rev)) else 0) := by
  classical
  subst hls
  by_cases hs : kappaOrCard s 0 = 0
  swap
  · refine ⟨0, fun _ => rfl, fun t => qSeries_ext fun j => ?_⟩
    rw [zero_mul, map_zero]
    have he : TensorProductAlgebra.idem Q (labels C w r) s = 0 := by
      refine TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ⟨⟨0, ?_⟩, fun m => ?_⟩
      · have := kappaOrCard_le_card s 0
        omega
      · rw [kappaOrCard, dif_pos hn] at hs
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hs)
          (Fin.le_def.1 (s.kappa.monotone (Fin.le_def.2 (Nat.zero_le _))))
    refine (coeff_gram s t j).trans ?_
    have hb : (grading C Q D (labels C w r) ν j).map (cutMap Q _ s t) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨x, _, rfl⟩
      show TensorProductAlgebra.idem Q _ s * x * TensorProductAlgebra.idem Q _ t = 0
      rw [he, zero_mul, zero_mul]
    rw [gramDim, hb, finrank_bot]
    rfl
  refine ⟨((S.datum.qRoot ^ RedOrder.valueScale C (rowWeights C w r) D
    (groupWord (List.ofFn fun a : Fin n => (a.rev : ℕ)) (groupList r s)).reverse :
      ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]), fun h => absurd hs h, fun t => ?_⟩
  refine (gram_eq_rowFun hD (isTopFunctional_endTop col fun _ _ => 0) r s hs t).trans
    (congrArg _ (congrArg (_ * ·) ?_))
  by_cases ht : kappaOrCard t 0 = 0
  · rw [if_pos ht]
    exact congrArg _ ((congrArg _ (projectiveVector_eq_rowVec col r t ht)).trans
      (rowCast_symm_rowCast _ _ _))
  · rw [if_neg ht, show projectiveVector col r t = 0 from if_neg ht]
    exact (congrArg _ (map_zero _)).trans (map_zero _)

omit hQ in
/-- A vector of the weight of a block is a combination of the vectors of the groups of its
triples. -/
theorem exists_sum_rowVec_of_mem (hls : labels C w r = ls)
    {x : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V}
    (hx : x ∈ (RibbonDiagramB.obj (rowObj col.obj r)).obj.weight (tripleWeight C w r ν)) :
    ∃ b : StendhalTriple ls ν → QSeries, (∀ t, kappaOrCard t 0 ≠ 0 → b t = 0) ∧
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] x : Completion col r) =
        ∑ t, (b t ⊗ₜ[ℤ[T;T⁻¹]] rowCast (map_endList col r) (rowVec col (endList r)
          (List.ofFn fun m : Fin n => blacksAfter t m.rev)) : Completion col r) := by
  classical
  subst hls
  obtain ⟨b, hb⟩ := exists_sum_projectiveVector_of_mem
    (hvec := (isTopFunctional_endTop col fun _ _ => 0).mem) r
    (span_projectiveVector_eq_top col r) hx
  refine ⟨fun t => if kappaOrCard t 0 = 0 then b t else 0, fun t ht => if_neg ht,
    hb.trans (Finset.sum_congr rfl fun t _ => ?_)⟩
  by_cases ht : kappaOrCard t 0 = 0
  · exact congrArg₂ (fun c y => (c ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r)) (if_pos ht).symm
      (projectiveVector_eq_rowVec col r t ht)
  · exact ((congrArg (fun y => (b t ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r))
      (show projectiveVector col r t = 0 from if_neg ht)).trans (TensorProduct.tmul_zero _ _)).trans
      ((congrArg (fun c => (c ⊗ₜ[ℤ[T;T⁻¹]] _ : Completion col r)) (if_neg ht)).trans
        (TensorProduct.zero_tmul _ _)).symm

end Row

section Pair

variable (a : (I → ℕ) × Bool)

/-- The tensor of the highest vector of the right end and the lowest one of the left end. -/
abbrev pairLowVec : (endRow col [(a.1, !a.2), a]).obj.V :=
  (endCons col (a.1, !a.2) [a]).hom.1
    (col.signedVec (a.1, !a.2) ⊗ₜ[ℤ[T;T⁻¹]] (endLowVec col a : (endRow col [a]).obj.V))

omit hQ in
/-- The labels of the two ends of an arc. -/
theorem labels_pair (hw : C.IsLongestWord w) :
    labels C w ![a, (a.1, !a.2)] = ![endLabel C w a, dualWeight C w (endLabel C w a)] := by
  funext m
  fin_cases m
  · rfl
  · obtain ⟨μ, b⟩ := a
    cases b <;> simp [labels, endLabel, dualWeight_involutive hw]

omit hQ in
/-- The weights of the ends of an arc and of the labels of its cap cancel. -/
theorem tripleWeight_pair (hw : C.IsLongestWord w) :
    tripleWeight C w ![a, (a.1, !a.2)] (content C w (endLabel C w a)) = 0 := by
  have h := tripleWeight_add_capContent ![a, (a.1, !a.2)] 0 hw rfl 0
  refine (congrArg (tripleWeight C w ![a, (a.1, !a.2)]) (zero_add _).symm).trans (h.trans ?_)
  simp [tripleWeight]

omit hQ in
/-- The lowest line of an end has the weight opposite to that of the other end of its arc. -/
theorem smul_endLowVec_mem :
    boxFactorial C w (endLabel C w a) S.q • endLowVec col a ∈
      (endObj col a).obj.weight (-endWeight (a.1, !a.2) (C := C) (w := w)) := by
  have h := applyF_mem (endObj col a).obj (fun _ _ => 0)
    (letters (boxList C w (endLabel C w a))) ((isTopFunctional_endTop col fun _ _ => 0).mem a)
  rw [applyF_letters] at h
  have hl : ∀ u : List I, lettersWeight C (fun _ _ => 0) (u.map Sum.inl) =
      ((u : Multiset I).map fun i b => -C.cartan b i).sum := fun u => by
    rw [Multiset.map_coe, Multiset.sum_coe, lettersWeight, List.map_map]
    rfl
  have ht := tripleWeight_pair a S.longest
  rw [tripleWeight, Fin.sum_univ_two, content_eq_divContent, ← coe_letters, ← hl] at ht
  have hw : endWeight a (C := C) (w := w) + lettersWeight C (fun _ _ => 0)
      ((letters (boxList C w (endLabel C w a))).map Sum.inl) =
        -endWeight (a.1, !a.2) (C := C) (w := w) :=
    eq_neg_of_add_eq_zero_left ((add_right_comm _ _ _).trans ht)
  rw [hw] at h
  exact h

omit hQ in
/-- The value of the functionals of a triple between the ends. -/
theorem rowFun_pair (v : List I) (x : (endRow col [(a.1, !a.2), a]).obj.V) :
    rowFun col (endTop col) [(a.1, !a.2), a] [[], v] x =
      rowFun col (endTop col) [a] [v]
        (topPart col (endTop col (a.1, !a.2)) ((endUncons col (a.1, !a.2) [a]).hom.1 x)) :=
  rowFun_nil_cons col _ _ _ _ _

omit hQ in
/-- The first coefficient of the tensor of the two extremal vectors. -/
theorem topPart_pairLowVec :
    topPart col (endTop col (a.1, !a.2))
        ((endUncons col (a.1, !a.2) [a]).hom.1 (pairLowVec col a)) = endLowVec col a := by
  refine (congrArg (topPart col _) (endUncons_endCons col _ _ _)).trans
    ((topPart_tmul col _ _ _).trans ?_)
  rw [(endTop_spec col _).1]
  exact one_smul _ _

omit hQ in
/-- The form of a cap annihilates the images of the operators `F`. -/
theorem capForm_applyF_eq_zero {u : List I} (hu : u ≠ [])
    (x : (endRow col [(a.1, !a.2), a]).obj.V) :
    capForm S.datum (col.obj a.1) a.2 (applyF (endRow col [(a.1, !a.2), a]).obj u x) = 0 := by
  obtain ⟨v, i, rfl⟩ := (List.eq_nil_or_concat' u).resolve_left hu
  rw [applyF_append]
  refine (calculusMap_capClass S.datum S.qRoot_eq (col.obj a.1) a.2 _).symm.trans ?_
  let _ : CategoryTheory.BraidedCategory
      (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
    (S.datum.laurentRibbon S.qRoot_eq).braided
  let f := ((TensorCat.RibbonStructure.mk (S.datum.laurentRibbon S.qRoot_eq).twist
    (S.datum.laurentRibbon S.qRoot_eq).isRibbon).tangleCalculus.map
      (capClass (col.obj a.1) a.2)).hom
  refine (LinearMap.congr_fun (f.2.1 _) _).trans ?_
  show RestrictedUq.trivialRep _ ℤ[T;T⁻¹] S.q _ _ = 0
  rw [RestrictedUq.trivialRep_F, if_neg one_ne_zero]
  rfl

variable [NeZero D] (hD : (D : ℤ) = C.index)
include hD

omit hQ [NeZero D] in
/-- The vector of a word of the box behind the left end. -/
theorem rowVec_pair_eq {u : List I} (hu : (u : Multiset I) = content C w (endLabel C w a)) :
    rowVec col [(a.1, !a.2), a] [[], u] =
      endLow col D a (applyF (endObj col a).obj u (col.signedVec a)) • pairLowVec col a := by
  have h := applyF_eq_smul_endLowVec col hD a hu
    (boxFactorial_ne_zero C w (endLabel C w a) S.q)
  show (endCons col (a.1, !a.2) [a]).hom.1 (col.signedVec (a.1, !a.2) ⊗ₜ[ℤ[T;T⁻¹]]
    applyF (endRow col [a]).obj u
      ((endCons col a []).hom.1 (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])))) = _
  have h1 : applyF (endRow col [a]).obj u
      ((endCons col a []).hom.1 (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))) =
      endLow col D a (applyF (endObj col a).obj u (col.signedVec a)) •
        (endLowVec col a : (endRow col [a]).obj.V) :=
    (congrArg (applyF (endRow col [a]).obj u) (one_smul ℤ[T;T⁻¹] _)).trans h
  rw [h1]
  exact ((endCons col (a.1, !a.2) [a]).hom.1 ∘ₗ TensorProduct.mk ℤ[T;T⁻¹]
    (endObj col (a.1, !a.2)).obj.V (endRow col [a]).obj.V (col.signedVec (a.1, !a.2))).map_smul _ _

omit hQ [NeZero D] in
/-- The form of a cap is `1` on the tensor of the two extremal vectors. -/
theorem capForm_pairLowVec :
    capForm S.datum (col.obj a.1) a.2 (pairLowVec col a) = 1 := by
  rcases a with ⟨μ, _ | _⟩
  · have key : ∀ f : Module.Dual ℤ[T;T⁻¹] (col.obj μ).obj.V,
        cupFactor C D w μ * f (col.vec μ) = 1 →
          f ((col.obj μ).obj.pivot S.datum.parity (col.vec μ)) = 1 := fun f hf => by
      rw [(col.obj μ).obj.pivot_apply_of_mem S.datum.parity (col.vec_mem μ), map_smul,
        smul_eq_mul, pivotUnit_eq_cupFactor S hD, hf]
    exact key _ (cupFactor_mul_dual_lowVector col hD μ)
  · exact col.dualVec_lowVector μ

omit hQ [NeZero D] in
/-- **The coefficient of the highest vector in the vector of a cup** is the lowest vector times
the factor of the shift. -/
theorem topPart_cupVector :
    topPart col (endTop col (a.1, !a.2))
        ((endUncons col (a.1, !a.2) [a]).hom.1 (cupVector S.datum (col.obj a.1) a.2)) =
      cupFactor C D w (endLabel C w a) • endLowVec col a := by
  have hmem := smul_endLowVec_mem col a
  have hκ := boxFactorial_ne_zero C w (endLabel C w a) S.q
  rcases a with ⟨μ, _ | _⟩
  · have htop : topPart col (endTop col (μ, true))
        ((endUncons col (μ, true) [(μ, false)]).hom.1 (cupVector S.datum (col.obj μ) false)) =
          (endTop col (μ, true) : Module.Dual ℤ[T;T⁻¹] (col.obj μ).obj.V) :=
      LinearMap.ext fun y => (lid_rTensor_dual_apply (endTop col (μ, true))
        (cupVector S.datum (col.obj μ) false) y).trans (congrArg _
        (LinearMap.congr_fun (dualTensorHom_comm_cupVector_false S.datum (col.obj μ)) y))
    refine htop.trans ((eq_endLow_smul_endLowVec col hD (μ, false) hκ hmem ?_).trans
      (congrArg (· • endLowVec col (μ, false)) ?_))
    · exact fun y hy z hz => (endTop_spec col (μ, true)).2 y
        (fun e => hy (e.trans (neg_neg _).symm)) z hz
    · show cupFactor C D w μ * endTop col (μ, true) (col.signedVec (μ, true)) = _
      rw [(endTop_spec col (μ, true)).1, mul_one]
      exact (cupFactor_dualWeight S.longest D μ).symm
  · refine (lid_rTensor_eval _ (cupVector S.datum (col.obj μ) true)).trans ?_
    refine (dualTensorHom_cupVector_true_apply S.datum (col.obj μ)
      (lowVector_mem_and_eq_zero_below S col μ).1).trans (congrArg (· • _) ?_)
    rw [show (fun i => -(dualWeight C w μ i : ℤ)) = -fun i => (dualWeight C w μ i : ℤ) from rfl,
      pivotUnit_neg S, inv_inv, pivotUnit_eq_cupFactor S hD,
      cupFactor_dualWeight S.longest]
    rfl

/-- The value of the module of the box at a triple between the red strands. -/
theorem pieceSeries_boxObj_eq_endLow
    (t : StendhalTriple ![endLabel C w a, dualWeight C w (endLabel C w a)]
      (content C w (endLabel C w a)))
    (h0 : (t.kappa 0 : ℕ) = 0)
    (h1 : (t.kappa 1 : ℕ) = Multiset.card (content C w (endLabel C w a))) :
    pieceSeries t (boxObj C D Q w (endLabel C w a)) = algebraMap ℤ[T;T⁻¹] QSeries
      (endLow col D a (applyF (endObj col a).obj (List.ofFn t.seq.1) (col.signedVec a))) := by
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  obtain ⟨t₀, h00, h01, hl, hpiece, hgram⟩ := exists_boxTriple_series C Q D w (endLabel C w a)
    S.qRoot_eq (qRoot_zpow_natCast (S := S) hD) hC S.longest
  obtain ⟨c, -, hc⟩ := exists_gram_eq_rowFun (Q := Q) col (n := 2) two_pos (labels_pair a S.longest)
    hD t₀
  set κ := boxFactorial C w (endLabel C w a) S.q
  set e := fun s : StendhalTriple ![endLabel C w a, dualWeight C w (endLabel C w a)]
    (content C w (endLabel C w a)) =>
      endLow col D a (applyF (endObj col a).obj (List.ofFn s.seq.1) (col.signedVec a))
  set ρ := c * rowFun col (endTop col) [(a.1, !a.2), a] [[], List.ofFn t₀.seq.1] (pairLowVec col a)
  have hval : ∀ s : StendhalTriple ![endLabel C w a, dualWeight C w (endLabel C w a)]
      (content C w (endLabel C w a)), (s.kappa 0 : ℕ) = 0 →
      (s.kappa 1 : ℕ) = Multiset.card (content C w (endLabel C w a)) →
      gram C Q D _ t₀ s = algebraMap ℤ[T;T⁻¹] QSeries (ρ * e s) := fun s hs0 hs1 => by
    refine (hc s).trans (congrArg _ ?_)
    rw [if_pos (show kappaOrCard s 0 = 0 from hs0)]
    show c * rowFun col (endTop col) [(a.1, !a.2), a] [blacksAfter t₀ 1, blacksAfter t₀ 0]
      (rowVec col [(a.1, !a.2), a] [blacksAfter s 1, blacksAfter s 0]) = _
    obtain ⟨e1, e2⟩ := blacksAfter_between t₀ h00 h01
    obtain ⟨e3, e4⟩ := blacksAfter_between s hs0 hs1
    rw [e1, e2, e3, e4, rowVec_pair_eq col a hD ((Fin.univ_val_map s.seq.1).symm.trans s.seq.2), map_smul, smul_eq_mul]
    simp only [ρ, e]
    ring
  have he : e t₀ = κ := by
    simp only [e, hl, applyF_letters, map_smul, smul_eq_mul]
    exact (congrArg (κ * ·) (endLow_endLowVec col hD a)).trans (mul_one κ)
  have hκ : algebraMap ℤ[T;T⁻¹] QSeries κ ≠ 0 := fun h =>
    boxFactorial_ne_zero C w _ S.q (algebraMap_qSeries_injective (h.trans (map_zero _).symm))
  have hρ : algebraMap ℤ[T;T⁻¹] QSeries ρ = algebraMap ℤ[T;T⁻¹] QSeries κ := by
    refine mul_right_cancel₀ hκ ?_
    rw [← map_mul, ← he, ← hval t₀ h00 h01, he]
    exact (hgram t₀ h01).trans (congrArg (_ * ·) hpiece)
  refine mul_left_cancel₀ hκ ?_
  rw [← hgram t h1, gram_comm, hval t h0 h1, map_mul, hρ]

/-- **The values of the module of the box are those of the form of the cap** (Webster,
Proposition 7.5). -/
theorem pieceSeries_boxObj_eq_capForm
    (t : StendhalTriple ![endLabel C w a, dualWeight C w (endLabel C w a)]
      (content C w (endLabel C w a)))
    (ht : kappaOrCard t 0 = 0) :
    pieceSeries t (boxObj C D Q w (endLabel C w a)) = algebraMap ℤ[T;T⁻¹] QSeries
      (capForm S.datum (col.obj a.1) a.2
        (rowVec col [(a.1, !a.2), a] [blacksAfter t 1, blacksAfter t 0])) := by
  by_cases h1 : (t.kappa 1 : ℕ) = Multiset.card (content C w (endLabel C w a))
  · obtain ⟨e1, e2⟩ := blacksAfter_between t ht h1
    refine (pieceSeries_boxObj_eq_endLow col a hD t ht h1).trans (congrArg _ ?_)
    rw [e1, e2, rowVec_pair_eq col a hD ((Fin.univ_val_map t.seq.1).symm.trans t.seq.2)]
    exact (((capForm S.datum (col.obj a.1) a.2).map_smul _ _).trans
      ((congrArg (_ * ·) (capForm_pairLowVec col a hD)).trans (mul_one _))).symm
  · have hlt : (t.kappa 1 : ℕ) < Multiset.card (content C w (endLabel C w a)) :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 (t.kappa 1).isLt) h1
    rw [pieceSeries_boxObj_eq_zero C D Q w _ hC S.longest hlt]
    refine ((congrArg _ ?_).trans (map_zero (algebraMap ℤ[T;T⁻¹] QSeries))).symm
    refine capForm_applyF_eq_zero col a ?_ _
    show blacksAfter t 1 ≠ []
    simp [blacksAfter, kappaOrCard]
    omega

/-- **The class of the module of the box is the vector of the cup**, up to the factor of its
shift (Webster, Proposition 7.5). -/
theorem exists_boxObj_class_cupVector :
    ∃ b : StendhalTriple ![endLabel C w a, dualWeight C w (endLabel C w a)]
        (content C w (endLabel C w a)) → QSeries,
      (∀ t, kappaOrCard t 0 ≠ 0 → b t = 0) ∧
      (∀ s, pieceSeries s (boxObj C D Q w (endLabel C w a)) =
        ∑ t, b t * gram C Q D ![endLabel C w a, dualWeight C w (endLabel C w a)] s t) ∧
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] cupVector S.datum (col.obj a.1) a.2 :
          QSeries ⊗[ℤ[T;T⁻¹]] (endRow col [(a.1, !a.2), a]).obj.V) =
        ∑ t, ((algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w (endLabel C w a)) * b t)
          ⊗ₜ[ℤ[T;T⁻¹]] rowVec col [(a.1, !a.2), a] [blacksAfter t 1, blacksAfter t 0] :
          QSeries ⊗[ℤ[T;T⁻¹]] (endRow col [(a.1, !a.2), a]).obj.V) := by
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  set lam := endLabel C w a
  set R := endRow col [(a.1, !a.2), a]
  set F := cupFactor C D w lam
  obtain ⟨F', hF'⟩ : ∃ F', F * F' = 1 := ⟨_, cupFactor_mul_inv (C := C) (w := w) (D := D) lam⟩
  have hcup := rho_cupVector S.datum S.qRoot_eq (col.obj a.1) a.2
  have hmem : cupVector S.datum (col.obj a.1) a.2 ∈
      (RibbonDiagramB.obj (rowObj col.obj ![a, (a.1, !a.2)])).obj.weight
        (tripleWeight C w ![a, (a.1, !a.2)] (content C w lam)) := by
    rw [tripleWeight_pair a S.longest]
    exact hcup.1
  obtain ⟨b, hb0, hb⟩ := exists_sum_rowVec_of_mem col (labels_pair a S.longest) hmem
  refine ⟨fun t => algebraMap ℤ[T;T⁻¹] QSeries F' * b t, fun t ht =>
    (congrArg _ (hb0 t ht)).trans (mul_zero _), fun s => ?_, ?_⟩
  swap
  · refine hb.trans (Finset.sum_congr rfl fun t _ => congrArg
      (fun c : QSeries => (c ⊗ₜ[ℤ[T;T⁻¹]] rowVec col [(a.1, !a.2), a]
        [blacksAfter t 1, blacksAfter t 0] : QSeries ⊗[ℤ[T;T⁻¹]] R.obj.V)) ?_)
    rw [← mul_assoc, ← map_mul, hF', map_one, one_mul]
  obtain ⟨c, hc0, hc⟩ := exists_gram_eq_rowFun (Q := Q) col (n := 2) two_pos
    (labels_pair a S.longest) hD s
  let ℓ : Module.Dual ℤ[T;T⁻¹] R.obj.V :=
    c • rowFun col (endTop col) [(a.1, !a.2), a] [blacksAfter s 1, blacksAfter s 0]
  let g : QSeries ⊗[ℤ[T;T⁻¹]] R.obj.V →ₗ[ℤ[T;T⁻¹]] QSeries :=
    (TensorProduct.rid ℤ[T;T⁻¹] QSeries).toLinearMap ∘ₗ ℓ.lTensor QSeries
  have hg : ∀ e x, g (e ⊗ₜ[ℤ[T;T⁻¹]] x) = algebraMap ℤ[T;T⁻¹] QSeries (ℓ x) * e := fun e x =>
    (TensorProduct.rid_tmul e (ℓ x)).trans (Algebra.smul_def _ _)
  have hsum : ∑ t, b t * gram C Q D ![lam, dualWeight C w lam] s t =
      algebraMap ℤ[T;T⁻¹] QSeries (ℓ (cupVector S.datum (col.obj a.1) a.2)) := by
    refine (((mul_one _).symm.trans (hg _ _).symm).trans
      ((congrArg g hb).trans ((map_sum g _ _).trans (Finset.sum_congr rfl fun t _ => ?_)))).symm
    refine (hg _ _).trans ?_
    by_cases ht : kappaOrCard t 0 = 0
    · rw [hc t, if_pos ht, mul_comm]
      rfl
    · rw [hb0 t ht, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun t _ => mul_assoc (algebraMap ℤ[T;T⁻¹] QSeries F') (b t) _,
    ← Finset.mul_sum, hsum, ← map_mul]
  by_cases hs0 : kappaOrCard s 0 = 0
  swap
  · rw [pieceSeries_boxObj_eq_zero_of_left C Q D w lam hs0]
    simp [ℓ, hc0 hs0]
  by_cases hs1 : (s.kappa 1 : ℕ) = Multiset.card (content C w lam)
  swap
  · rw [pieceSeries_boxObj_eq_zero C D Q w lam hC S.longest
      (lt_of_le_of_ne (Nat.lt_succ_iff.1 (s.kappa 1).isLt) hs1)]
    have hne : blacksAfter s 1 ≠ [] := by
      have := (s.kappa 1).isLt
      simp [blacksAfter, kappaOrCard]
      omega
    obtain ⟨v, j, hv⟩ := (List.eq_nil_or_concat' _).resolve_left hne
    have h0 : rowFun col (endTop col) [(a.1, !a.2), a] [blacksAfter s 1, blacksAfter s 0]
        (cupVector S.datum (col.obj a.1) a.2) = 0 := by
      rw [hv]
      exact (rowFun_concat col _ _ _ _ _ _ _).trans
        ((congrArg _ (hcup.2 j 1 one_ne_zero).1).trans (map_zero _))
    show (0 : QSeries) = algebraMap ℤ[T;T⁻¹] QSeries (F' * (c * _))
    rw [h0, mul_zero, mul_zero, map_zero]
  obtain ⟨e1, e2⟩ := blacksAfter_between s hs0 hs1
  obtain ⟨t₀, h00, h01, hl, -, hgram⟩ := exists_boxTriple_series C Q D w lam
    S.qRoot_eq (qRoot_zpow_natCast (S := S) hD) hC S.longest
  obtain ⟨e3, e4⟩ := blacksAfter_between t₀ h00 h01
  set κ := boxFactorial C w lam S.q
  have hκ : algebraMap ℤ[T;T⁻¹] QSeries κ ≠ 0 := fun h =>
    boxFactorial_ne_zero C w _ S.q (algebraMap_qSeries_injective (h.trans (map_zero _).symm))
  set φ := rowFun col (endTop col) [a] [List.ofFn s.seq.1]
  have hW : ℓ (pairLowVec col a) = c * φ (endLowVec col a) := by
    show c * rowFun col (endTop col) [(a.1, !a.2), a] [blacksAfter s 1, blacksAfter s 0] _ = _
    rw [e1, e2]
    exact congrArg (c * ·) ((rowFun_pair col a _ _).trans (congrArg φ (topPart_pairLowVec col a)))
  have hC' : ℓ (cupVector S.datum (col.obj a.1) a.2) = F * (c * φ (endLowVec col a)) := by
    show c * rowFun col (endTop col) [(a.1, !a.2), a] [blacksAfter s 1, blacksAfter s 0] _ = _
    rw [e1, e2]
    exact (congrArg (c * ·) ((rowFun_pair col a _ _).trans ((congrArg φ
      (topPart_cupVector col a hD)).trans (map_smul φ F _)))).trans (mul_left_comm c F _)
  rw [hC', ← mul_assoc, mul_comm F' F, hF', one_mul, ← hW]
  refine mul_left_cancel₀ hκ ?_
  rw [← hgram s hs1, hc t₀, if_pos (show kappaOrCard t₀ 0 = 0 from h00), ← map_mul]
  refine congrArg _ ?_
  show ℓ (rowVec col [(a.1, !a.2), a] [blacksAfter t₀ 1, blacksAfter t₀ 0]) = _
  rw [e3, e4, rowVec_pair_eq col a hD ((Fin.univ_val_map t₀.seq.1).symm.trans t₀.seq.2), hl]
  refine (ℓ.map_smul _ _).trans (congrArg (· * ℓ (pairLowVec col a)) ?_)
  rw [applyF_letters, map_smul, smul_eq_mul]
  exact (congrArg (κ * ·) (endLow_endLowVec col hD a)).trans (mul_one κ)

end Pair

end FloerLinks.Webster

end
