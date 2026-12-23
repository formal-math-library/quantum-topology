/-
Over the roots a chain map carries the monochrome functional or cycle as soon as it does so at
the coloured resolutions that no step touches.
-/
import Canon.Lemmas.FloerLinks.Monochrome.Cycle
import Canon.Lemmas.FloerLinks.Sweep.ComponentMatrices
import Canon.Lemmas.FloerLinks.Sweep.DotSlide
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly

/-!
# Survivors of the dot slides

Over the rational functions of the roots the dot slides contract all coloured resolutions but
those at which every strand keeps its pigment at every crossing: no step leaves or reaches these.
So a cycle is a combination of them up to a boundary, and carrying the monochrome functional or
the monochrome cycle is a condition on one column or one row of the matrix of the map.

## Main definitions

* `FloerLinks.Monochrome.chainVector`: the coordinates of an extended chain.

## Main results

* `FloerLinks.Monochrome.exists_contraction`: **the contraction onto the survivors.**
* `FloerLinks.Monochrome.carriesFunctional_iff`: **carrying the functional, by one column.**
* `FloerLinks.Monochrome.carriesVector_iff`: **carrying the cycle, by one row.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat
open FloerLinks.RootValue FloerLinks.Sweep

noncomputable section

namespace FloerLinks.Monochrome

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {i i' : ℤ}

open Classical in
/-- The coordinates of an extended chain on all coloured resolutions. -/
def chainVector : ExtendedChain (N := N) (RatFunInt N) D i →ₗ[RatFunInt N]
    Coloured N D → RatFunInt N :=
  LinearMap.pi fun x =>
    if h : D.stateDegree x.1 = i then
      (LinearMap.proj x.2.1).comp ((resolutionCoordinates N D x.1).comp (extendedPart ⟨x.1, h⟩))
    else 0

/-- The coordinates in the degree of the chain. -/
theorem chainVector_apply (v : ExtendedChain (N := N) (RatFunInt N) D i) {x : Coloured N D}
    (h : D.stateDegree x.1 = i) :
    chainVector v x = resolutionCoordinates N D x.1 (extendedPart ⟨x.1, h⟩ v) x.2.1 := by
  simp [chainVector, h]

/-- The coordinates in other degrees are zero. -/
theorem chainVector_of_ne (v : ExtendedChain (N := N) (RatFunInt N) D i) {x : Coloured N D}
    (h : D.stateDegree x.1 ≠ i) : chainVector v x = 0 := by
  simp [chainVector, h]

/-- The coordinates of a multiple of a chain. -/
theorem chainVector_tmul (b : RatFunInt N) (y : D.Chain N ℤ i) {x : Coloured N D}
    (h : D.stateDegree x.1 = i) :
    chainVector (b ⊗ₜ y) x = b * stateVector N D x.1 (y ⟨x.1, h⟩) x.2.1 := by
  rw [chainVector_apply _ h, extendedPart_tmul, resolutionCoordinates_tmul, Pi.smul_apply,
    smul_eq_mul]

/-- The coordinates determine an extended chain. -/
theorem chainVector_injective :
    Function.Injective (chainVector (N := N) (D := D) (i := i)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine eq_zero_of_extendedPart fun r => ?_
  rw [eq_sum_colourPoint (extendedPart r v),
    Finset.sum_eq_zero fun γ _ => by
      rw [← chainVector_apply v (x := ⟨r.1, γ⟩) r.2, hv, Pi.zero_apply, zero_smul],
    map_zero]

set_option maxHeartbeats 800000 in
-- the instances of the product of the state spaces are slow to unify
/-- The part at another resolution of a single class is zero. -/
theorem extendedPart_single_of_ne {r s : {r : D.State // D.stateDegree r = i}} (hne : s ≠ r)
    (w : ExtendedState N D r.1) : extendedPart s (extendedSingle r w) = 0 := by
  classical
  unfold extendedPart extendedSingle
  exact baseChange_proj_single_of_ne (R := SymPoly N ℤ)
    (φ := fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1))
    (RatFunInt N) hne w

/-- Every vector in the degree is that of a chain. -/
theorem exists_chainVector_eq {u : Coloured N D → RatFunInt N}
    (hu : ∀ x, D.stateDegree x.1 ≠ i → u x = 0) :
    ∃ v : ExtendedChain (N := N) (RatFunInt N) D i, chainVector v = u := by
  classical
  refine ⟨∑ r : {r : D.State // D.stateDegree r = i},
    extendedSingle r (∑ γ, u ⟨r.1, γ⟩ • colourPoint γ), funext fun x => ?_⟩
  by_cases h : D.stateDegree x.1 = i
  swap
  · rw [chainVector_of_ne _ h, hu x h]
  rw [chainVector_apply _ h, map_sum, Finset.sum_eq_single ⟨x.1, h⟩]
  · rw [extendedPart_single_self, map_sum, Finset.sum_apply, Finset.sum_eq_single x.2]
    · rw [map_smul, Pi.smul_apply, resolutionCoordinates_colourPoint, if_pos rfl, smul_eq_mul,
        mul_one]
    · intro γ _ hne
      rw [map_smul, Pi.smul_apply, resolutionCoordinates_colourPoint,
        if_neg fun e => hne (Subtype.ext e), smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro r _ hne
    exact extendedPart_single_of_ne hne.symm _
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A map of chains is a product with a matrix on coloured resolutions. -/
theorem chainVector_baseChange (T : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i')
    (P : ∀ (r : D.State) (r' : D'.State),
      StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r'))
    (M : Matrix (Coloured N D) (Coloured N D') (RatFunInt N))
    (hM : ∀ x x', M x x' = mapEntries (P x.1 x'.1) x.2 x'.2)
    (hT : ∀ y r', T y r' = ∑ r : {r : D.State // D.stateDegree r = i}, P r.1 r'.1 (y r))
    (hP : ∀ r r', D.stateDegree r = i → D'.stateDegree r' ≠ i' → P r r' = 0)
    (v : ExtendedChain (N := N) (RatFunInt N) D i) :
    chainVector (T.baseChange (RatFunInt N) v) = Matrix.vecMul (chainVector v) M := by
  classical
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => rw [map_add, map_add, map_add, hu, hw, Matrix.add_vecMul]
  | tmul b y =>
    funext x'
    rw [LinearMap.baseChange_tmul, Matrix.vecMul, dotProduct, Fintype.sum_sigma,
      ← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter fun r : D.State => D.stateDegree r = i))
        fun r _ hr => Finset.sum_eq_zero fun γ _ => by
          rw [chainVector_of_ne _ (x := ⟨r, γ⟩) fun e => hr (by simpa using e), zero_mul],
      Finset.sum_subtype (p := fun r => D.stateDegree r = i) (F := inferInstance) _
        (fun r => by simp)]
    by_cases h : D'.stateDegree x'.1 = i'
    · rw [chainVector_tmul b _ h, hT, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [stateVector_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [chainVector_tmul b y (x := ⟨r.1, γ⟩) r.2, hM, mul_assoc]
    · rw [chainVector_of_ne _ h]
      refine (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun γ _ => ?_).symm
      rw [hM, hP r.1 x'.1 r.2 h, mapEntries_zero, Matrix.zero_apply, mul_zero]

/-- A chain map multiplies the coordinates by its matrix. -/
theorem chainVector_extendedMap {d : ℤ} (f : GradedChainMap N D D' d)
    (v : ExtendedChain (N := N) (RatFunInt N) D i) :
    chainVector ((f.toFun i).baseChange (RatFunInt N) v) =
      Matrix.vecMul (chainVector v) (componentEntries f) :=
  chainVector_baseChange (f.toFun i) f.component _ (fun _ _ => rfl)
    (toFun_apply_eq_sum f i)
    (fun _ _ hr hr' => component_eq_zero f fun e => hr' (e.trans hr)) v

/-- The differential multiplies the coordinates by the steps. -/
theorem chainVector_differential (v : ExtendedChain (N := N) (RatFunInt N) D i) (hi : i' = i + 1) :
    chainVector (extendedDifferential (RatFunInt N) D i i' v) =
      Matrix.vecMul (chainVector v) (∑ c, stepEntries N D c) := by
  refine chainVector_baseChange _ (D.transition N ℤ) _ sum_stepEntries_apply
    (fun y r' => ?_) (fun r r' hr hr' => ?_) v
  · rw [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.sum_apply]
    rfl
  · rw [DrawnDiagram.transition]
    refine Finset.sum_eq_zero fun c _ => dif_neg fun h => hr' ?_
    rw [D.stateDegree_step h, hr, hi]

/-- The sum of the steps has no row at a survivor. -/
theorem sum_stepEntries_from (hD : D.IsUncoloured) {x : Coloured N D}
    (hx : ∀ c, slideWeight c x = 0) (y : Coloured N D) : (∑ c, stepEntries N D c) x y = 0 := by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun c _ =>
    by_contra fun h => ((exists_step_from_iff hD).1 ⟨y, h⟩).2 (hx c)

/-- The sum of the steps has no column at a survivor. -/
theorem sum_stepEntries_to (hD : D.IsUncoloured) (x : Coloured N D) {y : Coloured N D}
    (hy : ∀ c, slideWeight c y = 0) : (∑ c, stepEntries N D c) x y = 0 := by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun c _ =>
    by_contra fun h => ((exists_step_to_iff hD).1 ⟨x, h⟩).2 (hy c)

open Classical in
/-- **The contraction onto the survivors**, lowering the degree by one. -/
theorem exists_contraction (hD : D.IsUncoloured) :
    ∃ K : Matrix (Coloured N D) (Coloured N D) (RatFunInt N),
      (∀ x y, K x y ≠ 0 → D.stateDegree x.1 = D.stateDegree y.1 + 1) ∧
        (∑ c, stepEntries N D c) * K + K * (∑ c, stepEntries N D c) =
          Matrix.diagonal fun x => if ∀ c, slideWeight c x = 0 then 0 else 1 := by
  let μ : Fin D.numCrossings → Coloured N D → RatFunInt N := fun c x =>
    if ∀ e < c, slideWeight e x = 0 then (slideWeight c x)⁻¹ else 0
  have hμ : ∀ (c e : Fin D.numCrossings) (x y : Coloured N D),
      stepEntries N D e x y ≠ 0 → μ c x = μ c y := fun c e x y h => by
    simp only [μ, slideWeight_eq_of_step hD h]
  refine ⟨∑ c, Matrix.diagonal (μ c) * slideHomotopy N D c, fun x y h => ?_, ?_⟩
  · rw [Matrix.sum_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.diagonal_mul] at hc
    exact D.stateDegree_step (eq_of_slideHomotopy_ne_zero hD (right_ne_zero_of_mul hc))
  have hcomm : ∀ c, (∑ e, stepEntries N D e) * Matrix.diagonal (μ c) =
      Matrix.diagonal (μ c) * ∑ e, stepEntries N D e := fun c => by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => mul_diagonal_of_agree (hμ c e)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun c _ => show (∑ e, stepEntries N D e) *
      (Matrix.diagonal (μ c) * slideHomotopy N D c) +
      Matrix.diagonal (μ c) * slideHomotopy N D c * (∑ e, stepEntries N D e) =
      Matrix.diagonal fun x => μ c x * slideWeight c x by
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
      dotSlide hD c, Matrix.diagonal_mul_diagonal]]
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  swap
  · simp [hxy]
  subst hxy
  simp only [Matrix.diagonal_apply_eq]
  split_ifs with hs
  · exact Finset.sum_eq_zero fun c _ => by rw [hs c, mul_zero]
  push Not at hs
  obtain ⟨c, hc⟩ := hs
  obtain ⟨l, hl, hmin⟩ := (Finset.univ.filter fun e => slideWeight e x ≠ 0).exists_min_image id
    ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
  have hl' := (Finset.mem_filter.1 hl).2
  have hbefore : ∀ e < l, slideWeight e x = 0 := fun e he => by_contra fun h =>
    (hmin e (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).not_gt he
  rw [Finset.sum_eq_single l (fun e _ hne => ?_) (by simp)]
  · simp only [μ, if_pos hbefore]
    exact inv_mul_cancel₀ hl'
  · rcases hne.lt_or_gt with he | he
    · rw [hbefore e he, mul_zero]
    · simp only [μ]
      rw [if_neg fun h : ∀ d < e, slideWeight d x = 0 => hl' (h l he), zero_mul]

/-- **A cycle is a combination of survivors up to a boundary.** -/
theorem exists_add_boundary (hD : D.IsUncoloured) {u : Coloured N D → RatFunInt N}
    (hu : ∀ x, D.stateDegree x.1 ≠ i → u x = 0)
    (hcyc : Matrix.vecMul u (∑ c, stepEntries N D c) = 0) :
    ∃ q : Coloured N D → RatFunInt N, (∀ x, D.stateDegree x.1 ≠ i - 1 → q x = 0) ∧
      ∀ x, (∀ c, slideWeight c x = 0) → Matrix.vecMul q (∑ c, stepEntries N D c) x = 0 ∧
      ∀ y, ¬ (∀ c, slideWeight c y = 0) →
        Matrix.vecMul q (∑ c, stepEntries N D c) y = u y := by
  classical
  obtain ⟨K, hK, hKS⟩ := exists_contraction (N := N) hD
  refine ⟨Matrix.vecMul u K, fun x hx => ?_, fun x hx => ⟨?_, fun y hy => ?_⟩⟩
  · rw [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : D.stateDegree w.1 = i
    · rw [show K w x = 0 from by_contra fun h => hx (by have := hK w x h; omega), mul_zero]
    · rw [hu w hw, zero_mul]
  · rw [Matrix.vecMul, dotProduct]
    exact Finset.sum_eq_zero fun w _ => mul_eq_zero_of_right _ (sum_stepEntries_to hD w hx)
  · have e := congrFun (congrArg (Matrix.vecMul u) hKS) y
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hcyc,
      Matrix.zero_vecMul, zero_add, Matrix.vecMul_diagonal, if_neg hy, mul_one] at e
    exact e

/-- The oriented resolution coloured by one pigment is a survivor. -/
theorem slideWeight_monochromeColouring (hD : D.IsUncoloured) (a : Fin N)
    (c : Fin D.numCrossings) :
    slideWeight c (⟨orientedState D, monochromeColouring hD a⟩ : Coloured N D) = 0 := by
  rw [slideWeight_eq_zero_iff hD]
  have h : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 →
      D.pieceColour (orientedState D) (monochrome a) (.inr (c, k)) = {a} := fun k hk =>
    pieceColour_monochrome _ a (by rw [thickness_end hD _ c hk]; exact one_ne_zero)
  simp only [pigments]
  exact (h 0 (by decide)).trans (h 6 (by decide)).symm

/-- The functional is the coordinate at the oriented resolution coloured by the pigment. -/
theorem monochromeFunctional_eq_chainVector (hD : D.IsUncoloured) (a : Fin N)
    (v : ExtendedChain (N := N) (RatFunInt N) D 0) :
    monochromeFunctional D a v = chainVector v ⟨orientedState D, monochromeColouring hD a⟩ :=
  (monochromeFunctional_eq a v).trans (chainVector_apply v
    (x := (⟨orientedState D, monochromeColouring hD a⟩ : Coloured N D))
    (stateDegree_orientedState D)).symm

open Classical in
/-- The coordinates of a chain at one coloured resolution. -/
theorem chainVector_extendedSingle (r : {r : D.State // D.stateDegree r = i})
    (γ : {γ // γ ∈ (D.resolution r.1).colourings N}) :
    chainVector (extendedSingle r (colourPoint γ)) =
      Pi.single (⟨r.1, γ⟩ : Coloured N D) 1 := by
  funext x
  by_cases h : D.stateDegree x.1 = i
  swap
  · rw [chainVector_of_ne _ h, Pi.single_eq_of_ne]
    exact fun e => h ((congrArg (fun z : Coloured N D => D.stateDegree z.1) e).trans r.2)
  obtain ⟨s, δ⟩ := x
  rw [chainVector_apply _ h]
  by_cases hs : s = r.1
  · subst hs
    rw [extendedPart_single_self, resolutionCoordinates_colourPoint, Pi.single_apply]
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Subtype.ext_iff, eq_comm]
  · rw [extendedPart_single_of_ne fun e => hs (congrArg Subtype.val e), map_zero, Pi.zero_apply,
      Pi.single_eq_of_ne fun e => hs (congrArg Sigma.fst e)]

open Classical in
/-- The coordinates of the cycle. -/
theorem chainVector_monochromeCycle (hD : D.IsUncoloured) (a : Fin N) :
    chainVector (monochromeCycle hD a) =
      Pi.single (⟨orientedState D, monochromeColouring hD a⟩ : Coloured N D) 1 :=
  chainVector_extendedSingle (orientedIndex D) (monochromeColouring hD a)

variable {d : ℤ} {f : GradedChainMap N D D' d} {w : RatFunInt N}

set_option maxHeartbeats 1000000 in
-- the extended chains are products of state spaces, whose instances are slow to unify
open Classical in
/-- **The functional is carried exactly if the column at the monochrome colouring is `w` there
and zero at the other survivors.** -/
theorem carriesFunctional_iff (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (a : Fin N) :
    CarriesFunctional (monochromeFunctional D a) (monochromeFunctional D' a) (f.toFun 0) w ↔
      ∀ x : Coloured N D, (∀ c, slideWeight c x = 0) →
        componentEntries f x ⟨orientedState D', monochromeColouring hD' a⟩ =
          if x = ⟨orientedState D, monochromeColouring hD a⟩ then w else 0 := by
  set o : Coloured N D := ⟨orientedState D, monochromeColouring hD a⟩
  set o' : Coloured N D' := ⟨orientedState D', monochromeColouring hD' a⟩
  have read : ∀ v, monochromeFunctional D' a (extendedMap (RatFunInt N) (f.toFun 0) v) =
      ∑ x, chainVector v x * componentEntries f x o' := fun v => by
    rw [monochromeFunctional_eq_chainVector hD', extendedMap, chainVector_extendedMap]
    rfl
  constructor
  · intro hf x hx
    by_cases hdeg : D.stateDegree x.1 = 0
    swap
    · rw [if_neg fun e => hdeg ((congrArg (fun z : Coloured N D => D.stateDegree z.1) e).trans
        (stateDegree_orientedState D))]
      exact by_contra fun h => hdeg
        ((stateDegree_of_componentEntries h).symm.trans (stateDegree_orientedState D'))
    obtain ⟨v, hv⟩ := exists_chainVector_eq (i := 0) (u := Pi.single x 1) fun y hy =>
      Pi.single_eq_of_ne
        (fun e => hy ((congrArg (fun z : Coloured N D => D.stateDegree z.1) e).trans hdeg)) _
    have hcyc : extendedDifferential (RatFunInt N) D 0 1 v = 0 := chainVector_injective (by
      rw [chainVector_differential (D := D) (i := 0) (i' := 1) v (by norm_num), hv, map_zero]
      funext y
      rw [Matrix.single_one_vecMul]
      exact sum_stepEntries_from hD hx y)
    have e := hf v hcyc
    rw [read, monochromeFunctional_eq_chainVector hD, hv,
      Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_mul]) (by simp),
      Pi.single_eq_same, one_mul, Pi.single_apply] at e
    rw [e, mul_ite, mul_one, mul_zero]
    by_cases hxo : x = o
    · rw [if_pos hxo, if_pos hxo.symm]
    · rw [if_neg hxo, if_neg fun e => hxo e.symm]
  · intro hf v hv
    have hcyc : Matrix.vecMul (chainVector v) (∑ c, stepEntries N D c) = 0 := by
      refine (chainVector_differential (D := D) (i := 0) (i' := 1) v (by norm_num)).symm.trans ?_
      exact (congrArg chainVector hv).trans (map_zero _)
    obtain ⟨q, -, hq⟩ := exists_add_boundary hD (i := 0) (fun x hx => chainVector_of_ne v hx) hcyc
    have ho := slideWeight_monochromeColouring hD a
    -- the boundary part reads zero, the survivors of the cycle read alike
    have hzero : ∑ x, Matrix.vecMul q (∑ c, stepEntries N D c) x * componentEntries f x o' = 0 := by
      change Matrix.vecMul (Matrix.vecMul q (∑ c, stepEntries N D c)) (componentEntries f) o' = 0
      rw [Matrix.vecMul_vecMul, ← componentEntries_comm f, ← Matrix.vecMul_vecMul]
      exact Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _
        (sum_stepEntries_to hD' y (slideWeight_monochromeColouring hD' a))
    rw [read, monochromeFunctional_eq_chainVector hD, ← sub_zero
      (∑ x, chainVector v x * componentEntries f x o'), ← hzero, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single o (fun x _ hx => ?_) (by simp)]
    · rw [← sub_mul, (hq o ho).1, sub_zero, hf o ho, if_pos rfl, mul_comm]
    · rw [← sub_mul]
      by_cases hs : ∀ c, slideWeight c x = 0
      · rw [hf x hs, if_neg hx, mul_zero]
      · rw [(hq o ho).2 x hs, sub_self, zero_mul]

set_option maxHeartbeats 1000000 in
-- the extended chains are products of state spaces, whose instances are slow to unify
open Classical in
/-- **The cycle is carried exactly if the row at the monochrome colouring is `w` there and zero
at the other survivors.** -/
theorem carriesVector_iff (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (a : Fin N) :
    CarriesVector (monochromeCycle hD a) (monochromeCycle hD' a) (f.toFun 0) w ↔
      ∀ y : Coloured N D', (∀ c, slideWeight c y = 0) →
        componentEntries f ⟨orientedState D, monochromeColouring hD a⟩ y =
          if y = ⟨orientedState D', monochromeColouring hD' a⟩ then w else 0 := by
  set o : Coloured N D := ⟨orientedState D, monochromeColouring hD a⟩
  set o' : Coloured N D' := ⟨orientedState D', monochromeColouring hD' a⟩
  set u := extendedMap (RatFunInt N) (f.toFun 0) (monochromeCycle hD a) -
    w • monochromeCycle hD' a with hu
  have hcoord : ∀ y, chainVector u y = componentEntries f o y - if y = o' then w else 0 :=
    fun y => by
    rw [hu, map_sub, map_smul, extendedMap, chainVector_extendedMap, chainVector_monochromeCycle,
      chainVector_monochromeCycle, Matrix.single_one_vecMul, Pi.sub_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rfl
  constructor
  · rintro ⟨q, hq⟩ y hy
    rw [← sub_eq_zero, ← hcoord y, show u = extendedDifferential (RatFunInt N) D' (-1) 0 q from
      hq.symm, chainVector_differential q (by norm_num)]
    exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ (sum_stepEntries_to hD' x hy)
  · intro hf
    have hsurv : ∀ y, (∀ c, slideWeight c y = 0) → chainVector u y = 0 := fun y hy => by
      rw [hcoord, hf y hy, sub_self]
    have hcyc : Matrix.vecMul (chainVector u) (∑ c, stepEntries N D' c) = 0 := by
      rw [hu, map_sub, map_smul, extendedMap, chainVector_extendedMap, Matrix.sub_vecMul,
        Matrix.smul_vecMul,
        Matrix.vecMul_vecMul, componentEntries_comm, ← Matrix.vecMul_vecMul,
        chainVector_monochromeCycle, chainVector_monochromeCycle, Matrix.single_one_vecMul,
        Matrix.single_one_vecMul, show (∑ c, stepEntries N D c).row o = 0 from funext fun y =>
          sum_stepEntries_from hD (slideWeight_monochromeColouring hD a) y,
        show (∑ c, stepEntries N D' c).row o' = 0 from funext fun y =>
          sum_stepEntries_from hD' (slideWeight_monochromeColouring hD' a) y,
        Matrix.zero_vecMul, smul_zero, sub_zero]
    obtain ⟨q, hq₀, hq⟩ := exists_add_boundary hD' (fun y hy => chainVector_of_ne u hy) hcyc
    obtain ⟨b, hb⟩ := exists_chainVector_eq (i := -1) fun y hy => hq₀ y (by simpa using hy)
    refine ⟨b, chainVector_injective ?_⟩
    rw [chainVector_differential b (by norm_num), hb]
    change Matrix.vecMul q (∑ c, stepEntries N D' c) = chainVector u
    funext y
    have ho := slideWeight_monochromeColouring hD' a
    by_cases hs : ∀ c, slideWeight c y = 0
    · rw [(hq y hs).1, hsurv y hs]
    · exact (hq o' ho).2 y hs

end FloerLinks.Monochrome

end
