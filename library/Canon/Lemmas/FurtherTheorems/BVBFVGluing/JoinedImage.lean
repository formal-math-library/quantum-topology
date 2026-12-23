/-
The average over the lines of a seam of the Feynman state of joined forms.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamAverage

/-!
# The average of a joined state

The Feynman state of forms joined from two pieces, restricted to the residual fields of the glued
manifold and averaged over the lines of two families that the seam pairs, is the Feynman state of
the combined representatives and of the shifted propagator.

## Main results

* `FurtherTheorems.BVBFVGluing.comap_imageMap_componentMatrix`: the restriction, component by
  component.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type} [Fintype ι]
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {A : Bool → c.gaugeData.Res → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ}
  {χ : (t : c.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (c.gaugeData.deg t)]→L[ℝ] ℝ}
  {χ' : (t : c.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - c.gaugeData.deg t)]→L[ℝ] ℝ}

/-- **On formal functionals the restriction to the image substitutes the coefficients.** -/
theorem comap_imageMap_componentMatrix
    (hA : ∀ b t r, joinedDegree c₁ c₂ r ≠ c.gaugeData.deg t → A b t r = 0)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (l : List (c.gaugeData.variables ι).Point) :
    comap (imageMap G c₁ c₂ c (componentMatrix ι A)) F l =
      comap (coefficientMap (joinedData c₁ c₂ G chi chiDual eta) c.gaugeData.deg χ χ' A) F l := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    set T : (gluedVariables c₁ c₂ G ι).Point → StateRing :=
      fun y => comap (imageMap G c₁ c₂ c (componentMatrix ι A)) (insertion y F) l
    have hT : ∀ y, comap
        (coefficientMap (joinedData c₁ c₂ G chi chiDual eta) c.gaugeData.deg χ χ' A)
        (insertion y F) l = T y := fun y => (ih (insertion_mem hF y)).symm
    have hzero : ∀ j, T ⟨j, 0⟩ = 0 := fun j => by
      show comap _ (insertion ⟨j, 0⟩ F) l = 0
      rw [show insertion ⟨j, 0⟩ F = (0 : List (gluedVariables c₁ c₂ G ι).Point → StateRing) from
        funext fun k => apply_zero_cons hF j k]
      exact List.sum_eq_zero fun v hv => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv; rfl
    rw [comap_cons]
    refine Eq.trans ?_ ((comap_cons _ _ _ _).trans
      (congrArg List.sum (List.map_congr_left fun y _ => hT y))).symm
    obtain ⟨⟨b, i, t⟩ | a, v⟩ := x
    · change ℝ at v
      have hz : ∀ (y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) (a : ℝ), a = 0 →
          T (⟨Sum.inl y, (a * v : ℝ)⟩ : (gluedVariables c₁ c₂ G ι).Point) = 0 :=
        fun y a ha => (congrArg (fun d : ℝ => T ⟨Sum.inl y, d⟩)
          ((congrArg (· * v) ha).trans (zero_mul v))).trans (hzero _)
      have hleft : (((imageMap G c₁ c₂ c (componentMatrix ι A)).apply
          ⟨Sum.inl (b, i, t), v⟩).map T).sum =
            ∑ y, T (⟨Sum.inl y, (componentMatrix ι A (b, i, t) y * v : ℝ)⟩ :
              (gluedVariables c₁ c₂ G ι).Point) := by
        refine (congrArg List.sum (List.map_map.trans (List.map_map.trans rfl))).trans
          ((Finset.sum_map_toList _ _).trans
            (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hz y _ ?_))
        refine ite_eq_right_iff.2 fun e => hA b t y.2.2 fun hr =>
          hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, ?_⟩)
        simp only [coordinateDegree,
          show Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg y.2.2 = _ from hr]
        rw [show y.1 = b from e.1.symm]
      refine hleft.trans (Eq.trans ?_ (sum_coefficientMap_apply
        (G := joinedData c₁ c₂ G chi chiDual eta) hA hzero b i t v).symm)
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b, Fintype.sum_prod_type,
        Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [show componentMatrix ι A (b, i, t) (b, i, r) = A b t r from if_pos ⟨rfl, rfl⟩]
        rfl
      · exact fun j _ hj => Finset.sum_eq_zero fun r _ => hz _ _ (if_neg fun e => hj e.2.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
      · exact fun k _ hk => Finset.sum_eq_zero fun r _ => hz _ _ (if_neg fun e => hk e.1.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rfl

variable [DecidableEq ι] {J : Type} [Fintype J] {p : J → ℕ}
  {u v : J → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ} {V : Interaction n P.M ι}

/-- **The average of the state of joined forms** over the lines of two paired families is the state
of the combined representatives and of the shifted propagator. -/
theorem isSeriesExpectation_feynmanState (hV : V.IsUnimodular)
    (hu : ∀ j r, joinedDegree c₁ c₂ r ≠ p j → u j r = 0)
    (hv : ∀ j r, joinedDegree c₁ c₂ r ≠ p j + 1 → v j r = 0)
    (hA : ∀ b t r, joinedDegree c₁ c₂ r ≠ c.gaugeData.deg t → A b t r = 0)
    {μ : (x : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin n]→L[ℝ] ℝ}
    (hμ : ∀ (x : P.M × P.M)
        (w : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
      μ x w = ∑ s : JoinedPair c₁ c₂, pairedKernel n p u v s.1.1 s.1.2 *
        (-1) ^ (joinedDegree c₁ c₂ s.1.1 + 1) * crossValue (chi s.1.1 x.1) (chiDual s.1.2 x.2) w)
    (hχ : ∀ (t : c.gaugeData.Res) (x : P.M)
        (w : Fin (c.gaugeData.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x w = ∑ r, if h : joinedDegree c₁ c₂ r = c.gaugeData.deg t then
        A true t r * chi r x (w ∘ Fin.cast h) else 0)
    (hχ' : ∀ (t : c.gaugeData.Res) (x : P.M)
        (w : Fin (n + 1 - c.gaugeData.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x w = ∑ r, if h : joinedDegree c₁ c₂ r = c.gaugeData.deg t then
        A false t r * chiDual r x (w ∘ Fin.cast (by rw [h])) else 0)
    (hconv : FeynmanStateConverges V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
      P.boundaryOrientation) :
    IsSeriesExpectation (fun r => pairedDegree p (lineEquiv ι J r)) (pairedForm ι n p) _
      (comap (reductionMap G c₁ c₂ c ι (fun r => pairedDegree p (lineEquiv ι J r))
          (fun r => pairedLine u v (lineEquiv ι J r)) (componentMatrix ι A))
        (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation))
      (feynmanState V (c.gaugeData.withForms (eta + μ) χ χ') P.orientation
        P.boundaryOrientation) := by
  set D := joinedData c₁ c₂ G chi chiDual eta with hD
  have hdeg : ∀ r, D.deg r ≤ n + 1 := by
    rintro (r | r) <;> exact Nat.le_of_lt_succ r.1.2
  set R : List (gluedVariables c₁ c₂ G ι).Point → StateRing :=
    feynmanState V D P.orientation P.boundaryOrientation
  have hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing :=
    feynmanState_mem_formalFunctionals (G := D) hdeg hconv
  have hconvs : ∀ t : ℝ, FeynmanStateConverges V (D.withForms (D.eta + t • μ) D.chi D.chiDual)
      P.orientation P.boundaryOrientation :=
    feynmanStateConverges_withForms_add (G := D) (S := JoinedPair c₁ c₂)
      (c := fun s => pairedKernel n p u v s.1.1 s.1.2) (r := fun s => s.1.1) (r' := fun s => s.1.2)
      hdeg (fun s => s.2) hμ hconv
  have hconv₁ : FeynmanStateConverges V (D.withForms (D.eta + μ) D.chi D.chiDual)
      P.orientation P.boundaryOrientation := by
    have h := hconvs 1
    rwa [one_smul] at h
  set S : List (gluedVariables c₁ c₂ G ι).Point → StateRing :=
    feynmanState V (D.withForms (D.eta + μ) D.chi D.chiDual) P.orientation P.boundaryOrientation
  have hS : S ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing :=
    feynmanState_mem_formalFunctionals (G := D.withForms (D.eta + μ) D.chi D.chiDual) hdeg hconv₁
  set L := imageMap G c₁ c₂ c (componentMatrix ι A)
  have hstate : comap L S = feynmanState V (c.gaugeData.withForms (eta + μ) χ χ') P.orientation
      P.boundaryOrientation :=
    (funext fun l => comap_imageMap_componentMatrix G c₁ c₂ c (chi := chi) (chiDual := chiDual)
      (eta := eta + μ) hA hS l).trans (comap_feynmanState_withResidual
        (G := D.withForms (D.eta + μ) D.chi D.chiDual) hχ hχ' hconv₁).2
  -- the iterated contractions
  set E := entryContraction G c₁ c₂ (lineTensor c₁ c₂ (fun r => pairedLine u v (lineEquiv ι J r))
    (pairedForm ι n p))
  set T := kernelContraction G c₁ c₂ (ι := ι) (pairedKernel n p u v)
  have hE := iterate_entryContraction_pairedLine G c₁ c₂ hu hv hR
  have hT : ∀ (K m : ℕ) (l : List (gluedVariables c₁ c₂ G ι).Point),
      K * (∑ t, V.arity t) +
        (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum < 2 * m →
      PowerSeries.coeff K (T^[m] R l) = 0 := fun K m l h =>
    coeff_iterate_pairContraction_eq_zero (V := V) (G := D) (S := JoinedPair c₁ c₂)
      (fun s => pairedKernel n p u v s.1.1 s.1.2) (fun s => s.1.1) (fun s => s.1.2) K m [] l
      (by simp only [List.length_nil, Nat.zero_add]; exact h)
  have hline : ∀ (r : Fin (Fintype.card (Bool × ι × J))) y,
      coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠
        pairedDegree p (lineEquiv ι J r) → pairedLine u v (lineEquiv ι J r) y = 0 := by
    intro r y h
    generalize lineEquiv ι J r = m at h ⊢
    obtain ⟨_ | _, i, j⟩ := m
    · refine componentVector_eq_zero_of_degree false i (hv j) y fun e => h (e.trans ?_)
      simp only [pairedDegree, Bool.false_eq_true, if_false]
      push_cast
      ring
    · exact componentVector_eq_zero_of_degree true i (hu j) y h
  intro l K
  -- one summand
  have hsum : ∀ j, (seriesContraction (fun r => pairedDegree p (lineEquiv ι J r)) (pairedForm ι n p)
      _)^[j] (comap (reductionMap G c₁ c₂ c ι (fun r => pairedDegree p (lineEquiv ι J r))
        (fun r => pairedLine u v (lineEquiv ι J r)) (componentMatrix ι A)) R)
          (l.map fun x => ⟨Sum.inl x.1, x.2⟩) = comap L (E^[j] R) l := fun j => by
    rw [(iterate_seriesContraction_comap_reductionMap G c₁ c₂ c _ hline hR j).2,
      comap_reductionMap_map_inl]
  have hpair : ∀ j : ℕ, constantCoefficient ((Complex.I / 2) ^ j) j * comap L (E^[j] R) l =
      comap L (T^[j] R) l := fun j => by
    rw [← funext (hE j).2]
    exact (congrFun (comap_smul L _ _) l).symm
  have hscale : ∀ (a : ℂ) (j : ℕ), PowerSeries.coeff K (constantCoefficient a j *
      comap L (E^[j] R) l) = hbarMonomial a j * PowerSeries.coeff K (comap L (E^[j] R) l) :=
    fun a j => by rw [constantCoefficient, PowerSeries.coeff_C_mul]
  let bound : List (gluedVariables c₁ c₂ G ι).Point → ℕ := fun k => K * (∑ t, V.arity t) +
    (k.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum
  set N := ((L.choices l).map bound).sum + 1
  have hN : ∀ j, N ≤ j → PowerSeries.coeff K (comap L (T^[j] R) l) = 0 := fun j hj => by
    simp only [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    refine hT K j k ?_
    have : bound k ≤ ((L.choices l).map bound).sum := List.le_sum_of_mem (List.mem_map_of_mem hk)
    show bound k < 2 * j
    omega
  have hev : ∀ᶠ m : ℕ in Filter.atTop, ∀ k ∈ {k | k ∈ L.choices l}, PowerSeries.coeff K (S k) =
      PowerSeries.coeff K (∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹) • T^[j] R k) :=
    (List.finite_toSet _).eventually_all.2 fun k _ =>
      eventually_coeff_feynmanState_withForms_add (G := D) (S := JoinedPair c₁ c₂)
        (c := fun s => pairedKernel n p u v s.1.1 s.1.2) (r := fun s => s.1.1)
        (r' := fun s => s.1.2) hV hdeg (fun s => s.2) hμ hconvs K k
  obtain ⟨m, hm, hmN⟩ := (hev.and (Filter.eventually_ge_atTop N)).exists
  simp only [hsum]
  have hzero : ∀ j, N ≤ j → PowerSeries.coeff K (comap L (E^[j] R) l) = 0 := fun j hj => by
    have h := hN j hj
    rw [← hpair, hscale] at h
    have h' := congrArg (hbarMonomial ((Complex.I / 2) ^ j)⁻¹ (-(j : ℤ)) * ·) h
    simp only [← mul_assoc, hbarMonomial_mul, mul_zero] at h'
    rwa [inv_mul_cancel₀ (pow_ne_zero _ (by simp)), neg_add_cancel,
      show hbarMonomial 1 0 = 1 by simp [hbarMonomial], one_mul] at h'
  refine ⟨(Set.finite_Iio N).subset fun j hj => not_le.1 fun h => hj (hzero j h), ?_⟩
  rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.range m) fun j hj => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hj (mul_eq_zero_of_right _ (hzero j (by omega)))]
  refine (congrArg (PowerSeries.coeff K) (congrFun hstate l).symm).trans ?_
  have hfact : ∀ j : ℕ, hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j *
      PowerSeries.coeff K (comap L (E^[j] R) l) =
        ((j.factorial : ℝ)⁻¹) • PowerSeries.coeff K (comap L (T^[j] R) l) := fun j => by
    rw [← hpair, hscale, div_eq_inv_mul, ← QuantisationTheory.BVBFV.smul_hbarMonomial,
      smul_mul_assoc, ← algebraMap_smul ℂ ((j.factorial : ℝ)⁻¹)]
    simp
  simp only [hfact]
  have hchoices : PowerSeries.coeff K (comap L S l) = PowerSeries.coeff K (comap L
      (∑ j ∈ Finset.range m, algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹) • T^[j] R) l) := by
    simp only [comap, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun k hk => (hm k hk).trans ?_)
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, algebraMap_smul]
  rw [hchoices, QuantisationTheory.BVBFV.comap_finset_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comap_smul, Pi.smul_apply, algebraMap_smul]
  rfl

end FurtherTheorems.BVBFVGluing
