/-
The operator of Poincaré series between glued deformations and its transpose.
-/
import Canon.Lemmas.Kleinian.Gluing.GluedTransfer

/-!
# Differentials between glued deformations

Let `z` be glued from `x`.  A family of invariant differentials on the deformed domains of `z`
goes to one on those of `x`: on each domain of `x` the sum of the series of the discs whose
partners lie there.  The sum of the masses does not increase, and the operator is transpose to
carrying coefficients by gluing.

## Main definitions

* `Kleinian.Gluing.Setup.IsGlued.glueSeries`: the operator.

## Main results

* `Kleinian.Gluing.Setup.IsGlued.glueSeries_mem`: its values are invariant differentials.
* `Kleinian.Gluing.Setup.IsGlued.sum_mass_glueSeries_le`: it does not increase the mass.
* `Kleinian.Gluing.Setup.IsGlued.sum_setIntegral_glueSeries`: its transpose.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate ENNReal
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning Kleinian.PoincareSeries Kleinian.QuadraticDifferential

namespace Kleinian.Teichmueller.Deformation

variable {A : Frame} {x y : Deformation A} {F : Set ℂ}

/-- Equivalent deformations have one deformed group. -/
theorem deformedGroup_congr (h : x ≈ y) : x.deformedGroup = y.deformedGroup :=
  Subgroup.ext fun _ => by
    constructor <;> rintro ⟨a, ha, hab⟩
    · exact ⟨a, ha, conjugates_congr h ha hab⟩
    · exact ⟨a, ha, conjugates_congr (Setoid.symm h) ha hab⟩

/-- Equivalent deformations have one deformed domain. -/
theorem domain_congr (h : x ≈ y) : x.domain = y.domain :=
  congrArg (fun B => {z : ℂ | (z : OnePoint ℂ) ∉ B}) (Set.image_congr fun _ hu => h hu)

/-- A fundamental set is one for an equivalent deformation. -/
theorem isTiling_congr (h : x ≈ y)
    (hF : IsTiling (fun b : x.deformedGroup => planeMap b) x.domain F) :
    IsTiling (fun b : y.deformedGroup => planeMap b) y.domain F := by
  revert hF
  rw [domain_congr h]
  generalize hG : x.deformedGroup = G
  rw [deformedGroup_congr h] at hG
  subst hG
  exact id

/-- An invariant differential is one for an equivalent deformation. -/
theorem mem_invariantDifferentials_congr (h : x ≈ y) {φ : ℂ → ℂ}
    (hφ : φ ∈ invariantDifferentials (fun b : x.deformedGroup => planeMap b) x.domain F) :
    φ ∈ invariantDifferentials (fun b : y.deformedGroup => planeMap b) y.domain F := by
  revert hφ
  rw [domain_congr h]
  generalize hG : x.deformedGroup = G
  rw [deformedGroup_congr h] at hG
  subst hG
  exact id

end Kleinian.Teichmueller.Deformation

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} {A : Frame}

/-- The fundamental set of the stabiliser of a disc in its image. -/
def discSet (S : Setup I J) (j : J) (y : Deformation A) (G : Set ℂ) : Set ℂ :=
  S.discImage j y ∩ ⋃ t ∈ S.discReps j y,
    planeMap (t : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) '' G

open Classical in
variable [Fintype J] in
/-- The differentials on the domains of `x` obtained from differentials on those of `z`. -/
def IsGlued.glueSeries {x z : ∀ i, Deformation (S.frame i)} (hz : S.IsGlued x z) (hS : S.IsValid)
    (φ : I → ℂ → ℂ) (k : I) : ℂ → ℂ :=
  ∑ j : {j // S.piece (S.τ j) = k}, (hz.discTransfer hS j.2).series (φ (S.piece j))

variable (hS : S.IsValid) {x z : ∀ i, Deformation (S.frame i)} (hz : S.IsGlued x z)
  {F G : I → Set ℂ}
  (hF : ∀ i, IsTiling (fun b : (x i).deformedGroup => planeMap b) (x i).domain (F i))
  (hG : ∀ i, IsTiling (fun b : (z i).deformedGroup => planeMap b) (z i).domain (G i))

include hS hG in
/-- The mass on a domain is the sum of the masses on its discs. -/
theorem lintegral_eq_sum_discSet [Fintype J] [DecidableEq I] {φ : I → ℂ → ℂ}
    (hφ : ∀ i, φ i ∈ invariantDifferentials (fun b : (z i).deformedGroup => planeMap b)
      (z i).domain (G i)) (i : I) :
    ∫⁻ w in G i, ‖φ i w‖ₑ = ∑ j : {j // S.piece j = i},
      ∫⁻ w in S.discSet j (z (S.piece j)) (G (S.piece j)), ‖φ (S.piece j) w‖ₑ := by
  have := hS.countable i
  have := (z i).countable_deformedGroup
  rw [(isPartition_discImage hS (z i)).setLIntegral_eq_sum (hG i) (f := fun w => ‖φ i w‖ₑ)
    (fun a w hw => by rw [← enorm_pullback, (hφ i).2.2.1 a w hw])]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨j, rfl⟩ := j
  rfl

include hS hG in
/-- A differential is integrable on the discs. -/
theorem integrableOn_discSet [Fintype J] {φ : I → ℂ → ℂ}
    (hφ : ∀ i, φ i ∈ invariantDifferentials (fun b : (z i).deformedGroup => planeMap b)
      (z i).domain (G i)) (j : J) :
    IntegrableOn (φ (S.piece j)) (S.discSet j (z (S.piece j)) (G (S.piece j))) := by
  classical
  have := hS.countable (S.piece j)
  have := (z (S.piece j)).countable_deformedGroup
  have hW := isTiling_subgroup (hG (S.piece j)) (S.discGroup j (z (S.piece j)))
    (isOpen_discImage hS) (discImage_subset hS rfl)
    (fun b hb w hw => (mem_discImage_iff hS hb (discImage_subset hS rfl hw)).2 hw)
    (isComplement_discReps S j (z (S.piece j)))
  refine ⟨((hφ _).1.continuousOn.mono
    (hW.subset.trans (discImage_subset hS rfl))).aestronglyMeasurable hW.measurableSet,
      hasFiniteIntegral_iff_enorm.2 (lt_of_le_of_lt ?_ (hφ (S.piece j)).2.1.2)⟩
  have key := lintegral_eq_sum_discSet hS hG hφ (S.piece j)
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
    (Finset.mem_univ (⟨j, rfl⟩ : {j' // S.piece j' = S.piece j}))] at key
  exact (le_self_add).trans key.ge

variable [Fintype J] {φ ψ : I → ℂ → ℂ}
  (hφ : ∀ i, φ i ∈ invariantDifferentials (fun b : (z i).deformedGroup => planeMap b)
    (z i).domain (G i))

include hF hG hφ in
/-- The values are invariant differentials. -/
theorem IsGlued.glueSeries_mem (k : I) :
    hz.glueSeries hS φ k ∈ invariantDifferentials (fun b : (x k).deformedGroup => planeMap b)
      (x k).domain (F k) := by
  classical
  have := hS.countable k
  have := (x k).countable_deformedGroup
  refine Submodule.sum_mem _ fun j _ => ?_
  have := hS.countable (S.piece j)
  have := (z (S.piece j)).countable_deformedGroup
  exact (hz.discTransfer hS j.2).series_mem (hG _) (hF k) (hφ _)
    (integrableOn_discSet hS hG hφ j)

include hF hG hφ in
/-- The operator is additive. -/
theorem IsGlued.glueSeries_add
    (hψ : ∀ i, ψ i ∈ invariantDifferentials (fun b : (z i).deformedGroup => planeMap b)
      (z i).domain (G i)) (k : I) :
    hz.glueSeries hS (φ + ψ) k = hz.glueSeries hS φ k + hz.glueSeries hS ψ k := by
  classical
  have := hS.countable k
  have := (x k).countable_deformedGroup
  simp only [glueSeries, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => funext fun w => ?_
  have := hS.countable (S.piece j)
  have := (z (S.piece j)).countable_deformedGroup
  set d := hz.discTransfer hS j.2
  have hpull : d.pulled ((φ + ψ) (S.piece j)) =
      d.pulled (φ (S.piece j)) + d.pulled (ψ (S.piece j)) := by
    funext v
    by_cases hv : v ∈ d.target <;> simp [DiscTransfer.pulled, hv, pullback, add_mul]
  simp only [DiscTransfer.series, Pi.add_apply]
  by_cases hw : w ∈ (x k).domain
  · rw [indicator_of_mem hw, indicator_of_mem hw, indicator_of_mem hw, ← Pi.add_apply φ ψ, hpull]
    exact (d.automorphicData (hG _) (hF k) (hφ _)
      (integrableOn_discSet hS hG hφ j)).cosetTheta_add
      (d.automorphicData (hG _) (hF k) (hψ _) (integrableOn_discSet hS hG hψ j)) (hF k)
      (d.differentiableOn_pulled (hφ _).1) (d.differentiableOn_pulled (hψ _).1) hw
  · simp [indicator_of_notMem hw]

/-- The operator is homogeneous. -/
theorem IsGlued.glueSeries_smul (c : ℂ) (k : I) :
    hz.glueSeries hS (c • φ) k = c • hz.glueSeries hS φ k := by
  classical
  simp only [glueSeries, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => funext fun w => ?_
  set d := hz.discTransfer hS j.2
  have hpull : d.pulled ((c • φ) (S.piece j)) = c • d.pulled (φ (S.piece j)) := by
    funext v
    by_cases hv : v ∈ d.target <;> simp [DiscTransfer.pulled, hv, pullback, mul_assoc]
  simp only [DiscTransfer.series, Pi.smul_apply]
  rw [← Pi.smul_apply c φ, hpull]
  by_cases hw : w ∈ (x k).domain
  · simp only [indicator_of_mem hw, cosetTheta, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun t => by simp [pullback, mul_assoc]
  · simp [indicator_of_notMem hw]

include hS hG hφ in
/-- The masses on the discs add up to the masses on the domains. -/
theorem sum_mass_discSet [Fintype I] :
    ∑ j, mass (φ (S.piece j)) (S.discSet j (z (S.piece j)) (G (S.piece j))) =
      ∑ i, mass (φ i) (G i) := by
  classical
  rw [← Fintype.sum_fiberwise S.piece]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfin : ∀ j : {j // S.piece j = i},
      ∫⁻ w in S.discSet j (z (S.piece j)) (G (S.piece j)), ‖φ (S.piece j) w‖ₑ ≠ ⊤ := fun j =>
    (integrableOn_discSet hS hG hφ j).2.ne
  conv_rhs => rw [mass, integral_norm_eq_lintegral_enorm (hφ i).2.1.1,
    lintegral_eq_sum_discSet hS hG hφ i, ENNReal.toReal_sum fun j _ => hfin j]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mass, integral_norm_eq_lintegral_enorm (integrableOn_discSet hS hG hφ j).1]

include hF hG hφ in
/-- **The operator does not increase the mass.** -/
theorem IsGlued.sum_mass_glueSeries_le [Fintype I] :
    ∑ k, mass (hz.glueSeries hS φ k) (F k) ≤ ∑ i, mass (φ i) (G i) := by
  classical
  have hle : ∀ k, mass (hz.glueSeries hS φ k) (F k) ≤ ∑ j : {j // S.piece (S.τ j) = k},
      mass (φ (S.piece j)) (S.discSet j (z (S.piece j)) (G (S.piece j))) :=
    fun k => by
      have := hS.countable k
      have := (x k).countable_deformedGroup
      have := fun i => hS.countable i
      have := fun i => (z i).countable_deformedGroup
      exact mass_sum_series_le (fun j : {j // S.piece (S.τ j) = k} => hz.discTransfer hS j.2)
        (fun j => hG _) (hF k) (fun j => hφ _)
        fun j => integrableOn_discSet hS hG hφ j
  refine (Finset.sum_le_sum fun k _ => hle k).trans_eq ?_
  rw [Fintype.sum_fiberwise (fun j => S.piece (S.τ j)) fun j =>
      mass (φ (S.piece j)) (S.discSet j (z (S.piece j)) (G (S.piece j)))]
  exact sum_mass_discSet hS hG hφ

/-- A coefficient carried by gluing is the other one pulled back by the backward map. -/
theorem IsGlued.ae_carried {v : ∀ i, coefficientSpace (x i)} {u : ∀ i, coefficientSpace (z i)}
    (hu : IsCarried hS x z v u) {j : J} {k : I} (hj : S.piece (S.τ j) = k) :
    ∀ᵐ w, w ∈ (hz.discTransfer hS hj).target →
      (u (S.piece j) : Lp ℂ ⊤ (volume : Measure ℂ)) ((hz.discTransfer hS hj).map w) *
          conj (deriv (hz.discTransfer hS hj).map w) =
        (v k : Lp ℂ ⊤ (volume : Measure ℂ)) w * deriv (hz.discTransfer hS hj).map w := by
  subst hj
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  obtain ⟨zj, hzj⟩ := exists_transported (hS.carries j) (z (S.piece j))
  set Φ := S.gluedMap j xj zj
  set U := zj.map '' S.disc j
  have hU : IsOpen U := zj.map.isOpenMap _ (hS.isOpen j)
  have hΦ := hz j xj zj hxj hzj
  have hkey : ∀ᵐ q, q ∈ U → beltramiPullback hzj.matrix⁻¹
      (u (S.piece j) : Lp ℂ ⊤ (volume : Measure ℂ)) q =
        beltramiPullback hxj.matrix⁻¹ (v (S.piece (S.τ j)) : Lp ℂ ⊤ (volume : Measure ℂ)) (Φ q) *
          (conj (deriv Φ q) / deriv Φ q) := by
    filter_upwards [hu j xj zj hxj hzj,
      coeFn_pullbackLp hzj.matrix⁻¹ (u (S.piece j) : Lp ℂ ⊤ (volume : Measure ℂ)),
      ae_comp_of_injOn hU hΦ Φ.injective.injOn
        (coeFn_pullbackLp hxj.matrix⁻¹ (v (S.piece (S.τ j)) : Lp ℂ ⊤ (volume : Measure ℂ)))]
      with q h1 h2 h3 hq
    exact h2.symm.trans ((h1 hq).trans (congrArg (· * _) (h3 hq)))
  have hsymm := differentiableOn_symm Φ hU hΦ
  have hpull := ae_comp_of_injOn (Φ.isOpenMap _ hU) hsymm Φ.symm.injective.injOn hkey
  filter_upwards [ae_comp_moebiusMap hxj.matrix hpull, ae_denom_ne_zero hxj.matrix]
    with w hw hden hwT
  have h := eqOn_backMap hS j hxj hzj
  obtain ⟨-, hq, hdenz, hmap⟩ := h w hwT
  set p := moebiusMap hxj.matrix w
  set q := Φ.symm p
  have hp : p ∈ Φ '' U := ⟨q, hq, Φ.apply_symm_apply p⟩
  have hkey' := hw hp hq
  rw [Φ.apply_symm_apply] at hkey'
  -- the derivative of the backward map
  have hev : (hz.discTransfer hS (j := j) rfl).map =ᶠ[𝓝 w]
      fun v => moebiusMap hzj.matrix⁻¹ (Φ.symm (moebiusMap hxj.matrix v)) := by
    filter_upwards [(hz.discTransfer hS (j := j) rfl).isOpen_target.mem_nhds hwT] with v hv
      using (h v hv).2.2.2
  have hne : deriv Φ q ≠ 0 := deriv_ne_zero_of_injOn hU hΦ Φ.injective.injOn hq
  have hder : HasDerivAt (hz.discTransfer hS (j := j) rfl).map
      (moebiusDeriv hzj.matrix⁻¹ q * ((deriv Φ q)⁻¹ * moebiusDeriv hxj.matrix w)) w := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine (hasDerivAt_moebiusMap (hdenz q hq)).comp w (HasDerivAt.comp w ?_
      (hasDerivAt_moebiusMap hden))
    exact HasDerivAt.of_local_left_inverse Φ.symm.continuous.continuousAt
      (hΦ.differentiableAt (hU.mem_nhds hq)).hasDerivAt hne
      (Eventually.of_forall Φ.apply_symm_apply)
  rw [hder.deriv, show (hz.discTransfer hS (j := j) rfl).map w = moebiusMap hzj.matrix⁻¹ q from
    hev.eq_of_nhds]
  have hinv := (moebiusMap_inv_apply hden).2
  have hdd : moebiusDeriv hxj.matrix⁻¹ p * moebiusDeriv hxj.matrix w = 1 := by
    have h1 := ((hasDerivAt_moebiusMap (moebiusMap_inv_apply hden).1).comp w
      (hasDerivAt_moebiusMap hden)).unique ((hasDerivAt_id w).congr_of_eventuallyEq ?_)
    · exact h1
    filter_upwards [(isOpen_ne_fun (f := fun v => hxj.matrix 1 0 * v + hxj.matrix 1 1) (g := 0)
      (by fun_prop) continuous_const).mem_nhds hden] with v hv
      using (moebiusMap_inv_apply hv).2
  rw [beltramiPullback, beltramiPullback, hinv] at hkey'
  have hz0 := moebiusDeriv_ne_zero (hdenz q hq)
  have hx1 := moebiusDeriv_ne_zero hden
  rw [eq_one_div_of_mul_eq_one_left hdd] at hkey'
  simp only [map_mul, map_div₀, map_one, map_inv₀] at hkey' ⊢
  have hzc : conj (moebiusDeriv hzj.matrix⁻¹ q) ≠ 0 := by simpa using hz0
  have hxc : conj (moebiusDeriv hxj.matrix w) ≠ 0 := by simpa using hx1
  have hΦc : conj (deriv Φ q) ≠ 0 := by simpa using hne
  field_simp at hkey' ⊢
  linear_combination hkey'

/-- A coefficient times an integrable function is integrable. -/
private theorem integrableOn_coeFn_mul {f : ℂ → ℂ} {s : Set ℂ}
    (w : Lp ℂ ⊤ (volume : Measure ℂ)) (hf : IntegrableOn f s) :
    IntegrableOn (fun q => w q * f q) s :=
  hf.bdd_mul (Lp.aestronglyMeasurable w).restrict (ae_restrict_of_ae (ae_norm_coeFn_le w))

include hF hG hφ in
/-- The transpose on one disc. -/
theorem IsGlued.setIntegral_discSet {v : ∀ i, coefficientSpace (x i)}
    {u : ∀ i, coefficientSpace (z i)} (hu : IsCarried hS x z v u) {j : J} {k : I}
    (hj : S.piece (S.τ j) = k) :
    ∫ w in S.discSet j (z (S.piece j)) (G (S.piece j)),
        (u (S.piece j) : Lp ℂ ⊤ (volume : Measure ℂ)) w * φ (S.piece j) w =
      ∫ w in F k, (v k : Lp ℂ ⊤ (volume : Measure ℂ)) w *
        (hz.discTransfer hS hj).series (φ (S.piece j)) w := by
  have := hS.countable (S.piece j)
  have := hS.countable k
  have := (z (S.piece j)).countable_deformedGroup
  have := (x k).countable_deformedGroup
  set d := hz.discTransfer hS hj
  have hi : IntegrableOn (φ (S.piece j)) (d.sourceSet (G (S.piece j))) :=
    integrableOn_discSet hS hG hφ j
  have himg := d.isTiling_image (hG _) (hF k)
  have hW := d.isTiling_source (hG (S.piece j))
  have hiimg : IntegrableOn (φ (S.piece j)) (d.map '' d.targetSet (F k)) := by
    refine ⟨((hφ (S.piece j)).1.continuousOn.mono
      (himg.subset.trans d.source_subset)).aestronglyMeasurable himg.measurableSet,
        hasFiniteIntegral_iff_enorm.2 ?_⟩
    rw [himg.setLIntegral_eq hW
      (fun a q hq => by rw [← enorm_pullback, (hφ (S.piece j)).2.2.1 a.1 q (d.source_subset hq)])]
    exact hi.2
  have hinvz := fun a => mul_conj_deriv_of_mem_coefficientSpace (hG (S.piece j))
    (z (S.piece j)).exists_conjugates_planeMap (u (S.piece j)) a
  rw [d.setIntegral_mul_series (hG _) (hF k) (hφ _) hi (Lp.aestronglyMeasurable _).restrict
      ((ae_norm_coeFn_le _).mono fun q hq _ => hq)
      (fun g => mul_conj_deriv_of_mem_coefficientSpace (hF k) (x k).exists_conjugates_planeMap
        (v k) g),
    d.setIntegral_mul_pulled (hF k) (hz.ae_carried hS hu hj)]
  exact hW.setIntegral_mul_eq himg
    (fun a => (hinvz a).mono fun q hq hqs => hq (d.source_subset hqs))
    (fun a q hq => (hφ (S.piece j)).2.2.1 a.1 q (d.source_subset hq)) (integrableOn_coeFn_mul _ hi)
    (integrableOn_coeFn_mul _ hiimg)

include hF hG hφ in
/-- The pairing on the domains of `x`, disc by disc. -/
private theorem IsGlued.setIntegral_glueSeries_eq_sum [DecidableEq I]
    (v : ∀ i, coefficientSpace (x i)) (k : I) :
    ∫ w in F k, (v k : Lp ℂ ⊤ (volume : Measure ℂ)) w * hz.glueSeries hS φ k w =
      ∑ j : {j // S.piece (S.τ j) = k}, ∫ w in F (S.piece (S.τ j)),
        (v (S.piece (S.τ j)) : Lp ℂ ⊤ (volume : Measure ℂ)) w *
          (hz.discTransfer hS (j := (j : J)) rfl).series (φ (S.piece j)) w := by
  have := hS.countable k
  have := (x k).countable_deformedGroup
  simp only [glueSeries, Finset.sum_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => ?_]
  · refine Finset.sum_congr (by ext; simp) fun j _ => ?_
    obtain ⟨j, rfl⟩ := j
    rfl
  · have := hS.countable (S.piece j)
    have := (z (S.piece j)).countable_deformedGroup
    exact integrableOn_coeFn_mul _ ((hz.discTransfer hS j.2).series_mem (hG _) (hF k)
      (hφ _) (integrableOn_discSet hS hG hφ j)).2.1

include hS hG hφ in
/-- The pairing on the domains of `z`, disc by disc. -/
private theorem setIntegral_eq_sum_discSet [DecidableEq I] (u : ∀ i, coefficientSpace (z i))
    (i : I) :
    ∫ w in G i, (u i : Lp ℂ ⊤ (volume : Measure ℂ)) w * φ i w = ∑ j : {j // S.piece j = i},
      ∫ w in S.discSet j (z (S.piece j)) (G (S.piece j)),
        (u (S.piece j) : Lp ℂ ⊤ (volume : Measure ℂ)) w * φ (S.piece j) w := by
  have := hS.countable i
  have := (z i).countable_deformedGroup
  rw [(isPartition_discImage hS (z i)).setIntegral_eq_sum (hG i)
    (fun a => mul_conj_deriv_of_mem_coefficientSpace (hG i) (z i).exists_conjugates_planeMap
      (u i) a)
    (hφ i).2.2.1 (integrableOn_coeFn_mul _ (hφ i).2.1) fun j => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨j, rfl⟩ := j
    rfl
  obtain ⟨j, rfl⟩ := j
  exact integrableOn_coeFn_mul _ (integrableOn_discSet hS hG hφ j)

include hF hG hφ in
/-- **The transpose of carrying.**  A carried coefficient pairs with differentials as the original
one with their images. -/
theorem IsGlued.sum_setIntegral_glueSeries [Fintype I] {v : ∀ i, coefficientSpace (x i)}
    {u : ∀ i, coefficientSpace (z i)} (hu : IsCarried hS x z v u) :
    ∑ i, ∫ w in G i, (u i : Lp ℂ ⊤ (volume : Measure ℂ)) w * φ i w =
      ∑ k, ∫ w in F k, (v k : Lp ℂ ⊤ (volume : Measure ℂ)) w * hz.glueSeries hS φ k w := by
  classical
  rw [Finset.sum_congr rfl fun i _ => setIntegral_eq_sum_discSet hS hG hφ u i,
    Finset.sum_congr rfl fun k _ => hz.setIntegral_glueSeries_eq_sum hS hF hG hφ v k,
    Fintype.sum_fiberwise S.piece fun j => ∫ w in S.discSet j (z (S.piece j)) (G (S.piece j)),
        (u (S.piece j) : Lp ℂ ⊤ (volume : Measure ℂ)) w * φ (S.piece j) w,
    Fintype.sum_fiberwise (fun j => S.piece (S.τ j)) fun j => ∫ w in F (S.piece (S.τ j)),
      (v (S.piece (S.τ j)) : Lp ℂ ⊤ (volume : Measure ℂ)) w *
        (hz.discTransfer hS (j := j) rfl).series (φ (S.piece j)) w]
  exact Finset.sum_congr rfl fun j _ => hz.setIntegral_discSet hS hF hG hφ hu rfl

end Kleinian.Gluing.Setup
