/-
Coefficients on the discs of the gluing setting, spread over their translates.
-/
import Canon.Lemmas.Kleinian.Gluing.Setup
import Canon.Lemmas.Kleinian.Skinning.Plane

/-!
# Spreading coefficients over translates

A coefficient on each disc, invariant under its stabiliser, extends uniquely up to null sets to a
coefficient invariant under the group that vanishes off the translates of the discs.

## Main definitions

* `Kleinian.Gluing.Setup.spreadCoefficient`: the extension.

## Main results

* `Kleinian.Gluing.Setup.translate_eq_of_nonempty_inter`: translates are equal or disjoint.
* `Kleinian.Gluing.Setup.notMem_boundary_of_mem_translate`: translates lie in the domains.
* `Kleinian.Gluing.Setup.spreadCoefficient_ae_eq`: its values on a translate.
* `Kleinian.Gluing.Setup.spreadCoefficient_invariant`: its invariance.
* `Kleinian.Gluing.Setup.exists_spread`: the deformation with that coefficient.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning

namespace Kleinian.Gluing

/-- A matrix and its negative pull back alike. -/
theorem beltramiPullback_neg (g : SL(2, ℂ)) (μ : ℂ → ℂ) :
    beltramiPullback (-g) μ = beltramiPullback g μ := by
  funext z
  have h1 : moebiusMap (-g) z = moebiusMap g z := by
    simp only [moebiusMap, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul, ← neg_add,
      neg_div_neg_eq]
  have h2 : moebiusDeriv (-g) z = moebiusDeriv g z := by
    simp only [moebiusDeriv, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul,
      ← neg_add, neg_sq]
  rw [beltramiPullback, beltramiPullback, h1, h2]

/-- A chosen matrix pulls back as any other of its class. -/
theorem beltramiPullback_out (g : SL(2, ℂ)) (μ : ℂ → ℂ) :
    beltramiPullback (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out μ =
      beltramiPullback g μ := by
  rcases eq_or_eq_neg_of_moebiusAtInfinity_eq
    (g := (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out) (h := g)
    (fun p => by rw [← sphereMoebius_eq_out, sphereMoebius_mk]) with h | h <;> rw [h]
  rw [beltramiPullback_neg]

/-- Pulling back twice is pulling back by the product. -/
theorem beltramiPullback_beltramiPullback {g h : SL(2, ℂ)} {μ : ℂ → ℂ} {z : ℂ}
    (hg : g 1 0 * z + g 1 1 ≠ 0) :
    beltramiPullback g (beltramiPullback h μ) z = beltramiPullback (h * g) μ z := by
  have e : ∀ i j, (h * g) i j = h i 0 * g 0 j + h i 1 * g 1 j := fun i j => by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hden : (h * g) 1 0 * z + (h * g) 1 1 =
      (g 1 0 * z + g 1 1) * (h 1 0 * moebiusMap g z + h 1 1) := by
    rw [e, e, moebiusMap]
    field_simp
    ring
  have hmap : moebiusMap (h * g) z = moebiusMap h (moebiusMap g z) := by
    simp only [moebiusMap, e]
    field_simp
    ring_nf
  have hderiv : moebiusDeriv (h * g) z = moebiusDeriv h (moebiusMap g z) * moebiusDeriv g z := by
    rw [moebiusDeriv, moebiusDeriv, moebiusDeriv, hden, mul_pow, mul_inv, mul_comm]
  rw [beltramiPullback, beltramiPullback, beltramiPullback, hmap, hderiv, map_mul]
  ring

namespace Setup

variable {I J : Type*} (S : Setup I J)

/-- A finite point lies in a translate when the map of the plane carries it into the disc. -/
theorem coe_mem_translate {j : J} {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ S.translate j g ↔
      (S.chart j * g).out 1 0 * z + (S.chart j * g).out 1 1 ≠ 0 ∧
        planeMap (S.chart j * g) z ∈ S.disc j := by
  simp only [translate, mem_preimage, sphereMoebius_eq_out, planeMap]
  refine ⟨fun ⟨w, hw, e⟩ => ?_, fun ⟨h, hw⟩ => ⟨_, hw, (moebiusAtInfinity_coe_of_ne h).symm⟩⟩
  have h : (S.chart j * g).out 1 0 * z + (S.chart j * g).out 1 1 ≠ 0 :=
    denom_ne_zero_of_ne_infty (e ▸ OnePoint.coe_ne_infty w)
  rw [moebiusAtInfinity_coe_of_ne h, OnePoint.coe_eq_coe] at e
  exact ⟨h, e ▸ hw⟩

/-- The translates are open. -/
theorem isOpen_translate (hS : S.IsValid) (j : J)
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : IsOpen (S.translate j g) :=
  (OnePoint.isOpen_image_coe.2 (hS.isOpen j)).preimage (continuous_sphereMoebius _)

/-- The translate by `g * a` is that by `g` moved back by `a`. -/
theorem mem_translate_mul {j : J} {g a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    {u : OnePoint ℂ} : u ∈ S.translate j (g * a) ↔ sphereMoebius a u ∈ S.translate j g := by
  simp only [translate, mem_preimage, ← mul_assoc, map_mul, Equiv.Perm.mul_apply]

variable {S} in
/-- **Translates lie in the domains.** -/
theorem notMem_boundary_of_mem_translate (hS : S.IsValid) {j : J}
    {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ (S.frame (S.piece j)).group)
    {u : OnePoint ℂ} (hu : u ∈ S.translate j g) : u ∉ (S.frame (S.piece j)).boundary := fun h => by
  obtain ⟨w, hw, he⟩ := hu
  refine hS.notMem_boundary j w hw ?_
  rw [he]
  show sphereMoebius (S.chart j * g) u ∈ _
  rw [map_mul, Equiv.Perm.mul_apply, (hS.carries j).mem_boundary]
  exact (S.frame _).mapsTo g hg u h

variable {S} in
/-- Translates of discs that meet are equal. -/
theorem translate_eq_of_nonempty_inter (hS : S.IsValid) {j k : J} (hjk : S.piece j = S.piece k)
    {g h : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ (S.frame (S.piece j)).group)
    (hh : h ∈ (S.frame (S.piece j)).group)
    (hne : (S.translate j g ∩ S.translate k h).Nonempty) : S.translate j g = S.translate k h := by
  obtain ⟨u, hu, hu'⟩ := hne
  obtain ⟨rfl, ha⟩ := hS.precise j k hjk (h * g⁻¹) (mul_mem hh (inv_mem hg))
    ⟨sphereMoebius g u, (S.mem_translate_mul).1 (by rwa [one_mul]),
      (S.mem_translate_mul).1 (by rwa [inv_mul_cancel_right])⟩
  set a := S.chart j * (h * g⁻¹) * (S.chart j)⁻¹
  have key : ∀ v, sphereMoebius (S.chart j * h) v =
      sphereMoebius a (sphereMoebius (S.chart j * g) v) := fun v => by
    rw [← Equiv.Perm.mul_apply, ← map_mul]
    simp [a, mul_assoc]
  refine subset_antisymm (fun v hv => ?_) fun v hv => ?_ <;>
    simp only [translate, mem_preimage] at hv ⊢
  · rw [key]
    exact hS.mapsTo j a ha hv
  · rw [key] at hv
    have h' : sphereMoebius a⁻¹ (sphereMoebius a (sphereMoebius (S.chart j * g) v)) ∈
        (↑) '' S.disc j := hS.mapsTo j a⁻¹ (inv_mem ha) hv
    simp only [map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at h'
    exact h'


open Classical in
/-- The coefficient of the translates of the discs that restricts to `κ j` on the disc `j` in its
normalisation. -/
def spreadCoefficient (κ : J → ℂ → ℂ) (i : I) (z : ℂ) : ℂ :=
  if h : ∃ p : J × (S.frame i).group, S.piece p.1 = i ∧ (z : OnePoint ℂ) ∈ S.translate p.1 p.2
  then beltramiPullback (S.chart h.choose.1 * h.choose.2).out (κ h.choose.1) z else 0

variable {S} [Countable J]

/-- **The values on a translate.** -/
theorem spreadCoefficient_ae_eq (hS : S.IsValid) {κ : J → ℂ → ℂ}
    (hinv : ∀ j, ∀ a ∈ (S.glued j).group, κ j =ᵐ[volume] beltramiPullback a.out (κ j)) {i : I}
    {j : J} (hj : S.piece j = i) {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hg : g ∈ (S.frame i).group) :
    ∀ᵐ z : ℂ, (z : OnePoint ℂ) ∈ S.translate j g →
      S.spreadCoefficient κ i z = beltramiPullback (S.chart j * g).out (κ j) z := by
  have := hS.countable i
  have key : ∀ p : J × (S.frame i).group, ∀ᵐ z : ℂ, S.piece p.1 = i →
      (z : OnePoint ℂ) ∈ S.translate p.1 p.2 → (z : OnePoint ℂ) ∈ S.translate j g →
      beltramiPullback (S.chart p.1 * p.2).out (κ p.1) z =
        beltramiPullback (S.chart j * g).out (κ j) z := by
    intro p
    by_cases hp : S.piece p.1 = i ∧ ∃ u, u ∈ S.translate p.1 p.2 ∧ u ∈ S.translate j g
    · obtain ⟨hpi, u, hu, hu'⟩ := hp
      obtain ⟨hjk, ha⟩ := hS.precise j p.1 (hj.trans hpi.symm) ((p.2 : _) * g⁻¹)
        (by rw [hj]; exact mul_mem p.2.2 (inv_mem hg)) ⟨sphereMoebius g u,
          (S.mem_translate_mul).1 (by rwa [one_mul]),
          (S.mem_translate_mul).1 (by rwa [inv_mul_cancel_right])⟩
      obtain ⟨k, q⟩ := p
      obtain rfl : j = k := hjk
      set a := S.chart j * ((q : _) * g⁻¹) * (S.chart j)⁻¹
      have he : S.chart j * (q : _) = a * (S.chart j * g) := by simp [a, mul_assoc]
      filter_upwards [beltramiPullback_congr_ae (S.chart j * g).out (hinv j a ha)]
        with z hz _ _ hz'
      rw [hz, beltramiPullback_beltramiPullback ((S.coe_mem_translate).1 hz').1, he,
        ← beltramiPullback_out (a.out * _)]
      congr 2
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    · exact ae_of_all _ fun z h1 h2 h3 => absurd ⟨h1, _, h2, h3⟩ hp
  filter_upwards [ae_all_iff.2 key] with z hz hzj
  have h : ∃ p : J × (S.frame i).group,
      S.piece p.1 = i ∧ (z : OnePoint ℂ) ∈ S.translate p.1 p.2 := ⟨(j, ⟨g, hg⟩), hj, hzj⟩
  rw [spreadCoefficient, dif_pos h]
  exact hz _ h.choose_spec.1 h.choose_spec.2 hzj

/-- A bound on the discs bounds the spread coefficient. -/
theorem ae_norm_spreadCoefficient_le (hS : S.IsValid) {κ : J → ℂ → ℂ} {k : ℝ} (h₀ : 0 ≤ k)
    (hb : ∀ j, ∀ᵐ z, ‖κ j z‖ ≤ k) (i : I) : ∀ᵐ z, ‖S.spreadCoefficient κ i z‖ ≤ k := by
  have := hS.countable i
  filter_upwards [ae_all_iff.2 fun p : J × (S.frame i).group =>
    ae_comp_moebiusMap (S.chart p.1 * p.2).out (hb p.1)] with z hz
  unfold spreadCoefficient
  split_ifs with h
  · exact norm_beltramiPullback_le z h₀ (hz _)
  · rwa [norm_zero]

/-- The spread coefficient is measurable. -/
theorem aestronglyMeasurable_spreadCoefficient (hS : S.IsValid) {κ : J → ℂ → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (κ j) volume)
    (hinv : ∀ j, ∀ a ∈ (S.glued j).group, κ j =ᵐ[volume] beltramiPullback a.out (κ j)) (i : I) :
    AEStronglyMeasurable (S.spreadCoefficient κ i) volume := by
  have := hS.countable i
  set s : J × (S.frame i).group → Set ℂ := fun p =>
    {z | S.piece p.1 = i ∧ (z : OnePoint ℂ) ∈ S.translate p.1 p.2}
  have hs : ∀ p, MeasurableSet (s p) := fun p =>
    (MeasurableSet.const _).inter
      ((S.isOpen_translate hS _ _).preimage OnePoint.continuous_coe).measurableSet
  have hsupp : S.spreadCoefficient κ i = (⋃ p, s p).indicator (S.spreadCoefficient κ i) := by
    refine (indicator_eq_self.2 fun z hz => ?_).symm
    by_contra h
    exact hz (dif_neg fun ⟨p, hp⟩ => h (mem_iUnion.2 ⟨p, hp⟩))
  rw [hsupp, aestronglyMeasurable_indicator_iff (MeasurableSet.iUnion hs),
    aestronglyMeasurable_iUnion_iff]
  intro p
  refine (aestronglyMeasurable_beltramiPullback (S.chart p.1 * p.2).out (hm p.1)).restrict.congr ?_
  by_cases hp : S.piece p.1 = i
  · filter_upwards [ae_restrict_mem (hs p),
      ae_restrict_of_ae (spreadCoefficient_ae_eq hS hinv hp p.2.2)] with z hz h
    exact (h hz.2).symm
  · filter_upwards [ae_restrict_mem (hs p)] with z hz
    exact absurd hz.1 hp

/-- **The spread coefficient is invariant.** -/
theorem spreadCoefficient_invariant (hS : S.IsValid) {κ : J → ℂ → ℂ}
    (hinv : ∀ j, ∀ a ∈ (S.glued j).group, κ j =ᵐ[volume] beltramiPullback a.out (κ j)) {i : I}
    {g : SL(2, ℂ)} (hg : (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (S.frame i).group) :
    S.spreadCoefficient κ i =ᵐ[volume] beltramiPullback g (S.spreadCoefficient κ i) := by
  have := hS.countable i
  set a : (S.frame i).group := ⟨_, hg⟩
  have h1 : ∀ p : J × (S.frame i).group, ∀ᵐ z : ℂ, S.piece p.1 = i →
      (z : OnePoint ℂ) ∈ S.translate p.1 p.2 →
      S.spreadCoefficient κ i z = beltramiPullback (S.chart p.1 * p.2).out (κ p.1) z := fun p => by
    by_cases hp : S.piece p.1 = i
    · exact (spreadCoefficient_ae_eq hS hinv hp p.2.2).mono fun z h _ => h
    · exact ae_of_all _ fun z h => absurd h hp
  filter_upwards [ae_all_iff.2 h1, ae_comp_moebiusMap g (ae_all_iff.2 h1), ae_denom_ne_zero g]
    with z hz hz' hden
  have himg : sphereMoebius (a : _) (z : OnePoint ℂ) = (moebiusMap g z : OnePoint ℂ) := by
    rw [sphereMoebius_mk, moebiusAtInfinity_coe_of_ne hden]
  by_cases h : ∃ p : J × (S.frame i).group,
      S.piece p.1 = i ∧ (z : OnePoint ℂ) ∈ S.translate p.1 p.2
  · obtain ⟨p, hpi, hp⟩ := h
    have hq : (moebiusMap g z : OnePoint ℂ) ∈ S.translate p.1 (p.2 * a⁻¹ : _) := by
      rw [← himg, ← S.mem_translate_mul]
      simpa using hp
    conv_rhs => rw [beltramiPullback, hz' (p.1, p.2 * a⁻¹) hpi hq, ← beltramiPullback,
      beltramiPullback_beltramiPullback hden, ← beltramiPullback_out (_ * g)]
    rw [hz p hpi hp]
    congr 2
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    simp [a, mul_assoc]
  · rw [spreadCoefficient, dif_neg h, beltramiPullback, spreadCoefficient, dif_neg, zero_mul]
    rintro ⟨p, hpi, hp⟩
    refine h ⟨(p.1, p.2 * a), hpi, ?_⟩
    rw [← himg] at hp
    exact (S.mem_translate_mul).2 hp

/-- **The deformation with the spread coefficient.** -/
theorem exists_spread (hS : S.IsValid) {κ : J → ℂ → ℂ} {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hm : ∀ j, AEStronglyMeasurable (κ j) volume) (hb : ∀ j, ∀ᵐ z, ‖κ j z‖ ≤ k)
    (hinv : ∀ j, ∀ a ∈ (S.glued j).group, κ j =ᵐ[volume] beltramiPullback a.out (κ j)) (i : I) :
    ∃ (x : Deformation (S.frame i)) (p : ℂ → ℂ),
      HasWeakWirtinger x.map p fun z => S.spreadCoefficient κ i z * p z := by
  have hμ := aestronglyMeasurable_spreadCoefficient hS hm hinv i
  have hμb := ae_norm_spreadCoefficient_le hS h₀ hb i
  obtain ⟨H, p, h0, h1, hp⟩ := exists_solution h₀ h₁ hμ hμb
  refine ⟨⟨H, ⟨Real.artanh k, Real.artanh_nonneg h₀, ?_⟩, fun a ha => ?_⟩, p, hp⟩
  · rw [Real.tanh_artanh ⟨by linarith, h₁⟩]
    exact ⟨h0, h1, _, p, hμ, hμb, hp⟩
  · induction a using QuotientGroup.induction_on with | _ g => ?_
    exact exists_conjugates_of_invariant h₀ h₁ hμ hμb h0 h1 hp
      (spreadCoefficient_invariant hS hinv ha)

end Setup

end Kleinian.Gluing
