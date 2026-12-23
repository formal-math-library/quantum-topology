/-
Functions on a chart with poles of bounded order.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Orbits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique

/-!
# Functions with poles of bounded order

If a group acts on the upper half-plane with compact quotient, the functions on a chart of the
quotient with poles of bounded order over the complement form a space of finite dimension.

## Main definitions

* `UnitaryBundles.boundedPoles`: the space.

## Main results

* `UnitaryBundles.IsChart.finiteDimensional_boundedPoles`: its dimension is finite.
-/

noncomputable section

open Filter Topology UpperHalfPlane LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D : Set ℍ} {E : Type} [CommRing E] [Algebra ℂ E]
  {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ}

/-- A function without poles on the quotient is constant. -/
theorem IsChart.exists_eq_algebraMap (hj : IsProperCocompact j) (h : IsChart j D v) {a : E}
    (ha : HasPoles 0 fun z => v z a) : ∃ c : ℂ, a = algebraMap ℂ E c := by
  obtain ⟨f, hf, hfa, hfm⟩ := ha
  obtain ⟨S, hS, -, hD⟩ := h.exists_finite
  have hP : MeromorphicOn f upperHalfPlaneSet := fun z hz => by
    lift z to ℍ using hz
    by_cases hz : z ∈ D
    exacts [(hfm z hz).1, (hfa z hz).meromorphicAt]
  let F := toMeromorphicNFOn f upperHalfPlaneSet
  have hFa (z : ℍ) : AnalyticAt ℂ F z := by
    have hn : MeromorphicNFAt F z := meromorphicNFOn_toMeromorphicNFOn _ _ z.im_pos
    refine hn.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hP z.im_pos]
    by_cases hz : z ∈ D
    exacts [by simpa using (hfm z hz).2, (hfa z hz).meromorphicOrderAt_nonneg]
  have hF (z : {z // z ∉ D}) : F z.1 = v z a := by
    rw [show F z.1 = _ from toMeromorphicNFOn_eq_toMeromorphicNFAt hP z.1.im_pos,
      toMeromorphicNFAt_eq_self.2 (hfa z.1 z.2).meromorphicNFAt, ← hf]
  obtain ⟨K, hK, hKU, hcov⟩ := hj.2
  have hcont : ContinuousOn (fun z => ‖F z‖) K := fun z hz => by
    have hz := hKU hz
    lift z to ℍ using hz
    exact (hFa z).continuousAt.norm.continuousWithinAt
  obtain ⟨γ₀, hγ₀⟩ := hcov Complex.I (by simp [upperHalfPlaneSet])
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩ hcont
  have hle (z : {z // z ∉ D}) : ‖F z.1‖ ≤ ‖F z₀‖ := by
    obtain ⟨γ, hγ⟩ := hcov z.1 z.1.im_pos
    have hz : j γ • z.1 ∉ D := fun h => z.2 (by
      obtain ⟨δ, hδ⟩ := (hD _).1 h
      exact (hD _).2 ⟨δ * γ, by rwa [map_mul, mul_smul]⟩)
    rw [hF, ← h.apply_smul γ z ⟨_, hz⟩ rfl, ← hF]
    rw [moebius_coe] at hγ
    exact hmax hγ
  have hle' : IsMaxOn (norm ∘ F) upperHalfPlaneSet z₀ := isMaxOn_iff.2 fun z hz => by
    lift z to ℍ using hz
    have ht : Tendsto (fun w => ‖F w‖) (𝓝[≠] (z : ℂ)) (𝓝 ‖F z‖) :=
      (hFa z).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_notMem hj hS hD z] with w hw
    obtain ⟨w, hw, rfl⟩ := hw
    exact hle ⟨w, hw⟩
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet (fun z hz => by
      lift z to ℍ using hz
      exact (hFa z).differentiableAt.differentiableWithinAt) (hKU hz₀) hle'
  refine ⟨F z₀, h.eq_of_forall fun z => ?_⟩
  rw [← hF, AlgHom.commutes]
  exact hconst z.1.im_pos

/-- The leading coefficient of a function with a pole of bounded order. -/
theorem exists_tendsto_pow_mul {f : ℂ → ℂ} {x : ℂ} {n : ℕ} (hf : MeromorphicAt f x)
    (h : ((-(n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f x) :
    ∃ c, Tendsto (fun w => (w - x) ^ (n + 1) * f w) (𝓝[≠] x) (𝓝 c) ∧
      (c = 0 → ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f x) := by
  have hp : MeromorphicAt (fun w => (w - x) ^ (n + 1)) x := by fun_prop
  have ho := fun_meromorphicOrderAt_mul hp hf
  rw [fun_meromorphicOrderAt_pow_id_sub_const] at ho
  have hm := hp.fun_mul hf
  obtain ⟨c, hc⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).2 (by
    rw [ho]
    cases h1 : meromorphicOrderAt f x with
    | top => simp
    | coe m =>
      rw [h1] at h
      norm_cast at h ⊢
      omega)
  refine ⟨c, hc, fun h0 => ?_⟩
  have h2 := (tendsto_zero_iff_meromorphicOrderAt_pos hm).1 (h0 ▸ hc)
  rw [ho] at h2
  cases h1 : meromorphicOrderAt f x with
  | top => simp
  | coe m =>
    rw [h1] at h2
    norm_cast at h2 ⊢
    omega

variable (v) in
/-- The functions on a chart with poles of bounded order. -/
def boundedPoles (n : ℕ) : Submodule ℂ E where
  carrier := {a | HasPoles n fun z => v z a}
  add_mem' {a b} ha hb := by
    have h : HasPoles n fun z => v z a + v z b := HasPoles.add ha hb
    simpa using h
  zero_mem' := by
    have h := (hasPoles_const (D := D) 0).mono (Nat.zero_le n)
    simpa using h
  smul_mem' c a ha := by
    have h : HasPoles (0 + n) fun z => c * v z a := (hasPoles_const (D := D) c).mul ha
    simpa using h

/-- **The functions with poles of bounded order form a space of finite dimension.** -/
theorem IsChart.finiteDimensional_boundedPoles (hj : IsProperCocompact j) (h : IsChart j D v)
    (n : ℕ) : FiniteDimensional ℂ (boundedPoles v n) := by
  induction n with
  | zero =>
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {1}) fun a ha => ?_
    obtain ⟨c, rfl⟩ := h.exists_eq_algebraMap hj ha
    exact Submodule.mem_span_singleton.2 ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  | succ n ih =>
    obtain ⟨S, hS, -, hD⟩ := h.exists_finite
    have := hS.to_subtype
    have hSD (s : S) : s.1 ∈ D := (hD s).2 ⟨1, by simp⟩
    choose f hf hfa hfm using fun a : boundedPoles v (n + 1) => a.2
    choose c hc hc0 using fun (a : boundedPoles v (n + 1)) (s : S) =>
      exists_tendsto_pow_mul (hfm a s (hSD s)).1 (hfm a s (hSD s)).2
    have hev (s : S) {p : ℂ → Prop} (hp : ∀ z : {z // z ∉ D}, p z.1) :
        ∀ᶠ w in 𝓝[≠] ((s : ℍ) : ℂ), p w := by
      filter_upwards [eventually_notMem hj hS hD s] with w hw
      obtain ⟨w, hw, rfl⟩ := hw
      exact hp ⟨w, hw⟩
    let L : boundedPoles v (n + 1) →ₗ[ℂ] S → ℂ :=
      { toFun := c
        map_add' a b := funext fun s => tendsto_nhds_unique_of_eventuallyEq (hc (a + b) s)
          ((hc a s).add (hc b s)) (hev s fun z => by
            simp only [← hf, Submodule.coe_add, map_add, mul_add])
        map_smul' t a := funext fun s => tendsto_nhds_unique_of_eventuallyEq (hc (t • a) s)
          ((hc a s).const_mul t) (hev s fun z => by
            simp only [← hf, Submodule.coe_smul, map_smul, smul_eq_mul, mul_left_comm]) }
    have hker (a : L.ker) : a.1.1 ∈ boundedPoles v n := by
      refine ⟨f a.1, hf a.1, hfa a.1, fun z hz => ?_⟩
      obtain ⟨γ, hγ⟩ := (hD z).1 hz
      have h1 := le_meromorphicOrderAt_smul (a := (j γ)⁻¹) (z := j γ • z)
        (L := ContinuousLinearMap.id ℂ ℂ) (hfm a.1 _ (hSD ⟨_, hγ⟩)).1
        (hc0 a.1 ⟨_, hγ⟩ (congrFun (LinearMap.mem_ker.1 a.2) _)) ?_
      · rwa [inv_smul_smul] at h1
      rw [inv_smul_smul, inv_inv]
      filter_upwards [eventually_notMem hj hS hD z] with w hw
      obtain ⟨w, hw, rfl⟩ := hw
      have h2 : j γ • w ∉ D := fun h => hw (by
        obtain ⟨δ, hδ⟩ := (hD _).1 h
        exact (hD _).2 ⟨δ * γ, by rwa [map_mul, mul_smul]⟩)
      rw [moebius_coe, ContinuousLinearMap.id_apply]
      exact (hf a.1 ⟨w, hw⟩).symm.trans
        ((DFunLike.congr_fun (h.apply_smul γ ⟨w, hw⟩ ⟨_, h2⟩ rfl) _).symm.trans (hf a.1 ⟨_, h2⟩))
    have hfin : FiniteDimensional ℂ L.ker := FiniteDimensional.of_injective
      (((boundedPoles v (n + 1)).subtype ∘ₗ L.ker.subtype).codRestrict (boundedPoles v n) hker)
      fun a b hab => Subtype.ext (Subtype.ext
        (congrArg (fun u : boundedPoles v n => (u : E)) hab))
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker L (IsNoetherian.noetherian _) ?_⟩
    rw [top_inf_eq]
    exact Module.Finite.iff_fg.1 hfin

/-- **The functions with poles of bounded order** are linear combinations of finitely many, with
coefficients that depend linearly on finitely many values. -/
theorem IsChart.exists_eq_sum (hj : IsProperCocompact j) (h : IsChart j D v) (n : ℕ) :
    ∃ (r : ℕ) (e : Fin r → E) (c : Fin r → {z // z ∉ D} →₀ ℂ), ∀ a,
      HasPoles n (fun z => v z a) → a = ∑ i, (c i).sum (fun z t => t * v z a) • e i := by
  have := h.finiteDimensional_boundedPoles hj n
  let b := Module.finBasis ℂ (boundedPoles v n)
  let L (z : {z // z ∉ D}) : boundedPoles v n →ₗ[ℂ] ℂ :=
    (v z).toLinearMap ∘ₗ (boundedPoles v n).subtype
  have hL (i) : b.coord i ∈ Submodule.span ℂ (Set.range L) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun a ha => by
      have h0 : a = 0 := Subtype.ext (h.eq_of_forall fun z =>
        (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 ha z)).trans (map_zero (v z)).symm)
      rw [h0]
      exact zero_mem _
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (hL i)
  refine ⟨_, fun i => b i, c, fun a ha => ?_⟩
  have h1 (i) : b.repr ⟨a, ha⟩ i = (c i).sum fun z t => t * v z a := by
    rw [← b.coord_apply, ← hc i, Finsupp.sum, LinearMap.sum_apply]
    rfl
  conv_lhs => rw [← Submodule.coe_mk (p := boundedPoles v n) a ha, ← b.sum_repr ⟨a, ha⟩]
  simp only [Submodule.coe_sum, Submodule.coe_smul, h1]

end UnitaryBundles
