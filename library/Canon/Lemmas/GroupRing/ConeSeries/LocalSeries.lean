/-
Locally persistent families of series with canonical rank one images.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Series which are locally persistent in the level

Let data `d` have a real class `cl d` in coordinates of a free group `L` and a series `f d` on
`L`, with finitely many terms below each real level.  Suppose that below each level the series
persists to all nearby classes, and that two data of one integral class have series with the same
push-forward along it.  Then the series only depends on the class, and it is constant on every
preconnected set of classes of data.

This replaces the invariance along paths of the series of a manifold bounded by tori: the
persistence is the implicit function theorem, and the push-forward along an integral class is
an invariant of a closed manifold.

## Main results

* `GroupRing.series_eq_of_class_eq`: the series only depends on the class.
* `GroupRing.series_eq_of_isPreconnected`: it is constant on preconnected sets of classes.
* `GroupRing.series_eq_of_admissible_segment`: it is the same for two integral classes all of
  whose non-negative combinations are admissible.
-/

open Filter Topology Module

namespace GroupRing

/-- An open non-empty set of real vectors meets the complement of the kernels of finitely many
non-zero functionals. -/
theorem exists_mem_forall_apply_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset (E →L[ℝ] ℝ)) (hs : ∀ ℓ ∈ s, ℓ ≠ 0) {O : Set E} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ x ∈ O', ∀ ℓ ∈ s, ℓ x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, subset_rfl, hO, hne, by simp⟩
  | insert ℓ s _ ih =>
    obtain ⟨O', hsub, hO', ⟨x, hx⟩, hne'⟩ := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
    have hℓ0 : ℓ ≠ 0 := hs ℓ (Finset.mem_insert_self ℓ s)
    refine ⟨O' ∩ {y | ℓ y ≠ 0}, Set.inter_subset_left.trans hsub,
      hO'.inter (isOpen_ne_fun ℓ.continuous continuous_const), ?_, fun y hy k hk => ?_⟩
    · by_contra hempty
      have hker : ∀ y ∈ O', ℓ y = 0 := fun y hy => by_contra fun h => hempty ⟨y, hy, h⟩
      refine hℓ0 (ContinuousLinearMap.ext fun v => ?_)
      have hlim : Tendsto (fun r : ℝ => x + r • v) (𝓝[≠] 0) (𝓝 x) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        simpa using ((continuous_id.smul (continuous_const (y := v))).const_add x).tendsto (0 : ℝ)
      obtain ⟨r, hr, hr0⟩ :=
        ((hlim.eventually (hO'.mem_nhds hx)).and self_mem_nhdsWithin).exists
      have h := hker _ hr
      rw [map_add, map_smul, hker x hx, zero_add, smul_eq_zero] at h
      simpa using h.resolve_left hr0
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hy.2
      · exact hne' y hy.1 k hk

variable {L : Type*} [AddCommGroup L] {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)

/-- The real level of an element as a functional of the class. -/
theorem constr_apply_eq_sum (x : ι → ℝ) (h : L) :
    b.constr ℤ x h = ∑ i, (b.repr h i : ℝ) * x i := by
  simp [Basis.constr_apply_fintype, Basis.equivFun_apply]

theorem continuous_constr_apply (h : L) : Continuous fun x : ι → ℝ => b.constr ℤ x h := by
  simp only [constr_apply_eq_sum]
  fun_prop

/-- Near every class there is a positive multiple of an integral class whose level separates
finitely many given elements. -/
theorem exists_intCast_smul_mem_injOn (F : Finset L) {O : Set (ι → ℝ)} (hO : IsOpen O)
    (hne : O.Nonempty) :
    ∃ (n : ι → ℤ) (c : ℝ), 0 < c ∧ (c • fun i => (n i : ℝ)) ∈ O ∧
      Set.InjOn (b.constr ℤ n) F := by
  classical
  let ℓ : L → ((ι → ℝ) →L[ℝ] ℝ) := fun h =>
    ∑ i, (b.repr h i : ℝ) • ContinuousLinearMap.proj i
  have hℓ : ∀ h x, ℓ h x = b.constr ℤ x h := fun h x => by simp [ℓ]
  obtain ⟨O', hsub, hO', hne', hsep⟩ := exists_mem_forall_apply_ne_zero
    (((F ×ˢ F).filter fun p => p.1 ≠ p.2).image fun p => ℓ (p.1 - p.2)) (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ h0
      refine hp (sub_eq_zero.1 (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)))
      have h1 := DFunLike.congr_fun h0 (Pi.single i 1)
      simp [ℓ, Pi.single_apply, sub_eq_zero] at h1
      simp [h1]) hO hne
  set V : Set (ι → ℝ) := ⋃ c ∈ Set.Ioi (0 : ℝ), (fun x : ι → ℝ => c • x) ⁻¹' O'
  have hV : IsOpen V :=
    isOpen_biUnion fun c _ => hO'.preimage (continuous_const_smul c)
  have hsmul : ∀ r : ℝ, 0 < r → ∀ x ∈ V, r • x ∈ V := by
    intro r hr x hx
    obtain ⟨c, hc, hcx⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_iUnion₂.2 ⟨c / r, div_pos hc hr, ?_⟩
    show (c / r) • r • x ∈ O'
    rwa [smul_smul, div_mul_cancel₀ _ hr.ne']
  obtain ⟨x, hx⟩ := hne'
  obtain ⟨n, hn⟩ := exists_intCast_mem hV hsmul
    (x := x) (Set.mem_iUnion₂.2 ⟨1, Set.mem_Ioi.2 one_pos, by simpa using hx⟩)
  obtain ⟨c, hc, hcn⟩ := Set.mem_iUnion₂.1 hn
  refine ⟨n, c, hc, hsub hcn, fun h₁ hh₁ h₂ hh₂ he => by_contra fun hne'' => ?_⟩
  refine hsep _ hcn (ℓ (h₁ - h₂)) (Finset.mem_image.2 ⟨(h₁, h₂),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hh₁, hh₂⟩, hne''⟩, rfl⟩) ?_
  have hcast : ∀ h, b.constr ℤ (fun i => (n i : ℝ)) h = (b.constr ℤ n h : ℤ) := fun h => by
    simp [Basis.constr_apply_fintype, Basis.equivFun_apply]
  rw [map_smul, hℓ, map_sub, hcast, hcast, he, sub_self, smul_zero]

variable {D R : Type*} [AddCommMonoid R] {cl : D → ι → ℝ} {f : D → L → R}
  (hfin : ∀ d K, {h | f d h ≠ 0 ∧ b.constr ℤ (cl d) h ≤ K}.Finite)
  (hpersist : ∀ d K, ∀ᶠ x in 𝓝 (cl d), ∃ d', cl d' = x ∧ ∀ h, b.constr ℤ x h ≤ K →
    f d' h = if b.constr ℤ (cl d) h ≤ K + 1 then f d h else 0)
  (hpush : ∀ (n : ι → ℤ) (c : ℝ) d d', 0 < c → cl d = c • (fun i => (n i : ℝ)) → cl d' = cl d →
    mapSeries (b.constr ℤ n) (f d) = mapSeries (b.constr ℤ n) (f d'))

include hfin hpersist hpush in
/-- **The series only depends on the class.**  Near the class two data with different coefficients
persist to data of one integral class whose level separates the finitely many terms below, and
these have different push-forwards. -/
theorem series_eq_of_class_eq {d d' : D} (hd : cl d = cl d') : f d = f d' := by
  classical
  funext h₀
  set K : ℝ := b.constr ℤ (cl d) h₀ + 1 with hK
  set F : Finset L := insert h₀ ((hfin d (K + 1)).toFinset ∪ (hfin d' (K + 1)).toFinset)
  have hnhds : ∀ᶠ x in 𝓝 (cl d), b.constr ℤ x h₀ ≤ K ∧
      (∃ d₁, cl d₁ = x ∧ ∀ h, b.constr ℤ x h ≤ K →
        f d₁ h = if b.constr ℤ (cl d) h ≤ K + 1 then f d h else 0) ∧
      ∃ d₂, cl d₂ = x ∧ ∀ h, b.constr ℤ x h ≤ K →
        f d₂ h = if b.constr ℤ (cl d') h ≤ K + 1 then f d' h else 0 :=
    ((continuous_constr_apply b h₀).tendsto (cl d)).eventually
      (eventually_le_nhds (lt_add_one _)) |>.and
        ((hpersist d K).and (hd ▸ hpersist d' K))
  obtain ⟨O, hO, hOo, hdO⟩ := eventually_nhds_iff.1 hnhds
  obtain ⟨n, c, hc, hmem, hinj⟩ := exists_intCast_smul_mem_injOn b F hOo ⟨_, hdO⟩
  obtain ⟨hle, ⟨d₁, hd₁, hd₁f⟩, d₂, hd₂, hd₂f⟩ := hO _ hmem
  have hlevel : ∀ h, b.constr ℤ (c • fun i => (n i : ℝ)) h = c * (b.constr ℤ n h : ℤ) := fun h => by
    simp [Basis.constr_apply_fintype, Basis.equivFun_apply, Finset.mul_sum,
      mul_left_comm]
  -- along the integral class `h₀` is alone in its fibre
  have key : ∀ d₀ d₃, (hfin d₀ (K + 1)).toFinset ⊆ F → cl d₀ = cl d →
      (∀ h, b.constr ℤ (c • fun i => (n i : ℝ)) h ≤ K →
        f d₃ h = if b.constr ℤ (cl d₀) h ≤ K + 1 then f d₀ h else 0) →
      mapSeries (b.constr ℤ n) (f d₃) (b.constr ℤ n h₀) = f d₀ h₀ := by
    intro d₀ d₃ hsub hcl hf₃
    rw [mapSeries_eq_apply fun a ha hab => ?_, hf₃ h₀ hle, if_pos (by rw [hcl, hK]; linarith)]
    have haK : b.constr ℤ (c • fun i => (n i : ℝ)) a ≤ K := by
      rw [hlevel, hab, ← hlevel]
      exact hle
    rw [hf₃ a haK] at ha
    obtain ⟨hale, ha'⟩ := ne_eq _ _ ▸ ite_ne_right_iff.1 ha
    exact hinj (hsub ((Set.Finite.mem_toFinset _).2 ⟨ha', hale⟩))
      (Finset.mem_insert_self _ _) hab
  have h12 := congrFun (hpush n c d₁ d₂ hc hd₁ (hd₂.trans hd₁.symm)) (b.constr ℤ n h₀)
  rwa [key d d₁ (Finset.subset_union_left.trans (Finset.subset_insert _ _)) rfl hd₁f,
    key d' d₂ (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hd.symm hd₂f] at h12

include hfin hpersist hpush in
/-- **The series is constant on preconnected sets of classes.** -/
theorem series_eq_of_isPreconnected {S : Set (ι → ℝ)} (hS : IsPreconnected S)
    (hSd : S ⊆ Set.range cl) {d d' : D} (hd : cl d ∈ S) (hd' : cl d' ∈ S) : f d = f d' := by
  funext h
  -- the coefficient at `h` as a function of the class is locally constant on `S`
  let g : S → R := fun x => f (hSd x.2).choose h
  have hg : ∀ {d₀ : D} (hm : cl d₀ ∈ S), g ⟨_, hm⟩ = f d₀ h := fun hm => congrFun
    (series_eq_of_class_eq b hfin hpersist hpush (hSd hm).choose_spec) h
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨d₀, hd₀⟩ := hSd x.2
    set K := b.constr ℤ (cl d₀) h + 1
    have hev : ∀ᶠ y in 𝓝 (cl d₀), ∃ d₁, cl d₁ = y ∧ f d₁ h = f d₀ h := by
      filter_upwards [hpersist d₀ K, ((continuous_constr_apply b h).tendsto (cl d₀)).eventually
        (eventually_le_nhds (lt_add_one _))] with y ⟨d₁, hd₁, hd₁f⟩ hy
      exact ⟨d₁, hd₁, by rw [hd₁f h hy, if_pos (by linarith)]⟩
    rw [hd₀] at hev
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hev] with y ⟨d₁, hd₁, hd₁f⟩
    calc g y = g ⟨cl d₁, hd₁ ▸ y.2⟩ := congrArg g (Subtype.ext hd₁.symm)
      _ = f d₀ h := (hg _).trans hd₁f
      _ = g ⟨cl d₀, hd₀ ▸ x.2⟩ := (hg _).symm
      _ = g x := congrArg g (Subtype.ext hd₀)
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  exact (hg hd).symm.trans ((hloc.apply_eq_of_preconnectedSpace _ _).trans (hg hd'))

/-- A real combination of two integral classes which vanishes on a set forces a non-trivial
natural combination to vanish there. -/
theorem exists_natCast_combination_eq_zero {s : Set L} (α β : L →+ ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ∀ g ∈ s, (1 - t) * (α g : ℝ) + t * (β g : ℝ) = 0) :
    ∃ m n : ℕ, (m ≠ 0 ∨ n ≠ 0) ∧ ∀ g ∈ s, (m • α + n • β) g = 0 := by
  by_cases hα : ∀ g ∈ s, α g = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, fun g hg => by simpa using hα g hg⟩
  push Not at hα
  obtain ⟨g₀, hg₀, hne⟩ := hα
  by_cases ht0 : t = 0
  · exact absurd (by simpa [ht0] using h g₀ hg₀) hne
  by_cases hβ : β g₀ = 0
  · have h0 := h g₀ hg₀
    simp only [hβ, Int.cast_zero, mul_zero, add_zero, mul_eq_zero, Int.cast_eq_zero, hne,
      or_false] at h0
    refine ⟨0, 1, Or.inr one_ne_zero, fun g hg => ?_⟩
    have h1 := h g hg
    simp only [h0, zero_mul, zero_add, mul_eq_zero, Int.cast_eq_zero, ht0, false_or] at h1
    simpa using h1
  refine ⟨(β g₀).natAbs, (α g₀).natAbs, Or.inl (Int.natAbs_ne_zero.2 hβ), fun g hg => ?_⟩
  have h₀ := h g₀ hg₀
  have h₁ := h g hg
  -- the two values at `g₀` have opposite signs
  have key : (α g : ℝ) * β g₀ = β g * α g₀ := by
    have : t * ((α g : ℝ) * β g₀ - β g * α g₀) = 0 := by linear_combination (α g : ℝ) * h₀ -
      (α g₀ : ℝ) * h₁
    linarith [(mul_eq_zero.1 this).resolve_left ht0]
  have hsign : (α g₀ : ℝ) * β g₀ ≤ 0 := by
    have e : t * ((α g₀ : ℝ) * β g₀) = -((1 - t) * ((α g₀ : ℝ) * α g₀)) := by
      linear_combination (α g₀ : ℝ) * h₀
    nlinarith [mul_self_nonneg (α g₀ : ℝ), ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2)
      (mul_self_nonneg (α g₀ : ℝ)), lt_of_le_of_ne ht.1 (Ne.symm ht0)]
  have hsign' : α g₀ * β g₀ ≤ 0 := by exact_mod_cast hsign
  have key' : α g * β g₀ = β g * α g₀ := by exact_mod_cast key
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, Int.natCast_natAbs]
  rcases mul_nonpos_iff.1 hsign' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonpos hb, abs_of_nonneg ha]
    linarith
  · rw [abs_of_nonneg hb, abs_of_nonpos ha]
    linarith

include hfin hpersist hpush in
/-- **Admissible segments**: if every admissible real class has data and all non-negative
combinations of two integral classes are admissible, their data have the same series.  A class is
admissible when it vanishes on none of the given sets, the first homology of the end tori. -/
theorem series_eq_of_admissible_segment {J : Type*} (s : J → Set L) (α β : L →+ ℤ)
    (hseg : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → ∀ k, ∃ g ∈ s k, (m • α + n • β) g ≠ 0)
    (hdata : ∀ x : ι → ℝ, (∀ k, ∃ g ∈ s k, b.constr ℤ x g ≠ 0) → ∃ d, cl d = x) {d d' : D}
    (hd : cl d = fun i => (α (b i) : ℝ)) (hd' : cl d' = fun i => (β (b i) : ℝ)) :
    f d = f d' := by
  refine series_eq_of_isPreconnected b hfin hpersist hpush
    (convex_segment (cl d) (cl d')).isPreconnected (fun x hx => hdata x fun k => ?_)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [segment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  by_contra hk
  push Not at hk
  have hval : ∀ φ : L →+ ℤ, ∀ g, b.constr ℤ (fun i => (φ (b i) : ℝ)) g = (φ g : ℝ) := fun φ g => by
    have : b.constr ℤ (fun i => (φ (b i) : ℝ)) =
        ((Int.castAddHom ℝ).comp φ).toIntLinearMap := b.ext fun i => by
      rw [Basis.constr_basis]; rfl
    exact DFunLike.congr_fun this g
  obtain ⟨m, n, hmn, h0⟩ := exists_natCast_combination_eq_zero α β ht fun g hg => by
    have h := hk g hg
    rw [← hval α g, ← hval β g, ← hd, ← hd']
    simp only [constr_apply_eq_sum] at h ⊢
    rw [← h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨g, hg, hne⟩ := hseg m n hmn k
  exact hne (h0 g hg)

end GroupRing
