/-
Homomorphisms of the fundamental group of a surface before and after surgery on a circle.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CutEnds
import Canon.Bridge.Proofs.Surface.DehnLickorish.ExistsHumphriesCurves
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopConjugation
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Tower

/-!
# Homomorphisms after surgery

A homomorphism of the fundamental group of a surface under which a circle dies is one of the surface
cut along the circle and capped, and the other way round. Every homomorphism is the holonomy of a
local cocycle. One under which the circle dies has a potential on a band about the circle, and after
a change by this potential it extends by `1` over the caps. A local cocycle of the capped surface is
trivial near the two new points after a change by a potential; the values of the potential there are
free, so that a given dual circle dies as well.

## Main results

* `FurtherProofs.FloerNaturality.exists_holonomy_eq`: homomorphisms and local cocycles;
* `FurtherProofs.FloerNaturality.Cut.exists_lifts`: descent to the capped surface;
* `FurtherProofs.FloerNaturality.Cut.Dual.exists_lifts`: extension over a handle.
-/

noncomputable section

open Set Filter Function Canon FloerAnalysis IsLocalCocycle
open scoped Manifold ContDiff Topology unitInterval

namespace FurtherProofs.FloerNaturality

section Holonomy

variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] {φ : X → X → G}

/-- Every homomorphism of the fundamental group is the holonomy of a local cocycle. -/
theorem exists_holonomy_eq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) {x : X} (ρ : FundamentalGroup X x →* G) :
    ∃ (φ : X → X → G) (hφ : IsLocalCocycle φ), hφ.holonomy x = ρ := by
  obtain ⟨Γ, _, χ, hχ, hb⟩ := exists_bijective_holonomy hX x
  let E := MulEquiv.ofBijective _ hb
  let f : Γ →* G := ρ.comp E.symm.toMonoidHom
  refine ⟨_, isLocalCocycle_map hχ f, MonoidHom.ext fun l => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep l
  obtain ⟨ν, hν, -⟩ := hχ.exists_follows p.continuous (1 : Γ)
  have h1 := (isLocalCocycle_map hχ f).holonomy_eq_of_follows (c := p) (ν := fun t => f (ν t))
    fun t => (hν t).mono fun s hs => (congrArg f hs).trans (map_mul f _ _)
  have h2 : f (hχ.holonomy x (Path.Homotopic.Quotient.mk p)) =
      ρ (Path.Homotopic.Quotient.mk p) :=
    congrArg ρ (E.symm_apply_apply _)
  rw [hχ.holonomy_eq_of_follows hν, map_mul, map_inv] at h2
  exact h1.trans h2

/-- Joined to another base point by a path, loops have conjugate values. -/
theorem exists_holonomy_trans_symm (hφ : IsLocalCocycle φ) {x y : X} (u : Path x y) :
    ∃ g : G, ∀ p : Path y y,
      hφ.holonomy x (Path.Homotopic.Quotient.mk ((u.trans p).trans u.symm)) =
        g * hφ.holonomy y (Path.Homotopic.Quotient.mk p) * g⁻¹ := by
  let T : ∀ {x y : X}, Path x y → G := fun {x y} c =>
    (hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk c) ⟨⟨x, 1⟩, rfl⟩).1.value
  have hT : ∀ {x y w : X} (c : Path x y) (d : Path y w), T (c.trans d) = T c * T d := by
    intro x y w c d
    show (hφ.isCoveringMap.monodromy _ _).1.value = _
    rw [Path.Homotopic.Quotient.mk_trans, hφ.isCoveringMap.monodromy_trans_apply]
    simp only [T]
    generalize hp : hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk c) ⟨⟨x, 1⟩, rfl⟩ = p
    obtain ⟨⟨q, g⟩, hq⟩ := p
    obtain rfl : q = y := hq
    exact hφ.monodromy_mul_left _ g
  have hTsymm : ∀ {x y : X} (c : Path x y), T c.symm = (T c)⁻¹ := by
    intro x y c
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hT]
    show (hφ.isCoveringMap.monodromy _ _).1.value = 1
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm, hφ.isCoveringMap.monodromy_refl]
    rfl
  refine ⟨T u, fun p => ?_⟩
  show (T _)⁻¹ = T u * (T p)⁻¹ * (T u)⁻¹
  rw [hT, hT, hTsymm]
  group

end Holonomy

section Band

variable {F : BasedSurface} {G : Type*} [Group G] {φ : F → F → G} {γ : SimpleClosedCurve (𝓡 2) F}

/-- A local cocycle that is trivial on a circle has a potential on every band about it. -/
theorem exists_potential_band (hφ : IsLocalCocycle φ)
    (h : Body.Bounds (hφ.holonomy F.point).ker γ) {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b)
    (hbγ : ∀ t, b (t, 0) = γ t) :
    ∃ u : F → G, ∀ x ∈ range b, ∀ᶠ y in 𝓝 x, u x = φ x y * u y := by
  have hbc : Continuous b := hb.contMDiff.continuous
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ × ℝ → G, Follows φ b ν := by
    obtain ⟨ν, hν⟩ := exists_follows_of_homotopy hφ
      (K := fun q : I × (ℝ × ℝ) => b ((q.1 : ℝ) • q.2)) (by fun_prop) (ν := fun _ => 1) fun z =>
        Eventually.of_forall fun z' => by simp [hφ.self]
    exact ⟨ν, by simpa using hν⟩
  have hshift : Follows φ b fun q => ν (q.1 + 1, q.2) := by
    have h1 := hν.comp (f := fun q : ℝ × ℝ => (q.1 + 1, q.2)) (by fun_prop)
    rwa [show b ∘ (fun q : ℝ × ℝ => (q.1 + 1, q.2)) = b from funext fun q => hb.periodic _ _] at h1
  obtain ⟨u, p, hp, hup⟩ := h
  have h1 : ν (1, 0) = ν (0, 0) := by
    obtain ⟨g, hg⟩ := exists_holonomy_trans_symm hφ u
    have h2 : hφ.holonomy F.point (Path.Homotopic.Quotient.mk ((u.trans p).trans u.symm)) = 1 := hup
    have h3 : Follows φ p fun t : I => ν (t, 0) := by
      have h4 := hν.comp (f := fun t : I => ((t : ℝ), (0 : ℝ))) (by fun_prop)
      rwa [show b ∘ (fun t : I => ((t : ℝ), (0 : ℝ))) = p from
        funext fun t => (hbγ _).trans (hp t).symm] at h4
    rw [hg, hφ.holonomy_eq_of_follows h3, conj_eq_one_iff, mul_inv_eq_one] at h2
    simpa using h2
  have hper : ∀ q : ℝ × ℝ, ν (q.1 + 1, q.2) = ν q :=
    congrFun (hshift.eq hν (s₀ := (0, 0)) (by simpa using h1))
  have hint : ∀ (m : ℤ) (x s : ℝ), ν (x + m, s) = ν (x, s) := fun m x s => by
    have h : Periodic (fun x => ν (x, s)) 1 := fun x => hper (x, s)
    simpa using h.int_mul m x
  have hf : ν.FactorsThrough b := fun q q' hq => by
    obtain ⟨h2, m, hm⟩ := hb.injective_mod _ _ hq
    rw [show q' = (q.1 + m, q.2) from Prod.ext hm h2.symm, hint]
  refine ⟨extend b ν 1, ?_⟩
  rintro _ ⟨q, rfl⟩
  rw [← hb.isLocalDiffeomorph.isLocalHomeomorph.map_nhds_eq, eventually_map, hf.extend_apply]
  exact (hν q).mono fun q' hq' => by rwa [hf.extend_apply]

/-- A circle on which a local cocycle has a potential dies under its holonomy. -/
theorem bounds_ker_holonomy (hφ : IsLocalCocycle φ) (h : Killed φ γ.range) :
    Body.Bounds (hφ.holonomy F.point).ker γ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := .of_locallyPathConnectedSpace
  let p : Path (γ 0) (γ 0) :=
    { toFun := fun t => γ t
      continuous_toFun := γ.contMDiff_toFun.continuous.comp continuous_subtype_val
      source' := rfl
      target' := by simpa using γ.periodic 0 }
  let u : Path F.point (γ 0) := PathConnectedSpace.somePath _ _
  refine ⟨u, p, fun _ => rfl, ?_⟩
  obtain ⟨g, hg⟩ := exists_holonomy_trans_symm hφ u
  obtain ⟨m, hm⟩ := h.exists_follows p.continuous fun t => ⟨t, rfl⟩
  refine (hg p).trans ?_
  rw [hφ.holonomy_eq_of_follows hm, conj_eq_one_iff, mul_inv_eq_one, comp_apply, comp_apply,
    p.source, p.target]

end Band

section Surgery

open SimpleClosedCurve.CutAndCap

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier} {c : γ.CutAndCap}
  {G : Type*} [Group G]

open Classical in
/-- **A local cocycle of the capped surface** gives one of the old surface, after a change by a
potential with given values at the new points. -/
theorem exists_cocycle_toFun {ψ : c.surface.carrier → c.surface.carrier → G}
    (hψ : IsLocalCocycle ψ) (k : c.surface.carrier → G) :
    ∃ (v : c.surface.carrier → G) (φ : S.carrier → S.carrier → G), IsLocalCocycle φ ∧
      (∀ z ∈ c.centres, v z = k z ∧ ∀ᶠ y in 𝓝 z, v z = ψ z y * v y) ∧
      (∀ x ∈ γ.range, ∀ y, φ x y = 1 ∧ φ y x = 1) ∧
      ∀ x ∉ γ.range, ∀ y ∉ γ.range,
        φ x y = (v (c.toFun x))⁻¹ * ψ (c.toFun x) (c.toFun y) * v (c.toFun y) := by
  have hab : c.disc₁ 0 ≠ c.disc₂ 0 :=
    Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  let v : c.surface.carrier → G := fun y =>
    if y ∈ U then (ψ (c.disc₁ 0) y)⁻¹ * k (c.disc₁ 0) else (ψ (c.disc₂ 0) y)⁻¹ * k (c.disc₂ 0)
  have hv : ∀ z ∈ c.centres, ∀ᶠ y in 𝓝 z, v y = (ψ z y)⁻¹ * k z := by
    rintro z (rfl | rfl)
    · filter_upwards [hU.mem_nhds haU] with y hy
      exact if_pos hy
    · filter_upwards [hV.mem_nhds hbV] with y hy
      exact if_neg fun h => Set.disjoint_left.1 hUV h hy
  have hvz : ∀ z ∈ c.centres, v z = k z := fun z hz => by
    rw [(hv z hz).self_of_nhds, hψ.self, inv_one, one_mul]
  -- near the new points the function is a potential
  have hpot : ∀ z ∈ c.centres, ∀ᶠ y in 𝓝 z, ∀ᶠ w in 𝓝 y, v y = ψ y w * v w := fun z hz => by
    filter_upwards [hψ.trans z, hv z hz, eventually_eventually_nhds.2 (hv z hz)] with y h1 h2 h3
    filter_upwards [h1, h3] with w h4 h5
    rw [h2, h5, h4]
    group
  let φ : S.carrier → S.carrier → G := fun x y => if x ∈ γ.range ∨ y ∈ γ.range then 1 else
    (v (c.toFun x))⁻¹ * ψ (c.toFun x) (c.toFun y) * v (c.toFun y)
  have hφ1 : ∀ x ∈ γ.range, ∀ y, φ x y = 1 ∧ φ y x = 1 := fun x hx y =>
    ⟨if_pos (.inl hx), if_pos (.inr hx)⟩
  have hφ2 : ∀ x ∉ γ.range, ∀ y ∉ γ.range,
      φ x y = (v (c.toFun x))⁻¹ * ψ (c.toFun x) (c.toFun y) * v (c.toFun y) := fun x hx y hy =>
    if_neg (not_or.2 ⟨hx, hy⟩)
  have hO : IsOpen γ.rangeᶜ := γ.isCompact_range.isClosed.isOpen_compl
  have hct : ∀ x ∉ γ.range, Tendsto c.toFun (𝓝 x) (𝓝 (c.toFun x)) := fun x hx =>
    (contMDiffAt_toFun hx).continuousAt
  refine ⟨v, φ, ⟨fun x => ?_, fun x => ?_⟩, fun z hz => ⟨hvz z hz, ?_⟩, hφ1, hφ2⟩
  · by_cases hx : x ∈ γ.range
    · exact (hφ1 x hx x).1
    · rw [hφ2 x hx x hx, hψ.self]
      group
  · by_cases hx : x ∈ γ.range
    · filter_upwards [eventually_toFun_mem hpot hx] with y hy
      by_cases hyc : y ∈ γ.range
      · exact .of_forall fun z => by rw [(hφ1 x hx z).1, (hφ1 x hx y).1, (hφ1 y hyc z).1, one_mul]
      · filter_upwards [(hct y hyc).eventually (hy hyc), hO.mem_nhds hyc] with z hz hzc
        rw [(hφ1 x hx z).1, (hφ1 x hx y).1, hφ2 y hyc z hzc, hz]
        group
    · filter_upwards [(hct x hx).eventually (hψ.trans _), hO.mem_nhds hx] with y hy hyc
      filter_upwards [(hct y hyc).eventually hy, hO.mem_nhds hyc] with z hz hzc
      rw [hφ2 x hx z hzc, hφ2 x hx y hyc, hφ2 y hyc z hzc, hz]
      group
  · exact (hpot z hz).self_of_nhds

/-- Near a new point the capped surface is a side of the band. -/
theorem eventually_invFun_mem {z : c.surface.carrier} (hz : z ∈ c.centres) :
    ∀ᶠ y in 𝓝 z, y ∉ c.centres → c.invFun y ∈ range c.band := by
  obtain ⟨d, ε, hε, hd, -, rfl, hdb⟩ := c.exists_disc hz
  refine mem_of_superset (hd.isLocalHomeomorph.isOpenMap.isOpen_range.mem_nhds ⟨0, rfl⟩) ?_
  rintro _ ⟨v, rfl⟩ hv
  have hv0 : v ≠ 0 := fun h => hv (h ▸ hz)
  have h := hdb ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi)) ‖v‖
    (norm_pos_iff.2 hv0)
  rw [turnPolar_arg] at h
  rw [← h, c.leftInvOn (c.isAnnularBand_band.image_prod_subset_compl c.band_core (S := {0}ᶜ)
    (fun h => h rfl) ⟨(_, ε * ‖v‖), ⟨mem_univ _, mul_ne_zero hε (norm_pos_iff.2 hv0).ne'⟩, rfl⟩)]
  exact ⟨_, rfl⟩

open Classical in
/-- **A local cocycle with a potential near the circle** gives one of the capped surface. -/
theorem exists_cocycle_invFun {φ : S.carrier → S.carrier → G} (hφ : IsLocalCocycle φ)
    {u : S.carrier → G} (hu : ∀ x ∈ range c.band, ∀ᶠ y in 𝓝 x, u x = φ x y * u y) :
    ∃ ψ : c.surface.carrier → c.surface.carrier → G, IsLocalCocycle ψ ∧
      ∀ x ∉ γ.range, ∀ y ∉ γ.range, ψ (c.toFun x) (c.toFun y) = (u x)⁻¹ * φ x y * u y := by
  let ψ : c.surface.carrier → c.surface.carrier → G := fun a b =>
    if a ∈ c.centres ∨ b ∈ c.centres then 1 else
      (u (c.invFun a))⁻¹ * φ (c.invFun a) (c.invFun b) * u (c.invFun b)
  have h1 : ∀ a ∈ c.centres, ∀ b, ψ a b = 1 := fun a ha b => if_pos (.inl ha)
  have h2 : ∀ a ∉ c.centres, ∀ b ∉ c.centres,
      ψ a b = (u (c.invFun a))⁻¹ * φ (c.invFun a) (c.invFun b) * u (c.invFun b) :=
    fun a ha b hb => if_neg (not_or.2 ⟨ha, hb⟩)
  have hct : ∀ a ∉ c.centres, Tendsto c.invFun (𝓝 a) (𝓝 (c.invFun a)) := fun a ha =>
    (contMDiffAt_invFun ha).continuousAt
  have hO : IsOpen c.centresᶜ := isOpen_compl_centres
  refine ⟨ψ, ⟨fun a => ?_, fun a => ?_⟩, fun x hx y hy => ?_⟩
  · by_cases ha : a ∈ c.centres
    · exact h1 a ha a
    · rw [h2 a ha a ha, hφ.self]
      group
  · by_cases ha : a ∈ c.centres
    · filter_upwards [eventually_invFun_mem ha] with b hb
      by_cases hbc : b ∈ c.centres
      · exact .of_forall fun d => by rw [h1 a ha, h1 a ha, h1 b hbc, one_mul]
      · filter_upwards [(hct b hbc).eventually (hu _ (hb hbc)), hO.mem_nhds hbc] with d hd hdc
        rw [h1 a ha, h1 a ha, h2 b hbc d hdc, hd]
        group
    · filter_upwards [(hct a ha).eventually (hφ.trans _), hO.mem_nhds ha] with b hb hbc
      filter_upwards [(hct b hbc).eventually hb, hO.mem_nhds hbc] with d hd hdc
      rw [h2 a ha d hdc, h2 a ha b hbc, h2 b hbc d hdc, hd]
      group
  · rw [h2 _ (c.mapsTo_toFun hx) _ (c.mapsTo_toFun hy), c.leftInvOn hx, c.leftInvOn hy]

/-- A circle that crosses the circle of a surgery once becomes an embedded arc between the two new
points. -/
theorem exists_range_eq_arc {δ : SimpleClosedCurve (𝓡 2) S.carrier} (h : γ.IsTransverse δ)
    (hγ : ∃ x, γ.range ∩ δ.range = {x}) :
    ∃ f : I → c.surface.carrier, Continuous f ∧ Injective f ∧
      range f = c.centres ∪ c.toFun '' (δ.range \ γ.range) := by
  obtain ⟨x, hx⟩ := hγ
  obtain ⟨hxγ, s, rfl⟩ := hx.symm.subset (mem_singleton x)
  have hoff : ∀ t ∈ Ioo s (s + 1), δ t ∉ γ.range := fun t ht h => by
    obtain ⟨m, rfl⟩ := δ.injective_mod s t (mem_singleton_iff.1 (hx.subset ⟨h, t, rfl⟩)).symm
    have h1 : (0 : ℝ) < m := by linarith [ht.1]
    have h2 : (m : ℝ) < 1 := by linarith [ht.2]
    have h3 : (0 : ℤ) < m := by exact_mod_cast h1
    have h4 : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  obtain ⟨a, b, hab, hne, ha, hb⟩ := c.exists_ends h hxγ
  have hb' : Tendsto (fun t => c.toFun (δ t)) (𝓝[<] (s + 1)) (𝓝 b) := by
    have h1 : Tendsto (fun t : ℝ => t - 1) (𝓝[<] (s + 1)) (𝓝[<] s) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right (1 : ℝ)).tendsto' _ _ (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
          simp only [mem_Iio] at ht ⊢; exact sub_lt_iff_lt_add.2 ht⟩
    refine (hb.comp h1).congr fun t => ?_
    rw [comp_apply, ← δ.periodic (t - 1), sub_add_cancel]
  have hs : s < s + 1 := lt_add_of_pos_right _ zero_lt_one
  have hc : ContinuousOn (fun t => c.toFun (δ t)) (Ioo s (s + 1)) := fun t ht =>
    ((contMDiffAt_toFun (hoff t ht)).continuousAt.comp
      δ.contMDiff_toFun.continuous.continuousAt).continuousWithinAt
  let f : ℝ → c.surface.carrier := extendFrom (Ioo s (s + 1)) fun t => c.toFun (δ t)
  have h0 : f s = a := eq_lim_at_left_extendFrom_Ioo hs ha
  have h1 : f (s + 1) = b := eq_lim_at_right_extendFrom_Ioo hs hb'
  have hi : ∀ t ∈ Ioo s (s + 1), f t = c.toFun (δ t) := fun t ht => extendFrom_extends hc t ht
  have hz : ∀ {t}, t ∈ Ioo s (s + 1) → f t ≠ a ∧ f t ≠ b := fun {t} ht => by
    have h2 := c.mapsTo_toFun (hoff t ht)
    change c.toFun (δ t) ∉ c.centres at h2
    rwa [hab, mem_insert_iff, mem_singleton_iff, not_or, ← hi t ht] at h2
  have hcase : ∀ r : I, r = 0 ∧ f (s + r) = a ∨ r = 1 ∧ f (s + r) = b ∨
      s + (r : ℝ) ∈ Ioo s (s + 1) := fun r => by
    rcases r.2.1.eq_or_lt with h2 | h2
    · exact .inl ⟨Subtype.ext h2.symm, by rw [← h2, add_zero, h0]⟩
    rcases r.2.2.eq_or_lt with h3 | h3
    · exact .inr (.inl ⟨Subtype.ext h3, by rw [h3, h1]⟩)
    exact .inr (.inr ⟨lt_add_of_pos_right _ h2, add_lt_add_of_le_of_lt le_rfl h3⟩)
  refine ⟨fun r => f (s + r), ?_, fun r r' (hr : f _ = f _) => ?_, ?_⟩
  · exact (continuousOn_Icc_extendFrom_Ioo hc ha hb').comp_continuous (by fun_prop) fun r =>
      ⟨le_add_of_nonneg_right r.2.1, add_le_add le_rfl r.2.2⟩
  · rcases hcase r with ⟨h2, h3⟩ | ⟨h2, h3⟩ | h2 <;> rcases hcase r' with ⟨h4, h5⟩ | ⟨h4, h5⟩ | h4
    · rw [h2, h4]
    · exact absurd (h3.symm.trans (hr.trans h5)) hne
    · exact absurd (hr.symm.trans h3) (hz h4).1
    · exact absurd (h5.symm.trans (hr.symm.trans h3)) hne
    · rw [h2, h4]
    · exact absurd (hr.symm.trans h3) (hz h4).2
    · exact absurd (hr.trans h5) (hz h2).1
    · exact absurd (hr.trans h5) (hz h2).2
    · rw [hi _ h2, hi _ h4] at hr
      obtain ⟨m, hm⟩ := δ.injective_mod _ _ (c.leftInvOn.injOn (hoff _ h2) (hoff _ h4) hr)
      have h3 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [h2.2, h4.1]
      have h5 : (m : ℝ) < (1 : ℤ) := by push_cast; linarith [h2.1, h4.2]
      obtain rfl : m = 0 := by linarith [Int.cast_lt.1 h3, Int.cast_lt.1 h5]
      exact Subtype.ext (by simpa using hm.symm)
  · rw [hab]
    refine Subset.antisymm ?_ (union_subset (insert_subset_iff.2 ⟨⟨0, by simpa using h0⟩,
      singleton_subset_iff.2 ⟨1, h1⟩⟩) ?_)
    · rintro _ ⟨r, rfl⟩
      rcases hcase r with h2 | h2 | h2
      · exact .inl (.inl h2.2)
      · exact .inl (.inr h2.2)
      · exact .inr ⟨_, ⟨⟨_, rfl⟩, hoff _ h2⟩, (hi _ h2).symm⟩
    · rintro _ ⟨_, ⟨⟨t, rfl⟩, ht⟩, rfl⟩
      have h2 : δ (s + Int.fract (t - s)) = δ t := by
        have h3 := δ.periodic.int_mul ⌊t - s⌋ (s + Int.fract (t - s))
        rw [← h3]
        congr 1
        linarith [Int.fract_add_floor (t - s)]
      have h3 : 0 < Int.fract (t - s) := (Int.fract_nonneg _).lt_of_ne fun h4 => ht (by
        rw [← h2, ← h4, add_zero]
        exact hxγ)
      refine ⟨⟨Int.fract (t - s), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      show f (s + Int.fract (t - s)) = _
      rw [hi _ ⟨lt_add_of_pos_right _ h3, add_lt_add_of_le_of_lt le_rfl (Int.fract_lt_one (t - s))⟩,
          h2]

end Surgery

open BasedSurface

variable {F : BasedSurface} {K : Cut F} {G : Type*} [Group G]

/-- Every homomorphism of the fundamental group of a based surface is the holonomy of a local
cocycle. -/
theorem BasedSurface.exists_holonomy_eq (ρ : FundamentalGroup F F.point →* G) :
    ∃ (φ : F → F → G) (hφ : IsLocalCocycle φ), hφ.holonomy F.point = ρ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := .of_locallyPathConnectedSpace
  exact FloerNaturality.exists_holonomy_eq
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) F) ρ

/-- **Extension over a handle.** Every homomorphism of the fundamental group of the capped surface
comes from one of the old surface under which the circle and a given dual circle die. -/
theorem Cut.Dual.exists_lifts (e : K.Dual) (ρ' : FundamentalGroup K.base K.base.point →* G) :
    ∃ ρ : FundamentalGroup F F.point →* G, K.Lifts ρ' ρ ∧ Body.Bounds ρ.ker e.curve := by
  obtain ⟨ψ, hψ, hρ⟩ : ∃ (ψ : K.cap.surface.carrier → K.cap.surface.carrier → G)
      (hψ : IsLocalCocycle ψ), hψ.holonomy (K.cap.toFun F.point) = ρ' :=
    K.base.exists_holonomy_eq ρ'
  obtain ⟨f, hf, hfi, hfr⟩ := exists_range_eq_arc (c := K.cap) e.isTransverse e.crossing
  obtain ⟨ν, hν, -⟩ := hψ.exists_follows hf (1 : G)
  obtain ⟨m, hm⟩ := killed_range (hf.isClosedEmbedding hfi).isEmbedding hν
  obtain ⟨v, φ, hφ, hv, h1, h2⟩ := exists_cocycle_toFun (c := K.cap) hψ m
  have hO : IsOpen K.curve.rangeᶜ := K.curve.isCompact_range.isClosed.isOpen_compl
  let ρ : FundamentalGroup F F.point →* G :=
    (MulAut.conj (v (K.cap.toFun F.point))).toMonoidHom.comp (hφ.holonomy F.point)
  have hker : ρ.ker = (hφ.holonomy F.point).ker := by
    ext x
    exact conj_eq_one_iff
  refine ⟨ρ, ⟨fun p q hp hq => ?_, hker ▸ bounds_ker_holonomy hφ ⟨1, fun x hx => ?_⟩⟩,
    hker ▸ bounds_ker_holonomy hφ ?_⟩
  · have hc : ContinuousOn K.cap.toFun (range p) :=
      K.cap.contMDiffOn_toFun.continuousOn.mono (range_subset_iff.2 hp)
    have h3 := hψ.holonomy_map'_of_gauge hφ (u := fun x => (v (K.cap.toFun x))⁻¹) hc fun t => by
      filter_upwards [hO.mem_nhds (hp t)] with z hz
      rw [h2 _ (hp t) z hz]
      group
    have h4 : q = p.map' hc := Path.ext (funext hq)
    rw [← hρ, h4]
    refine Eq.trans ?_ h3.symm
    rw [inv_inv]
    rfl
  · exact .of_forall fun y => by rw [(h1 x hx y).1, one_mul]; rfl
  -- the potential along the dual circle
  rw [hfr] at hm
  classical
  let u : F → G := fun x =>
    if x ∈ K.curve.range then 1 else (v (K.cap.toFun x))⁻¹ * m (K.cap.toFun x)
  have hu1 : ∀ x ∈ K.curve.range, u x = 1 := fun x hx => if_pos hx
  have hu2 : ∀ x ∉ K.curve.range, u x = (v (K.cap.toFun x))⁻¹ * m (K.cap.toFun x) :=
    fun x hx => if_neg hx
  refine ⟨u, fun x hx => ?_⟩
  by_cases hxc : x ∈ K.curve.range
  · have h3 : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z,
        y ∈ K.cap.centres ∪ K.cap.toFun '' (e.curve.range \ K.curve.range) → v y = m y :=
      fun z hz => by
        filter_upwards [(hv z hz).2, eventually_nhdsWithin_iff.1 (hm z (.inl hz))] with y h4 h5 h6
        rw [(hv z hz).1, h5 h6] at h4
        exact (mul_left_cancel h4).symm
    filter_upwards [nhdsWithin_le_nhds (eventually_toFun_mem h3 hxc), self_mem_nhdsWithin] with y
      h4 hy
    rw [hu1 x hxc, (h1 x hxc y).1, one_mul]
    by_cases hyc : y ∈ K.curve.range
    · rw [hu1 y hyc]
    · rw [hu2 y hyc, h4 hyc (.inr ⟨y, ⟨hy, hyc⟩, rfl⟩), inv_mul_cancel]
  · have h3 := (SimpleClosedCurve.CutAndCap.contMDiffAt_toFun (c := K.cap) hxc).continuousAt
    filter_upwards [nhdsWithin_le_nhds (h3.eventually (eventually_nhdsWithin_iff.1
      (hm _ (.inr ⟨x, ⟨hx, hxc⟩, rfl⟩)))), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hO.mem_nhds hxc)] with y h4 hy hyc
    rw [hu2 x hxc, hu2 y hyc, h2 x hxc y hyc, h4 (.inr ⟨y, ⟨hy, hyc⟩, rfl⟩)]
    group

/-- **Descent.** A homomorphism of the fundamental group under which the circle dies comes from the
capped surface. -/
theorem Cut.exists_lifts (K : Cut F) {ρ : FundamentalGroup F F.point →* G}
    (hρ : Body.Bounds ρ.ker K.curve) :
    ∃ ρ' : FundamentalGroup K.base K.base.point →* G, K.Lifts ρ' ρ := by
  obtain ⟨φ, hφ, rfl⟩ := F.exists_holonomy_eq ρ
  obtain ⟨u, hu⟩ := exists_potential_band hφ hρ K.cap.isAnnularBand_band K.cap.band_core
  obtain ⟨ψ, hψ, h⟩ := exists_cocycle_invFun (c := K.cap) hφ hu
  have hO : IsOpen K.curve.rangeᶜ := K.curve.isCompact_range.isClosed.isOpen_compl
  let ρ' : FundamentalGroup K.cap.surface.carrier (K.cap.toFun F.point) →* G :=
    (MulAut.conj (u F.point)).toMonoidHom.comp (hψ.holonomy (K.cap.toFun F.point))
  refine ⟨ρ', fun p q hp hq => ?_, hρ⟩
  have hc : ContinuousOn K.cap.toFun (range p) :=
    K.cap.contMDiffOn_toFun.continuousOn.mono (range_subset_iff.2 hp)
  have h1 := hψ.holonomy_map'_of_gauge hφ (u := u) hc fun t => by
    filter_upwards [hO.mem_nhds (hp t)] with z hz
    exact h _ (hp t) z hz
  have h2 : q = p.map' hc := Path.ext (funext hq)
  rw [h2]
  refine Eq.trans ?_ (congrArg (fun g => u F.point * g * (u F.point)⁻¹) h1).symm
  show hφ.holonomy F.point (Path.Homotopic.Quotient.mk p) = _
  group

/-- The circle and a dual circle change their parts. -/
theorem Cut.Dual.exists_cut (e : K.Dual) :
    ∃ (K' : Cut F) (c : K'.Dual), K'.curve = e.curve ∧ c.curve = K.curve := by
  have hx : ∃ x, e.curve.range ∩ K.curve.range = {x} := inter_comm _ _ ▸ e.crossing
  exact ⟨⟨e.curve, e.notMem, F.surface.isConnected_compl_of_isTransverse e.isTransverse.symm
    (ncard_eq_one.2 hx), e.curve.nonempty_cutAndCap.some⟩,
    ⟨K.curve, K.notMem, e.isTransverse.symm, hx⟩, rfl, rfl⟩

end FurtherProofs.FloerNaturality

end
