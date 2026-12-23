/-
The limit points of orbit maps of groups all of whose limit points are radial or bounded parabolic.
-/
import Canon.Lemmas.Hyperbolic.Degeneration.BoundedTrace
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspFinite
import Canon.Lemmas.Kleinian.Jordan.FloydMap
import Canon.Lemmas.Kleinian.Jordan.GrowthCorollary

/-!
# Orbit maps of geometrically finite groups

Let a group act on the sphere through a representation with finite kernel and discrete image, so
that every point of a closed invariant set with two points is radial or bounded parabolic, with
virtually cyclic stabilisers of the latter.  The orbit of a point of an invariant open set off
this set then has small segments, and its limit points are conical or parabolic in the sense of
Floyd's map: radial points are conical, and modulo the stabiliser of a bounded parabolic point the
orbit stays away from it, as a bounded parabolic point is not radial.

## Main results

* `Kleinian.Jordan.tendsto_zpow_cofinite`: the powers of a parabolic element tend to its fixed
  point.
* `Kleinian.Jordan.hasSmallSegments_of_radial_or_bounded`: small segments.
* `Kleinian.Jordan.isConicalLimit_or_isParabolicLimit`: the limit points.
* `Kleinian.Jordan.limitPoints_orbit_subset`: they lie in the invariant set.
-/

open Filter Topology Set Matrix Complex
open Kleinian.Uniformisation Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

/-- A parabolic element fixing `∞` translates, and so do its powers. -/
theorem exists_zpow_apply_eq_add {g τ : SL(2, ℂ)}
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g ∞) = moebiusAtInfinity g ∞) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ (n : ℤ) (z : ℂ), moebiusAtInfinity (τ ^ n) (moebiusAtInfinity g z) =
      moebiusAtInfinity g ((z + n * v : ℂ) : OnePoint ℂ) := by
  obtain ⟨h0, h1, hv⟩ := parabolic_coordinates hpar hfix
  refine ⟨_, hv, fun n => ?_⟩
  have step : ∀ z : ℂ, moebiusAtInfinity τ (moebiusAtInfinity g z) = moebiusAtInfinity g
      ((z + (g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1 : ℂ) : OnePoint ℂ) := fun z => by
    rw [← moebiusAtInfinity_mul, show τ * g = g * (g⁻¹ * τ * g) by group, moebiusAtInfinity_mul,
      moebiusAtInfinity_coe_of_upper h0, h1, one_mul]
  generalize (g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1 = v at step ⊢
  induction n using Int.induction_on with
  | zero => simp [moebiusAtInfinity_one]
  | succ i ih =>
    intro z
    rw [_root_.zpow_add, zpow_one, moebiusAtInfinity_mul, step, ih]
    push_cast
    ring_nf
  | pred i ih =>
    intro z
    have h := ih (z - v)
    rw [show -(i : ℤ) = (-(i : ℤ) - 1) + 1 by ring, _root_.zpow_add, zpow_one,
      moebiusAtInfinity_mul, step, sub_add_cancel] at h
    rw [h]
    push_cast
    ring_nf

/-- The high powers of a parabolic element carry every point near its fixed point. -/
theorem tendsto_zpow_cofinite {τ : SL(2, ℂ)} (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    {x : OnePoint ℂ} (hfix : moebiusAtInfinity τ x = x) (w : OnePoint ℂ) :
    Tendsto (fun n : ℤ => moebiusAtInfinity (τ ^ n) w) cofinite (𝓝 x) := by
  obtain ⟨g, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity τ (moebiusAtInfinity g ∞) = moebiusAtInfinity g ∞ at hfix
  show Tendsto _ _ (𝓝 (moebiusAtInfinity g ∞))
  obtain ⟨v, hv, hzpow⟩ := exists_zpow_apply_eq_add hpar hfix
  obtain ⟨u, rfl⟩ := (Deformation.moebiusHomeomorph g).surjective w
  rw [Deformation.moebiusHomeomorph_apply]
  induction u using OnePoint.rec with
  | infty =>
    have hn : ∀ n : ℤ, moebiusAtInfinity (τ ^ n) (moebiusAtInfinity g ∞) =
        moebiusAtInfinity g ∞ := fun n => by
      induction n using Int.induction_on with
      | zero => rw [zpow_zero, moebiusAtInfinity_one]
      | succ i ih => rw [_root_.zpow_add, zpow_one, moebiusAtInfinity_mul, hfix, ih]
      | pred i ih =>
        rwa [show -(i : ℤ) = (-(i : ℤ) - 1) + 1 by ring, _root_.zpow_add, zpow_one,
          moebiusAtInfinity_mul, hfix] at ih
    simp only [hn]
    exact tendsto_const_nhds
  | coe z =>
    simp only [hzpow]
    refine ((Deformation.moebiusHomeomorph g).continuous.tendsto ∞).comp
      (OnePoint.tendsto_coe_infty.comp ?_)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun n : ℤ => ?_) (tendsto_atTop_add_const_right cofinite (-‖z‖)
      ((tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite).atTop_mul_const
        (norm_pos_iff.2 hv)))
    have h := norm_sub_le (z + n * v) z
    rw [add_sub_cancel_left, norm_mul, norm_intCast] at h
    simp only [Function.comp_apply, Real.norm_eq_abs]
    linarith

variable {G : Type*} [Group G] {ρ ρ' : G →* SL(2, ℂ)} {Λ : Set (OnePoint ℂ)}

/-- A sequence leaving every finite set leaves every compact set in a discrete image with finite
kernel. -/
theorem tendsto_cocompact_of_finite_ker [DiscreteTopology ρ.range]
    (hker : {g | ρ g = 1}.Finite) {a : ℕ → G} (ha : Tendsto a atTop cofinite) :
    Tendsto (fun n => ρ (a n)) atTop (cocompact SL(2, ℂ)) := by
  refine (exists_mem_forall_eq_or_tendsto (Γ := ρ.range) fun n => ⟨a n, rfl⟩).resolve_left ?_
  rintro ⟨γ, -, φ, hφ, hc⟩
  obtain ⟨n, hn⟩ := ((ha.comp hφ.tendsto_atTop).eventually
    (hker.image (a (φ 0) * ·)).eventually_cofinite_notMem).exists
  exact hn ⟨(a (φ 0))⁻¹ * a (φ n), by simp [hc n, hc 0], mul_inv_cancel_left _ _⟩

/-- **Small segments**: if every point of a closed invariant set with two points is radial or
bounded parabolic, the latter with virtually cyclic stabilisers, the orbit of a point of an
invariant open set has small segments. -/
theorem hasSmallSegments_of_radial_or_bounded [DiscreteTopology ρ.range] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hfin : S.Finite) (hker : {g | ρ g = 1}.Finite)
    (hΛ : IsClosed Λ) (hinv : ∀ g, ∀ y ∈ Λ, moebiusAtInfinity (ρ g) y ∈ Λ) (hnt : Λ.Nontrivial)
    (h : ∀ x ∈ Λ, IsRadialPoint ρ.range x ∨ IsBoundedParabolicPoint ρ.range Λ x)
    (hstab : ∀ x ∈ Λ, IsBoundedParabolicPoint ρ.range Λ x → ∃ τ : G,
      (ρ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity (ρ τ) x = x ∧
        ∃ R : Set G, R.Finite ∧
          ∀ k, moebiusAtInfinity (ρ k) x = x → ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r)
    {W : Set (OnePoint ℂ)} (hW : IsOpen W) (hout : Wᶜ.Nontrivial)
    (hWinv : ∀ g, ∀ x ∈ W, moebiusAtInfinity (ρ g) x ∈ W) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ W) :
    HasSmallSegments (SimpleGraph.mulCayley S).dist
      (fun g => moebiusAtInfinity (ρ g) (z : OnePoint ℂ)) := by
  have hinv' : ∀ γ ∈ ρ.range, ∀ y ∈ Λ, moebiusAtInfinity γ y ∈ Λ := by
    rintro _ ⟨g, rfl⟩; exact hinv g
  obtain ⟨X, hX⟩ := exists_isGeometricallyFiniteOn hΛ hinv' h
  -- the cusps in the set
  set X' := X ∩ Λ
  have hX' : IsGeometricallyFiniteOn ρ.range Λ X' := by
    refine ⟨hX.finite.inter_of_left _, fun x hx => hX.isBoundedParabolicPoint x hx.1,
      fun y hy => (hX.radial_or_cusp y hy).imp id ?_⟩
    rintro ⟨x, hx, γ, hγ, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, γ, hγ, rfl⟩
    have := hinv' _ (inv_mem hγ) _ hy
    rwa [moebiusAtInfinity_inv_apply] at this
  exact hasSmallSegments_of_isGeometricallyFiniteOn hS hfin ρ hker hX' hΛ hinv hnt
    (fun x hx => hstab x hx.2 (hX.isBoundedParabolicPoint x hx.1)) hW hout hWinv hz

variable {W : Set (OnePoint ℂ)} {z : OnePoint ℂ}

/-- Modulo the stabiliser of a bounded parabolic point the orbit stays away from it. -/
theorem exists_isCompact_stabiliser_cover [DiscreteTopology ρ.range] {x : OnePoint ℂ}
    (hbp : IsBoundedParabolicPoint ρ.range Λ x) (hx : x ∈ Λ)
    (hinv : ∀ g, ∀ y ∈ Λ, moebiusAtInfinity (ρ g) y ∈ Λ) (hW : IsOpen W) (hout : Wᶜ.Nontrivial)
    (hWinv : ∀ g, ∀ y ∈ W, moebiusAtInfinity (ρ g) y ∈ W) (hdisj : Disjoint W Λ) (hz : z ∈ W) :
    ∃ K : Set (OnePoint ℂ), IsCompact K ∧ x ∉ K ∧ ∀ g, ∃ p,
      moebiusAtInfinity (ρ p) x = x ∧ moebiusAtInfinity (ρ (p * g)) z ∈ K := by
  obtain ⟨⟨τ, hτ, hpar, hfix⟩, K₀, hK₀, hxK₀, hcov⟩ := hbp
  set T := (fun g => moebiusAtInfinity (ρ g) z) '' {g | moebiusAtInfinity (ρ g) x ∈ K₀}
  have hxz : x ≠ z := fun e => hdisj.notMem_of_mem_left (e ▸ hz : x ∈ W) hx
  have hWiff : ∀ γ ∈ ρ.range, ∀ y, moebiusAtInfinity γ y ∈ W ↔ y ∈ W := by
    rintro _ ⟨g, rfl⟩ y
    refine ⟨fun hy => ?_, hWinv g y⟩
    have := hWinv g⁻¹ _ hy
    rwa [map_inv, moebiusAtInfinity_inv_apply] at this
  have hxT : x ∉ closure T := fun hcl => by
    have : FirstCountableTopology (OnePoint ℂ) := ⟨OnePoint.isCountablyGenerated_nhds⟩
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hcl
    choose g hg hgu using hu
    rcases exists_mem_forall_eq_or_tendsto (Γ := ρ.range) (g := fun n => ρ (g n))
      (fun n => ⟨g n, rfl⟩) with ⟨γ, hγ, φ, hφ, hc⟩ | hesc
    · have he : moebiusAtInfinity γ z = x := tendsto_nhds_unique tendsto_const_nhds
        ((hux.comp hφ.tendsto_atTop).congr fun n => by simp [← hgu, hc n])
      exact hdisj.notMem_of_mem_left (he ▸ (hWiff γ hγ z).2 hz : x ∈ W) hx
    · obtain ⟨φ, hφ, c, d, hcd, -⟩ := exists_collapsesTo hesc
      replace hcd : CollapsesTo (fun n => ρ (g (φ n))) c d := hcd
      have hcx : c = x := tendsto_nhds_unique
        (hcd.tendsto_apply fun e => hcd.repelling_notMem hW hout
          (fun n => hWiff _ ⟨_, rfl⟩) (e ▸ hz))
        ((hux.comp hφ.tendsto_atTop).congr fun n => (hgu (φ n)).symm)
      by_cases hxd : x = d
      · -- `x` would be radial
        obtain ⟨k, hk, ψ, hψ, hlim⟩ := hK₀.tendsto_subseq fun n => hg (φ n)
        have hrad : IsRadialPoint ρ.range x :=
          ⟨fun n => ρ (g (φ (ψ n))), k, x, fun e => hxK₀ (e ▸ hk), fun n => ⟨_, rfl⟩, hlim,
            fun y hy => hcx ▸ (hcd.tendsto_apply (fun e => hy (e.trans hxd.symm))).comp
              hψ.tendsto_atTop⟩
        obtain ⟨δ, hδ, hmem⟩ := exists_mem_shallowPoints hτ hpar hfix
        exact (hrad.moebius_mem hδ).notMem_shallowPoints hmem
      · exact hxK₀ (hK₀.isClosed.mem_of_tendsto (hcx ▸ hcd.tendsto_apply hxd)
          (Eventually.of_forall fun n => hg (φ n)))
  refine ⟨insert z (closure T), isClosed_closure.isCompact.insert z,
    fun h => h.elim hxz hxT, fun g => ?_⟩
  by_cases hgx : moebiusAtInfinity (ρ g) x = x
  · refine ⟨g⁻¹, ?_, Or.inl ?_⟩
    · conv_lhs => rw [← hgx]
      rw [map_inv, moebiusAtInfinity_inv_apply]
    · rw [inv_mul_cancel, map_one, moebiusAtInfinity_one]
  · obtain ⟨_, ⟨p, rfl⟩, hpx, hpK⟩ := hcov _ (hinv g x hx) hgx
    refine ⟨p, hpx, Or.inr (subset_closure ⟨p * g, ?_, rfl⟩)⟩
    rwa [mem_ofPred_eq, map_mul, moebiusAtInfinity_mul]

/-- **The limit points**: radial points are conical and bounded parabolic points parabolic for
the orbit, the latter with one limit in a second representation in which their stabiliser is
parabolic. -/
theorem isConicalLimit_or_isParabolicLimit [DiscreteTopology ρ.range]
    (hinv : ∀ g, ∀ y ∈ Λ, moebiusAtInfinity (ρ g) y ∈ Λ)
    (h : ∀ x ∈ Λ, IsRadialPoint ρ.range x ∨ IsBoundedParabolicPoint ρ.range Λ x)
    (hstab : ∀ x ∈ Λ, IsBoundedParabolicPoint ρ.range Λ x → ∃ τ : G,
      (ρ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity (ρ τ) x = x ∧
        (ρ' τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ ∃ R : Set G, R.Finite ∧
          ∀ k, moebiusAtInfinity (ρ k) x = x → ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r)
    (hW : IsOpen W) (hout : Wᶜ.Nontrivial) (hWinv : ∀ g, ∀ y ∈ W, moebiusAtInfinity (ρ g) y ∈ W)
    (hdisj : Disjoint W Λ) (hz : z ∈ W) (z' : OnePoint ℂ) {x : OnePoint ℂ} (hx : x ∈ Λ) :
    IsConicalLimit (fun g => moebiusAtInfinity (ρ g)) (fun g => moebiusAtInfinity (ρ g) z) x ∨
      IsParabolicLimit (fun g => moebiusAtInfinity (ρ g)) (fun g => moebiusAtInfinity (ρ g) z)
        (fun g => moebiusAtInfinity (ρ' g) z') x := by
  rcases h x hx with ⟨γ, a, b, hab, hγ, hxa, hyb⟩ | hbp
  · choose c hc using hγ
    refine Or.inl ⟨c, a, b, hab, by simpa only [hc] using hxa, fun g => ?_⟩
    simp only [map_mul, hc, moebiusAtInfinity_mul]
    exact hyb _ fun e => hdisj.notMem_of_mem_left (e ▸ hWinv g z hz : x ∈ W) hx
  · obtain ⟨τ, hpar, hfix, hpar', R, hR, hRstab⟩ := hstab x hx hbp
    obtain ⟨y, hy⟩ : ∃ y, moebiusAtInfinity (ρ' τ) y = y := by
      obtain ⟨k, hk⟩ := Hyperbolic.exists_conj_apply_zero_one_eq_zero (ρ' τ)
      have hd : (k⁻¹ * ρ' τ * k) 1 1 ≠ 0 := fun e => by
        have := (k⁻¹ * ρ' τ * k).det_coe
        rw [Matrix.det_fin_two, hk, e] at this
        simp at this
      refine ⟨moebiusAtInfinity k ((0 : ℂ) : OnePoint ℂ), ?_⟩
      rw [← moebiusAtInfinity_mul, show ρ' τ * k = k * (k⁻¹ * ρ' τ * k) by group,
        moebiusAtInfinity_mul, moebiusAtInfinity_zero_eq, hk, spherePoint, if_neg hd, zero_div]
    obtain ⟨K, hK, hxK, hcov⟩ := exists_isCompact_stabiliser_cover hbp hx hinv hW hout hWinv
      hdisj hz
    let P : Subgroup G :=
      { carrier := {p | moebiusAtInfinity (ρ p) x = x}
        one_mem' := by simp [moebiusAtInfinity_one]
        mul_mem' := fun {p q} hp hq => by
          simp only [mem_ofPred_eq] at hp hq ⊢
          rw [map_mul, moebiusAtInfinity_mul, hq, hp]
        inv_mem' := fun {p} hp => by
          simp only [mem_ofPred_eq] at hp ⊢
          conv_lhs => rw [← hp]
          rw [map_inv, moebiusAtInfinity_inv_apply] }
    refine Or.inr ⟨P, K, y, hK, hxK, fun p hp => hp, hcov, fun p hp hesc g => ?_⟩
    choose m r hr hpm using fun n => hRstab (p n) (hp n)
    have hm : Tendsto m atTop cofinite := le_cofinite_iff_eventually_ne.2 fun c => by
      rw [eventually_map]
      filter_upwards [hesc.eventually (hR.image (τ ^ c * ·)).eventually_cofinite_notMem]
        with n hn e
      exact hn ⟨r n, hr n, by rw [hpm n, e]⟩
    have key : ∀ (σ : G →* SL(2, ℂ)) (x' w : OnePoint ℂ),
        (σ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → moebiusAtInfinity (σ τ) x' = x' →
        Tendsto (fun n => moebiusAtInfinity (σ (p n * g)) w) atTop (𝓝 x') := by
      intro σ x' w hp' hf'
      refine tendsto_def.2 fun V hV => ?_
      have hall : ∀ᶠ k : ℤ in cofinite, ∀ s ∈ R,
          moebiusAtInfinity (σ τ ^ k) (moebiusAtInfinity (σ (s * g)) w) ∈ V :=
        hR.eventually_all.2 fun s _ => (tendsto_zpow_cofinite hp' hf' _).eventually_mem hV
      filter_upwards [hm.eventually hall] with n hn
      have := hn (r n) (hr n)
      rwa [← moebiusAtInfinity_mul, ← map_zpow, ← map_mul, ← mul_assoc, ← hpm n] at this
    exact ⟨key ρ x z hpar hfix, key ρ' y z' hpar' hy⟩

/-- The limit points of the orbit lie in a closed invariant set with two points. -/
theorem limitPoints_orbit_subset [DiscreteTopology ρ.range] (hker : {g | ρ g = 1}.Finite)
    (hΛ : IsClosed Λ) (hinv : ∀ g, ∀ y ∈ Λ, moebiusAtInfinity (ρ g) y ∈ Λ) (hnt : Λ.Nontrivial)
    (hW : IsOpen W) (hout : Wᶜ.Nontrivial) (hWinv : ∀ g, ∀ y ∈ W, moebiusAtInfinity (ρ g) y ∈ W)
    (hz : z ∈ W) : limitPoints (fun g => moebiusAtInfinity (ρ g) z) ⊆ Λ := by
  rintro x ⟨a, ha, hax⟩
  obtain ⟨φ, hφ, c, d, hcd, -⟩ := exists_collapsesTo (tendsto_cocompact_of_finite_ker hker ha)
  replace hcd : CollapsesTo (fun n => ρ (a (φ n))) c d := hcd
  have hd : d ∉ W := hcd.repelling_notMem hW hout fun n y => by
    refine ⟨fun hy => ?_, hWinv _ y⟩
    have := hWinv (a (φ n))⁻¹ _ hy
    rwa [map_inv, moebiusAtInfinity_inv_apply] at this
  rw [tendsto_nhds_unique (hax.comp hφ.tendsto_atTop) (hcd.tendsto_apply fun e => hd (e ▸ hz))]
  obtain ⟨y, hy, hyd⟩ := hnt.exists_ne d
  exact hΛ.mem_of_tendsto (hcd.tendsto_apply hyd) (Eventually.of_forall fun n => hinv _ y hy)

end Kleinian.Jordan

end
