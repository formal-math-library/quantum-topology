/-
Stabilisers of representations whose infinitesimal centraliser is the centre.
-/
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Canon.Lemmas.Goldman.Symplectic.Slice
import Mathlib.Topology.DiscreteSubset

/-!
# Stabilisers of conjugation on representations

For a compact connected Lie group `G` the infinitesimal centraliser of a representation is the
centre exactly when the stabiliser is finite modulo the centre of `G`, and then the elements near
`1` of the stabiliser are central.

## Main results

* `Goldman.oneParameter_mem_center_iff`: a central generator gives central elements.
* `Goldman.eventually_mem_center_of_conjHom_eq`: the stabiliser is central near `1`.
* `Goldman.mem_minimal_iff_finite_stabiliser`: finiteness modulo the centre.
-/

open Filter Function NormedSpace Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G] {π : Type*} [Group π]

omit [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G]
  [ConnectedSpace G] in
/-- An element fixes a representation exactly when it commutes with all its values. -/
theorem conjHom_eq_self_iff {k : G} {φ : π →* G} :
    conjHom k φ = φ ↔ ∀ γ, Commute k (φ γ) :=
  ⟨fun h γ => mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h γ),
    fun h => MonoidHom.ext fun γ => mul_inv_eq_iff_eq_mul.2 (h γ)⟩

/-- The one-parameter subgroup of a vector lies in the centre exactly when the vector is
central. -/
theorem oneParameter_mem_center_iff {v : E} {γ : ℝ → G} (h0 : γ 0 = 1)
    (hγ : ∀ w t, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w)
      (-structureForm 𝓘(ℝ, E) G v (chartAd 𝓘(ℝ, E) (γ t) w)) t) :
    (∀ t, γ t ∈ Subgroup.center G) ↔ v ∈ centerSubmodule 𝓘(ℝ, E) G := by
  simp only [mem_center_iff_chartAd_eq_id (E := E)]
  exact chartAd_oneParameter_eq_id_iff h0 hγ

variable {φ : π →* G}

/-- **The stabiliser is central near `1`.** -/
theorem eventually_mem_center_of_conjHom_eq
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    ∀ᶠ k in 𝓝 (1 : G), conjHom k φ = φ → k ∈ Subgroup.center G := by
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let S : Subgroup G := Subgroup.centralizer (range φ)
  have hS : ∀ k, k ∈ S ↔ conjHom k φ = φ := fun k => by
    rw [Subgroup.mem_centralizer_iff, conjHom_eq_self_iff, forall_mem_range]
    exact forall_congr' fun a => eq_comm
  have hSc : IsClosed (S : Set G) := Set.isClosed_centralizer _
  have hcl : IsClosed ((S.toSubmonoid.map ι : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
      Set (Matrix (Fin n) (Fin n) ℂ)) := (hSc.isCompact.image hι).isClosed
  have hmi : ∀ y ∈ S.toSubmonoid.map ι, ∃ z ∈ S.toSubmonoid.map ι, y * z = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨ι g⁻¹, ⟨g⁻¹, S.inv_mem hg, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  obtain ⟨𝔥, h𝔥⟩ := Gauge.exists_submodule_lieAlgebra hcl
  obtain ⟨log, hmem, -, -, hexp, -⟩ := Gauge.exists_log hcl hmi 𝔥 h𝔥
  filter_upwards [(map_one ι ▸ hι.tendsto 1).eventually hexp] with k hk hfix
  have hsub : Gauge.lieAlgebra (S.toSubmonoid.map ι) ⊆ Gauge.lieAlgebra (MonoidHom.mrange ι) :=
    fun X hX t => by
      obtain ⟨g, -, hg⟩ := hX t
      exact ⟨g, hg⟩
  obtain ⟨v, hv⟩ : log (ι k) ∈ range (repDeriv (E := E) ι) := by
    rw [range_repDeriv hι hinj]
    exact hsub ((h𝔥 _).1 (hmem _))
  obtain ⟨γ, hγ, -, h0, -, hcomm, hder⟩ := exists_oneParameter_of_injective hι hinj v
  have hmemS : ∀ t, γ t ∈ S := fun t => by
    obtain ⟨g, hgS, hg⟩ := (h𝔥 _).1 (hmem (ι k)) t
    have e : g = γ t := hinj (hg.trans (by rw [hγ, hv]))
    exact e ▸ hgS
  have hvc : v ∈ centerSubmodule 𝓘(ℝ, E) G :=
    mem_center_of_forall_fixed hφ fun a =>
      (hcomm (φ a)).2 fun t => ((conjHom_eq_self_iff.1 ((hS _).1 (hmemS t))) a).symm
  have hk1 : γ 1 = k := hinj <| by rw [hγ, one_smul, hv, hk ⟨k, (hS k).2 hfix, rfl⟩]
  exact hk1 ▸ (oneParameter_mem_center_iff h0 hder).2 hvc 1

/-- **The criterion of finite stabilisers**: the infinitesimal centraliser of a representation is
the centre exactly when its stabiliser is finite modulo the centre. -/
theorem mem_minimal_iff_finite_stabiliser (φ : π →* G) :
    φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π ↔
      ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' {h | conjHom h φ = φ}).Finite := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set s := (QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' {h | conjHom h φ = φ}
  have hclosed : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  refine ⟨fun hφ => ?_, fun hfin X => ⟨fun hX => ?_, fun hX a => ?_⟩⟩
  · have hS : IsClosed {h : G | conjHom h φ = φ} := by
      simp only [conjHom_eq_self_iff, ofPred_forall, commute_iff_eq]
      exact isClosed_iInter fun a =>
        isClosed_eq (continuous_mul_const (φ a)) (continuous_const_mul (φ a))
    refine (hS.isCompact.image QuotientGroup.continuous_mk).finite (isDiscrete_iff_forall_mem_exists_isOpen.2 ?_)
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨U, hU, hUo, h1⟩ := mem_nhds_iff.1 (eventually_mem_center_of_conjHom_eq hφ)
    refine ⟨QuotientGroup.mk '' ((h * ·) '' U), QuotientGroup.isOpenMap_coe _
      ((Homeomorph.mulLeft h).isOpenMap _ hUo), Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, h', hh', he⟩
      have hz : h'⁻¹ * (h * u) ∈ Subgroup.center G := QuotientGroup.eq.1 he
      have hu' : conjHom u φ = φ := conjHom_eq_self_iff.2 fun a => by
        have e : u = h⁻¹ * h' * (h'⁻¹ * (h * u)) := by group
        rw [e]
        exact ((conjHom_eq_self_iff.1 hh a).inv_left.mul_left (conjHom_eq_self_iff.1 hh' a)).mul_left
          (Subgroup.mem_center_iff.1 hz (φ a)).symm
      refine mem_singleton_iff.2 (QuotientGroup.eq.2 ?_)
      rw [mul_inv_rev, inv_mul_cancel_right]
      exact inv_mem (hU hu hu')
    · rintro _ rfl
      exact ⟨⟨h, ⟨1, h1, mul_one h⟩, rfl⟩, h, hh, rfl⟩
  · obtain ⟨γ, hγc, h0, -, hcomm, -⟩ := exists_oneParameter (G := G) (@id E X)
    have hin : ∀ t, (γ t : G ⧸ Subgroup.center G) ∈ s := fun t =>
      ⟨γ t, conjHom_eq_self_iff.2 fun a =>
        ((hcomm (φ a)).1 ((adRepresentation_apply (φ a) X).symm.trans (hX a)) t).symm, rfl⟩
    have : Finite s := hfin.to_subtype
    have : IsClosed ((Subgroup.center G : Subgroup G) : Set G) := hclosed
    refine fun k => (adRepresentation_apply k X).trans ((hcomm k).2 fun t => ?_)
    have he := PreconnectedSpace.constant (f := fun t => (⟨_, hin t⟩ : s)) inferInstance
      ((QuotientGroup.continuous_mk.comp hγc).subtype_mk _) (x := 0) (y := t)
    have he' : ((γ 0 : G) : G ⧸ Subgroup.center G) = γ t := congrArg Subtype.val he
    exact Subgroup.mem_center_iff.1 (by simpa [h0] using QuotientGroup.eq.1 he') k
  · exact hX (φ a)

end Goldman
