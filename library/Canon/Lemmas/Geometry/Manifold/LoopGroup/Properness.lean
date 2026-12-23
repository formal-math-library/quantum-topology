/-
Based loops act freely and properly on connections.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.LieAction
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The action of based loops on connections

For a compact group of unitary elements with Lie algebra `𝔤` the map `(u, a) ↦ (u • a, a)`, for
loops `u` with values in the group that are one at zero, is a closed embedding onto the pairs of
connections with the same holonomy.  So the action is free and proper and its orbits are the fibres
of the holonomy.

## Main results

* `LoopGauge.isClosed_sameHolonomy`: the pairs with the same holonomy form a closed set.
* `LoopGauge.isClosedEmbedding_actLie`: the embedding.
* `LoopGauge.isProperMap_actLie`: properness.
-/

open Filter Function Topology NormedSpace SobolevCircle Set
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ} {hs : 1 / 2 < s} {𝔤 : Submodule ℝ A}
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}

variable (T) in
/-- The loops with values in the group that are one at zero. -/
def basedLoops (ι : G →* A) (hs : 1 / 2 < s) : Set (Vec A s) :=
  {u | (∀ x : AddCircle T, Vec.vals hs u x ∈ range ι) ∧ Vec.vals hs u (0 : AddCircle T) = 1}

variable (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))

include hι hinj hu h𝔤

/-- The pairs with the same holonomy form a closed set. -/
theorem isClosed_sameHolonomy (hs : 1 / 2 < s) : IsClosed (sameHolonomy T hs 𝔤) := by
  have h : Continuous fun a : Vec 𝔤 (s - 1) => transport T hs (Vec.map 𝔤.subtypeL a) T :=
    (contDiff_transport hι hinj hu h𝔤 hs ⟨hT.out.le, le_rfl⟩).continuous
  exact isClosed_eq (h.comp continuous_fst) (h.comp continuous_snd)

/-- A based loop and a connection give a pair with the same holonomy. -/
theorem mk_actLie_mem_sameHolonomy {u : Vec A s} (h : u ∈ basedLoops T ι hs)
    (a : Vec 𝔤 (s - 1)) : (a, actLie T hs u a) ∈ sameHolonomy T hs 𝔤 := by
  show _ = _
  rw [transport_actLie_period hι hinj hu h𝔤 h.1, h.2, star_one, one_mul, mul_one]

/-- **The embedding.** -/
theorem isClosedEmbedding_actLie (hs : 1 / 2 < s) :
    IsClosedEmbedding fun p : basedLoops T ι hs × Vec 𝔤 (s - 1) =>
      (actLie T hs (p.1 : Vec A s) p.2, p.2) := by
  obtain ⟨D, hD, hDp⟩ := exists_smooth_division (T := T) hι hinj hu h𝔤 hs
  set f : basedLoops T ι hs × Vec 𝔤 (s - 1) → Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1) :=
    fun p => (actLie T hs (p.1 : Vec A s) p.2, p.2)
  have hf : Continuous f := ((contDiff_actLie (T := T) hs).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).prodMk continuous_snd
  let R : Set (Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1)) := Prod.swap ⁻¹' sameHolonomy T hs 𝔤
  have hR : IsClosed R := (isClosed_sameHolonomy hι hinj hu h𝔤 hs).preimage continuous_swap
  have hfR : ∀ p, f p ∈ R := fun p => mk_actLie_mem_sameHolonomy hι hinj hu h𝔤 p.1.2 p.2
  let g : R → basedLoops T ι hs × Vec 𝔤 (s - 1) := fun q =>
    (⟨D (q.1.2, q.1.1), (hDp _ q.2).1, (hDp _ q.2).2.1⟩, q.1.2)
  have hg : Continuous g := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (continuous_snd.comp continuous_subtype_val)
    exact hD.continuousOn.comp_continuous
      ((continuous_snd.comp continuous_subtype_val).prodMk
        (continuous_fst.comp continuous_subtype_val)) fun q => q.2
  have hgf : ∀ p, g ⟨f p, hfR p⟩ = p := fun p => by
    refine Prod.ext (Subtype.ext ?_) rfl
    refine (hDp _ (hfR p)).eq hu h𝔤 ⟨p.1.2.1, p.1.2.2, ?_⟩
    exact (map_subtype_actLie hι hinj hu h𝔤 p.1.2.1 p.2).symm
  have hfg : ∀ q : R, f (g q) = q.1 := fun q => by
    refine Prod.ext ?_ rfl
    refine (congrArg (Vec.map (WittenVolume.proj 𝔤)) (hDp _ q.2).2.2).trans ?_
    rw [Vec.map_map]
    exact Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) _
  let e : basedLoops T ι hs × Vec 𝔤 (s - 1) ≃ₜ R :=
    { toFun := fun p => ⟨f p, hfR p⟩
      invFun := g
      left_inv := hgf
      right_inv := fun q => Subtype.ext (hfg q)
      continuous_toFun := hf.subtype_mk _
      continuous_invFun := hg }
  exact hR.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

/-- **Properness.** -/
theorem isProperMap_actLie (hs : 1 / 2 < s) :
    IsProperMap fun p : basedLoops T ι hs × Vec 𝔤 (s - 1) =>
      (actLie T hs (p.1 : Vec A s) p.2, p.2) :=
  (isClosedEmbedding_actLie hι hinj hu h𝔤 hs).isProperMap

end LoopGauge
