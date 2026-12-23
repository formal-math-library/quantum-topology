/-
The gauge action on connections with values in the Lie algebra.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Division

/-!
# The gauge action on connections with values in the Lie algebra

For a compact group of unitary elements with Lie algebra `𝔤` the loops with values in the group act
on the connections with values in `𝔤`; the holonomy at `T` is conjugated by the value at zero, and
over a section of the holonomy every connection has a based transform that brings it to the section,
depending smoothly on it.

## Main definitions

* `LoopGauge.actLie`: the action.

## Main results

* `LoopGauge.transport_actLie`: equivariance of the transport.
* `LoopGauge.hasDerivAt_actLie_expVec`: the infinitesimal action.
* `LoopGauge.exists_gauge_section`: smooth local gauges.
-/

open Filter Function Topology NormedSpace SobolevCircle Set
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ} {hs : 1 / 2 < s} {𝔤 : Submodule ℝ A}

variable (T) in
/-- The action on connections with values in `𝔤`. -/
def actLie (hs : 1 / 2 < s) (u : Vec A s) (a : Vec 𝔤 (s - 1)) : Vec 𝔤 (s - 1) :=
  Vec.map (WittenVolume.proj 𝔤) (act T hs u (Vec.map 𝔤.subtypeL a))

/-- The action is smooth. -/
theorem contDiff_actLie (hs : 1 / 2 < s) :
    ContDiff ℝ ∞ fun p : Vec A s × Vec 𝔤 (s - 1) => actLie T hs p.1 p.2 :=
  (Vec.map _).contDiff.comp ((contDiff_act (T := T) hs).comp
    (contDiff_fst.prodMk ((Vec.map _).contDiff.comp contDiff_snd)))

/-- The unit fixes all connections. -/
@[simp] theorem actLie_one (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) :
    actLie T hs (Vec.const T 1 : Vec A s) a = a := by
  rw [actLie, act_one, Vec.map_map]
  exact Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) _

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))

include hι hinj hu h𝔤

/-- Loops in the group act inside the connections with values in `𝔤`. -/
theorem map_subtype_actLie {u : Vec A s} (hur : ∀ x : AddCircle T, Vec.vals hs u x ∈ range ι)
    (a : Vec 𝔤 (s - 1)) :
    Vec.map 𝔤.subtypeL (actLie T hs u a) = act T hs u (Vec.map 𝔤.subtypeL a) :=
  map_subtype_proj_act hι hinj hu h𝔤 hur a

/-- The action is a group action. -/
theorem actLie_mul (u : Vec A s) {v : Vec A s}
    (hvr : ∀ x : AddCircle T, Vec.vals hs v x ∈ range ι) (a : Vec 𝔤 (s - 1)) :
    actLie T hs (Vec.bilin (mulMap A) hs (abs_self_le hs) u v) a =
      actLie T hs u (actLie T hs v a) := by
  rw [actLie, act_mul (fun x => by obtain ⟨g, hg⟩ := hvr x; exact hg ▸ hu g),
    ← map_subtype_actLie hι hinj hu h𝔤 hvr]
  rfl

/-- The transport is equivariant. -/
theorem transport_actLie {u : Vec A s} (hur : ∀ x : AddCircle T, Vec.vals hs u x ∈ range ι)
    (a : Vec 𝔤 (s - 1)) (t : ℝ) :
    transport T hs (Vec.map 𝔤.subtypeL (actLie T hs u a)) t =
      Vec.vals hs u (0 : AddCircle T) * transport T hs (Vec.map 𝔤.subtypeL a) t *
        star (Vec.vals hs u (t : AddCircle T)) := by
  rw [map_subtype_actLie hι hinj hu h𝔤 hur,
    transport_act (fun x => by obtain ⟨g, hg⟩ := hur x; exact hg ▸ hu g)
      (map_star_subtype hu h𝔤 a)]

/-- The holonomy is conjugated by the value at zero. -/
theorem transport_actLie_period {u : Vec A s}
    (hur : ∀ x : AddCircle T, Vec.vals hs u x ∈ range ι) (a : Vec 𝔤 (s - 1)) :
    transport T hs (Vec.map 𝔤.subtypeL (actLie T hs u a)) T =
      Vec.vals hs u (0 : AddCircle T) * transport T hs (Vec.map 𝔤.subtypeL a) T *
        star (Vec.vals hs u (0 : AddCircle T)) := by
  rw [transport_actLie hι hinj hu h𝔤 hur, AddCircle.coe_period]

omit hι hinj hu h𝔤 in
/-- The infinitesimal action. -/
theorem hasDerivAt_actLie_expVec (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) (v : Vec A s) :
    HasDerivAt (fun δ : ℝ => actLie T hs (expVec T hs (δ • v)) a)
      (Vec.map (WittenVolume.proj 𝔤) (infAct T hs (Vec.map 𝔤.subtypeL a) v)) 0 :=
  (Vec.map (WittenVolume.proj 𝔤)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_act_expVec (T := T) hs (Vec.map 𝔤.subtypeL a) v)

/-- **Smooth local gauges.** Near every connection the holonomy has a section `σ` and each
connection `a` is the transform of `σ` of its holonomy by a based loop depending smoothly on `a`. -/
theorem exists_gauge_section (hs : 1 / 2 < s) (a₀ : Vec 𝔤 (s - 1)) :
    ∃ (O : Set A) (σ : A → Vec 𝔤 (s - 1)) (g : Vec 𝔤 (s - 1) → Vec A s), IsOpen O ∧
      transport T hs (Vec.map 𝔤.subtypeL a₀) T ∈ O ∧ ContDiffOn ℝ ∞ σ O ∧
      ContDiffOn ℝ ∞ g {a | transport T hs (Vec.map 𝔤.subtypeL a) T ∈ O} ∧
      (∀ k, ι k ∈ O → transport T hs (Vec.map 𝔤.subtypeL (σ (ι k))) T = ι k) ∧
      ∀ a, transport T hs (Vec.map 𝔤.subtypeL a) T ∈ O →
        (∀ x : AddCircle T, Vec.vals hs (g a) x ∈ range ι) ∧
          Vec.vals hs (g a) (0 : AddCircle T) = 1 ∧
          actLie T hs (g a) (σ (transport T hs (Vec.map 𝔤.subtypeL a) T)) = a := by
  obtain ⟨O, σ, hO, h0, hσ, -, hsec⟩ :=
    exists_transport_section (T := T) hι hinj hu h𝔤 hs a₀
  obtain ⟨D, hD, hDp⟩ := exists_smooth_division (T := T) hι hinj hu h𝔤 hs
  let H : Vec 𝔤 (s - 1) → A := fun a => transport T hs (Vec.map 𝔤.subtypeL a) T
  have hH : ContDiff ℝ ∞ H := contDiff_transport hι hinj hu h𝔤 hs ⟨hT.out.le, le_rfl⟩
  have hmem : ∀ a, H a ∈ O → (σ (H a), a) ∈ sameHolonomy T hs 𝔤 := fun a ha => by
    obtain ⟨k, hk⟩ := transport_subtype_mem (T := T) hι hu h𝔤 hs a T
    simp only [H, sameHolonomy, mem_ofPred_eq, hk] at ha ⊢
    exact hsec k ha
  refine ⟨O, σ, fun a => D (σ (H a), a), hO, h0, hσ,
    hD.comp ((hσ.comp hH.contDiffOn fun a ha => ha).prodMk contDiffOn_id) hmem, hsec,
    fun a ha => ?_⟩
  obtain ⟨hr, h00, hact⟩ := hDp _ (hmem a ha)
  refine ⟨hr, h00, ?_⟩
  simp only [actLie, H] at hact ⊢
  rw [hact, Vec.map_map]
  exact Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) _

end LoopGauge
