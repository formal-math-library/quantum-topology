/-
The based transform between connections with the same holonomy depends smoothly on them.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Holonomy

/-!
# Division by based transforms

Two connections with values in the Lie algebra of a compact group of unitary elements and with the
same transport at `T` differ by exactly one transform with values in the group that is one at zero,
and this transform depends smoothly on the two connections.

## Main results

* `LoopGauge.eq_of_act_eq`: uniqueness.
* `LoopGauge.exists_smooth_division`: the smooth division.
-/

open Filter Function Topology NormedSpace SobolevCircle Set
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ} {hs : 1 / 2 < s}

/-- The inverse transform. -/
theorem act_star_act {u : Vec A s} (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A)
    (a : Vec A (s - 1)) : act T hs (Vec.map (starMap A) u) (act T hs u a) = a := by
  rw [← act_mul hu, star_mul_eq_one hu, act_one]

/-- Transforms that are one at zero and agree on one connection are equal. -/
theorem eq_of_act_eq {u v : Vec A s} (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A)
    (hv : ∀ x : AddCircle T, Vec.vals hs v x ∈ unitary A)
    (hu0 : Vec.vals hs u (0 : AddCircle T) = 1) (hv0 : Vec.vals hs v (0 : AddCircle T) = 1)
    {a : Vec A (s - 1)} (ha : Vec.map (starMap A) a = -a)
    (h : act T hs u a = act T hs v a) : u = v := by
  set w := Vec.bilin (mulMap A) hs (abs_self_le hs) (Vec.map (starMap A) v) u with hw_def
  have hw : w = Vec.const T 1 := by
    refine eq_one_of_act_eq (T := T) (hs := hs) (fun x => ?_) ?_ ha ?_
    · rw [hw_def, vals_mul]
      exact mul_mem (by simpa using Unitary.star_mem (hv x)) (hu x)
    · simp [hw_def, hu0, hv0]
    · rw [hw_def, act_mul hu, h, act_star_act hv]
  refine Vec.ext_vals (T := T) hs fun x => ?_
  have hx : star (Vec.vals hs v x) * Vec.vals hs u x = 1 := by
    simpa [hw_def] using congrArg (fun z => Vec.vals (T := T) hs z x) hw
  calc Vec.vals hs u x = Vec.vals hs v x * (star (Vec.vals hs v x) * Vec.vals hs u x) := by
        rw [← mul_assoc, (Unitary.mem_iff.1 (hv x)).2, one_mul]
    _ = Vec.vals hs v x := by rw [hx, mul_one]

variable {𝔤 : Submodule ℝ A} {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {ι : G →* A}

variable (T) in
/-- The pairs of connections with the same transport at `T`. -/
def sameHolonomy (hs : 1 / 2 < s) (𝔤 : Submodule ℝ A) : Set (Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1)) :=
  {p | transport T hs (Vec.map 𝔤.subtypeL p.1) T = transport T hs (Vec.map 𝔤.subtypeL p.2) T}

variable (T) in
/-- A based transform with values in the group takes the first connection to the second. -/
def IsBasedTransform (ι : G →* A) (hs : 1 / 2 < s) (p : Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1))
    (u : Vec A s) : Prop :=
  (∀ x : AddCircle T, Vec.vals hs u x ∈ Set.range ι) ∧ Vec.vals hs u (0 : AddCircle T) = 1 ∧
    act T hs u (Vec.map 𝔤.subtypeL p.1) = Vec.map 𝔤.subtypeL p.2

omit [TopologicalSpace G] [CompactSpace G] in
/-- There is at most one. -/
theorem IsBasedTransform.eq (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    {p : Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1)} {u v : Vec A s} (h : IsBasedTransform T ι hs p u)
    (h' : IsBasedTransform T ι hs p v) : u = v := by
  have hun : ∀ {w : Vec A s}, IsBasedTransform T ι hs p w →
      ∀ x : AddCircle T, Vec.vals hs w x ∈ unitary A := fun hw x => by
    obtain ⟨g, hg⟩ := hw.1 x
    exact hg ▸ hu g
  exact eq_of_act_eq (hun h) (hun h') h.2.1 h'.2.1 (map_star_subtype hu h𝔤 _)
    (h.2.2.trans h'.2.2.symm)

/-- Near a pair with a given transform the transforms are given by a smooth formula. -/
theorem exists_division_nhds (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    {p₀ : Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1)} {u₀ : Vec A s}
    (h₀ : IsBasedTransform T ι hs p₀ u₀) :
    ∃ (O : Set (Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1))) (D : _ → Vec A s), IsOpen O ∧ p₀ ∈ O ∧
      ContDiffOn ℝ ∞ D O ∧ ∀ p ∈ O ∩ sameHolonomy T hs 𝔤, IsBasedTransform T ι hs p (D p) := by
  obtain ⟨Ψ, W, V, X, hW, ha₀, hV, hX, -, hX0, hall, -⟩ :=
    exists_slice (T := T) hι hinj hu h𝔤 hs p₀.1
  obtain ⟨U, L, -, -, -, -, -, hlog⟩ := exists_groupLog hι hinj h𝔤
  obtain ⟨N, hNO, hN, h0N⟩ := mem_nhds_iff.1 hlog
  have hu₀ : ∀ x : AddCircle T, Vec.vals hs u₀ x ∈ unitary A := fun x => by
    obtain ⟨g, hg⟩ := h₀.1 x
    exact hg ▸ hu g
  set u' := Vec.map (starMap A) u₀ with hu'_def
  have hu'r : ∀ x : AddCircle T, Vec.vals hs u' x ∈ Set.range ι := fun x => by
    obtain ⟨g, hg⟩ := h₀.1 x
    exact ⟨g⁻¹, by simp [hu'_def, ← hg, star_apply_eq_inv hu]⟩
  let β : Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1) → Vec 𝔤 (s - 1) := fun p =>
    Vec.map (WittenVolume.proj 𝔤) (act T hs u' (Vec.map 𝔤.subtypeL p.2))
  have hβ : ContDiff ℝ ∞ β := (Vec.map _).contDiff.comp
    ((contDiff_act (T := T) hs).comp
      (contDiff_const.prodMk ((Vec.map _).contDiff.comp contDiff_snd)))
  have hβ₀ : β p₀ = p₀.1 := by
    simp only [β, ← h₀.2.2, hu'_def, act_star_act hu₀, Vec.map_map]
    exact Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) _
  set W' := W ∩ X ⁻¹' N with hW'_def
  have hW' : IsOpen W' := hX.continuousOn.isOpen_inter_preimage hW hN
  have ha₀' : p₀.1 ∈ W' := ⟨ha₀, show X p₀.1 ∈ N by rwa [hX0]⟩
  let E : Vec 𝔤 (s - 1) → Vec A s := fun a => expVec T hs (Vec.map 𝔤.subtypeL (V a))
  have hE : ContDiffOn ℝ ∞ E W :=
    (contDiff_expVec (T := T) hs).comp_contDiffOn ((Vec.map _).contDiff.comp_contDiffOn hV)
  set O := Prod.fst ⁻¹' W' ∩ β ⁻¹' W' with hO_def
  let mul : Vec A s →L[ℝ] Vec A s →L[ℝ] Vec A s := Vec.bilin (mulMap A) hs (abs_self_le hs)
  refine ⟨O, fun p => mul u₀ (mul (E (β p)) (Vec.map (starMap A) (E p.1))),
    (hW'.preimage continuous_fst).inter (hW'.preimage hβ.continuous), ⟨ha₀', by
      rw [mem_preimage, hβ₀]; exact ha₀'⟩, ?_, ?_⟩
  · have h₁ : ContDiffOn ℝ ∞ (fun p => E (β p)) O :=
      hE.comp hβ.contDiffOn fun p hp => hp.2.1
    have h₂ : ContDiffOn ℝ ∞ (fun p : Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1) =>
        Vec.map (starMap A) (E p.1)) O :=
      (Vec.map _).contDiff.comp_contDiffOn (hE.comp contDiff_fst.contDiffOn fun p hp => hp.1.1)
    exact (mul u₀).contDiff.comp_contDiffOn
      ((mul.contDiff.comp_contDiffOn h₁).clm_apply h₂)
  rintro p ⟨hp, hsame⟩
  have hEr : ∀ a x, Vec.vals (T := T) hs (E a) x ∈ Set.range ι := fun a x =>
    expVec_subtype_mem_range h𝔤 hs (V a) x
  have hEu : ∀ a x, Vec.vals (T := T) hs (E a) x ∈ unitary A := fun a x => by
    obtain ⟨g, hg⟩ := hEr a x
    exact hg ▸ hu g
  have hTz : ((T : ℝ) : AddCircle T) = 0 := AddCircle.coe_period T
  have hexp0 : exp (-((0 : 𝔤) : A)) = 1 := by simp
  have hβp : Vec.map 𝔤.subtypeL (β p) = act T hs u' (Vec.map 𝔤.subtypeL p.2) :=
    map_subtype_proj_act hι hinj hu h𝔤 hu'r _
  have hu'u : ∀ x : AddCircle T, Vec.vals hs u' x ∈ unitary A := fun x => by
    obtain ⟨g, hg⟩ := hu'r x
    exact hg ▸ hu g
  have hT' : transport T hs (Vec.map 𝔤.subtypeL (β p)) T =
      transport T hs (Vec.map 𝔤.subtypeL p.1) T := by
    rw [hβp, transport_act hu'u (map_star_subtype hu h𝔤 _), hTz,
      show Vec.vals hs u' (0 : AddCircle T) = 1 by simp [hu'_def, h₀.2.1], star_one, one_mul,
      mul_one]
    exact hsame.symm
  have hX' : X (β p) = X p.1 := by
    have h := hT'
    rw [(hall _ hp.2.1).2.2 T ⟨hT.out.le, le_rfl⟩, (hall _ hp.1.1).2.2 T ⟨hT.out.le, le_rfl⟩, hTz,
      (hall _ hp.2.1).1, (hall _ hp.1.1).1, hexp0, mul_one, mul_one,
      step_eq_one (by linarith [hT.out]), one_smul, one_smul] at h
    have h' := congrArg (· * star (transport T hs (Vec.map 𝔤.subtypeL p₀.1) T)) h
    simp only [mul_assoc, (Unitary.mem_iff.1 (transport_mem_unitary _ _ _)).2, mul_one] at h'
    rw [← (hNO hp.2.2).2, h', (hNO hp.1.2).2]
  have hkey : act T hs (mul (E (β p)) (Vec.map (starMap A) (E p.1))) (Vec.map 𝔤.subtypeL p.1) =
      Vec.map 𝔤.subtypeL (β p) := by
    conv_lhs => rw [← (hall _ hp.1.1).2.1]
    rw [act_mul (fun x => by simpa using Unitary.star_mem (hEu p.1 x)), act_star_act (hEu p.1),
      ← hX', (hall _ hp.2.1).2.1]
  have hr : ∀ x : AddCircle T,
      Vec.vals hs (mul (E (β p)) (Vec.map (starMap A) (E p.1))) x ∈ Set.range ι := fun x => by
    obtain ⟨g, hg⟩ := hEr (β p) x
    obtain ⟨k, hk⟩ := hEr p.1 x
    exact ⟨g * k⁻¹, by simp [mul, ← hg, ← hk, map_mul, star_apply_eq_inv hu]⟩
  refine ⟨fun x => ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := h₀.1 x
    obtain ⟨k, hk⟩ := hr x
    exact ⟨g * k, by rw [map_mul, hg, hk]; exact (vals_mul ..).symm⟩
  · simp [mul, E, h₀.2.1, (hall _ hp.1.1).1, (hall _ hp.2.1).1]
  · rw [act_mul (fun x => by obtain ⟨g, hg⟩ := hr x; exact hg ▸ hu g), hkey, hβp, hu'_def]
    conv_lhs => rw [← act_mul (fun x => by simpa using Unitary.star_mem (hu₀ x)),
      mul_star_eq_one hu₀, act_one]

/-- **Smooth division.** -/
theorem exists_smooth_division (hι : Continuous ι) (hinj : Injective ι)
    (hu : ∀ g, ι g ∈ unitary A) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (hs : 1 / 2 < s) :
    ∃ D : Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1) → Vec A s, ContDiffOn ℝ ∞ D (sameHolonomy T hs 𝔤) ∧
      ∀ p ∈ sameHolonomy T hs 𝔤, IsBasedTransform T ι hs p (D p) := by
  classical
  have hex : ∀ p ∈ sameHolonomy T hs 𝔤, ∃ u, IsBasedTransform T ι hs p u := fun p hp =>
    exists_act_eq_of_transport_eq hι hu h𝔤 hs hp
  choose D hD using hex
  refine ⟨fun p => if hp : p ∈ sameHolonomy T hs 𝔤 then D p hp else 0, fun p hp => ?_,
    fun p hp => by simp only [dif_pos hp]; exact hD p hp⟩
  obtain ⟨O, E, hO, hpO, hE, hEp⟩ := exists_division_nhds hι hinj hu h𝔤 (hD p hp)
  refine ((hE.contDiffAt (hO.mem_nhds hpO)).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO)]
      with q hq hqO
    rw [dif_pos hq]
    exact (hD q hq).eq hu h𝔤 (hEp q ⟨hqO, hq⟩)
  · rw [dif_pos hp]
    exact (hD p hp).eq hu h𝔤 (hEp p ⟨hpO, hp⟩)

end LoopGauge
