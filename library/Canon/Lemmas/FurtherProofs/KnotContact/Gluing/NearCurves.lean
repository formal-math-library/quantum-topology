/-
Curves near a map of the half plane with cylinders at its ends are discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SameActions

/-!
# Curves near a map

A map of the half plane with marked points tends to cylinders at its real marked points and at
infinity.  A curve near it, with moved punctures and with the limits of the map there, is a disc
with these cylinders at its ends.

## Main definitions

* `KnotContact.Gluing.HasEndAt 𝒯 L R V T i x u`, `KnotContact.Gluing.HasEndAtTop 𝒯 L R V T i u`:
  maps that tend to a cylinder, and targets for which this cylinder has its action.

## Main results

* `KnotContact.Compactness.IsEndDisc.hasEndAt`,
  `KnotContact.Compactness.IsEndDisc.hasEndAtTop`: maps that are a disc near one of its ends.
* `KnotContact.Gluing.isEndDisc_of_motion`: curves near a map are discs.
-/

open Set Filter Topology Metric Bornology

namespace KnotContact.Gluing

open Compactness (Cylinders IsBoundedCurve IsConfined IsCurve IsEndDisc IsSetting Target
  HasCylinderEnds relDist)

variable {ν κ U : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν} {T T' : Target}
  {i c : ν} {e : κ → ν} {x : ℝ} {u f : ℂ → Phase}

/-- At the real point `x` the map `u` tends to a translate of the cylinder `i`, and near its values
the weight of `T` is that of a target for which this cylinder has its action. -/
structure HasEndAt (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ν) (T : Target) (i : ν)
    (x : ℝ) (u : ℂ → Phase) : Prop where
  exists_translate : ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (u z)
    (scaleFibre s (V.map i (z - x)))) (𝓝[upperHalf \ {(x : ℂ)}] (x : ℂ)) (𝓝 0)
  exists_target : ∃ T' ∈ 𝒯, (∃ f a, HasCylinderAt 𝒯 L R V i a f ∧
      Tendsto (T'.halfAction f a) (𝓝[>] 0) (𝓝 (V.action i))) ∧
    ∀ᶠ z in 𝓝[upperHalf \ {(x : ℂ)}] (x : ℂ), ∀ y, relDist y (u z) ≤ 1 / 2 →
      T.weight y = T'.weight y

/-- The same at infinity. -/
structure HasEndAtTop (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ν) (T : Target)
    (i : ν) (u : ℂ → Phase) : Prop where
  exists_translate : ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (u z) (scaleFibre s (V.map i z)))
    (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)
  exists_target : ∃ T' ∈ 𝒯, (∃ f, HasCylinderAtTop 𝒯 L R V i f ∧
      Tendsto (T'.halfAction f 0) atTop (𝓝 (V.action i))) ∧
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, ∀ y, relDist y (u z) ≤ 1 / 2 → T.weight y = T'.weight y

section Ends

variable [Finite κ] {b : κ → ℝ}

/-- A map that is a disc near its puncture `b j`, in affine coordinates and with scaled
covectors. -/
theorem _root_.KnotContact.Compactness.IsEndDisc.hasEndAt (hf : IsEndDisc T' L R V b c e f)
    (hV : IsSetting 𝒯 L R V) (hT' : T' ∈ 𝒯) (j : κ) {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hu : ∀ᶠ z in 𝓝[upperHalf \ {(x : ℂ)}] (x : ℂ), u z = scaleFibre s (f (b j + d * (z - x))))
    (hT : ∀ᶠ z in 𝓝[upperHalf \ {(b j : ℂ)}] (b j : ℂ), ∀ y, relDist y (f z) ≤ 1 / 2 →
      (T.scale s).weight y = T'.weight y) : HasEndAt 𝒯 L R V T (e j) x u := by
  obtain ⟨α, hα⟩ := hV.map_mul (e j)
  obtain ⟨s₀, hs₀, h1⟩ := hf.exists_end j
  obtain ⟨-, Z, e', hZ, he', hw⟩ := id hf
  have h2 := (hf.hasCylinderAt hT' j).comp_affine hV hs one_pos (b j)
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at h2
  refine ⟨⟨s * (s₀ * d ^ α), by positivity,
    (tendsto_relDist_affine (y := x) hα hs hd h1).congr' ?_⟩,
    T'.scale s⁻¹, hV.isFamily.scale_mem T' hT' _ (inv_pos.2 hs), ⟨_, _, h2, ?_⟩, ?_⟩
  · filter_upwards [hu] with z hz
    rw [hz]
  · refine (he' j ▸ hw.ends_action (b j) (Finset.mem_coe.1 (hZ ▸ mem_range_self j))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (Target.halfAction_scale hs hr (b j)).symm
  · filter_upwards [hu, (tendsto_affine_upperHalf hd (b j) x).eventually hT] with z hz hz' y hy
    have h3 : scaleFibre s (scaleFibre s⁻¹ y) = y := by
      rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hs.ne', scaleFibre, one_smul]
    have h4 := hz' (scaleFibre s⁻¹ y) (by
      rwa [← Compactness.relDist_scaleFibre hs, h3, ← hz])
    change s * T.weight (scaleFibre s (scaleFibre s⁻¹ y)) = _ at h4
    rw [h3] at h4
    change _ = s⁻¹ * T'.weight (scaleFibre s⁻¹ y)
    rw [← h4, inv_mul_cancel_left₀ hs.ne']

/-- A map that is a disc near infinity. -/
theorem _root_.KnotContact.Compactness.IsEndDisc.hasEndAtTop (hf : IsEndDisc T' L R V b c e f)
    (hT' : T' ∈ 𝒯) (hu : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, u z = f z)
    (hT : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, ∀ y, relDist y (f z) ≤ 1 / 2 →
      T.weight y = T'.weight y) : HasEndAtTop 𝒯 L R V T c u := by
  obtain ⟨s₀, hs₀, h1⟩ := hf.exists_top
  obtain ⟨-, Z, e', hZ, he', hw⟩ := id hf
  refine ⟨⟨s₀, hs₀, h1.congr' ?_⟩, T', hT', ⟨f, hf.hasCylinderAtTop hT', hw.top_action⟩, ?_⟩
  · filter_upwards [hu] with z hz
    rw [hz]
  · filter_upwards [hu, hT] with z hz hz'
    rwa [hz]

end Ends

/-- Near a marked point there is no other one. -/
theorem nhdsWithin_sdiff_finset {X : Finset ℂ} {a : ℂ} (ha : a ∈ X) :
    𝓝[upperHalf \ X] a = 𝓝[upperHalf \ {a}] a := by
  refine le_antisymm (nhdsWithin_mono _ (sdiff_subset_sdiff_right (singleton_subset_iff.2 ha)))
    (nhdsWithin_le_iff.2 ?_)
  have h1 : ∀ᶠ z in 𝓝 a, ∀ x ∈ X, x ≠ a → z ≠ x := by
    refine X.eventually_all.2 fun x _ => ?_
    by_cases hx : x = a
    · exact .of_forall fun _ h => absurd hx h
    · exact (eventually_ne_nhds (Ne.symm hx)).mono fun z hz _ => hz
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with z hz hz'
  exact ⟨hz.1, fun h => hz' z h hz.2 rfl⟩

/-- **Curves near a map are discs.**  After a motion the curve `g` is near the map `u`, and it has
the limits of `u` at the punctures `x i` and at infinity. -/
theorem isEndDisc_of_motion [Finite κ] (hV : IsSetting 𝒯 L R V) (hR : IsConfined 𝒯 L R V)
    (hT : T ∈ 𝒯) {X : Finset ℂ} {Z : Finset ℝ} {m : Motion U} (hm : m.IsMotion Z) {q : U → ℝ}
    (hq : m.IsSmall q) (hXm : ScaledHalfPlane.IsMarking X) {g : ℂ → Phase}
    (hu : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0)
    (hg : IsCurve T.acs L upperHalf {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} g)
    (hgR : ∀ z ∈ upperHalf \ X, ‖(g (m.map q z)).1‖ ≤ R + 1)
    (hgu : ∀ a : ℝ, (a : ℂ) ∈ X → Tendsto (fun z => relDist (g (m.map q z)) (u z))
      (𝓝[upperHalf \ X] (a : ℂ)) (𝓝 0))
    (hgu' : Tendsto (fun z => relDist (g (m.map q z)) (u z)) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0))
    {x a : κ → ℝ} (hx : Function.Injective x) (hxZ : range x = Z)
    (hX : ∀ b : ℝ, (b : ℂ) ∈ X ↔ b ∈ Z) (ha : ∀ i, m.map q (x i) = a i)
    (he : ∀ i, HasEndAt 𝒯 L R V T (e i) (x i) u) (hc : HasEndAtTop 𝒯 L R V T c u) :
    IsEndDisc T L R V a c e g := by
  classical
  have hbij := hm.bijOn q hq
  have hreal (b : ℝ) : (b : ℂ) ∈ upperHalf := (Complex.ofReal_im b).ge
  have hainj : Function.Injective a := fun i j hij => hx (Complex.ofReal_injective
    (hbij.injOn (hreal _) (hreal _) (by rw [ha, ha, hij])))
  have hxZ' (i : κ) : x i ∈ Z := Finset.mem_coe.1 (hxZ ▸ mem_range_self i)
  obtain ⟨Y, hY⟩ := (finite_range a).exists_finset_coe
  have hYa {z : ℂ} : (∀ b ∈ Y, z ≠ (b : ℂ)) ↔ ∀ i, z ≠ a i := by
    simp only [← Finset.mem_coe, hY, mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have hdom : {z : ℂ | ∀ b : ℝ, (b : ℂ) ∈ X → z ≠ m.map q b} = {z | ∀ b ∈ Y, z ≠ (b : ℂ)} := by
    ext z
    simp only [mem_ofPred_eq, ← Finset.mem_coe, hY, hX, ← hxZ, mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, ha]
  have hb : IsBoundedCurve T L (R + 1) upperHalf {z | ∀ b ∈ Y, z ≠ (b : ℂ)} g :=
      ⟨hdom ▸ hg, fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn hz.2
    refine hgR y ⟨hy, fun hyX => ?_⟩
    have h1 : ((y.re : ℝ) : ℂ) = y := Complex.ext rfl (le_antisymm hy (hXm.2 y hyX))
    have h2 : y.re ∈ range x := hxZ ▸ (hX y.re).1 (h1.symm ▸ hyX)
    obtain ⟨i, hi⟩ := h2
    exact hYa.1 hz.1 i (by rw [← ha, hi, h1])⟩
  -- near the punctures
  have hend (i : κ) : (∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (g z)
      (scaleFibre s (V.map (e i) (z - a i)))) (𝓝[upperHalf \ {(a i : ℂ)}] (a i : ℂ)) (𝓝 0)) ∧
        ∀ T' : Target, (∀ᶠ z in 𝓝[upperHalf \ {(x i : ℂ)}] (x i : ℂ), ∀ y,
          relDist y (u z) ≤ 1 / 2 → T.weight y = T'.weight y) →
        ∀ᶠ z in 𝓝[upperHalf \ {(a i : ℂ)}] (a i : ℂ), T.weight (g z) = T'.weight (g z) := by
    obtain ⟨ρ, hρ, h1⟩ := hm.affine (x i) (hxZ' i)
    obtain ⟨b, d, hd, h2⟩ := h1 q hq
    have h3 : (b : ℂ) = a i := by
      rw [← ha, h2 _ (hreal _) (by simpa using hρ.le), sub_self, mul_zero, add_zero]
    have hl := tendsto_affine_upperHalf (inv_pos.2 hd) (x i) (a i)
    have hxX := (hX _).2 (hxZ' i)
    have h4 : Tendsto (fun z : ℂ => relDist (g z) (u (x i + (d⁻¹ : ℝ) * (z - a i))))
        (𝓝[upperHalf \ {(a i : ℂ)}] (a i : ℂ)) (𝓝 0) := by
      refine ((nhdsWithin_sdiff_finset hxX ▸ hgu _ hxX).comp hl).congr' ?_
      have h5 : ∀ᶠ z in 𝓝[upperHalf \ {(x i : ℂ)}] (x i : ℂ), z ∈ upperHalf ∧ ‖z - x i‖ ≤ ρ := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)] with
          z hz hz'
        exact ⟨hz.1, (mem_ball_iff_norm.1 hz').le⟩
      filter_upwards [hl.eventually h5] with z hz
      rw [Function.comp_apply, h2 _ hz.1 hz.2, h3, add_sub_cancel_left, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_mul, add_sub_cancel]
    refine ⟨?_, fun T' hT' => ?_⟩
    · obtain ⟨s, hs, h5⟩ := (he i).exists_translate
      obtain ⟨α, hα⟩ := hV.map_mul (e i)
      have h6 := tendsto_relDist_affine (y := a i) hα one_pos (inv_pos.2 hd) h5
      simp only [scaleFibre, one_smul, one_mul] at h6
      refine ⟨s * d⁻¹ ^ α, by positivity, Compactness.tendsto_relDist_trans ?_ ?_ h4 h6⟩
      · exact hl.eventually (nhdsWithin_sdiff_finset hxX ▸ eventually_nhdsWithin_of_forall hu)
      · exact eventually_nhdsWithin_of_forall fun z hz => smul_ne_zero (by positivity)
          (hV.map_snd_ne_zero (e i) (by simpa [upperHalf] using hz.1) (sub_ne_zero.2 hz.2))
    · filter_upwards [hl.eventually hT', h4.eventually_le_const one_half_pos] with z h5 h6
      exact h5 _ h6
  -- near infinity
  have htop : (∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (g z) (scaleFibre s (V.map c z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) ∧
        ∀ T' : Target, (∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, ∀ y,
          relDist y (u z) ≤ 1 / 2 → T.weight y = T'.weight y) →
        ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, T.weight (g z) = T'.weight (g z) := by
    obtain ⟨ρ, h1⟩ := hm.affine_top
    obtain ⟨d, hd, h2⟩ := h1 q hq
    have hl := tendsto_mul_upperHalf (inv_pos.2 hd)
    have h4 : Tendsto (fun z : ℂ => relDist (g z) (u ((d⁻¹ : ℝ) * z))) (cobounded ℂ ⊓ 𝓟 upperHalf)
        (𝓝 0) := by
      refine (hgu'.comp hl).congr' ?_
      have h5 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf ∧ ρ ≤ ‖z‖ := by
        filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
          mem_inf_of_left (eventually_cobounded_le_norm ρ)] with z hz hz' using ⟨hz, hz'⟩
      filter_upwards [hl.eventually h5] with z hz
      rw [Function.comp_apply, h2 _ hz.1 hz.2, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_mul]
    refine ⟨?_, fun T' hT' => ?_⟩
    · obtain ⟨s, hs, h5⟩ := hc.exists_translate
      obtain ⟨α, hα⟩ := hV.map_mul c
      refine ⟨s * d⁻¹ ^ α, by positivity, Compactness.tendsto_relDist_trans ?_ ?_ h4
        (tendsto_relDist_affine_top hα (inv_pos.2 hd) h5)⟩
      · refine hl.eventually (p := fun z => (u z).2 ≠ 0) ?_
        filter_upwards [mem_inf_of_right (mem_principal_self upperHalf), mem_inf_of_left
          (isBounded_def.1 X.finite_toSet.isBounded)] with z hz hz'
        exact hu z ⟨hz, hz'⟩
      · filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
          mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz hz'
        exact smul_ne_zero (by positivity) (hV.map_snd_ne_zero c hz hz')
    · filter_upwards [hl.eventually hT', h4.eventually_le_const one_half_pos] with z h5 h6
      exact h5 _ h6
  have hcyl : HasCylinderEnds T L (R + 1) V Y c (Function.extend a e fun _ => c) g := by
    refine { hb with
      top := htop.1
      top_action := ?_
      ends := ?_
      ends_action := ?_ }
    · obtain ⟨T', hT', ⟨f, hf, hfA⟩, hw⟩ := hc.exists_target
      obtain ⟨r, hr⟩ := Finite.exists_le fun i => |a i|
      refine HasCylinderAtTop.tendsto_halfAction (R₁ := R + 1) ⟨T, hT, max r 1, by positivity,
        hb.mono isClosed_closedBall.isOpen_compl fun z hz => hYa.2 fun i hi => hz ?_, htop.1⟩
        hV hf hT' hfA (htop.2 T' hw)
      rw [hi, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (hr i).trans (le_max_left _ _)
    · intro b hbY
      obtain ⟨i, rfl⟩ := hY.le hbY
      rw [hainj.extend_apply]
      exact (hend i).1
    · intro b hbY
      obtain ⟨i, rfl⟩ := hY.le hbY
      obtain ⟨T', hT', ⟨f, y, hf, hfA⟩, hw⟩ := (he i).exists_target
      rw [hainj.extend_apply]
      have h1 : ∀ᶠ z : ℂ in 𝓝 (a i : ℂ), ∀ j, j ≠ i → z ≠ a j := eventually_all.2 fun j => by
        by_cases hj : j = i
        · exact .of_forall fun _ h => absurd hj h
        · exact (eventually_ne_nhds fun h => hj (hainj (Complex.ofReal_injective h)).symm).mono
            fun z hz _ => hz
      obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
      refine HasCylinderAt.tendsto_halfAction (R₁ := R + 1) ⟨T, hT, r, hr,
        hb.mono (isOpen_ball.sdiff isClosed_singleton) fun z hz => hYa.2 fun j hj => ?_,
        (hend i).1⟩ hV hf hT' hfA ((hend i).2 T' hw)
      by_cases hji : j = i
      · exact hz.2 (hji ▸ hj)
      · exact h2 z hz.1 j hji hj
  exact ⟨hainj, Y, Function.extend a e fun _ => c, hY.symm, hainj.extend_apply _ _,
    { hcyl with norm_le := fun z hz => hR T hT _ _ _ g hcyl z hz.2 hz.1 }⟩

end KnotContact.Gluing
