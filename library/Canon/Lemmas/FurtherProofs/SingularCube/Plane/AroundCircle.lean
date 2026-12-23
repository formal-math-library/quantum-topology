/-
A circle which is born around another one.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.CircleFactor
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.LoweredChart
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StillTubes

/-!
# Circles around others

A circle is born around another one: the disc which it bounds passes under the inner circle.  So
this birth commutes up to sign with births and deaths of the inner circle, and with its tubes.

## Main results

* `FurtherProofs.SingularCube.LinkGroups.exists_comm_loweredChart`
* `FurtherProofs.SingularCube.PlaneTubes.exists_around`
-/

open Set Filter Function Manifold Metric Jordan
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {U L₀ K : Set Y} {T : LinkGroups U L₀}
  {κ : ℂ × ℝ → Y} {B : ℂ → ℝ}

/-- **Changes over the plane and over the lowered plane** can be exchanged, if the first ones happen
over the lowered part. -/
theorem LinkGroups.exists_comm_loweredChart (hκ : IsChartOff U κ) (hK : Disjoint K (range κ))
    (hB : ContDiff ℝ ∞ B) {N : Set ℂ} (hN : IsCompact N) (hNB : ∀ z ∈ N, B z = 1)
    {f f' p p' : ℂ → ℝ} (hff' : f' =ᶠ[cocompact ℂ] f) (hfB : ∀ z, f z = 0 ∨ f' z = 0 → B z = 0)
    (hp : ∀ z ∉ N, p z = 1 ∧ p' z = 1)
    {n : T.Group (planeLink κ K ((f * p) ⁻¹' {0})) →+ T.Group (planeLink κ K ((f * p') ⁻¹' {0}))}
    {n' : T.Group (planeLink κ K ((f' * p) ⁻¹' {0})) →+ T.Group (planeLink κ K ((f' * p') ⁻¹' {0}))}
    {m : T.Group (planeLink κ K ((f * p) ⁻¹' {0})) →+ T.Group (planeLink κ K ((f' * p) ⁻¹' {0}))}
    {m' : T.Group (planeLink κ K ((f * p') ⁻¹' {0})) →+ T.Group (planeLink κ K ((f' * p') ⁻¹' {0}))}
    (hn : T.IsMap (changeSurface κ (f * p) (f * p') (planeLink κ K ((f * p) ⁻¹' {0}))) (-1) 2 _ _ n)
    (hn' : T.IsMap (changeSurface κ (f' * p) (f' * p') (planeLink κ K ((f' * p) ⁻¹' {0}))) (-1) 2
      _ _ n')
    (hm : T.IsMap (changeSurface (loweredChart κ B) f f' (planeLink κ K ((f * p) ⁻¹' {0}))) (-1) 2
      _ _ m)
    (hm' : T.IsMap (changeSurface (loweredChart κ B) f f' (planeLink κ K ((f * p') ⁻¹' {0}))) (-1) 2
      _ _ m') : ∃ s : ℤˣ, ∀ x, m' (n x) = s • n' (m x) := by
  have hκ' := hκ.loweredChart hB
  have hU {κ : ℂ × ℝ → Y} (hκ : IsChartOff U κ) (A : Set ℂ) :
      Disjoint (κ '' (A ×ˢ {0})) (closure U) :=
    (hκ.disjoint.closure_right hκ.isLocalDiffeomorph.isOpen_range).mono_left
      (image_subset_range _ _)
  have hA {κ : ℂ × ℝ → Y} (hκ : IsChartOff U κ) {A : Set ℂ} (hA : IsCompact A) :
      IsClosed (κ '' (A ×ˢ {0})) :=
    ((hA.prod isCompact_singleton).image hκ.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hc : HasCompactSupport (f' - f) := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
    filter_upwards [hff'] with z hz
    simp [hz]
  have hB0 (r : ℂ → ℝ) (hr : ∀ z ∉ N, r z = 1) (z) (hz : r z = 0) : B z = 1 :=
    hNB z (by_contra fun h => one_ne_zero ((hr z h).symm.trans hz))
  have h₁ (g : ℂ → ℝ) (t : ℝ) (y) (hy : y ∉ κ '' (N ×ˢ {0})) :
      (t, y) ∈ changeSurface κ (g * p) (g * p') (planeLink κ K ((g * p) ⁻¹' {0})) ↔
        y ∈ planeLink κ K ((g * p) ⁻¹' {0}) := by
    by_cases h : y ∈ range κ
    · obtain ⟨q, rfl⟩ := h
      rw [mem_changeSurface_iff hκ.injective, mem_planeLink_iff hκ.injective hK]
      refine and_congr_left fun h => ?_
      have h1 := hp q.1 fun h1 => hy ⟨q, ⟨h1, h⟩, rfl⟩
      simp [h1]
    · exact mem_changeSurface_iff_of_notMem h
  have h₂ (r : ℂ → ℝ) (hr : ∀ z ∉ N, r z = 1) (t : ℝ) (y)
      (hy : y ∉ loweredChart κ B '' (tsupport (f' - f) ×ˢ {0})) :
      (t, y) ∈ changeSurface (loweredChart κ B) f f' (planeLink κ K ((f * r) ⁻¹' {0})) ↔
        y ∈ planeLink κ K ((f * r) ⁻¹' {0}) := by
    by_cases h : y ∈ range (loweredChart κ B)
    · obtain ⟨q, rfl⟩ := h
      have hW (z) (hz : z ∈ (f * r) ⁻¹' {0}) : B z = 0 ∨ B z = 1 :=
        (mul_eq_zero.1 hz).imp (fun h => hfB z (.inl h)) (hB0 r hr z)
      rw [mem_changeSurface_iff hκ'.injective, loweredChart_mem_planeLink_iff hκ.injective hK hW]
      refine and_congr_left fun h => ?_
      have h1 : (f' - f) q.1 = 0 :=
        image_eq_zero_of_notMem_tsupport fun h1 => hy ⟨q, ⟨h1, h⟩, rfl⟩
      rw [show f' q.1 - f q.1 = 0 from h1, mul_zero, add_zero]
      refine ⟨fun h2 => ⟨mul_eq_zero_of_left h2 _, hfB _ (.inl h2)⟩, fun h2 =>
        (mul_eq_zero.1 h2.1).resolve_right fun h3 => one_ne_zero ((hB0 r hr _ h3).symm.trans h2.2)⟩
    · exact mem_changeSurface_iff_of_notMem h
  refine T.exists_comm (hA hκ hN) (hA hκ' hc) ?_ (hU hκ _) (hU hκ' _) hn hm hn' hm'
    (fun t _ y => ⟨fun hy => ⟨h₁ f t y hy, h₁ f' t y hy⟩, fun hy => ?_⟩)
    fun t _ y => ⟨fun hy => ⟨h₂ p (fun z hz => (hp z hz).1) t y hy,
      h₂ p' (fun z hz => (hp z hz).2) t y hy⟩, fun hy => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩ ⟨⟨w, u⟩, ⟨-, hu⟩, hw⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hκ.injective hw)
    obtain rfl : w = z := h1
    obtain rfl : r = 0 := hr
    obtain rfl : u = 0 := hu
    have h3 : Real.arctan 0 - 4 * B w = 0 := h2
    rw [Real.arctan_zero, hNB w hz] at h3
    norm_num at h3
  · by_cases h : y ∈ range κ
    · obtain ⟨⟨z, r⟩, rfl⟩ := h
      rw [mem_changeSurface_iff hκ.injective, mem_changeSurface_iff hκ.injective]
      refine and_congr_left fun h => ?_
      obtain rfl : r = 0 := h
      have h1 (g : ℂ → ℝ) : (g * p) z + Real.smoothTransition t * ((g * p') z - (g * p) z) =
          g z * (p z + Real.smoothTransition t * (p' z - p z)) := by
        simp only [Pi.mul_apply]
        ring
      rw [h1, h1]
      by_cases hz : B z = 0
      · have h2 : (f' - f) z = 0 := image_eq_zero_of_notMem_tsupport fun h1 =>
          hy ⟨(z, 0), ⟨h1, rfl⟩, by simp [loweredChart, hz]⟩
        rw [← sub_eq_zero.1 (show f' z - f z = 0 from h2)]
      · rw [mul_eq_zero_iff_left fun h => hz (hfB z (.inl h)),
          mul_eq_zero_iff_left fun h => hz (hfB z (.inr h))]
    · rw [mem_changeSurface_iff_of_notMem h, mem_changeSurface_iff_of_notMem h,
        mem_planeLink_iff_of_notMem h, mem_planeLink_iff_of_notMem h]
  · by_cases h : y ∈ range (loweredChart κ B)
    · obtain ⟨q, rfl⟩ := h
      rw [mem_changeSurface_iff hκ'.injective, mem_changeSurface_iff hκ'.injective]
    · rw [mem_changeSurface_iff_of_notMem h, mem_changeSurface_iff_of_notMem h]
      refine or_congr_right (exists_congr fun z => and_congr_left fun hz => ?_)
      have h1 := hp z fun h1 => hy ⟨(z, 0), ⟨h1, rfl⟩, hz⟩
      simp [h1]

namespace PlaneTubes

variable {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {X : Type*} {V S : X → Set ℂ}
  (𝒯 : PlaneTubes T part K κ V S) {o : ℂ → ℝ} {Z C C' : Set ℂ}
include 𝒯

omit [IsManifold (𝓡 3) ∞ Y] [SigmaCompactSpace Y] in
/-- Growing regions of the lowered plane have maps. -/
theorem exists_isMap_loweredChart (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) (hB : ContDiff ℝ ∞ B)
    {f f' r : ℂ → ℝ} (hf : IsPicture o f) (hf' : IsPicture o f') (hff' : f ≤ f' ∨ f' ≤ f)
    (hfr : IsPicture o (f * r)) (hfB : ∀ z, f z = 0 ∨ f' z = 0 → B z = 0)
    (hr : ∀ z, r z = 0 → B z = 1) :
    ∃ m, T.IsMap (changeSurface (loweredChart κ B) f f' (planeLink κ K ((f * r) ⁻¹' {0}))) (-1) 2
      (planeLink κ K ((f * r) ⁻¹' {0})) (planeLink κ K ((f' * r) ⁻¹' {0})) m := by
  have hκ := 𝒯.isChartOff
  have h0 (z) (hz : B z = 0) : r z ≠ 0 := fun h => one_ne_zero ((hr z h).symm.trans hz)
  have h1 {g : ℂ → ℝ} (hg : ∀ z, g z = 0 → B z = 0) (z) (hz : z ∈ (g * r) ⁻¹' {0}) :
      B z = 0 ∨ B z = 1 := (mul_eq_zero.1 hz).imp (hg z) (hr z)
  have h2 {g : ℂ → ℝ} (hg : ∀ z, g z = 0 → B z = 0) (z) :
      g z = 0 ↔ z ∈ (g * r) ⁻¹' {0} ∧ B z = 0 :=
    ⟨fun h => ⟨mul_eq_zero_of_left h _, hg z h⟩,
      fun h => (mul_eq_zero.1 h.1).resolve_right (h0 z h.2)⟩
  have hL := 𝒯.isLink_planeLink ho hfr
  have hc := isChange_loweredChart hκ.injective 𝒯.disjoint (h1 fun z h => hfB z (.inl h))
    (h1 fun z h => hfB z (.inr h)) (fun z hz => by
      have h3 : f z ≠ 0 := fun h => hz (hfB z (.inl h))
      have h4 : f' z ≠ 0 := fun h => hz (hfB z (.inr h))
      simp [h3, h4]) hf hf' (h2 fun z h => hfB z (.inl h)) (h2 fun z h => hfB z (.inr h))
  exact T.exists_isMap (hc.isSurface (hκ.loweredChart hB) hff' hL.isSubmanifoldAt
    fun _ => hL.mem_iff)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] in
/-- Growing regions of a plane which goes down under a tube commute with this tube. -/
theorem map_tube_of_loweredChart (hB : ContDiff ℝ ∞ B) (hB0 : ∀ z, 0 ≤ B z) {x : X}
    (hBx : ∀ z, ∀ h ≤ 0, κ (z, h) ∈ 𝒯.place x → B z = 1) (hx : Z ∩ V x = S x) {f f' : ℂ → ℝ}
    {L' : Set Y} {m : T.Group (planeLink κ K Z) →+ T.Group L'}
    (hm : T.IsMap (changeSurface (loweredChart κ B) f f' (planeLink κ K Z)) (-1) 2 _ _ m) (a) :
    m (𝒯.tube x _ a) = 𝒯.tube x _ (m a) := by
  refine (𝒯.isTubeAction x).map_apply hm (fun t _ y hy => ?_) a
  by_cases h : y ∈ range (loweredChart κ B)
  · obtain ⟨⟨z, r⟩, rfl⟩ := h
    rw [mem_changeSurface_iff (𝒯.isChartOff.loweredChart hB).injective]
    refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain rfl : r = 0 := h.2
      have h1 : Real.arctan 0 - 4 * B z ≤ 0 := by linarith [Real.arctan_zero, hB0 z]
      have h2 : -1 < Real.arctan 0 - 4 * B z := (𝒯.mem_place hy h1).1
      rw [Real.arctan_zero, hBx z _ h1 hy] at h2
      norm_num at h2
    · have h1 : Real.arctan r - 4 * B z = 0 :=
        ((mem_planeLink_iff 𝒯.isChartOff.injective 𝒯.disjoint).1 h).2
      rw [hBx z _ h1.le hy] at h1
      linarith [Real.arctan_lt_pi_div_two r, Real.pi_lt_four]
  · rw [mem_changeSurface_iff_of_notMem h, 𝒯.mem_planeLink_iff_of_mem_place hx hy]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] in
/-- A plane can go down inside a circle, under a given part and under given tubes. -/
theorem exists_lowered [Finite X] {N : Set ℂ} (hN : IsCompact N) (hC' : IsJordanCurve C')
    (hCC' : C ⊆ inside C') (hNC : N ⊆ inside C') : ∃ B : ℂ → ℝ, ContDiff ℝ ∞ B ∧
      HasCompactSupport B ∧ (∀ z, B z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∉ inside C', B z = 0) ∧
        (∀ z ∈ N, B z = 1) ∧ ∀ x, S x ⊆ C → C' ∩ V x ⊆ S x → ∀ z, ∀ h ≤ 0, κ (z, h) ∈ 𝒯.place x →
          B z = 1 := by
  choose e he _ _ heV heS hel using fun x => (𝒯.isColumn x).exists_continuous 𝒯.isChartOff
  let P : Set X := {x | S x ⊆ C ∧ C' ∩ V x ⊆ S x}
  have hP (x) (hx : x ∈ P) : V x ⊆ inside C' := by
    have h1 : e x 0 ∈ S x := heS x ▸ mem_image_of_mem (e x) rfl
    exact subset_inside_of_isPreconnected (heV x ▸ isPreconnected_range (he x))
      (disjoint_left.2 fun z hz hz' =>
        (disjoint_inside C').le_bot ⟨hCC' (hx.1 (hx.2 ⟨hz', hz⟩)), hz'⟩)
      (heV x ▸ mem_range_self 0) (hCC' (hx.1 h1))
  have h1 : IsCompact (N ∪ ⋃ x ∈ P, e x '' (Icc (-1) 1 ×ℂ Icc (-5) 5)) :=
    hN.union (P.toFinite.isCompact_biUnion fun x _ =>
      (isCompact_Icc.reProdIm isCompact_Icc).image (he x))
  obtain ⟨B, hB, hBc, hBC, hB1, W, -, hNW, hW⟩ := DiracSystem.exists_cutoff h1 hC'.isOpen_inside
    (union_subset hNC (iUnion₂_subset fun x hx => (image_subset_range _ _).trans
      ((heV x).subset.trans (hP x hx))))
  refine ⟨B, hB, hBc, hB1, fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hBC h),
    fun z hz => hW z (hNW (.inl hz)), fun x hx hx' z h hh hz => hW z (hNW (.inr ?_))⟩
  obtain ⟨-, w, hw, hwz⟩ := 𝒯.mem_place hz hh
  refine mem_biUnion (x := x) ⟨hx, hx'⟩ ⟨w, ?_, congrArg Prod.fst
    (𝒯.isChartOff.injective ((hel x w).symm.trans hwz))⟩
  exact ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩

/-- **A circle is born around another one**, at another height. -/
theorem exists_around [Finite X] (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) (hC : IsJordanCurve C)
    (hC' : IsJordanCurve C') (hCC' : C ⊆ inside C') (hZ : Disjoint (cell C') Z)
    (h : AreInOrder o Z Z (Z ∪ C)) (h' : AreInOrder o Z Z (Z ∪ C'))
    {b' : T.Group (planeLink κ K Z) →+ T.Group (planeLink κ K (Z ∪ C'))}
    (hb' : T.IsGrowth κ _ _ b') :
    ∃ m : T.Group (planeLink κ K (Z ∪ C)) →+ T.Group (planeLink κ K (Z ∪ C' ∪ C)),
      (∀ b b₁, T.IsGrowth κ (planeLink κ K Z) (planeLink κ K (Z ∪ C)) b →
        T.IsGrowth κ (planeLink κ K (Z ∪ C')) (planeLink κ K (Z ∪ C' ∪ C)) b₁ →
          ∃ s : ℤˣ, ∀ a, m (b a) = s • b₁ (b' a)) ∧
      (∀ d d₁, T.IsGrowth κ (planeLink κ K (Z ∪ C)) (planeLink κ K Z) d →
        T.IsGrowth κ (planeLink κ K (Z ∪ C' ∪ C)) (planeLink κ K (Z ∪ C')) d₁ →
          ∃ s : ℤˣ, ∀ a, d₁ (m a) = s • b' (d a)) ∧
      ∀ x, S x ⊆ C → (Z ∪ C' ∪ C) ∩ V x = S x → ∀ a, m (𝒯.tube x _ a) = 𝒯.tube x _ (m a) := by
  obtain ⟨-, -, G, -, -, hG, -, -, hGZ, -⟩ := h
  obtain ⟨f₀, f, f', -, hf, hf', -, rfl, hfZ', hff'⟩ := h'
  have hle : f ≤ f' ∨ f' ≤ f := hff'.imp And.right And.left
  have hκ := 𝒯.isChartOff
  have hK := 𝒯.disjoint
  have hO := hC'.isConnected_inside.isPreconnected
  obtain ⟨y, hy⟩ := hC.nonempty
  have hCO : cell C ⊆ inside C' := hC'.cell_subset_inside_of_mem hC
    ((disjoint_inside C').mono_left hCC') hy (.inl (hCC' hy))
  have hOZ : Disjoint (inside C') (f ⁻¹' {0}) := hZ.mono_left (inside_subset_cell C')
  have hOZ' : Disjoint (inside C') (f' ⁻¹' {0}) :=
    hfZ' ▸ disjoint_union_right.2 ⟨hOZ, disjoint_inside C'⟩
  have hGC : G ⁻¹' {0} \ C = f ⁻¹' {0} := by
    rw [hGZ, union_sdiff_right, (hOZ.mono_left hCC').symm.sdiff_eq_left]
  obtain ⟨ρ, hρ⟩ := hG.exists_isCircleFactor ⟨hC, hGZ ▸ subset_union_right,
    hGC ▸ isClosed_singleton.preimage hf.contDiff.continuous⟩ hC'.isOpen_inside hO hCO (hGC ▸ hOZ)
  have hρc : IsCompact (tsupport (ρ - 1)) := by
    have h1 : HasCompactSupport (ρ - 1) := by
      rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
      filter_upwards [hρ.eventuallyEq] with z hz
      simp [hz]
    exact h1.isCompact
  have hρ1 (z) (hz : z ∉ tsupport (ρ - 1)) : ρ z = 1 :=
    sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport hz : (ρ - 1) z = 0)
  obtain ⟨B, hB, hBc, hB01, hBO, hBN, hBx⟩ := 𝒯.exists_lowered hρc hC' hCC' hρ.tsupport_subset
  have hfB (z) (hz : f z = 0 ∨ f' z = 0) : B z = 0 :=
    hBO z fun h => hz.elim (fun h' => hOZ.le_bot ⟨h, h'⟩) fun h' => hOZ'.le_bot ⟨h, h'⟩
  have hfρ := hρ.isPicture_mul hC hCC' hf hOZ
  have hfρ' := hρ.isPicture_mul hC hCC' hf' hOZ'
  have hleρ := hρ.mul_le_or_le_mul hO hf hOZ
  have hleρ' := hρ.mul_le_or_le_mul hO hf' hOZ'
  have e1 := hρ.mul_preimage_zero f
  have e2 := hρ.mul_preimage_zero f'
  rw [hfZ'] at e2
  revert b'
  rw [← e2, ← e1, ← hfZ']
  intro b' hb'
  obtain ⟨m, hm⟩ := 𝒯.exists_isMap_loweredChart ho hB hf hf' hle hfρ hfB fun z hz =>
    hBN z (by_contra fun h => one_ne_zero ((hρ1 z h).symm.trans hz))
  have hn := 𝒯.exists_isMap_loweredChart (r := 1) ho hB hf hf' hle (by rwa [mul_one]) hfB
    fun z hz => (one_ne_zero hz).elim
  rw [mul_one, mul_one] at hn
  obtain ⟨n, hn⟩ := hn
  obtain ⟨n', hn', hs'⟩ := hb'.exists_isMap_planeLink hκ 𝒯.isLink hK ho hf hf' hle
  have hbn : ∃ s : ℤˣ, ∀ x, b' x = s • n x := by
    obtain ⟨s, hs⟩ := LinkGroups.exists_eq_smul_of_loweredChart hκ hK hB hBc hB01 hf hf' hle hfB
      hn' hn
    obtain ⟨s', hs'⟩ := hs'
    exact ⟨s' * s, fun x => by rw [hs', hs, smul_smul, mul_assoc, Int.units_mul_self, mul_one]⟩
  have hff : f' =ᶠ[cocompact ℂ] f := hf'.eventuallyEq.trans hf.eventuallyEq.symm
  have hmm : ∃ s : ℤˣ, ∀ x, m x = s • m x := ⟨1, fun x => (one_smul _ _).symm⟩
  have h₁ := fun k k' l l' => LinkGroups.exists_comm_loweredChart (T := T) (n := k) (n' := k')
    (m := l) (m' := l') hκ hK hB hρc hBN hff hfB (p := 1) (p' := ρ) fun z hz => ⟨rfl, hρ1 z hz⟩
  have h₂ := fun k k' l l' => LinkGroups.exists_comm_loweredChart (T := T) (n := k) (n' := k')
    (m := l) (m' := l') hκ hK hB hρc hBN hff hfB (p := ρ) (p' := 1) fun z hz => ⟨hρ1 z hz, rfl⟩
  rw [mul_one, mul_one] at h₁ h₂
  refine ⟨m, fun b b₁ hb hb₁ => ?_, fun d d₁ hd hd₁ => ?_, fun x hx hxV =>
    𝒯.map_tube_of_loweredChart hB (fun z => (hB01 z).1) (hBx x hx fun z hz =>
      hxV.subset ⟨e2.superset (.inl (.inr hz.1)), hz.2⟩) (Subset.antisymm (fun z hz => hxV.subset
        ⟨e2.superset ((e1.subset hz.1).imp_left .inl), hz.2⟩) fun z hz =>
          ⟨e1.superset (.inr (hx hz)), (hxV.superset hz).2⟩) hm⟩
  · obtain ⟨β, hβ, hbβ⟩ := hb.exists_isMap_planeLink hκ 𝒯.isLink hK ho hf hfρ hleρ.symm
    obtain ⟨β₁, hβ₁, hbβ₁⟩ := hb₁.exists_isMap_planeLink hκ 𝒯.isLink hK ho hf' hfρ' hleρ'.symm
    exact exists_eq_smul_of_square (h₁ β β₁ n m hβ hβ₁ hn hm) hbβ hmm hbn hbβ₁
  · obtain ⟨δ, hδ, hdδ⟩ := hd.exists_isMap_planeLink hκ 𝒯.isLink hK ho hfρ hf hleρ
    obtain ⟨δ₁, hδ₁, hdδ₁⟩ := hd₁.exists_isMap_planeLink hκ 𝒯.isLink hK ho hfρ' hf' hleρ'
    obtain ⟨s, hs⟩ := exists_eq_smul_of_square (h₂ δ δ₁ m n hδ hδ₁ hm hn) hdδ hbn hmm hdδ₁
    exact ⟨s, fun a => by rw [hs, smul_smul, Int.units_mul_self, one_smul]⟩

end PlaneTubes

end FurtherProofs.SingularCube
