/-
Moves of a part of a Kirby tangle in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Beside
import Canon.Lemmas.Kirby.EmbeddedTangle.PartRims

/-!
# Moves in a part of the cube

The 2-deformations of a part of a Kirby tangle are 2-deformations of the whole.

## Main results

* `Kirby.CubeTangle.IsIsotopic.part`, `Kirby.CubeTangle.IsPair.part`,
  `Kirby.CubeTangle.IsPush.part`, `Kirby.CubeTangle.IsSlide.part`: the 2-deformations.
* `Kirby.CubeTangle.IsStack.twoEquivalent`, `Kirby.CubeTangle.IsHalves.twoEquivalent`: 2-equivalent
  Kirby tangles on top of each other and side by side.
-/

open Function Metric Set TangleB Manifold Topology
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y Z X₁ Y₁ X₂ Y₂ : Finset ℝ} {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {L L' : CubeTangle X₁ Y₁}
  {K K' : CubeTangle X Y} {C : Set (ℝ × ℝ × ℝ)} {𝒞 : Set (Set (ℝ × ℝ × ℝ))}

theorem image_fst_halfPlanes {a c : ℕ} (T : FramedTangleB a c) :
    Prod.fst '' halfPlanes T = T.carrier := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨q, ⟨ν, v, hν, -⟩, rfl⟩
    exact T.fst_mem_carrier_of_mem_framing (q := (q.1, ν)) hν
  · obtain ⟨ν, hν⟩ : ∃ ν, (p, ν) ∈ T.framing := by
      rcases hp with hp | hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, T.mem_framing_arc i ht⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, T.mem_framing_circle j t⟩
    obtain ⟨v, hv⟩ := T.exists_mem_orientedCarrier_of_mem_framing hν
    exact ⟨(p, ν), ⟨ν, v, hν, hv, 1, 0, one_pos, by simp⟩, rfl⟩

/-! ### Isotopies -/

theorem IsIsotopic.refl (K : CubeTangle X Y) : K.IsIsotopic K :=
  isIsotopic_of_undotted_eq rfl rfl

theorem IsIsotopic.trans {K₁ K₂ K₃ : CubeTangle X Y} (h : K₁.IsIsotopic K₂)
    (h' : K₂.IsIsotopic K₃) : K₁.IsIsotopic K₃ := by
  obtain ⟨Θ, hΘ, hp, hd⟩ := h
  obtain ⟨Θ', hΘ', hp', hd'⟩ := h'
  have e : pushPair (fun p => Θ' 1 (Θ 1 p)) = pushPair (Θ' 1) ∘ pushPair (Θ 1) :=
    pushPair_comp ((hΘ.contDiff 1).differentiable (by simp))
      ((hΘ'.contDiff 1).differentiable (by simp))
  refine ⟨_, hΘ'.comp hΘ, by rw [e, image_comp, hp, hp'], ?_⟩
  rw [hd', hd, image_image]
  simp only [image_image]

theorem IsIsotopic.symm (h : K.IsIsotopic K') : K'.IsIsotopic K := by
  obtain ⟨Θ, hΘ, hp, hd⟩ := h
  obtain ⟨Θ', hΘ', hi⟩ := hΘ.exists_inverse
  have e : Θ' 1 ∘ Θ 1 = id := funext fun x => (hi 1 x).1
  have e' : pushPair (Θ' 1) ∘ pushPair (Θ 1) = id := by
    rw [← pushPair_comp ((hΘ.contDiff 1).differentiable (by simp))
      ((hΘ'.contDiff 1).differentiable (by simp)), e]
    ext1 q
    simp [pushPair]
  refine ⟨Θ', hΘ', by rw [← hp, ← image_comp, e', image_id], ?_⟩
  rw [hd, image_image]
  simp only [← image_comp, e, image_id, image_id']

/-- Isotopies of a part are isotopies of the whole. -/
theorem IsIsotopic.part (e : L.IsIsotopic L') (hφ : IsPartMap φ) (h : HasPart φ L K C 𝒞)
    (h' : HasPart φ L' K' C 𝒞) : K.IsIsotopic K' := by
  obtain ⟨Θ, hΘ, hp, hd⟩ := e
  obtain ⟨R, hR, hRφ⟩ := hφ.isSupportedFamily hΘ
  have hRC : ∀ p ∉ φ '' openBox 1 1, R 1 p = p := fun p hp => hR.eq_of_notMem 1 hp
  have hC : R 1 '' C = C := by
    refine (image_congr fun p hp => ?_).trans (image_id C)
    exact hRC p fun h'' => h.disjoint.notMem_of_mem_left hp h''
  have h𝒞 : (R 1 '' ·) '' 𝒞 = 𝒞 := by
    refine (image_congr fun Δ hΔ => ?_).trans (image_id 𝒞)
    refine (image_congr fun p hp => ?_).trans (image_id Δ)
    exact hRC p fun h'' => (h.disjoint_disk Δ hΔ).notMem_of_mem_left hp h''
  have hu : L'.undotted = Θ 1 '' L.undotted := by
    rw [undotted, undotted, ← image_fst_halfPlanes, ← hp, image_image, ← image_fst_halfPlanes,
      image_image]
    rfl
  have hRim : ∀ S : Set (ℝ × ℝ × ℝ), R 1 '' (φ '' S) = φ '' (Θ 1 '' S) := fun S => by
    rw [image_image, image_image]
    exact image_congr fun p _ => hRφ 1 p
  refine isIsotopic_of_image_eq (hR.mono (image_subset_iff.2 hφ.1)) ?_ ?_ fun p hp' => ?_
  · rw [h'.undotted_eq, h.undotted_eq, image_union, hC, hRim, hu]
  · rw [h'.disks_eq, h.disks_eq, image_union, h𝒞, hd, image_image, image_image]
    simp only [hRim]
  · by_cases hpφ : p ∈ φ '' openBox 1 1
    · obtain ⟨q, hq, rfl⟩ := hpφ
      obtain ⟨hφs, ψ, -, hψ, -⟩ := hφ.exists_inverse
      have hqL : q ∈ L.undotted := by
        rw [h.undotted_eq] at hp'
        obtain ⟨q', hq', e⟩ | hC' := hp'
        · rwa [← hψ q, ← e, hψ]
        · exact absurd (mem_image_of_mem φ hq) (h.disjoint.notMem_of_mem_left hC')
      have h0 := hp.symm.subset (mem_halfPlanes_of_isBlackboard L'.toKirbyTangle.isBlackboard
        (hu.symm.subset (mem_image_of_mem _ hqL)))
      obtain ⟨⟨q', u⟩, hq', e⟩ := h0
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain rfl := (hΘ.bijective 1).1 e₁
      refine ⟨_, h.mem_halfPlanes hφ hq', Prod.ext rfl ?_⟩
      have hd₁ := (hR.contDiff 1).differentiable (by simp)
      have hd₂ := (hΘ.contDiff 1).differentiable (by simp)
      have hd₃ := hφs.differentiable (by simp)
      have e₃ : R 1 ∘ φ = φ ∘ Θ 1 := funext (hRφ 1)
      have e₄ := congrArg (fun f => fderiv ℝ f q' u) e₃
      simp only [fderiv_comp _ (hd₁ _) (hd₃ _), fderiv_comp _ (hd₃ _) (hd₂ _)] at e₄
      refine e₄.trans ?_
      rw [ContinuousLinearMap.comp_apply, e₂, hφ.fderiv_apply]
    · have he : R 1 =ᶠ[𝓝 p] id := hR.eventually_eq 1 hpφ
      refine ⟨(p, (0, -1, 0)), mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hp', ?_⟩
      rw [pushPair, he.eq_of_nhds, he.fderiv_eq]
      simp

/-- Pairs in a part are pairs in the whole. -/
theorem IsPair.part (e : L.IsPair L') (hφ : IsPartMap φ) (h : HasPart φ L K C 𝒞)
    (h' : HasPart φ L' K' C 𝒞) : K.IsPair K' := by
  obtain ⟨Δ, hΔ, S, hS, hd, hu, x, hx, hxΔ⟩ := e
  have hi := hφ.injective
  have hΔb := subset_openBox_of_mem_disks hΔ
  obtain ⟨y, hy⟩ := nonempty_of_mem_disks hΔ
  have hSb : S ⊆ openBox 1 1 := by
    obtain ⟨j, rfl⟩ := hS
    have h := range_subset_iff.2 (L'.toKirbyTangle.circle_mem_openBox j)
    rwa [L'.width_eq, L'.height_eq] at h
  refine ⟨φ '' Δ, h'.disks_eq ▸ Or.inl (mem_image_of_mem _ hΔ), φ '' S,
    h'.image_mem_closedComponents hφ hS, ?_, ?_, φ x, mem_image_of_mem _ hx, ?_⟩
  · have hn : φ '' Δ ∉ 𝒞 := fun h'' =>
      (h.disjoint_disk _ h'').le_bot ⟨mem_image_of_mem φ hy, mem_image_of_mem φ (hΔb hy)⟩
    rw [h.disks_eq, h'.disks_eq, hd, union_sdiff_distrib, image_sdiff (image_injective.2 hi),
      image_singleton, sdiff_singleton_eq_self hn]
  · rw [h.undotted_eq, h'.undotted_eq, hu, union_sdiff_distrib, image_sdiff hi,
      (h.disjoint.mono_right (image_mono hSb)).sdiff_eq_left]
  · rw [h'.undotted_inter_image hi hΔb, hxΔ, image_singleton]

/-! ### Pushes -/

theorem IsFlatPiece.part {p : ℝ × ℝ → ℝ × ℝ × ℝ} {R : Set (ℝ × ℝ)} (hp : IsFlatPiece p R)
    (hφ : IsPartMap φ) : IsFlatPiece (φ ∘ p) R := by
  obtain ⟨hs, hi, hm, hd⟩ := hp
  have hφs := hφ.exists_inverse.1
  refine ⟨hφs.comp hs, hφ.injective.comp_injOn hi, hφ.1.comp hm, fun q hq => ?_⟩
  have hproj : ContDiff ℝ ∞ (proj ∘ φ ∘ p) :=
    (contDiff_fst.prodMk contDiff_snd.snd).comp (hφs.comp hs)
  obtain ⟨-, k, m, k', m', hk, hk', e⟩ := hφ
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1 - m) / k, (q.2 - m') / k') := by fun_prop
  have h : proj ∘ p = (fun q : ℝ × ℝ => ((q.1 - m) / k, (q.2 - m') / k')) ∘ proj ∘ φ ∘ p :=
    funext fun q => by simp [proj, e, hk, hk']
  have h' := hd q hq
  rw [h, fderiv_comp _ (hG.differentiable (by simp) _) (hproj.differentiable (by simp) _)] at h'
  exact Injective.of_comp h'

theorem HasPart.agreeOutside (h : HasPart φ L K C 𝒞) (h' : HasPart φ L' K' C 𝒞) (hφ : IsPartMap φ)
    {p : ℝ × ℝ → ℝ × ℝ × ℝ} {R A A' : Set (ℝ × ℝ)} (hp : MapsTo p R (openBox 1 1))
    (e : L.AgreeOutside L' p R A A') : K.AgreeOutside K' (φ ∘ p) R A A' := by
  obtain ⟨e₁, e₂, e₃⟩ := e
  have hi := hφ.injective
  have hR := hp.image_subset
  have key : ∀ {L : CubeTangle X₁ Y₁} {K : CubeTangle X Y}, HasPart φ L K C 𝒞 →
      K.undotted \ φ '' (p '' R) = φ '' (L.undotted \ p '' R) ∪ C := fun h => by
    rw [h.undotted_eq, union_sdiff_distrib, image_sdiff hi,
      (h.disjoint.mono_right (image_mono hR)).sdiff_eq_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [image_comp, key h, key h', e₁]
  · rw [image_comp, h.undotted_inter_image hi hR, e₂, image_comp]
  · rw [image_comp, h'.undotted_inter_image hi hR, e₃, image_comp]

/-- The dotted unknots outside of a part miss the part. -/
theorem HasPart.disjoint_dotted (h : HasPart φ L K C 𝒞) (hφ : IsPartMap φ) {S : Set (ℝ × ℝ × ℝ)}
    (hS : S ⊆ openBox 1 1) (hL : Disjoint L.dotted S) : Disjoint K.dotted (φ '' S) := by
  have hd : ∀ p, Injective (fderiv ℝ φ p) := fun p v w e => by
    obtain ⟨a, b, ha, hb, h⟩ := hφ.exists_fderiv_eq p
    simp only [h, Prod.mk.injEq, mul_right_inj' ha, mul_right_inj' hb] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  rw [dotted_eq, h.disks_eq, biUnion_union, disjoint_union_left, biUnion_image, disks,
    biUnion_range]
  constructor
  · refine disjoint_iUnion_left.2 fun i => ?_
    rw [← image_comp, rim_image_closedBall ((L.isDiskEmbedding i).comp hφ.exists_inverse.1
      hφ.injective hd), image_comp, disjoint_image_iff hφ.injective]
    exact disjoint_iUnion_left.1 hL i
  · refine disjoint_iUnion₂_left.2 fun Δ hΔ => (h.disjoint_disk Δ hΔ).mono ?_ (image_mono hS)
    rintro _ ⟨f, -, rfl, hp⟩
    exact image_mono sphere_subset_closedBall hp

/-- Pushes in a part are pushes in the whole. -/
theorem IsPush.part (e : L.IsPush L') (hφ : IsPartMap φ) (h : HasPart φ L K C 𝒞)
    (h' : HasPart φ L' K' C 𝒞) : K.IsPush K' := by
  obtain ⟨p, f, g, Δ, hΔ, hp, hd, hr, hpΔ, hp', hf, hg, hfg, hm, hc, he⟩ := e
  have hi := hφ.injective
  refine ⟨φ ∘ p, f, g, φ '' Δ, h.disks_eq ▸ Or.inl (mem_image_of_mem _ hΔ), hp.part hφ, ?_, ?_, ?_,
    ?_, hf, hg, hfg, hm, hc, h.agreeOutside h' hφ hp.2.2.1 he⟩
  · rw [h.disks_eq, h'.disks_eq, hd]
  · rw [image_comp]
    exact h.disjoint_dotted hφ hp.2.2.1.image_subset hr
  · rw [image_comp, ← image_inter hi, hpΔ, image_comp]
  · rw [h.disks_eq, image_comp]
    rintro _ (⟨Δ', hΔ', rfl⟩ | hΔ') hne
    · exact (disjoint_image_iff hi).2 (hp' Δ' hΔ' fun h => hne (h ▸ rfl))
    · exact (h.disjoint_disk _ hΔ').mono_right (image_mono hp.2.2.1.image_subset)

/-! ### Slides -/

/-- The annulus between a closed component and its parallel lies in the cube. -/
theorem IsParallel.image_subset {a : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : L.IsParallel a) :
    a '' (univ ×ˢ Icc 0 1) ⊆ openBox 1 1 := by
  rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
  obtain ⟨t', ht', e⟩ := Function.Periodic.exists_mem_Ico (f := fun t => a (t, u))
    (fun t => ha.2.1 t u) four_pos t (-1)
  rw [show a (t, u) = a (t', u) from e]
  exact ha.1.2.2.1 ⟨⟨ht'.1, by linarith [ht'.2]⟩, hu⟩

/-- **Parts.**  Parallels in a part of a Kirby tangle are parallels in the whole. -/
theorem IsParallel.part {a : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : L.IsParallel a) (hφ : IsPartMap φ)
    (h : HasPart φ L K C 𝒞) : K.IsParallel (φ ∘ a) := by
  have hb := ha.image_subset
  obtain ⟨hp, hper, hc, hu, hr, hd⟩ := ha
  have hi := hφ.injective
  have hφs := hφ.exists_inverse.1
  have hrange : range (fun t => (φ ∘ a) (t, 0)) = φ '' range fun t => a (t, 0) :=
    range_comp φ fun t => a (t, 0)
  have hr' : Disjoint K.dotted ((φ ∘ a) '' (univ ×ˢ Icc 0 1)) := by
    rw [image_comp]
    exact h.disjoint_dotted hφ hb hr
  refine ⟨hp.part hφ, fun t u => congrArg φ (hper t u), ?_, ?_, hr', fun i w hw t u hu e => ?_⟩
  · rw [hrange]
    exact h.image_mem_closedComponents hφ hc
  · rw [image_comp, h.undotted_inter_image hi hb, hu, hrange]
  · have hau := hb (mem_image_of_mem a (show (t, u) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, hu⟩))
    have hw1 : ‖w‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) fun e' =>
      disjoint_left.1 hr' (mem_iUnion.2 ⟨i, w, mem_sphere_zero_iff_norm.2 e', e⟩)
        ⟨(t, u), ⟨trivial, hu⟩, rfl⟩
    have hΔ : K.toKirbyTangle.disk i '' closedBall 0 1 ∈ K.disks := mem_range_self i
    rw [h.disks_eq] at hΔ
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ | hΔ := hΔ
    · obtain ⟨w', hw', e', hv⟩ := (L.isDiskEmbedding j).exists_of_image_eq (K.isDiskEmbedding i)
        hφs hi hφ.injective_fderiv hj hw1 e
      obtain ⟨h1, h2⟩ := hd j w' hw' t u hu e'
      refine ⟨fun h3 => h1 (hv _ ?_), fun v hv => hj.subset (mem_image_of_mem φ (h2 v hv))⟩
      rwa [fderiv_comp _ (hφs.differentiable (by simp) _) (hp.1.differentiable (by simp) _)] at h3
    · exact absurd (mem_image_of_mem φ hau)
        ((h.disjoint_disk _ hΔ).notMem_of_mem_left ⟨w, hw, e⟩)

/-- Slides in a part that is not turned are slides in the whole. -/
theorem IsSlide.part (e : L.IsSlide L') (hφ : IsPartMap φ) (hφ' : Monotone φ)
    (h : HasPart φ L K C 𝒞) (h' : HasPart φ L' K' C 𝒞) : K.IsSlide K' := by
  obtain ⟨a, c, d, r, s, η, B, ha, ⟨hr, hs, hη⟩, hB, hBb, hBd, hBu, haB, haB', hd, hu⟩ := e
  have hi := hφ.injective
  have ha' := ha.part hφ h
  obtain ⟨hφb, k, m, k', m', hk, hk', e⟩ := id hφ
  have h01 := hφ' (show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≤ (1, 0, 1) from
    ⟨zero_le_one, le_rfl, zero_le_one⟩)
  simp only [e, mul_zero, zero_add, mul_one, Prod.mk_le_mk, le_add_iff_nonneg_left] at h01
  replace hk := hk.lt_of_le' h01.1
  replace hk' := hk'.lt_of_le' h01.2.2
  have hsurj : Surjective φ := fun q => ⟨((q.1 - m) / k, q.2.1, (q.2.2 - m') / k'), by
    rw [e]
    ext <;> simp [hk.ne', hk'.ne', mul_div_cancel₀]⟩
  have hx : ∀ x y, k * x + m - (k * y + m) = k * (x - y) := fun x y => by ring
  have hz : ∀ x y, k' * x + m' - (k' * y + m') = k' * (x - y) := fun x y => by ring
  have hP : ∀ {P P' : ℝ × ℝ × ℝ → Prop}, (∀ q, P' (φ q) ↔ P q) →
      φ '' {q ∈ B | P q} = {q ∈ φ '' B | P' q} := fun {P P'} h => by
    rw [show {q ∈ B | P q} = B ∩ φ ⁻¹' {q | P' q} from Set.ext fun q => and_congr_right' (h q).symm,
      image_inter_preimage]
    rfl
  have hφe : ∀ x y : ℝ, k * x + m = k * y + m ↔ x = y := fun x y => by simp [hk.ne']
  refine ⟨φ ∘ a, k * c + m, k' * d + m', k * r, s, k' * η, φ '' B, ha',
    ⟨by positivity, hs, by positivity⟩, ?_, (image_mono hBb).trans hφb.image_subset, ?_, ?_,
    fun t ht u hu => ?_, fun t ht u hu => ?_, ?_, ?_⟩
  · rw [← image_preimage_eq {q : ℝ × ℝ × ℝ | _} hsurj, hB]
    congr 1
    ext q
    simp only [mem_preimage, mem_ofPred_eq, e, hx, hz, abs_mul, abs_of_pos hk, abs_of_pos hk',
      mul_left_comm (2 : ℝ), mul_lt_mul_iff_right₀ hk', mul_left_comm (4 : ℝ),
      mul_lt_mul_iff_right₀ hk]
  · rw [h.disks_eq]
    rintro _ (⟨Δ, hΔ, rfl⟩ | hΔ)
    · exact (disjoint_image_iff hi).2 (hBd Δ hΔ)
    · exact (h.disjoint_disk _ hΔ).mono_right (image_mono hBb)
  · rw [h.undotted_inter_image hi hBb, hBu]
    refine hP fun q => ?_
    rw [e, show k * c + m - 3 * (k * r) = k * (c - 3 * r) + m by ring,
      show k * c + m + k * r = k * (c + r) + m by ring, hφe, hφe]
  · rw [comp_apply, haB t ht u hu, e]
    ext <;> simp only <;> ring
  · rw [comp_apply, hi.mem_set_image]
    exact haB' t ht u hu
  · rw [h.disks_eq, h'.disks_eq, hd]
  · have hCB : C \ φ '' B = C := (h.disjoint.mono_right (image_mono hBb)).sdiff_eq_left
    have hr : range (fun t => (φ ∘ a) (t, 1)) = φ '' range fun t => a (t, 1) :=
      range_comp φ fun t => a (t, 1)
    rw [h'.undotted_eq, hu, image_union, image_sdiff hi, image_union, hP (P' := fun q =>
      (q.1 = k * c + m - 3 * (k * r) ∨ ((q.1 - (k * c + m)) / (k * r),
        (q.2.2 - (k' * d + m')) / (k' * η)) ∈ turns) ∧ q.2.1 = 0), h.undotted_eq, hr]
    · simp only [union_sdiff_distrib, hCB]
      ac_rfl
    · intro q
      rw [e, hx, hz, mul_div_mul_left _ _ hk.ne', mul_div_mul_left _ _ hk'.ne',
        show k * c + m - 3 * (k * r) = k * (c - 3 * r) + m by ring, hφe]

/-! ### Isotopies of the parts of a juxtaposition -/

theorem IsStack.isIsotopic_of_lower {K₁ K₁' : CubeTangle X Z} {K₂ : CubeTangle Z Y}
    (h : K₁.IsStack K₂ K) (h' : K₁'.IsStack K₂ K') (e : K₁.IsIsotopic K₁') : K.IsIsotopic K' :=
  e.part isPartMap_lower h.hasPart_lower h'.hasPart_lower

theorem IsStack.isIsotopic_of_upper {K₁ : CubeTangle X Z} {K₂ K₂' : CubeTangle Z Y}
    (h : K₁.IsStack K₂ K) (h' : K₁.IsStack K₂' K') (e : K₂.IsIsotopic K₂') : K.IsIsotopic K' :=
  e.part isPartMap_upper h.hasPart_upper h'.hasPart_upper

/-! ### 2-equivalence of the parts of a juxtaposition -/

/-- 2-equivalent parts make 2-equivalent wholes. -/
theorem TwoEquivalent.part (e : L.TwoEquivalent L') (hφ : IsPartMap φ) (hφ' : Monotone φ)
    (hex : ∀ L'' : CubeTangle X₁ Y₁, ∃ K'' : CubeTangle X Y, HasPart φ L'' K'' C 𝒞)
    (h : HasPart φ L K C 𝒞) (h' : HasPart φ L' K' C 𝒞) : K.TwoEquivalent K' := by
  induction e generalizing K K' with
  | rel _ _ e =>
    refine .rel _ _ ?_
    rcases e with e | e | e | e
    exacts [Or.inl (e.part hφ h h'), Or.inr (Or.inl (e.part hφ h h')),
      Or.inr (Or.inr (Or.inl (e.part hφ h h'))), Or.inr (Or.inr (Or.inr (e.part hφ hφ' h h')))]
  | refl _ => exact .rel _ _ (Or.inl (isIsotopic_of_undotted_eq
      (h.undotted_eq.trans h'.undotted_eq.symm) (h.disks_eq.trans h'.disks_eq.symm)))
  | symm _ _ _ ih => exact .symm _ _ (ih h' h)
  | trans _ L'' _ _ _ ih ih' =>
    obtain ⟨K'', h''⟩ := hex L''
    exact .trans _ _ _ (ih h h'') (ih' h'' h')

theorem IsStack.twoEquivalent {K₁ K₁' : CubeTangle X Z} {K₂ K₂' : CubeTangle Z Y}
    (h : K₁.IsStack K₂ K) (h' : K₁'.IsStack K₂' K') (e₁ : K₁.TwoEquivalent K₁')
    (e₂ : K₂.TwoEquivalent K₂') : K.TwoEquivalent K' := by
  obtain ⟨M, hM⟩ := exists_isStack K₁' K₂
  have hl : Monotone fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 / 2) := fun _ _ h =>
    ⟨h.1, h.2.1, div_le_div_of_nonneg_right h.2.2 zero_le_two⟩
  have hu : Monotone fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, (q.2.2 + 1) / 2) := fun _ _ h =>
    ⟨h.1, h.2.1, div_le_div_of_nonneg_right (add_le_add h.2.2 le_rfl) zero_le_two⟩
  exact .trans _ _ _ (e₁.part isPartMap_lower hl (fun L => (exists_isStack L K₂).imp fun _ h =>
    h.hasPart_lower) h.hasPart_lower hM.hasPart_lower) (e₂.part isPartMap_upper hu (fun L =>
      (exists_isStack K₁' L).imp fun _ h => h.hasPart_upper) hM.hasPart_upper h'.hasPart_upper)

theorem IsHalves.twoEquivalent {K₁ K₁' : CubeTangle X₁ Y₁} {K₂ K₂' : CubeTangle X₂ Y₂}
    (h : K₁.IsHalves K₂ K) (h' : K₁'.IsHalves K₂' K') (e₁ : K₁.TwoEquivalent K₁')
    (e₂ : K₂.TwoEquivalent K₂') : K.TwoEquivalent K' := by
  obtain ⟨rfl, rfl⟩ := h.eq_endHalves
  have hex := fun (L₁ : CubeTangle X₁ Y₁) (L₂ : CubeTangle X₂ Y₂) =>
    exists_isHalves L₁ L₂ (fun _ => mem_endHalves) fun _ => mem_endHalves
  obtain ⟨M, hM⟩ := hex K₁' K₂
  have hl : Monotone fun q : ℝ × ℝ × ℝ => (q.1 / 2, q.2) := fun _ _ h =>
    ⟨div_le_div_of_nonneg_right h.1 zero_le_two, h.2⟩
  have hr : Monotone fun q : ℝ × ℝ × ℝ => ((q.1 + 1) / 2, q.2) := fun _ _ h =>
    ⟨div_le_div_of_nonneg_right (add_le_add h.1 le_rfl) zero_le_two, h.2⟩
  exact .trans _ _ _ (e₁.part isPartMap_left hl (fun L => (hex L K₂).imp fun _ h => h.hasPart_left)
    h.hasPart_left hM.hasPart_left) (e₂.part isPartMap_right hr (fun L => (hex K₁' L).imp fun _ h =>
      h.hasPart_right) hM.hasPart_right h'.hasPart_right)

end Kirby.CubeTangle

end
