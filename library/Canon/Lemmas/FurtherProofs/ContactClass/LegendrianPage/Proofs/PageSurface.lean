/-
The closed page of an open book as a part of a closed surface, and loops in it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.ArcSides
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PageBouquet
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PeakFunction
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.RibbonFunction

/-!
# Loops in a page as loops in a surface

The closed page of an open book is the part of a closed surface where a regular function is not
negative.  Loops through a point of the page are loops in this part, and the other way round.

## Main definitions

* `FurtherProofs.ContactClass.IsPagePart π L ι h r`: the page as a part of a surface.

## Main results

* `FurtherProofs.ContactClass.exists_isPagePart`: the surface.
* `FurtherProofs.ContactClass.IsPagePart.exists_isPositiveSystem`: loops of the surface.
* `FurtherProofs.ContactClass.IsPagePart.isPageBouquet`: loops of the page.
-/

open Set Function Filter Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {w : M}

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {ι : X → M} {h : X → ℝ} {r : M → X}

/-- The closed page of angle `π` is the part of the surface `X` where the function `h` is not
negative, and near the open page there is a smooth retraction `r` to it. -/
structure IsPagePart (π : M → ℂ) (L : Knot.Link (𝓡 3) M n) (ι : X → M) (h : X → ℝ) (r : M → X) :
    Prop where
  isEmbedding : IsEmbedding ι
  contMDiff : ContMDiff (𝓡 2) (𝓡 3) ∞ ι
  image_eq : ι '' {y | 0 ≤ h y} = (⋃ i, range (L i)) ∪ {q | π q = -1}
  eq_zero_iff : ∀ y, h y = 0 ↔ ι y ∈ ⋃ i, range (L i)
  contMDiffAt : ∀ x ∈ openPage L π, ContMDiffAt (𝓡 3) (𝓡 2) ∞ r x
  apply_eq : ∀ y, 0 < h y → r (ι y) = y

namespace IsPagePart

variable (hX : IsPagePart π L ι h r)
include hX

omit [IsManifold (𝓡 2) ∞ X] in
/-- The open page is the part where the function is positive. -/
theorem pos_iff (y : X) : 0 < h y ↔ ι y ∈ openPage L π := by
  have h1 : 0 ≤ h y ↔ ι y ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} := by
    rw [← hX.image_eq, hX.isEmbedding.injective.mem_set_image, mem_ofPred_eq]
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, hX.eq_zero_iff, h1]
  exact ⟨fun h => ⟨h.1.resolve_left h.2, h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- The points of the open page. -/
theorem apply_retraction {x : M} (hx : x ∈ openPage L π) : ι (r x) = x := by
  obtain ⟨y, -, rfl⟩ := hX.image_eq.ge (Or.inr hx.1)
  rw [hX.apply_eq y ((hX.pos_iff y).2 hx)]

omit [IsManifold (𝓡 2) ∞ X] in
/-- The page is immersed. -/
theorem injective_mfderiv [T2Space M] {y : X} (hy : 0 < h y) (hh : Continuous h) :
    Injective (mfderiv (𝓡 2) (𝓡 3) ι y) := by
  have h1 : r ∘ ι =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_lt continuous_const hh).mem_nhds hy] with z hz using hX.apply_eq z hz
  have h2 := mfderiv_comp y ((hX.contMDiffAt _ ((hX.pos_iff y).1 hy)).mdifferentiableAt (by simp))
    (hX.contMDiff.mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_id] at h2
  exact Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 2) r (ι y)) fun a b hab => by
    exact (DFunLike.congr_fun h2 a).trans (hab.trans (DFunLike.congr_fun h2 b).symm)

/-- An immersed disc in the page is a chart of the surface. -/
theorem isLocalDiffeomorphAt {c : ℂ → M} {z : ℂ}
    (hc : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ c y ∧ c y ∈ openPage L π)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) c z)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (r ∘ c) z := by
  have h1 : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (r ∘ c) y :=
    hc.mono fun y hy => (hX.contMDiffAt _ hy.2).comp y hy.1
  have h2 : c =ᶠ[𝓝 z] ι ∘ r ∘ c := hc.mono fun y hy => (hX.apply_retraction hy.2).symm
  rw [h2.mfderiv_eq, mfderiv_comp z (hX.contMDiff.mdifferentiableAt (by simp))
    (h1.self_of_nhds.mdifferentiableAt (by simp))] at hinj
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (r ∘ c) z
  have h3 : Injective D := Injective.of_comp hinj
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint h1 ⟨h3,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
        (by simp)).1 h3⟩

/-- **Loops in the page** are loops in the surface. -/
theorem exists_isPositiveSystem [T2Space M] {κ : Type*} [Nonempty κ] {g : κ → ℝ → M}
    (hg : IsPageBouquet π L w g) (hr : ReachesBinding π L (⋃ i, g i '' Icc 0 1)) :
    ∃ χ a S, IsPositiveSystem h (fun i => r ∘ g i) (r w) χ a S := by
  have hgr : ∀ i u, ι (r (g i u)) = g i u := fun i u => hX.apply_retraction (hg.mem_page i u)
  have hgs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (r ∘ g i) := fun i u =>
    (hX.contMDiffAt _ (hg.mem_page i u)).comp u (hg.contMDiff i u)
  have hg0 : ∀ i u, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (r ∘ g i) u (1 : ℝ) ≠ 0 := fun i u h0 =>
    hg.mfderiv_ne_zero i u (by
      have h1 := mfderiv_comp u (hX.contMDiff.mdifferentiableAt (by simp))
        ((hgs i).mdifferentiableAt (x := u) (by simp))
      rw [show ι ∘ r ∘ g i = g i from funext (hgr i)] at h1
      rw [h1]
      exact (congrArg (mfderiv (𝓡 2) (𝓡 3) ι _) h0).trans (map_zero (mfderiv (𝓡 2) (𝓡 3) ι _)))
  choose S hS hSg using fun i =>
    exists_stripAlong (t := 1 / 2) (Eventually.of_forall (hgs i)) (hg0 i _)
  obtain ⟨χ, a, hχ, hχπ⟩ := hg.exists_star
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hχw : χ 0 = g i₀ 0 := by simpa using (hχ.eq_ray i₀).self_of_nhds.1.symm
  have hχB : ∀ᶠ z in 𝓝 0, χ z ∉ ⋃ i, range (L i) :=
    hχ.contMDiffAt.self_of_nhds.continuousAt.eventually
      (L.isClosed_carrier.isOpen_compl.mem_nhds (hχw ▸ (hg.mem_page i₀ 0).2))
  refine ⟨r ∘ χ, a, S, ⟨⟨hgs, hg0, fun i => congrArg r (hg.apply_zero i),
    fun i => congrArg r (hg.apply_one i), fun i k u hu v hv he => hg.eq_of_eq i k u hu v hv (by
      rw [← hgr i, ← hgr k]
      exact congrArg ι he), hX.isLocalDiffeomorphAt (by
        filter_upwards [hχ.contMDiffAt, hχπ, hχB] with z h1 h2 h3 using ⟨h1, h2, h3⟩)
      hχ.injective_mfderiv, hχ.injective, hχ.norm_eq,
    fun i => (hχ.eq_ray i).mono fun u hu => ⟨congrArg r hu.1, congrArg r hu.2⟩, hS,
    fun i => ⟨1, one_pos, (hSg i).mono fun u hu => by rw [one_mul, hu]⟩⟩,
    fun i u => (hX.pos_iff _).2 ((hgr i u).symm ▸ hg.mem_page i u), fun x hx hxΓ => ?_⟩⟩
  obtain ⟨C, hC, hCc, hxC, b, hbC, hb⟩ := hr (ι x) ⟨(hX.pos_iff x).1 hx, fun hm => hxΓ (by
    obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, u, hu, (congrArg r he).trans (hX.apply_eq x hx)⟩)⟩
  have hCX : ∀ q ∈ C, ∃ y, 0 ≤ h y ∧ ι y = q := fun q hq => hX.image_eq.ge (hC hq).1
  refine ⟨ι ⁻¹' C, fun y hy => ⟨?_, fun hm => (hC hy).2 ?_⟩, ?_, hxC, ?_⟩
  · obtain ⟨z, hz, hzy⟩ := hCX _ hy
    rwa [hX.isEmbedding.injective hzy] at hz
  · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, u, hu, (hgr i u).symm⟩
  · rwa [← hX.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    exact fun q hq => (hCX q hq).imp fun y hy => hy.2
  · obtain ⟨y, -, rfl⟩ := hCX b hbC
    exact ⟨y, hbC, (hX.eq_zero_iff y).2 hb⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- **Loops in the surface** are loops in the page. -/
theorem isPageBouquet [T2Space M] (hh : Continuous h) {κ : Type*} [Nonempty κ] {g : κ → ℝ → X}
    {w : X} {χ : ℂ → X} {a : κ × Bool → ℂ} {S : κ → ℝ × ℝ → X}
    (hg : IsPositiveSystem h g w χ a S) : IsPageBouquet π L (ι w) (fun i => ι ∘ g i) ∧
      ReachesBinding π L (⋃ i, (ι ∘ g i) '' Icc 0 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hχ0 : χ 0 = g i₀ 0 := by simpa using (hg.apply_ray i₀).self_of_nhds.1.symm
  obtain ⟨Φ, hΦ0, hΦ⟩ := id hg.isLocalDiffeomorphAt_star
  have hχ : ∀ᶠ z in 𝓝 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ z := by
    filter_upwards [Φ.open_source.mem_nhds hΦ0] with z hz using ⟨Φ, hz, hΦ⟩
  refine ⟨⟨fun i => hX.contMDiff.comp (hg.contMDiff i), fun i u h0 => hg.mfderiv_ne_zero i u ?_,
    fun i u => (hX.pos_iff _).1 (hg.pos i u), fun i => congrArg ι (hg.apply_zero i),
    fun i => congrArg ι (hg.apply_one i),
    fun i k u hu v hv he => hg.eq_of_eq i k u hu v hv (hX.isEmbedding.injective he),
    ι ∘ χ, a, ⟨hχ.mono fun z hz => hX.contMDiff.contMDiffAt.comp z hz.contMDiffAt, ?_,
      hg.injective_ray, hg.norm_ray,
      fun i => (hg.apply_ray i).mono fun u hu => ⟨congrArg ι hu.1, congrArg ι hu.2⟩⟩, ?_⟩,
    fun x ⟨hx, hxΓ⟩ => ?_⟩
  · refine hX.injective_mfderiv (hg.pos i u) hh (Eq.trans ?_ (map_zero _).symm)
    exact (mfderiv_comp_apply u (hX.contMDiff.mdifferentiableAt (by simp))
      ((hg.contMDiff i).mdifferentiableAt (by simp)) (1 : ℝ)).symm.trans h0
  · rw [mfderiv_comp 0 (hX.contMDiff.mdifferentiableAt (by simp))
      (hχ.self_of_nhds.contMDiffAt.mdifferentiableAt (by simp))]
    exact (hX.injective_mfderiv (hχ0 ▸ hg.pos i₀ 0) hh).comp
      (hχ.self_of_nhds.mfderivToContinuousLinearEquiv (by simp)).injective
  · filter_upwards [hχ.self_of_nhds.contMDiffAt.continuousAt.eventually
      ((isOpen_lt continuous_const hh).mem_nhds (hχ0 ▸ hg.pos i₀ 0))] with z hz
    exact ((hX.pos_iff _).1 hz).1
  · obtain ⟨y, -, rfl⟩ := hX.image_eq.ge (Or.inr hx.1)
    obtain ⟨C, hC, hCc, hyC, b, hbC, hb⟩ := hg.exists_reaching y ((hX.pos_iff y).2 hx) fun hm => by
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hm
      exact hxΓ (mem_iUnion.2 ⟨i, u, hu, rfl⟩)
    refine ⟨ι '' C, ?_, hCc.image ι hX.isEmbedding.continuous.continuousOn, ⟨y, hyC, rfl⟩,
      ι b, ⟨b, hbC, rfl⟩, (hX.eq_zero_iff b).1 hb⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hX.image_eq.le ⟨z, (hC hz).1, rfl⟩, fun hm => (hC hz).2 ?_⟩
    obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, u, hu, hX.isEmbedding.injective he⟩

end IsPagePart

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The closed page lies in a closed surface**, as the part where a regular function is not
negative. -/
theorem exists_isPagePart (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hP : (openPage L π).Nonempty) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Manifold.Orientation (𝓡 2) X) (ι : X → M) (h : X → ℝ) (r : M → X),
      IsPagePart π L ι h r ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y)) ∧
      ι '' {y | h y ≤ 0} = (⋃ i, range (L i)) ∪ {q | π q = 1} := by
  obtain ⟨hsm, -, T, -, hπ⟩ := id hB
  obtain ⟨X, _, _, _, _, _, oX, ι, h, hem, hι, hrange, hh, hreg, hnn, hz, -, hlift⟩ :=
    exists_pageHeight o hsm hπ
  obtain ⟨D, q, hD, hPD, hq, hqD, hqP⟩ := exists_pageProjection hB
  have hPr : openPage L π ⊆ range ι := fun x hx => hrange ▸ Or.inr (Or.inr hx.1)
  have : Nonempty X := by
    obtain ⟨x, hx⟩ := hP
    exact (hPr hx).nonempty
  have hpos : ∀ y, 0 < h y → ι y ∈ openPage L π := fun y hy =>
    have h1 := mt (hz y).2 hy.ne'
    ⟨((hnn y).1 hy.le).resolve_left h1, h1⟩
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oX, ι, h,
    fun x => invFun ι (q x), ⟨hem, hι, ?_, hz, fun x hx => ?_, fun y hy => ?_⟩, hh, hreg, ?_⟩
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hnn y).1 hy
    · obtain ⟨y, rfl⟩ := hrange.ge (hx.imp_right Or.inr)
      exact ⟨y, (hnn y).2 hx, rfl⟩
  · exact (hlift (hq.congr fun x hx => invFun_eq (hPr (hqD hx)))).contMDiffAt
      (hD.mem_nhds (hPD hx))
  · rw [hqP _ (hpos y hy), leftInverse_invFun hem.injective]
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rcases hrange.le (mem_range_self y) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact Or.inl ((hz y).1 (le_antisymm hy ((hnn y).2 (Or.inr h1))))
    · obtain ⟨y, rfl⟩ := hrange.ge (hx.imp_right Or.inl)
      refine ⟨y, show h y ≤ 0 from not_lt.1 fun hy => ?_, rfl⟩
      have h1 := hx.resolve_left (hpos y hy).2
      rw [mem_ofPred_eq, (hpos y hy).1] at h1
      norm_num at h1

end FurtherProofs.ContactClass
