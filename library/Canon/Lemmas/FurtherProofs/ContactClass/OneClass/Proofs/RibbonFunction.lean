/-
Functions that measure the distance from loops in a page.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RibbonFunction
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SurfaceRibbon
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.PageHeight

/-!
# Functions about loops in a page

Some loops in a page have functions near them that vanish on them and have no other critical points.
The page is a part of a closed surface, where such functions are sums of squares; the pages near it
turn back to it.

## Main results

* `FurtherProofs.ContactClass.exists_pageProjection`: the projection to a page.
* `FurtherProofs.ContactClass.exists_isRibbonFunction`: the function.
-/

open Set Function Filter Topology ContactClass FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- The pages near a page turn back to it. -/
theorem exists_pageProjection (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π) :
    ∃ (D : Set M) (q : M → M), IsOpen D ∧ openPage L π ⊆ D ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ q D ∧
      MapsTo q D (openPage L π) ∧ ∀ x ∈ openPage L π, q x = x := by
  obtain ⟨hsm, -, T, -, hπ⟩ := hB
  obtain ⟨H, hH, -, hturn, -⟩ := exists_pageTurn hsm hπ
  obtain ⟨-, hH0, hHB, hHπ⟩ := hturn
  have hBc : IsClosed (⋃ i, range (L i)) :=
    isClosed_iUnion_of_finite fun i => (L.isCompact_range i).isClosed
  have hD : IsOpen ((⋃ i, range (L i))ᶜ ∩ π ⁻¹' {z | -z ∈ Complex.slitPlane}) :=
    ContinuousOn.isOpen_inter_preimage (fun x hx => (hsm x hx).1.continuousAt.continuousWithinAt)
      hBc.isOpen_compl (Complex.isOpen_slitPlane.preimage continuous_neg)
  refine ⟨_, fun x => H (-(Complex.log (-π x)).im) x, hD,
    fun x hx => ⟨hx.2, by simp [show π x = -1 from hx.1]⟩,
    fun x hx => ContMDiffAt.contMDiffWithinAt ?_, fun x hx => ⟨?_, fun hxB => hx.1 ?_⟩,
    fun x hx => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => -(Complex.log (-z)).im) (π x) :=
      (Complex.imCLM.contDiff.contDiffAt.comp _ (((Complex.contDiffAt_log
        hx.2).restrict_scalars ℝ).comp _ contDiff_neg.contDiffAt)).neg
    exact (hH.contMDiffAt (x := (-(Complex.log (-π x)).im, x))).comp (f := fun x =>
      (-(Complex.log (-π x)).im, x)) x
      ((h1.contMDiffAt.comp x (hsm x hx.1).1).prodMk contMDiffAt_id)
  · have h1 := Complex.norm_mul_exp_arg_mul_I (-π x)
    rw [norm_neg, (hsm x hx.1).2.1, Complex.ofReal_one, one_mul] at h1
    refine (hHπ _ x hx.1).trans ?_
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (-π x).arg := ⟨_, rfl⟩
    rw [Complex.log_im, ← hθ, Circle.coe_exp, neg_eq_iff_eq_neg.1 (h1.symm.trans (by rw [← hθ])),
      mul_neg, ← Complex.exp_add]
    simp
  · have h1 := hHB (-(Complex.log (-π x)).im) _ hxB
    exact (H _).injective h1 ▸ hxB
  · have h1 : -(Complex.log (-π x)).im = 0 := by simp [show π x = -1 from hx.1]
    simp only [h1]
    exact hH0 x

/-- **Functions about loops in a page.**  Near the loops dual to some strips, in a given
neighbourhood, there is a function that measures the distance from them. -/
theorem exists_isRibbonFunction (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    {T : Knot.Tube L} {δ : ℝ} {κ : Type} [Finite κ] {F : κ → ℝ × ℝ → M}
    (hF : IsStripSystem π T δ F) {w : M} {g : κ → ℝ → M} (hg : IsDualLoops π L F w g) {N : Set M}
    (hN : N ∈ 𝓝ˢ (⋃ i, g i '' Icc 0 1)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ (V : Set M) (ε ρ : ℝ) (f : M → ℝ), V ⊆ N ∧ 0 < ε ∧ 0 < ρ ∧ ρ < ρ₀ ∧
      IsRibbonFunction π (openPage L π) F (⋃ i, g i '' Icc 0 1) V ε ρ f := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨∅, 1, ρ₀ / 2, 0, empty_subset _, one_pos, half_pos hρ₀, half_lt_self hρ₀, ?_⟩
    constructor <;> simp
  obtain ⟨T', -, hπ⟩ := hB.2.2
  obtain ⟨X, _, _, _, _, _, -, ι, h, hemb, hι, hrange, hh, -, hh0, hh1, -, hlift⟩ :=
    exists_pageHeight o hB.1 hπ
  have hP : ∀ y, 0 < h y ↔ ι y ∈ openPage L π := fun y => by
    rw [lt_iff_le_and_ne, hh0, ne_comm, ne_eq, hh1]
    exact ⟨fun h1 => ⟨h1.1.resolve_left h1.2, h1.2⟩, fun h1 => ⟨Or.inr h1.1, h1.2⟩⟩
  have hPr : openPage L π ⊆ range ι := fun x hx => hrange ▸ Or.inr (Or.inr hx.1)
  obtain ⟨i₀⟩ := id hκ
  have hX : Nonempty X := by
    obtain ⟨y, -⟩ := hPr (hg.mem_page i₀ 0)
    exact ⟨y⟩
  let l : M → X := invFun ι
  have hl : ∀ x ∈ openPage L π, ι (l x) = x := fun x hx => invFun_eq (hPr hx)
  have hlι : ∀ y, l (ι y) = y := leftInverse_invFun hemb.injective
  -- maps to the page are maps to the surface
  have hloc : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (_ : Module.finrank ℝ E' = 2)
      {c : E' → M} {z : E'}, (∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E') (𝓡 3) ∞ c y ∧ c y ∈ openPage L π) →
      Injective (mfderiv 𝓘(ℝ, E') (𝓡 3) c z) →
      IsLocalDiffeomorphAt 𝓘(ℝ, E') (𝓡 2) ∞ (l ∘ c) z := by
    intro E' _ _ hE' c z hc hinj
    have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
    obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 hc
    have h1 : ContMDiffOn 𝓘(ℝ, E') (𝓡 2) ∞ (l ∘ c) U := hlift (ContMDiffOn.congr
      (fun y hy => (hU y hy).1.contMDiffWithinAt) fun y hy => hl _ (hU y hy).2)
    have h2 : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E') (𝓡 2) ∞ (l ∘ c) y := by
      filter_upwards [hUo.mem_nhds hzU] with y hy using h1.contMDiffAt (hUo.mem_nhds hy)
    have h3 : c =ᶠ[𝓝 z] ι ∘ l ∘ c := hc.mono fun y hy => (hl _ hy.2).symm
    have h4 : Injective (mfderiv 𝓘(ℝ, E') (𝓡 2) (l ∘ c) z) := by
      rw [h3.mfderiv_eq, mfderiv_comp z (hι.mdifferentiableAt (by simp))
        (h2.self_of_nhds.mdifferentiableAt (by simp))] at hinj
      exact Injective.of_comp hinj
    let D : E' →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, E') (𝓡 2) (l ∘ c) z
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint h2 ⟨h4,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
          (by rw [hE', finrank_euclideanSpace_fin])).1 h4⟩
  have hgl : ∀ i u, ι (l (g i u)) = g i u := fun i u => hl _ (hg.mem_page i u)
  have hFl : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, F i p ∈ openPage L π := fun i p hp =>
    hF.mem_page i p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  have hBc : IsClosed (⋃ i, range (L i)) :=
    isClosed_iUnion_of_finite fun i => (L.isCompact_range i).isClosed
  have hbox : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  have hgs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (l ∘ g i) := fun i => contMDiffOn_univ.1 (hlift (by
    rw [show ι ∘ l ∘ g i = g i from funext (hgl i)]
    exact (hg.contMDiff i).contMDiffOn))
  obtain ⟨χ, a, hχ, hχ0, hχπ, ha, ha1, hga⟩ := hg.exists_star
  have hχB : ∀ᶠ y in 𝓝 0, χ y ∉ ⋃ i, range (L i) := by
    refine hχ.self_of_nhds.continuousAt.eventually (hBc.isOpen_compl.mem_nhds ?_)
    have h1 : g i₀ 0 = χ 0 := by simpa using (hga i₀).self_of_nhds.1
    exact h1 ▸ (hg.mem_page i₀ 0).2
  have hsys : IsLoopSystem (E := EuclideanSpace ℝ (Fin 2)) (fun i => l ∘ g i) (l w) (l ∘ χ) a
      fun i => l ∘ F i :=
    { contMDiff := hgs
      mfderiv_ne_zero := fun i u h0 => hg.mfderiv_ne_zero i u (by
        have h1 := mfderiv_comp u (hι.mdifferentiableAt (by simp))
          ((hgs i).mdifferentiableAt (x := u) (by simp))
        rw [show ι ∘ l ∘ g i = g i from funext (hgl i)] at h1
        rw [h1]
        exact (congrArg (mfderiv (𝓡 2) (𝓡 3) ι _) h0).trans (map_zero (mfderiv (𝓡 2) (𝓡 3) ι _)))
      apply_zero := fun i => congrArg l (hg.apply_zero i)
      apply_one := fun i => congrArg l (hg.apply_one i)
      eq_of_eq := fun i k u hu v hv he => hg.eq_of_eq i k u hu v hv (by
        rw [← hgl i, ← hgl k]
        exact congrArg ι he)
      isLocalDiffeomorphAt_star := hloc (by simp) (by
        filter_upwards [hχ, hχπ, hχB] with y h1 h2 h3 using ⟨h1, h2, h3⟩) hχ0
      injective_ray := ha
      norm_ray := ha1
      apply_ray := fun i => (hga i).mono fun u hu => ⟨congrArg l hu.1, congrArg l hu.2⟩
      isLocalDiffeomorphAt_strip := fun i => hloc (by simp) (by
        filter_upwards [hbox.mem_nhds (by norm_num)] with p hp using
          ⟨(hF.contMDiffOn i).contMDiffAt (hbox.mem_nhds hp), hFl i p hp⟩)
        (hF.mfderiv_injective i _ (by norm_num))
      exists_apply_half := fun i => (hg.exists_crossing i).imp fun c hc =>
        ⟨hc.1, hc.2.mono fun u hu => congrArg l hu⟩ }
  -- the function on the surface
  have hΓ : ∀ x ∈ openPage L π, l x ∈ (⋃ i, (l ∘ g i) '' Icc 0 1) ↔ x ∈ ⋃ i, g i '' Icc 0 1 := by
    intro x hx
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨u, hu, by rw [← hgl, ← hl x hx]; exact congrArg ι he⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  obtain ⟨V, ε, ρ, f, hVN, hε, hρ, hρ1, hf⟩ := hsys.exists_isSurfaceRibbon (by simp)
    (N := ι ⁻¹' interior N ∩ h ⁻¹' Ioi 0) (((isOpen_interior.preimage hemb.continuous).inter
      (isOpen_Ioi.preimage hh.continuous)).mem_nhdsSet.2 (by
        rintro x hx
        obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
        refine ⟨?_, (hP _).2 ((hgl i u).symm ▸ hg.mem_page i u)⟩
        rw [mem_preimage, comp_apply, hgl]
        exact subset_interior_iff_mem_nhdsSet.2 hN (mem_iUnion.2 ⟨i, u, hu, rfl⟩)))
    (lt_min hρ₀ (by norm_num : (0 : ℝ) < 1 / 4))
  -- back to the manifold
  obtain ⟨D, q, hD, hPD, hq, hqD, hqP⟩ := exists_pageProjection hB
  have hqs : ContMDiffOn (𝓡 3) (𝓡 2) ∞ (l ∘ q) D :=
    hlift (hq.congr fun x hx => hl _ (hqD hx))
  have hV : ∀ y ∈ V, ι y ∈ ((D ∩ (l ∘ q) ⁻¹' V) ∩ interior N) ∩ openPage L π ∧
      f (l (q (ι y))) = f y := fun y hy => by
    have h1 : ι y ∈ openPage L π := (hP y).1 (hVN hy).2
    have h2 : l (q (ι y)) = y := by rw [hqP _ h1, hlι]
    exact ⟨⟨⟨⟨hPD h1, by rwa [mem_preimage, comp_apply, h2]⟩, (hVN hy).1⟩, h1⟩, congrArg f h2⟩
  have hV' : ∀ x ∈ ((D ∩ (l ∘ q) ⁻¹' V) ∩ interior N) ∩ openPage L π, ∃ y ∈ V, ι y = x :=
    fun x hx => ⟨l x, by simpa [hqP x hx.2] using hx.1.1.2, hl x hx.2⟩
  have hsq : ∀ p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ,
      p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    have h1 := hρ1.trans_le (min_le_right _ _)
    exact prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (Icc_subset_Ioo (by linarith) (by linarith))
  refine ⟨(D ∩ (l ∘ q) ⁻¹' V) ∩ interior N, ε, ρ, fun x => f (l (q x)),
    inter_subset_right.trans interior_subset, hε, hρ, hρ1.trans_le (min_le_left _ _),
    { isOpen := (hqs.continuousOn.isOpen_inter_preimage hD hf.isOpen).inter isOpen_interior
      subset := fun x hx => ?_
      continuousOn := hf.continuous.comp_continuousOn (hqs.continuousOn.mono
        (inter_subset_left.trans inter_subset_left))
      nonneg := fun x _ => hf.nonneg _
      eq_zero_iff := fun x hx => ?_
      isCompact := ?_
      contMDiffAt := fun x hx hx0 _ => (hf.contMDiffAt _ hx.1.2 hx0).comp x
        (hqs.contMDiffAt (hD.mem_nhds hx.1.1))
      exists_ne_zero := fun x hx hx0 _ => ?_
      apply_square := fun i p hp => ?_ }⟩
  · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
    have h1 := (hV _ (hf.subset (mem_iUnion.2 ⟨i, u, hu, rfl⟩))).1.1
    rwa [comp_apply, hgl] at h1
  · obtain ⟨y, hy, rfl⟩ := hV' x hx
    rw [(hV y hy).2, hf.eq_zero_iff y hy, ← hΓ _ hx.2, hlι]
  · convert hf.isCompact.image hemb.continuous using 1
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxε⟩
      obtain ⟨y, hy, rfl⟩ := hV' x hx
      exact ⟨y, ⟨hy, (hV y hy).2 ▸ hxε⟩, rfl⟩
    · rintro _ ⟨y, ⟨hy, hyε⟩, rfl⟩
      exact ⟨(hV y hy).1, (hV y hy).2.trans_le hyε⟩
  · obtain ⟨y, hy, rfl⟩ := hV' x hx
    rw [(hV y hy).2] at hx0
    obtain ⟨u, hu⟩ : ∃ u, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f y u ≠ 0 := by
      by_contra! h1
      exact hf.mfderiv_ne_zero y hy hx0 (ContinuousLinearMap.ext h1)
    have hιd : MDifferentiableAt (𝓡 2) (𝓡 3) ι y := hι.mdifferentiableAt (by simp)
    refine ⟨mfderiv (𝓡 2) (𝓡 3) ι y u, ?_, ?_⟩
    · have h1 := mfderiv_comp y ((hB.1 _ hx.2.2).1.mdifferentiableAt (by simp)) hιd
      have h2 : π ∘ ι =ᶠ[𝓝 y] fun _ => -1 := by
        filter_upwards [hf.isOpen.mem_nhds hy] with z hz using (hV z hz).1.2.1
      rw [h2.mfderiv_eq, mfderiv_const] at h1
      exact (congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => l u) h1).symm
    · have h0 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => f (l (q x))) (ι y) := by
        have h1 := hx.1.1
        have h2 : l (q (ι y)) = y := by rw [hqP _ hx.2, hlι]
        exact (ContMDiffAt.comp (g := f) (f := l ∘ q) (ι y) (hf.contMDiffAt _ h1.2 (by
          rwa [comp_apply, h2])) (hqs.contMDiffAt (hD.mem_nhds h1.1))).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp y h0 hιd
      have h2 : (fun x => f (l (q x))) ∘ ι =ᶠ[𝓝 y] f := by
        filter_upwards [hf.isOpen.mem_nhds hy] with z hz using (hV z hz).2
      rw [h2.mfderiv_eq] at h1
      exact fun h3 => hu ((congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => l u) h1).trans h3)
  · have h1 := hf.apply_square i p hp
    have h2 := hV _ h1.1
    rw [comp_apply, hl _ (hFl i p (hsq p hp))] at h2
    exact ⟨h2.1, h2.2.trans h1.2⟩

end FurtherProofs.ContactClass
