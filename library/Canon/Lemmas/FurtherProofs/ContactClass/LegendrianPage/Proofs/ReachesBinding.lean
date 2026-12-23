/-
Legendrian loops in a page do not close off a part of it.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.DoubleSurface
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.LegendrianRegion
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PageBouquet
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms

/-!
# Legendrian loops in a page

The page of an open book is a part of a closed surface, on which the derivative of an adapted form
is an area form.  So every part of the page off a bouquet of Legendrian loops reaches the binding.

## Main results

* `FurtherProofs.ContactClass.IsPageBouquet.reachesBinding`: the points of the page are joined to
  the binding off the loops.
-/

open Set Function Filter Topology ContactClass Manifold3 Module GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

section Star

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {κ : Type*}
  {g : κ → ℝ → M} {χ : ℂ → M} {a : κ × Bool → ℂ}

/-- The velocity of a ray of the disc. -/
theorem IsStar.mfderiv_ray (h : IsStar g χ a) (c : ℂ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => χ (u * c)) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 c := by
  have h0 : ((0 : ℝ) : ℂ) * c = 0 := by rw [Complex.ofReal_zero, zero_mul]
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * c) c 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const c
  have h2 := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (f := fun u : ℝ => (u : ℂ) * c)
    (h.contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
    h1.differentiableAt.mdifferentiableAt h0 (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h2
  have h3 : fderiv ℝ (fun u : ℝ => (u : ℂ) * c) 0 1 = c :=
    fderiv_apply_one_eq_deriv.trans h1.deriv
  exact h2.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0) h3)

/-- A loop of the star that returns along the line on which it leaves goes round smoothly. -/
theorem IsStar.eventually_eq (h : IsStar g χ a) {i : κ}
    (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (g i)) {r : ℝ}
    (hr : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      r • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) :
    ∀ᶠ s in 𝓝 (0 : ℝ), g i (1 + s) = g i s := by
  have h0 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 (a (i, false)) := by
    have h1 : g i =ᶠ[𝓝 0] fun u => χ (u * a (i, false)) := (h.eq_ray i).mono fun u hu => hu.1
    exact (DFunLike.congr_fun h1.mfderiv_eq (1 : ℝ)).trans (h.mfderiv_ray _)
  have h1 : -(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 (a (i, true)) := by
    have h2 : (fun u => g i (1 - u)) =ᶠ[𝓝 0] fun u => χ (u * a (i, true)) :=
      (h.eq_ray i).mono fun u hu => hu.2
    have h3 : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h4 := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (f := fun u : ℝ => 1 - u)
      (hg.mdifferentiableAt (by simp)) h3.differentiableAt.mdifferentiableAt (sub_zero 1) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h4
    have h5 : fderiv ℝ (fun u : ℝ => 1 - u) 0 1 = -1 :=
      fderiv_apply_one_eq_deriv.trans h3.deriv
    exact (map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) 1) (1 : ℝ)).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) 1) h5).symm.trans
        (h4.symm.trans ((DFunLike.congr_fun h2.mfderiv_eq (1 : ℝ)).trans (h.mfderiv_ray _))))
  have hlin : ∀ (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) {p q : EuclideanSpace ℝ (Fin 3)} {v : ℂ},
      p = r • q → q = A v → -p = A ((-r) • v) := fun A p q v hp hq => by
    rw [hp, hq, map_smul, neg_smul]
  have h2 : a (i, true) = (-r) • a (i, false) := h.injective_mfderiv (h1.symm.trans (hlin _ hr h0))
  have h3 : a (i, true) = -a (i, false) := by
    have h4 := congrArg norm h2
    rw [norm_smul, h.norm_eq, h.norm_eq, mul_one, norm_neg, Real.norm_eq_abs, eq_comm,
      abs_eq one_pos.le] at h4
    rcases h4 with rfl | rfl
    · rw [h2, neg_one_smul]
    · rw [neg_neg, one_smul] at h2
      exact absurd (h.injective h2) (by simp)
  have h4 : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  filter_upwards [h.eq_ray i, h4.eventually (h.eq_ray i)] with s hs hs'
  have h5 := hs'.2
  rw [sub_neg_eq_add] at h5
  rw [h5, hs.1, h3]
  push_cast
  ring_nf

end Star

section Page

/-- An injective map of a plane to the kernel of a covector on a space of dimension three is onto
it. -/
theorem exists_apply_eq_of_forall_eq_zero
    {A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : Injective A)
    {θ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hθ : θ ≠ 0) (h : ∀ u, θ (A u) = 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : θ v = 0) : ∃ u, A u = v := by
  have h1 := Dual.finrank_ker_add_one_of_ne_zero (f := θ) hθ
  rw [finrank_euclideanSpace_fin] at h1
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.codRestrict (LinearMap.ker θ) h) (by rw [finrank_euclideanSpace_fin]; omega)).1
      (fun a b hab => hA (congrArg Subtype.val hab)) ⟨v, hv⟩
  exact ⟨u, congrArg Subtype.val hu⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- On a surface immersed in a page, the derivative of an adapted form has no zeros. -/
theorem extDeriv_pullback_ne_zero (hB : IsSupportingOpenBook.IsOpenBook o L π)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hβs : Manifold.IsSmoothForm (𝓡 3) β)
    (hβ : IsSupportingOpenBook.IsAdapted o L π β) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {ι : X → M}
    (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) {y : X} (hy : ι y ∉ ⋃ j, range (L j))
    (hιy : Injective (mfderiv (𝓡 2) (𝓡 3) ι y)) (hπ : ∀ᶠ z in 𝓝 y, π (ι z) = π (ι y)) :
    Manifold.extDeriv (𝓡 2) (Manifold.pullback (𝓡 2) (𝓡 3) ι β) y ≠ 0 := by
  obtain ⟨e, -, h0, h1, -, hpos⟩ := exists_page_frame hB hβ hy
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 2) (𝓡 3) ι y).toLinearMap
  let θ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (Complex.imLm.comp
    ((LinearMap.mulLeft ℝ (conj (π (ι y)))).comp (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (ι y)).toLinearMap))
  have hθ : ∀ v, θ v = (conj (π (ι y)) * dC π (ι y) v).im := fun v => rfl
  have hθ0 : θ ≠ 0 := fun h => (hB.1 _ hy).2.2 (ContinuousLinearMap.ext fun v =>
    dC_eq_zero_of_im_eq_zero hB hy ((hθ v).symm.trans (by rw [h]; rfl)))
  have hA : ∀ u, θ (A u) = 0 := fun u => by
    have h2 : dC π (ι y) (A u) = 0 := by
      have h3 := mfderiv_comp_apply y ((hB.1 _ hy).1.mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp)) u
      have h4 : π ∘ ι =ᶠ[𝓝 y] fun _ => π (ι y) := hπ
      rw [h4.mfderiv_eq, mfderiv_const] at h3
      exact h3.symm
    rw [hθ, h2, mul_zero, Complex.zero_im]
  have hpre : ∀ v : EuclideanSpace ℝ (Fin 3), dC π (ι y) v = 0 → ∃ u, A u = v := fun v hv =>
    exists_apply_eq_of_forall_eq_zero hιy hθ0 hA (by rw [hθ, hv, mul_zero, Complex.zero_im])
  obtain ⟨u, hu⟩ := hpre _ h0
  obtain ⟨v, hv⟩ := hpre _ h1
  intro h
  rw [Manifold.extDeriv_pullback hβs hι] at h
  have h2 := DFunLike.congr_fun h ![u, v]
  refine hpos.ne' (Eq.trans (congrArg (Manifold.extDeriv (𝓡 3) β (ι y)) ?_) h2)
  funext i
  fin_cases i
  exacts [hu.symm, hv.symm]

end Page

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {w : M} {κ : Type} [Finite κ]
  {g : κ → ℝ → M}

/-- **Legendrian loops in a page do not close off a part of it.** -/
theorem IsPageBouquet.reachesBinding (hg : IsPageBouquet π L w g)
    (hB : IsSupportingOpenBook.IsOpenBook o L π)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hβs : IsContactForm o β)
    (hβ : IsSupportingOpenBook.IsAdapted o L π β)
    (hleg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, β (g i u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] = 0) :
    ReachesBinding π L (⋃ i, g i '' Icc 0 1) := by
  obtain ⟨T, -, hπ⟩ := hB.2.2
  obtain ⟨X, _, _, _, _, _, ι, -, ⟨R⟩, hemb, hι, hιd, hrange, -, -, -, -, -, hlift⟩ :=
    FarFloer.Contact.exists_doubleSurface o hB.1 hπ
  have hBc : IsClosed (⋃ j, range (L j)) := L.isClosed_carrier
  -- the sides of the double are open
  have hside : ∀ s : ℝ, s = 1 ∨ s = -1 → IsOpen {y | π (ι y) = s ∧ ι y ∉ ⋃ j, range (L j)} := by
    refine fun s hs => isOpen_iff_mem_nhds.2 fun y ⟨h1, h2⟩ => ?_
    have h3 : ContinuousAt (fun z => s * (π (ι z)).re) y := continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp
        ((hB.1 _ h2).1.continuousAt.comp hemb.continuous.continuousAt))
    have h4 : 0 < s * (π (ι y)).re := by
      rw [h1, Complex.ofReal_re]
      rcases hs with rfl | rfl <;> norm_num
    filter_upwards [(hBc.preimage hemb.continuous).isOpen_compl.mem_nhds h2,
      continuousAt_const.eventually_lt h3 h4] with z hz hz'
    refine ⟨?_, hz⟩
    rcases (hrange.le (mem_range_self z)).resolve_left hz with h | h <;>
      rcases hs with rfl | rfl <;> simp [h] at hz' ⊢ <;> linarith
  set U : Set X := ι ⁻¹' openPage L π
  have hUo : IsOpen U := by
    have h1 := hside (-1) (.inr rfl)
    rw [Complex.ofReal_neg, Complex.ofReal_one] at h1
    exact h1
  -- the loops on the double
  choose γ hγ using fun i u => show ∃ y, ι y = g i u from
    hrange.ge (.inr (.inr (hg.mem_page i u).1))
  have hγg : ∀ i, ι ∘ γ i = g i := fun i => funext (hγ i)
  have hγ01 : ∀ i, γ i 1 = γ i 0 := fun i =>
    hemb.injective (by rw [hγ, hγ, hg.apply_one, hg.apply_zero])
  have hγs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i) := fun i =>
    contMDiffOn_univ.1 (hlift (by rw [hγg]; exact (hg.contMDiff i).contMDiffOn))
  have hγd : ∀ i u, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 2) (𝓡 3) ι (γ i u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) u (1 : ℝ)) := fun i u => by
    rw [← hγg i]
    exact mfderiv_comp_apply u (hι.mdifferentiableAt (by simp))
      ((hγs i).mdifferentiableAt (by simp)) (1 : ℝ)
  -- the form on the double
  set b := Manifold.pullback (𝓡 2) (𝓡 3) ι β
  have hb : Manifold.IsSmoothForm (𝓡 2) b := hβs.1.pullback hι
  have hD : ∀ y ∈ U, Manifold.extDeriv (𝓡 2) b y ≠ 0 := fun y hy =>
    extDeriv_pullback_ne_zero hB hβs.1 hβ hι hy.2 (hιd y)
      (eventually_of_mem (hUo.mem_nhds hy) fun z hz => hz.1.trans hy.1.symm)
  intro x hx
  obtain ⟨y, rfl⟩ : x ∈ range ι := hrange.ge (.inr (.inr hx.1.1))
  have hΓ : ∀ z, z ∈ (⋃ i, γ i '' Icc (0 : ℝ) 1) → ι z ∈ ⋃ i, g i '' Icc 0 1 := fun z hz => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, u, hu, (hγ i u).symm⟩
  have hΓ' : ∀ z, ι z ∈ (⋃ i, g i '' Icc (0 : ℝ) 1) → z ∈ ⋃ i, γ i '' Icc 0 1 := fun z hz => by
    obtain ⟨i, u, hu, h⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, u, hu, hemb.injective ((hγ i u).trans h)⟩
  have key := not_closure_subset_of_legendrian R hb hUo hD hγs (fun i u h => ?_)
    (fun i u => ?_) hγ01 (fun i u hu => ?_) (fun i hi => ?_)
    (x := y) ⟨hx.1, fun h => hx.2 (hΓ y h)⟩
  · obtain ⟨z, hz, hzU⟩ := not_subset.1 key
    set W := connectedComponentIn (U \ ⋃ i, γ i '' Icc 0 1) y
    have hzB : ι z ∈ ⋃ j, range (L j) := by
      by_contra hzB
      rcases (hrange.le (mem_range_self z)).resolve_left hzB with h | h
      · obtain ⟨p, hp, hpW⟩ := mem_closure_iff.1 hz _ (hside 1 (.inl rfl)) ⟨by simpa using h, hzB⟩
        have h1 := hp.1.symm.trans (connectedComponentIn_subset _ _ hpW).1.1
        norm_num at h1
      · exact hzU ⟨h, hzB⟩
    refine ⟨ι '' insert z W, ?_, ?_, mem_image_of_mem ι (.inr (mem_connectedComponentIn ?_)),
      ι z, mem_image_of_mem ι (.inl rfl), hzB⟩
    · rintro _ ⟨p, rfl | hp, rfl⟩
      · refine ⟨.inl hzB, fun h => ?_⟩
        obtain ⟨i, u, -, hu⟩ := mem_iUnion.1 h
        exact (hg.mem_page i u).2 (hu ▸ hzB)
      · have h1 := connectedComponentIn_subset _ _ hp
        exact ⟨.inr h1.1.1, fun h => h1.2 (hΓ' p h)⟩
    · exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hz subset_closure)).image ι hemb.continuous.continuousOn
    · exact ⟨hx.1, fun h => hx.2 (hΓ y h)⟩
  · exact hg.mfderiv_ne_zero i u ((hγd i u).trans
      ((congrArg (mfderiv (𝓡 2) (𝓡 3) ι (γ i u)) h).trans (map_zero _)))
  · rw [mem_preimage, hγ]
    exact hg.mem_page i u
  · have h1 : ∀ p : M, p = g i u → β p ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3))] = 0 := fun p hp => hp ▸ hleg i u hu
    refine (congrArg (β (ι (γ i u))) ?_).trans (h1 _ (hγ i u))
    funext k
    fin_cases k
    exact (hγd i u).symm
  · obtain ⟨χ, a, hχ, -⟩ := hg.exists_star
    obtain ⟨r, hr⟩ := hi
    refine (hχ.eventually_eq (hg.contMDiff i) (r := r) ?_).mono fun s hs =>
      hemb.injective (by rw [hγ, hγ, hs])
    rw [hγd, hγd]
    have h1 : ∀ p q : X, p = q → ∀ v : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) (𝓡 3) ι p (r • v) : EuclideanSpace ℝ (Fin 3)) =
          r • (mfderiv (𝓡 2) (𝓡 3) ι q v : EuclideanSpace ℝ (Fin 3)) := by
      rintro p _ rfl v
      exact map_smul (mfderiv (𝓡 2) (𝓡 3) ι p) r v
    exact (congrArg (mfderiv (𝓡 2) (𝓡 3) ι (γ i 1)) hr).trans (h1 _ _ (hγ01 i) _)

end FurtherProofs.ContactClass
