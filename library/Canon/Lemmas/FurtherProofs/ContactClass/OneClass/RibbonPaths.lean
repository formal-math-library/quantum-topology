/-
Ways up and down a function about loops in a page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RibbonFunction
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StripMatch
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Ways up and down

A function about loops in a page has no critical points near them.  So from each point near the
loops one may go up, away from them, and down to them, and on the way down one need not cross a line
of the squares of the strips.

## Main results

* `FurtherProofs.ContactClass.eventually_mem_image_of_page`: immersions of the plane in a page are
  open.
* `FurtherProofs.ContactClass.IsRibbonFunction.exists_way_up`,
  `FurtherProofs.ContactClass.IsRibbonFunction.exists_way_down`: the ways.
-/

open Set Function Filter Topology Module FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function on a compact set that decreases from each point off `G` along connected sets leads to
`G`. -/
theorem exists_isPreconnected_of_descent {X : Type*} [TopologicalSpace X] {Z G : Set X}
    (hZ : IsCompact Z) (hZc : IsClosed Z) {f : X → ℝ} (hf : ContinuousOn f Z)
    (h : ∀ y ∈ Z, y ∉ G → ∃ C ⊆ Z, IsPreconnected C ∧ y ∈ C ∧ ∃ z ∈ C, f z < f y) {x : X}
    (hx : x ∈ Z) : ∃ C ⊆ Z, IsPreconnected C ∧ x ∈ C ∧ (C ∩ G).Nonempty := by
  have hKZ := connectedComponentIn_subset Z x
  have hxK := mem_connectedComponentIn hx
  have hK : IsClosed (connectedComponentIn Z x) := isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hxK)
      (hZc.closure_subset_iff.2 hKZ))
  obtain ⟨y, hy, hyK⟩ := (hZ.of_isClosed_subset hK hKZ).exists_isMinOn ⟨x, hxK⟩ (hf.mono hKZ)
  refine ⟨_, hKZ, isPreconnected_connectedComponentIn, hxK, y, hy, by_contra fun hyG => ?_⟩
  obtain ⟨C, hC, hCc, hyC, z, hz, hzy⟩ := h y (hKZ hy) hyG
  exact hzy.not_ge (hyK (connectedComponentIn_eq hy ▸ hCc.subset_connectedComponentIn hyC hC hz))

/-- A plane in space is the kernel of each map to the complex plane that vanishes on it and is not
zero. -/
theorem exists_eq_of_comp_eq_zero {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : Injective A)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ} (hD : D ≠ 0) (hDA : D ∘L A = 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : D v = 0) : ∃ u, A u = v := by
  have h1 : finrank ℝ (LinearMap.range A.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hA]
    simp
  have h3 := Submodule.finrank_lt (s := LinearMap.ker D.toLinearMap) fun h => hD
    (ContinuousLinearMap.ext fun v => h.ge (Submodule.mem_top (x := v)))
  rw [finrank_euclideanSpace_fin] at h3
  have h4 : LinearMap.range A.toLinearMap = LinearMap.ker D.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (by omega)
    rintro _ ⟨u, rfl⟩
    exact DFunLike.congr_fun hDA u
  exact h4.ge hv

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {B : Set M} {π : M → ℂ}

/-- An immersion of the plane in a page is open in the page. -/
theorem eventually_mem_image_of_page (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {F : ℝ × ℝ → M} {p : ℝ × ℝ} {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝 p)
    (hF : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F q ∧ π (F q) = -1)
    (hF' : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p)) (hp : F p ∉ B) :
    ∀ᶠ y in 𝓝 (F p), π y = -1 → y ∈ F '' O := by
  obtain ⟨ρ, U, hU, hpU, hUB, hρ, hρi, hρd⟩ := exists_pageReader hB hsm hp hF.self_of_nhds.2
  have hρp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ ρ (F p) := hρ.contMDiffAt (hU.mem_nhds hpU)
  have hFp := hF.self_of_nhds.1
  have hFU : ∀ᶠ q in 𝓝 p, F q ∈ U := hFp.continuousAt.eventually (hU.mem_nhds hpU)
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ρ ∘ F) p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [mfderiv_comp p (hρp.mdifferentiableAt (by simp)) (hFp.mdifferentiableAt (by simp))] at hv
    refine (injective_iff_map_eq_zero _).1 hF' v (hρd _ hpU _ ?_ hv)
    have h1 : π ∘ F =ᶠ[𝓝 p] fun _ => (-1 : ℂ) := hF.mono fun q hq => hq.2
    have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_const, mfderiv_comp p ((hsm _ hp).1.mdifferentiableAt (by simp))
      (hFp.mdifferentiableAt (by simp))] at h2
    exact DFunLike.congr_fun h2 v
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ρ ∘ F) p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (show ℝ × ℝ →ₗ[ℝ] ℝ × ℝ from
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ρ ∘ F) p).toLinearMap))).1 hinj⟩
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ))
    (J := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint (by
      filter_upwards [hF, hFU] with q h1 h2
      exact (hρ.contMDiffAt (hU.mem_nhds h2)).comp q h1.1) hbij
  have himg : (ρ ∘ F) '' (O ∩ {q | F q ∈ U ∧ π (F q) = -1}) ∈ 𝓝 (ρ (F p)) := by
    have := hloc.map_nhds_eq'
    rw [comp_apply] at this
    rw [← this]
    exact image_mem_map (inter_mem hO (hFU.and (hF.mono fun q hq => hq.2)))
  filter_upwards [hU.mem_nhds hpU, hρp.continuousAt himg] with y hy ⟨q, ⟨hqO, hqU, hq1⟩, hqy⟩ hy1
  exact ⟨q, hqO, hρi ⟨hqU, hq1⟩ ⟨hy, hy1⟩ hqy⟩

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {κ : Type}
  {F : κ → ℝ × ℝ → M} {Γ V : Set M} {ε ρ : ℝ} {f : M → ℝ}

/-- **Ways up and down.**  From a point of the page off the loops one may go up (`0 < b`) and down
(`b < 0`), near the point. -/
theorem IsRibbonFunction.exists_way (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (h : IsRibbonFunction π (openPage L π) F Γ V ε ρ f) {x : M} (hx : x ∈ V ∩ openPage L π)
    (h0 : 0 < f x) (hε : f x < ε) {N : Set M} (hN : N ∈ 𝓝 x) {b : ℝ} (hb : b ≠ 0) :
    ∃ C ⊆ N ∩ (V ∩ openPage L π), IsPreconnected C ∧ x ∈ C ∧ (∀ y ∈ C, 0 ≤ b * (f y - f x)) ∧
      ∃ y ∈ C, 0 < b * (f y - f x) := by
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  obtain ⟨σ, R, hR, -, hσ, hσ', -, hσR, hσV, ⟨p, hp, rfl⟩, -⟩ := exists_pagePatch hL hB.1 hx.2.2
    hx.2.1 (inter_mem hN (h.isOpen.mem_nhds hx.1))
  obtain ⟨v, hv, hfv⟩ := h.exists_ne_zero _ hx h0 hε
  have hσp := (hσ.contMDiffAt (hR.mem_nhds hp)).mdifferentiableAt (by simp)
  have hfp := (h.contMDiffAt _ hx.1 h0 hε).mdifferentiableAt (by simp)
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
    A = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ p := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ,
    D = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (σ p) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
    e = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (σ p) := ⟨_, rfl⟩
  have h2 : D ∘L A = 0 := by
    have h3 : π ∘ σ =ᶠ[𝓝 p] fun _ => (-1 : ℂ) := by
      filter_upwards [hR.mem_nhds hp] with q hq using (hσR q hq).1
    have := h3.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_const, mfderiv_comp p ((hB.1 _ hx.2.2).1.mdifferentiableAt (by simp)) hσp] at this
    rw [hA, hD]
    exact this
  obtain ⟨u, hu⟩ := exists_eq_of_comp_eq_zero (hA ▸ hσ' p hp) (hD ▸ (hB.1 _ hx.2.2).2.2) h2
    (hD ▸ hv)
  have hc : e (A u) ≠ 0 := by
    rw [hu, he]
    exact hfv
  have hg : HasFDerivAt (f ∘ σ) (e ∘L A) p := by
    have := (hfp.hasMFDerivAt.comp p hσp.hasMFDerivAt).hasFDerivAt
    rw [hA, he]
    exact this
  let w := (b * e (A u)) • u
  have hd : HasDerivAt (fun t : ℝ => f (σ (p + t • w))) (b * e (A u) * e (A u)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have h3 : HasFDerivAt (f ∘ σ) (e ∘L A) (p + (0 : ℝ) • w) := by simpa using hg
    refine (h3.comp_hasDerivAt (0 : ℝ) h1).congr_deriv ?_
    simp [w]
  have hbc : 0 < b * (b * e (A u) * e (A u)) := by
    have := mul_self_pos.2 (mul_ne_zero hb hc)
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < b * (f (σ (p + t • w)) - f (σ p)) ∧ p + t • w ∈ R := by
    have h1 := ((hasDerivAt_iff_tendsto_slope_zero.1 hd).const_mul b).eventually (Ioi_mem_nhds hbc)
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ R :=
      (by fun_prop : Continuous fun t : ℝ => p + t • w).continuousAt (by simpa using hR.mem_nhds hp)
    filter_upwards [nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne') h1, nhdsWithin_le_nhds h3,
      self_mem_nhdsWithin] with t h1 h3 ht
    refine ⟨?_, h3⟩
    have h4 := mul_pos (show 0 < t from ht) h1
    rw [zero_smul, add_zero, zero_add, smul_eq_mul, mul_left_comm, mul_inv_cancel_left₀
      (ne_of_gt ht)] at h4
    exact h4
  obtain ⟨δ, hδ, hδR⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have hIcc : ∀ t ∈ Icc 0 δ, 0 ≤ b * (f (σ (p + t • w)) - f (σ p)) ∧ p + t • w ∈ R := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using hp
    · exact (hδR ⟨h, ht.2⟩).imp_left le_of_lt
  refine ⟨(fun t : ℝ => σ (p + t • w)) '' Icc 0 δ, ?_, isPreconnected_Icc.image _
    (hσ.continuousOn.comp (by fun_prop) fun t ht => (hIcc t ht).2), ⟨0, ⟨le_rfl, hδ.le⟩, by simp⟩,
    ?_, _, mem_image_of_mem _ ⟨hδ.le, le_rfl⟩, (hδR ⟨hδ, le_rfl⟩).1⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 := hσV (mem_image_of_mem σ (hIcc t ht).2)
    exact ⟨h1.1, h1.2, hσR _ (hIcc t ht).2⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hIcc t ht).1

/-- A function about loops takes smaller values near each point of the page off the loops. -/
theorem IsRibbonFunction.mem_closure (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (h : IsRibbonFunction π (openPage L π) F Γ V ε ρ f) {x : M} (hx : x ∈ V ∩ openPage L π)
    (h0 : 0 < f x) (hε : f x < ε) : x ∈ closure {y ∈ V ∩ openPage L π | f y < f x} := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨C, hC, -, -, -, y, hy, hyx⟩ := h.exists_way hB hx h0 hε hN (b := -1) (by norm_num)
  exact ⟨y, (hC hy).1, (hC hy).2, by linarith⟩

/-- **The way up.**  From each point near the loops one may go up to the value `ε`. -/
theorem IsRibbonFunction.exists_way_up (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (h : IsRibbonFunction π (openPage L π) F Γ V ε ρ f) {x : M} (hx : x ∈ V ∩ openPage L π)
    (h0 : 0 < f x) (hε : f x ≤ ε) : ∃ C ⊆ V ∩ openPage L π, IsPreconnected C ∧ x ∈ C ∧
      (∀ y ∈ C, f x ≤ f y) ∧ ∃ y ∈ C, f y = ε := by
  have hZ : IsClosed ({y ∈ V ∩ openPage L π | f y ≤ ε} ∩ f ⁻¹' Ici (f x)) :=
    (h.continuousOn.mono fun y hy => hy.1.1).preimage_isClosed_of_isClosed h.isCompact.isClosed
      isClosed_Ici
  obtain ⟨C, hC, hCc, hxC, y, hyC, hy⟩ := exists_isPreconnected_of_descent
    (h.isCompact.of_isClosed_subset hZ inter_subset_left) hZ (f := -f) (G := {y | f y = ε})
    (h.continuousOn.mono fun y hy => hy.1.1.1).neg (fun y hy hyε => by
      have hyε : f y < ε := hy.1.2.lt_of_ne hyε
      obtain ⟨C, hC, hCc, hyC, hCy, z, hz, hzy⟩ := h.exists_way hB hy.1.1 (h0.trans_le hy.2) hyε
        ((h.continuousOn.continuousAt (h.isOpen.mem_nhds hy.1.1.1)) (Iio_mem_nhds hyε)) one_ne_zero
      refine ⟨C, fun z hz => ⟨⟨(hC hz).2, le_of_lt (hC hz).1⟩, ?_⟩, hCc, hyC, z, hz, ?_⟩
      · have := hCy z hz
        have h1 : f x ≤ f y := hy.2
        rw [mem_preimage, mem_Ici]
        linarith
      · simp only [Pi.neg_apply]
        linarith) ⟨⟨hx, hε⟩, le_refl (f x)⟩
  exact ⟨C, fun y hy => (hC hy).1.1, hCc, hxC, fun y hy => (hC hy).2, y, hyC, hy⟩

/-- **The way down.**  From each point near the loops one may go down to them without crossing the
lines at the height `s` of the squares. -/
theorem IsRibbonFunction.exists_way_down [CompactSpace M] [Finite κ]
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π) {T : Knot.Tube L} {δ : ℝ} {ι : Type}
    {F : ι → ℝ × ℝ → M} (hF : IsStripSystem π T δ F) {j : κ → ι} (hj : Injective j)
    (h : IsRibbonFunction π (openPage L π) (fun k => F (j k)) Γ V ε ρ f) (hρ : ρ < 1 / 2) {x : M}
    (hx : x ∈ V ∩ openPage L π) (hxε : f x < ε) (hxρ : f x < ρ) {s : ℝ} (hs : |s| < ρ)
    (hxs : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, F (j k) (t, s) ≠ x) :
    ∃ C ⊆ V ∩ openPage L π, IsPreconnected C ∧ x ∈ C ∧ (∀ y ∈ C, f y ≤ f x) ∧ (C ∩ Γ).Nonempty ∧
      ∀ k, ∀ t ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ), F (j k) (t, s) ∉ C := by
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  -- the points of the squares
  have hsq : ∀ p : ℝ × ℝ, |p.1 - 1 / 2| ≤ ρ → |p.2| ≤ ρ →
      p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ := fun p h1 h2 =>
    ⟨⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩, abs_le.1 h2⟩
  have hbox : ∀ p : ℝ × ℝ, |p.1 - 1 / 2| ≤ ρ → |p.2| ≤ ρ →
      p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun p h1 h2 =>
    ⟨⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩,
      by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
  have hinj : ∀ k l, ∀ p q : ℝ × ℝ, |p.1 - 1 / 2| ≤ ρ → |p.2| ≤ ρ → |q.1 - 1 / 2| ≤ ρ → |q.2| ≤ ρ →
      F (j k) p = F (j l) q → k = l ∧ p = q := fun k l p q h1 h2 h3 h4 he =>
    (hF.eq_of_apply_eq (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hbox p h1 h2))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hbox q h3 h4)) he).imp_left fun h => hj h
  -- a thin strip about the line
  obtain ⟨η, hη, hηρ, hxη⟩ : ∃ η > 0, |s| + η ≤ ρ ∧ ∀ k, ∀ p : ℝ × ℝ, |p.1 - 1 / 2| ≤ ρ →
      |p.2 - s| < η → F (j k) p ≠ x := by
    by_cases hx' : ∃ k, ∃ p : ℝ × ℝ, |p.1 - 1 / 2| ≤ ρ ∧ |p.2| ≤ ρ ∧ F (j k) p = x
    · obtain ⟨k, p, hp1, hp2, rfl⟩ := hx'
      have hps : p.2 - s ≠ 0 := fun h0 => hxs k p.1 (Ioo_subset_Icc_self (hbox p hp1 hp2).1) (by
        rw [← sub_eq_zero.1 h0])
      refine ⟨min |p.2 - s| (ρ - |s|), lt_min (abs_pos.2 hps) (by linarith),
        by linarith [min_le_right |p.2 - s| (ρ - |s|)], fun l q hq1 hq2 he => ?_⟩
      have hq3 : |q.2| ≤ ρ := by
        have := abs_sub_abs_le_abs_sub q.2 s
        linarith [hq2.trans_le (min_le_right |p.2 - s| (ρ - |s|))]
      obtain ⟨-, rfl⟩ := hinj l k q p hq1 hq3 hp1 hp2 he
      exact (hq2.trans_le (min_le_left _ _)).false
    · refine ⟨ρ - |s|, by linarith, by linarith, fun l q hq1 hq2 he => hx' ⟨l, q, hq1, ?_, he⟩⟩
      have := abs_sub_abs_le_abs_sub q.2 s
      linarith
  have hηle : ∀ p : ℝ × ℝ, |p.2 - s| ≤ η → |p.2| ≤ ρ := fun p hp => by
    have := abs_sub_abs_le_abs_sub p.2 s
    linarith
  let O : Set M := ⋃ k, F (j k) '' {p | |p.1 - 1 / 2| < ρ ∧ |p.2 - s| < η}
  let S : Set M := ⋃ k, F (j k) '' {p | |p.1 - 1 / 2| ≤ ρ ∧ |p.2 - s| ≤ η}
  let Z : Set M := {y ∈ V ∩ openPage L π | f y ≤ f x} \ O
  have hK : IsClosed {y ∈ V ∩ openPage L π | f y ≤ f x} := by
    have h1 := (h.continuousOn.mono fun y hy => hy.1.1).preimage_isClosed_of_isClosed
      h.isCompact.isClosed (isClosed_Iic (a := f x))
    convert h1 using 1
    ext y
    exact ⟨fun hy => ⟨⟨hy.1, hy.2.trans hxε.le⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
  have hZ : IsClosed Z := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    by_cases hyK : y ∈ {y ∈ V ∩ openPage L π | f y ≤ f x}
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 fun hyO => hy ⟨hyK, hyO⟩)
      have hpb := hbox p hp.1.le (hηle p hp.2.le)
      have hnb : ∀ᶠ q in 𝓝 p, q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpb
      have hpO : {p : ℝ × ℝ | |p.1 - 1 / 2| < ρ ∧ |p.2 - s| < η} ∈ 𝓝 p :=
        ((isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - 1 / 2|) (by fun_prop) continuous_const).inter
          (isOpen_lt (f := fun p : ℝ × ℝ => |p.2 - s|) (by fun_prop) continuous_const)).mem_nhds hp
      filter_upwards [eventually_mem_image_of_page hL hB.1 hpO (hnb.mono fun q hq =>
        ⟨(hF.contMDiffOn (j k)).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq),
          (hF.mem_page (j k) q ⟨hq.1, Ioo_subset_Icc_self hq.2⟩).1⟩)
        (hF.mfderiv_injective (j k) p hpb) hyK.1.2.2] with z hz hzZ
      exact hzZ.2 (mem_iUnion.2 ⟨k, hz hzZ.1.1.2.1⟩)
    · exact mem_of_superset (hK.isOpen_compl.mem_nhds hyK) fun z hz hzZ => hz hzZ.1
  have hS : IsClosed S := by
    refine isClosed_iUnion_of_finite fun k => (IsCompact.image_of_continuousOn ?_ ?_).isClosed
    · refine (isCompact_Icc (a := 1 / 2 - ρ) (b := 1 / 2 + ρ) |>.prod
        (isCompact_Icc (a := s - η) (b := s + η))).of_isClosed_subset
          ((isClosed_le (f := fun p : ℝ × ℝ => |p.1 - 1 / 2|) (by fun_prop) continuous_const).inter
            (isClosed_le (f := fun p : ℝ × ℝ => |p.2 - s|) (by fun_prop) continuous_const))
              fun p hp => ?_
      have h1 := abs_le.1 hp.1
      have h2 := abs_le.1 hp.2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact (hF.continuousOn (j k)).mono fun p hp => prod_mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self (hbox p hp.1 (hηle p hp.2))
  obtain ⟨C, hC, hCc, hxC, hCΓ⟩ := exists_isPreconnected_of_descent (Z := Z) (G := Γ) (f := f)
    (h.isCompact.of_isClosed_subset hZ fun y hy => ⟨hy.1.1, hy.1.2.trans hxε.le⟩) hZ
    (h.continuousOn.mono fun y hy => hy.1.1.1) (fun y hy hyΓ => by
      have hy0 : 0 < f y := (h.nonneg y hy.1.1.1).lt_of_ne fun h0 =>
        hyΓ ((h.eq_zero_iff y hy.1.1).1 h0.symm)
      by_cases hyS : y ∈ S
      · obtain ⟨k, p, ⟨hp1, hp2⟩, rfl⟩ := mem_iUnion.1 hyS
        have hsqp := fun t (ht : |t - 1 / 2| ≤ ρ) =>
          h.apply_square k (t, p.2) (hsq _ ht (hηle p hp2))
        have hfp : f (F (j k) p) = |p.1 - 1 / 2| := (hsqp p.1 hp1).2
        have hp3 : |p.2 - s| = η := hp2.antisymm (not_lt.1 fun h' =>
          hy.2 (mem_iUnion.2 ⟨k, p, ⟨hfp ▸ hy.1.2.trans_lt hxρ, h'⟩, rfl⟩))
        have hle : ∀ t ∈ uIcc (1 / 2) p.1, |t - 1 / 2| ≤ |p.1 - 1 / 2| := fun t ht =>
          abs_sub_left_of_mem_uIcc ht
        refine ⟨(fun t => F (j k) (t, p.2)) '' uIcc (1 / 2) p.1, ?_, isPreconnected_uIcc.image _
          ((hF.continuousOn (j k)).comp (by fun_prop) fun t ht => ?_),
          ⟨p.1, right_mem_uIcc, rfl⟩, _, mem_image_of_mem _ left_mem_uIcc, ?_⟩
        · rintro _ ⟨t, ht, rfl⟩
          have ht1 := (hle t ht).trans hp1
          refine ⟨⟨(hsqp t ht1).1, ?_⟩, fun hO => ?_⟩
          · rw [(hsqp t ht1).2]
            exact (hle t ht).trans (hfp ▸ hy.1.2)
          · obtain ⟨l, q, hq, he⟩ := mem_iUnion.1 hO
            obtain ⟨-, rfl⟩ := hinj l k q (t, p.2) hq.1.le (hηle q hq.2.le) ht1 (hηle p hp2) he
            exact hq.2.ne hp3
        · exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
            (hbox (t, p.2) ((hle t ht).trans hp1) (hηle p hp2))
        · rw [(hsqp (1 / 2) (by simpa using (abs_nonneg _).trans hp1)).2]
          simpa using hy0
      · obtain ⟨C, hC, hCc, hyC, hCy, z, hz, hzy⟩ := h.exists_way hB hy.1.1 hy0
          (hy.1.2.trans_lt hxε) (hS.isOpen_compl.mem_nhds hyS) (b := -1) (by norm_num)
        refine ⟨C, fun z hz => ⟨⟨(hC hz).2, ?_⟩, fun hzO => (hC hz).1 ?_⟩, hCc, hyC, z, hz,
          by linarith⟩
        · linarith [hCy z hz, hy.1.2]
        · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hzO
          exact mem_iUnion.2 ⟨k, p, ⟨hp.1.le, hp.2.le⟩, rfl⟩)
    ⟨⟨hx, le_rfl⟩, fun hxO => by
      obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hxO
      exact hxη k p hp.1.le hp.2 rfl⟩
  refine ⟨C, fun y hy => (hC hy).1.1, hCc, hxC, fun y hy => (hC hy).1.2, hCΓ, fun k t ht htC => ?_⟩
  have ht1 : |t - 1 / 2| ≤ ρ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := (hC htC).1.2
  rw [(h.apply_square k (t, s) (hsq _ ht1 hs.le)).2] at h1
  exact (hC htC).2 (mem_iUnion.2 ⟨k, (t, s), ⟨h1.trans_lt hxρ, by simpa using hη⟩, rfl⟩)

end FurtherProofs.ContactClass
