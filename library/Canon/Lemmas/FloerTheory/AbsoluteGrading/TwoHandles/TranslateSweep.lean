/-
The flow that sweeps one circle over two regions onto the other.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateCover
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateCurve
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateFlow
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Sweeping one circle onto the other

Let two circles bound two regions on opposite sides of each, and let each region carry a function
that can be raised together with the height of the first circle and against that of the second.
A field that does all of this has a flow that carries the first circle over the regions, so the
second circle lies in the band it sweeps out, across the fibres, and is a wave there.

## Main definitions

* `FloerTheory.AbsoluteGrading.HasLensFunction`: the function of one region and its directions.

## Main results

* `FloerTheory.AbsoluteGrading.mem_closure_of_side`: an arc is in the closure of its region.
* `FloerTheory.AbsoluteGrading.exists_sweep_wave`: the band and the wave.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- On the closed region `R` there is a smooth function that can be raised at each point together
with `g` on `Γ` and against `h` on `Δ`, and that rises on `Γ` wherever `g` does. -/
def HasLensFunction (R Γ Δ : Set S) (g h : S → ℝ) : Prop :=
  ∃ (O : Set S) (y : S → ℝ), IsOpen O ∧ closure R ⊆ O ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ y O ∧
    ∀ x ∈ closure R, ∃ v : TangentSpace 𝓘(ℝ, ℂ) x, 0 < rate y x v ∧
      (x ∈ Γ → 0 < rate g x v ∧
        ∀ u : TangentSpace 𝓘(ℝ, ℂ) x, 0 < rate g x u → 0 < rate y x u) ∧
      (x ∈ Δ → rate h x v < 0)

omit [ChartedSpace ℂ S] in
/-- A point where a region is one side of a sided set is in its closure. -/
theorem mem_closure_of_side {R B : Set S} {k : S → ℝ} {x : S} (hB : IsSided B k) (hx : x ∈ B)
    (hev : ∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < k y) : x ∈ closure R := by
  obtain ⟨N, -, -, -, -, -, hc, -⟩ := hB ∅ isClosed_empty x hx (notMem_empty x)
  refine mem_closure_iff_nhds.2 fun M hM => ?_
  obtain ⟨y, ⟨hyM, hy⟩, -, hyk⟩ := mem_closure_iff_nhds.1 hc _ (inter_mem hM hev)
  exact ⟨y, hyM, hy.2 hyk⟩

omit [ChartedSpace ℂ S] in
/-- The closed arc of a region is in its closure. -/
theorem image_Icc_subset_closure {R : Set S} {η : ℝ → S} {k : S → ℝ} (hη : Continuous η)
    (hs : IsSided (range η) k) {a a' : ℝ} (ha : a < a')
    (hev : ∀ s ∈ Ioo a a', ∀ᶠ y in 𝓝 (η s), y ∈ R ↔ 0 < k y) : η '' Icc a a' ⊆ closure R := by
  rintro _ ⟨s, hs', rfl⟩
  rw [← closure_Ioo ha.ne] at hs'
  have hsub : η '' Ioo a a' ⊆ closure R := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_closure_of_side hs (mem_range_self t) (hev t ht)
  exact closure_minimal hsub isClosed_closure (image_closure_subset_closure_image hη ⟨s, hs', rfl⟩)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A point of a circle off the other is inside the arc. -/
theorem mem_image_Ioo {γ : ℝ → S} {B : Set S} {a a' : ℝ} {x : S} (hx : x ∈ γ '' Icc a a')
    (ha : γ a ∈ B) (ha' : γ a' ∈ B) (hxB : x ∉ B) : x ∈ γ '' Ioo a a' := by
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨s, ⟨hs.1.lt_of_ne fun e => hxB (e ▸ ha), hs.2.lt_of_ne fun e => hxB (e ▸ ha')⟩, rfl⟩

variable [CompactSpace S] [RiemannSurface S]

/-- **The circle swept onto the other is a wave.** -/
theorem exists_sweep_wave {γ δ : ℝ → S} {OG OH W Rp Rm : Set S} {g h : S → ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) (hγp : Periodic γ (2 * π))
    (hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π))
    (hγd : ∀ s, curveVelocity γ s ≠ 0)
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ δ) (hδp : Periodic δ (2 * π))
    (hδi : ∀ s t, δ s = δ t → ∃ k : ℤ, s - t = k * (2 * π))
    (hδd : ∀ r, curveVelocity δ r ≠ 0)
    (hOG : IsOpen OG) (hγO : range γ ⊆ OG) (hgs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g OG)
    (hg0 : ∀ x ∈ OG, g x = 0 ↔ x ∈ range γ)
    (hgr : ∀ x ∈ range γ, ∃ v : TangentSpace 𝓘(ℝ, ℂ) x, 0 < rate g x v)
    (hOH : IsOpen OH) (hδO : range δ ⊆ OH) (hhs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h OH)
    (hh0 : ∀ x ∈ OH, h x = 0 ↔ x ∈ range δ)
    (hsC : IsSided (range δ) h)
    (hRp : IsLensRegion Rp W γ δ g h) (hRm : IsLensRegion Rm W γ δ (-g) (-h))
    (hpm : closure Rp ∩ closure Rm ⊆ range γ ∩ range δ)
    (hLp : HasLensFunction Rp (range γ) (range δ) g h)
    (hLm : HasLensFunction Rm (range γ) (range δ) (-g) (-h))
    (hW : IsClosed W) (hWd : Disjoint W (range γ ∪ range δ))
    (hcross : ∀ r s, γ s = δ r → signedArea (curveVelocity δ r) (curveVelocity γ s) ≠ 0)
    (htwo : (range δ ∩ range γ).ncard = 2) :
    ∃ G : ℝ × ℝ → S, IsBand G ∧ (∀ p, G p ∉ W) ∧ (range fun s => G (s, 0)) = range γ ∧
      (range fun s => G (s, wave (1 / 4, 0) s)) = range δ := by
  have := SmoothEmbedding.isManifold_real S
  have hγc : IsClosed (range γ) :=
    (hγp.compact_of_continuous Real.two_pi_pos.ne' hγ.continuous).isClosed
  have hδc : IsClosed (range δ) :=
    (hδp.compact_of_continuous Real.two_pi_pos.ne' hδ.continuous).isClosed
  obtain ⟨Op, yp, hOp, hpO, hyp, hvp⟩ := hLp
  obtain ⟨Om, ym, hOm, hmO, hym, hvm⟩ := hLm
  obtain ⟨c, c', hcc, hc', hendc, -, hIc⟩ := hRp.exists_arc_right
  obtain ⟨e, e', hee, he', hende, -, hIe⟩ := hRm.exists_arc_right
  have hcsub := image_Icc_subset_closure hδ.continuous hsC hcc fun s hs => (hIc s hs).2
  have hesub := image_Icc_subset_closure hδ.continuous hsC.neg hee fun s hs => (hIe s hs).2
  have hcover : range δ ⊆ δ '' Icc c c' ∪ δ '' Icc e e' :=
    range_subset_arcs hδp hδi hcc hc' hee he' (hendc.symm.trans hende) (disjoint_left.2 (by
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
      exact (hIc s hs).1 (hpm ⟨hcsub ⟨s, Ioo_subset_Icc_self hs, rfl⟩,
        hts ▸ hesub ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩).1))
  have hδK : range δ ⊆ closure Rp ∪ closure Rm := hcover.trans (union_subset_union hcsub hesub)
  -- the neighbourhood
  obtain ⟨O, Np, Nm, hO, hΓO, hOOG, hNp, hNm, hdN, hNpos, hNneg, hOdiff, hpN, hmN⟩ :=
    exists_two_sided_nhds hγc hOG hγO hgs.continuousOn hg0 hRp.eventually_pos_left
      (fun x hx => (hRm.eventually_pos_left x hx).mono fun y hy hyR => by simpa using hy hyR)
      (hpm.trans inter_subset_left)
  set N := (O ∪ Np ∪ Nm) ∩ Wᶜ
  have hN : IsOpen N := ((hO.union hNp).union hNm).inter hW.isOpen_compl
  have hpN' : closure Rp ⊆ N := fun x hx => ⟨by
    by_cases hxγ : x ∈ range γ
    · exact Or.inl (Or.inl (hΓO hxγ))
    · exact Or.inl (Or.inr (hpN ⟨hx, hxγ⟩)), disjoint_left.1 hRp.disjoint_closure hx⟩
  have hmN' : closure Rm ⊆ N := fun x hx => ⟨by
    by_cases hxγ : x ∈ range γ
    · exact Or.inl (Or.inl (hΓO hxγ))
    · exact Or.inr (hmN ⟨hx, hxγ⟩), disjoint_left.1 hRm.disjoint_closure hx⟩
  have hγN : range γ ⊆ N := fun x hx =>
    ⟨Or.inl (Or.inl (hΓO hx)), fun hW' => disjoint_left.1 hWd hW' (Or.inl hx)⟩
  have hδN : range δ ⊆ N := hδK.trans (union_subset hpN' hmN')
  -- the field
  have hneg : ∀ (f : S → ℝ) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      rate (-f) x v = -rate f x v := fun f x v => by
    simp only [rate, mfderiv_neg]
    rfl
  have hnegv : ∀ (f : S → ℝ) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      rate f x ((-1 : ℝ) • v) = -rate f x v := fun f x v => by
    simpa using rate_smul_add f x v v (-1) 0
  obtain ⟨V, L, hV, hL, hLN, hVL, hinc⟩ := exists_field_increasing (ι := Fin 4)
    (O := ![Op, Om, OG, OH]) (C := ![closure Rp, closure Rm, range γ, range δ])
    (f := ![yp, -ym, g, -h]) (N := N)
    (Fin.forall_fin_succ.2 ⟨hOp, Fin.forall_fin_succ.2 ⟨hOm, Fin.forall_fin_succ.2
      ⟨hOG, Fin.forall_fin_succ.2 ⟨hOH, fun i => i.elim0⟩⟩⟩⟩)
    (Fin.forall_fin_succ.2 ⟨isClosed_closure, Fin.forall_fin_succ.2 ⟨isClosed_closure,
      Fin.forall_fin_succ.2 ⟨hγc, Fin.forall_fin_succ.2 ⟨hδc, fun i => i.elim0⟩⟩⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hpO, Fin.forall_fin_succ.2 ⟨hmO, Fin.forall_fin_succ.2
      ⟨hγO, Fin.forall_fin_succ.2 ⟨hδO, fun i => i.elim0⟩⟩⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hyp, Fin.forall_fin_succ.2 ⟨hym.neg, Fin.forall_fin_succ.2
      ⟨hgs, Fin.forall_fin_succ.2 ⟨hhs.neg, fun i => i.elim0⟩⟩⟩⟩) hN
    (Fin.forall_fin_succ.2 ⟨hpN', Fin.forall_fin_succ.2 ⟨hmN', Fin.forall_fin_succ.2
      ⟨hγN, Fin.forall_fin_succ.2 ⟨hδN, fun i => i.elim0⟩⟩⟩⟩)
    (fun x => by
      suffices key : ∃ v : TangentSpace 𝓘(ℝ, ℂ) x, (x ∈ closure Rp → 0 < rate yp x v) ∧
          (x ∈ closure Rm → 0 < rate (-ym) x v) ∧ (x ∈ range γ → 0 < rate g x v) ∧
          (x ∈ range δ → 0 < rate (-h) x v) by
        obtain ⟨v, k0, k1, k2, k3⟩ := key
        exact ⟨v, Fin.forall_fin_succ.2 ⟨k0, Fin.forall_fin_succ.2 ⟨k1, Fin.forall_fin_succ.2
          ⟨k2, Fin.forall_fin_succ.2 ⟨k3, fun i => i.elim0⟩⟩⟩⟩⟩
      by_cases hxp : x ∈ closure Rp
      · obtain ⟨v, hy, hg, hh⟩ := hvp x hxp
        refine ⟨v, fun _ => hy, fun hxm => ?_, fun hx => (hg hx).1, fun hx => by
          rw [hneg]; linarith [hh hx]⟩
        have hxγ := (hpm ⟨hxp, hxm⟩).1
        obtain ⟨u, -, hgu, -⟩ := hvm x hxm
        have := (hgu hxγ).2 ((-1 : ℝ) • v) (by rw [hneg, hnegv]; linarith [(hg hxγ).1])
        rw [hnegv] at this
        rwa [hneg]
      by_cases hxm : x ∈ closure Rm
      · obtain ⟨u, hy, hg, hh⟩ := hvm x hxm
        refine ⟨(-1 : ℝ) • u, fun h' => absurd h' hxp, fun _ => ?_, fun hx => ?_, fun hx => ?_⟩
        · rw [hneg, hnegv]
          linarith
        · have := (hg hx).1
          rw [hneg] at this
          rwa [hnegv]
        · have := hh hx
          rw [hneg] at this
          rw [hneg, hnegv]
          linarith
      have hxδ : x ∉ range δ := fun h' => (hδK h').elim hxp hxm
      by_cases hxγ : x ∈ range γ
      · obtain ⟨v, hv⟩ := hgr x hxγ
        exact ⟨v, fun h' => absurd h' hxp, fun h' => absurd h' hxm, fun _ => hv,
          fun h' => absurd h' hxδ⟩
      · exact ⟨0, fun h' => absurd h' hxp, fun h' => absurd h' hxm, fun h' => absurd h' hxγ,
          fun h' => absurd h' hxδ⟩)
  have hip : ∀ x ∈ closure Rp, 0 < rate yp x (V x) := hinc 0
  have him : ∀ x ∈ closure Rm, 0 < rate (-ym) x (V x) := hinc 1
  have hig : ∀ x ∈ range γ, 0 < rate g x (V x) := hinc 2
  have hih : ∀ x ∈ range δ, rate h x (V x) < 0 := fun x hx => by
    have := hinc 3 x hx
    change 0 < rate (-h) x (V x) at this
    rw [hneg] at this
    linarith
  obtain ⟨Θ, hΘ0, hΘadd, hΘ, hΘL, hband⟩ := exists_flowBand hγ hγp hγi hγd hO hΓO
    (hgs.mono hOOG) (fun s => (hg0 _ (hγO (mem_range_self s))).2 (mem_range_self s)) hV
    (fun s => hig _ (mem_range_self s)) hNp hNm hdN hNpos hNneg hL hVL (fun x hx => by
      rcases (hLN hx.1).1 with (h' | h') | h'
      exacts [hOdiff ⟨h', hx.2⟩, Or.inl h', Or.inr h'])
  -- the second circle is reached
  have hstart : ∀ {k : S → ℝ} {R : Set S} {x : S} {W' : (y : S) → TangentSpace 𝓘(ℝ, ℂ) y}
      {σ : ℝ → S}, IsMIntegralCurve σ W' → σ 0 = x → x ∈ range δ → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ k OH →
      k x = 0 → rate k x (W' x) < 0 → (∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < k y) →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), σ (-τ) ∈ closure R := by
    intro k R x W' σ hσ hσ0 hx hk hk0 hneg' hev
    have hd : HasDerivAt (fun t => k (σ t)) (rate k (σ 0) (W' (σ 0))) 0 :=
      hasDerivAt_comp_orbit hOH hk hσ (hσ0 ▸ hδO hx)
    have hd' : HasDerivAt (fun t => k (σ t)) (rate k x (W' x)) 0 := hσ0 ▸ hd
    have hsl := (hd'.tendsto_slope.eventually (gt_mem_nhds hneg')).filter_mono
      (nhdsWithin_mono 0 fun t (ht : t ∈ Iio (0 : ℝ)) => (mem_Iio.1 ht).ne)
    have hneg'' : Tendsto (fun τ : ℝ => -τ) (𝓝[>] 0) (𝓝[<] 0) := by
      simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
    have hnb : ∀ᶠ t in 𝓝[<] (0 : ℝ), σ t ∈ R ↔ 0 < k (σ t) :=
      (((show Continuous σ from hσ.continuous).tendsto' 0 x hσ0).eventually hev).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hneg''.eventually hsl, hneg''.eventually hnb, self_mem_nhdsWithin]
      with τ h1 h2 hτ
    rw [slope_def_field, hσ0, hk0, sub_zero, sub_zero] at h1
    have hτ' : 0 < τ := hτ
    refine subset_closure (h2.2 ?_)
    exact (div_neg_iff.1 h1).elim And.left fun h' => absurd h'.2 (by linarith)
  have hsweep : ∀ r, ∃ t, ∃ x ∈ range γ, Θ t x = δ r := by
    intro r
    rcases hδK (mem_range_self r) with hr | hr
    · refine mem_sweep_of_increasing (Z := range γ) hΘ hΘ0 hΘadd hV isClosed_closure.isCompact hOp
        hpO hyp hip (fun x hx hxγ => ?_) hr
      by_cases hxR : x ∈ Rp
      · have hc : Tendsto (fun τ => Θ (-τ) x) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
          (((hΘ x).continuous.comp continuous_neg).tendsto' 0 x (by simp [hΘ0])).mono_left
            nhdsWithin_le_nhds
        exact (hc.eventually (hRp.isOpen.mem_nhds hxR)).mono fun τ hτ => subset_closure hτ
      have hxδ : x ∈ range δ := (hRp.frontier_subset
        (hRp.isOpen.frontier_eq.symm ▸ ⟨hx, hxR⟩)).resolve_left hxγ
      obtain ⟨a, a', -, -, hend, hcl, hI⟩ := hRp.exists_arc_right
      obtain ⟨s, hs, rfl⟩ := mem_image_Ioo (B := range γ) (hcl ⟨hx, hxδ⟩)
        (hend.symm.subset (mem_insert _ _)).2 (hend.symm.subset (mem_insert_of_mem _ rfl)).2 hxγ
      exact hstart (hΘ _) (hΘ0 _) hxδ hhs ((hh0 _ (hδO hxδ)).2 hxδ) (hih _ hxδ) (hI s hs).2
    · set V' : (y : S) → TangentSpace 𝓘(ℝ, ℂ) y := fun y => (-1 : ℝ) • V y
      have hΘ' : ∀ x, IsMIntegralCurve (fun t => Θ (-t) x) V' := fun x => by
        have h' := (hΘ x).comp_mul (-1)
        rwa [show ((fun t => Θ t x) ∘ fun t => t * (-1)) = fun t => Θ (-t) x from
          funext fun t => by simp] at h'
      have key : ∀ x ∈ closure Rm, x ∉ range γ →
          ∀ᶠ τ in 𝓝[>] (0 : ℝ), Θ (- -τ) x ∈ closure Rm := fun x hx hxγ => by
        by_cases hxR : x ∈ Rm
        · have hc : Tendsto (fun τ => Θ (- -τ) x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
            simpa using ((hΘ x).continuous.tendsto' 0 x (hΘ0 x)).mono_left nhdsWithin_le_nhds
          exact (hc.eventually (hRm.isOpen.mem_nhds hxR)).mono fun τ hτ => subset_closure hτ
        have hxδ : x ∈ range δ := (hRm.frontier_subset
          (hRm.isOpen.frontier_eq.symm ▸ ⟨hx, hxR⟩)).resolve_left hxγ
        obtain ⟨a, a', -, -, hend, hcl, hI⟩ := hRm.exists_arc_right
        obtain ⟨s, hs, rfl⟩ := mem_image_Ioo (B := range γ) (hcl ⟨hx, hxδ⟩)
          (hend.symm.subset (mem_insert _ _)).2 (hend.symm.subset (mem_insert_of_mem _ rfl)).2 hxγ
        refine hstart (hΘ' _) (by simp [hΘ0]) hxδ hhs.neg ?_ ?_ (hI s hs).2
        · simp [(hh0 _ (hδO hxδ)).2 hxδ]
        · show rate (-h) (δ s) ((-1 : ℝ) • V (δ s)) < 0
          rw [hneg, hnegv]
          linarith [hih _ hxδ]
      obtain ⟨t, x, hx, e⟩ := mem_sweep_of_increasing (V := V') (Θ := fun t => Θ (-t))
        (Z := range γ) hΘ' (fun x => by simp [hΘ0])
        (fun s t x => by simp only [neg_add]; exact hΘadd _ _ _)
        (hV.const_smul_section (a := (-1 : ℝ))) isClosed_closure.isCompact hOm hmO hym
        (fun x hx => by rw [hnegv]; have := him x hx; rw [hneg] at this; linarith)
        key hr
      exact ⟨-t, x, hx, e⟩
  -- a bound for the times
  obtain ⟨T, hT⟩ : ∃ T : ℕ, range δ ⊆ (fun p : ℝ × ℝ => Θ (((T : ℝ) + 1) * p.2) (γ p.1)) ''
      {p | |p.2| < 1} := by
    have hmono : ∀ {m n : ℕ}, m ≤ n → (fun p : ℝ × ℝ => Θ (((m : ℝ) + 1) * p.2) (γ p.1)) ''
        {p | |p.2| < 1} ⊆ (fun p : ℝ × ℝ => Θ (((n : ℝ) + 1) * p.2) (γ p.1)) '' {p | |p.2| < 1} := by
      rintro m n hmn _ ⟨p, hp, rfl⟩
      have hn : (0 : ℝ) < n + 1 := by positivity
      refine ⟨(p.1, ((m : ℝ) + 1) * p.2 / (n + 1)), ?_, ?_⟩
      · show |((m : ℝ) + 1) * p.2 / (n + 1)| < 1
        rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos (show (0 : ℝ) < m + 1 by positivity),
          div_lt_one hn]
        exact (mul_lt_of_lt_one_right (by positivity) hp).trans_le (by exact_mod_cast Nat.add_le_add_right hmn 1)
      · simp only [mul_div_cancel₀ _ hn.ne']
    refine (hδp.compact_of_continuous Real.two_pi_pos.ne' hδ.continuous).elim_directed_cover
      (fun n : ℕ => (fun p : ℝ × ℝ => Θ (((n : ℝ) + 1) * p.2) (γ p.1)) '' {p | |p.2| < 1})
      (fun n => isOpen_image_band (hband _ (by positivity)) isOpen_strip fun _ h => h) ?_
      (fun m n => ⟨max m n, hmono (le_max_left m n), hmono (le_max_right m n)⟩)
    rintro _ ⟨r, rfl⟩
    obtain ⟨t, _, ⟨s, rfl⟩, e⟩ := hsweep r
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    refine mem_iUnion.2 ⟨n, (s, t / ((n : ℝ) + 1)), ?_, ?_⟩
    · show |t / ((n : ℝ) + 1)| < 1
      rw [abs_div, abs_of_pos (show (0 : ℝ) < n + 1 by positivity), div_lt_one (by positivity)]
      linarith
    · simpa [mul_div_cancel₀ _ (show (n : ℝ) + 1 ≠ 0 by positivity)] using e
  set G : ℝ × ℝ → S := fun p => Θ (((T : ℝ) + 1) * p.2) (γ p.1)
  have hT0 : (0 : ℝ) < T + 1 := by positivity
  have hG : IsBand G := hband _ hT0
  have hG0 : (fun s => G (s, 0)) = γ := funext fun s => by simp [G, hΘ0]
  have hGv : ∀ s, curveVelocity γ s = bandDeriv G (s, 0) (1, 0) := fun s =>
    hG.curveVelocity_eq (q := fun u => (u, (0 : ℝ))) ((hasDerivAt_id s).prodMk
      (hasDerivAt_const s (0 : ℝ))) (Eventually.of_forall fun u => (congrFun hG0 u).symm)
  -- across the fibres
  have hacr : ∀ r (q : ℝ × ℝ), |q.2| < 1 → G q = δ r →
      signedArea (curveVelocity δ r) (bandDeriv G q (0, 1)) ≠ 0 := fun r q hq e => by
    intro harea
    obtain ⟨a, ha⟩ := exists_smul_of_signedArea_eq_zero (hδd r) harea
    have hrx : δ r ∈ range δ := mem_range_self r
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) h (δ r) :=
      (hhs.contMDiffAt (hOH.mem_nhds (hδO hrx))).mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h (δ r) (curveVelocity δ r) = 0 := by
      have hz : HasDerivAt (h ∘ δ) 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun u =>
          (hh0 _ (hδO (mem_range_self u))).2 (mem_range_self u))
      have hc := mfderiv_comp r hd (hδ.mdifferentiableAt (by simp))
      rw [hz.hasFDerivAt.hasMFDerivAt.mfderiv] at hc
      refine (DFunLike.congr_fun hc (1 : ℝ)).symm.trans ?_
      exact smul_zero (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h (δ r) (bandDeriv G q (0, 1)) =
        ((T : ℝ) + 1) * rate h (δ r) (V (δ r)) := by
      have hdG : HasFDerivAt (h ∘ G) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h (δ r) : ℂ →L[ℝ] ℝ).comp
          (bandDeriv G q)) q := by
        have hh' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ) h (G q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h (δ r)) := by
          rw [e]
          exact hd.hasMFDerivAt
        exact hasMFDerivAt_iff_hasFDerivAt.1
          (hh'.comp q (hG.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt)
      have hline := HasFDerivAt.comp_hasDerivAt_of_eq (f := fun u : ℝ => (q.1, u)) q.2 hdG
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
      have horb : HasDerivAt (fun u : ℝ => h (Θ (((T : ℝ) + 1) * u) (γ q.1)))
          (rate h (δ r) (V (δ r)) * ((T : ℝ) + 1)) q.2 := by
        have ho := hasDerivAt_comp_orbit hOH hhs (hΘ (γ q.1)) (t := ((T : ℝ) + 1) * q.2)
          (by rw [show Θ (((T : ℝ) + 1) * q.2) (γ q.1) = δ r from e]; exact hδO hrx)
        rw [show Θ (((T : ℝ) + 1) * q.2) (γ q.1) = δ r from e] at ho
        refine ho.comp q.2 ?_
        simpa using (hasDerivAt_id q.2).const_mul ((T : ℝ) + 1)
      rw [mul_comm]
      exact ((hline.unique horb :) )
    have h3 := (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h (δ r)) ha).symm.trans h2
    have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h (δ r) (a • curveVelocity δ r) = 0 :=
      (ContinuousLinearMap.map_smul _ a (curveVelocity δ r)).trans
        ((congrArg (a • ·) h1).trans (smul_zero a))
    exact (mul_neg_of_pos_of_neg hT0 (hih _ hrx)).ne (h3.symm.trans h4)
  obtain ⟨G', hG', hmem, hcoreG, hwave⟩ := exists_band_wave_of_acrossFibres hG hδ hδp hδi
    (fun r => hT (mem_range_self r)) hacr
    (fun r x e => by
      rw [← hGv]
      exact hcross r x ((congrFun hG0 x).symm.trans e))
    (by rw [hG0]; exact htwo)
  refine ⟨G', hG', fun p => ?_, by rw [hcoreG, hG0], hwave⟩
  obtain ⟨q, -, e⟩ := hmem p
  rw [e]
  exact (hLN (hΘL q.1 _)).2

end FloerTheory.AbsoluteGrading
