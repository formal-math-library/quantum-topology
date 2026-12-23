/-
The disc that the pants of a handleslide give in a capped surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SlideKills
import Canon.Lemmas.FloerAnalysis.BP.SlidePants
import Canon.Lemmas.FloerAnalysis.MOV.PantsImage
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Sutured.Slides.CappingBasic

/-!
# The disc of a handleslide

Let embedded pants be bounded by two circles of a capping and a third circle.  In the capped
surface the pants with the centres of their sides of the two circles are a disc bounded by the
image of the third circle.

## Main results

* `Sutured.Slides.Capping.exists_pantsDisc`: the disc.
-/

open Set Function Filter Topology Metric FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.Capping

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]
  {n : ℕ} {γ : Fin n → Circle → X}

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] in
/-- The three boundary images of embedded pants are different. -/
theorem boundaryImages_ne {U : Set ℂ} {P : ℂ → X} (hsub : Manifold3.discWithHoles 2 ⊆ U)
    (hinj : InjOn P U) {A B : Set X} : BP.boundaryImages P ≠ {A, B} := by
  intro h
  have hQ : ∀ z : ℂ, ‖z‖ ≤ 3 → 1 / 4 ≤ ‖z‖ → 1 / 4 ≤ ‖z - 1‖ → z ∈ U := fun z h3 h0 h1 =>
    hsub ⟨by norm_num; exact h3, fun k hk => by interval_cases k <;> simp <;> linarith⟩
  have m3 : P 3 ∈ P '' sphere (0 : ℂ) 3 := mem_image_of_mem P (by simp)
  have m0 : P (1 / 4) ∈ P '' sphere (0 : ℂ) (1 / 4) :=
    mem_image_of_mem P (by simp)
  have m1 : P (5 / 4) ∈ P '' sphere (1 : ℂ) (1 / 4) :=
    mem_image_of_mem P (by simp; norm_num)
  have sub3 : sphere (0 : ℂ) 3 ⊆ U := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    exact hQ z hz.le (by linarith) (by linarith)
  have sub0 : sphere (0 : ℂ) (1 / 4) ⊆ U := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have := norm_sub_norm_le 1 z
    rw [norm_one, norm_sub_rev] at this
    exact hQ z (by linarith) hz.ge (by linarith)
  have d30 : P '' sphere (0 : ℂ) 3 ≠ P '' sphere 0 (1 / 4) := fun e => by
    obtain ⟨z, hz, hze⟩ := e.subset m3
    have := hinj (sub0 hz) (sub3 (by simp)) hze
    subst this
    norm_num at hz
  have d31 : P '' sphere (0 : ℂ) 3 ≠ P '' sphere 1 (1 / 4) := fun e => by
    obtain ⟨z, hz, hze⟩ := e.symm.subset m1
    have hu : (5 / 4 : ℂ) ∈ U := hQ _ (by norm_num) (by norm_num) (by norm_num)
    have := hinj (sub3 hz) hu hze
    subst this
    norm_num at hz
  have d01 : P '' sphere (0 : ℂ) (1 / 4) ≠ P '' sphere 1 (1 / 4) := fun e => by
    obtain ⟨z, hz, hze⟩ := e.symm.subset m1
    have hu : (5 / 4 : ℂ) ∈ U := hQ _ (by norm_num) (by norm_num) (by norm_num)
    have := hinj (sub0 hz) hu hze
    subst this
    norm_num at hz
  have e3 : P '' sphere (0 : ℂ) 3 = A ∨ P '' sphere (0 : ℂ) 3 = B := h.subset (Or.inl rfl)
  have e0 : P '' sphere (0 : ℂ) (1 / 4) = A ∨ P '' sphere (0 : ℂ) (1 / 4) = B :=
    h.subset (Or.inr (Or.inl rfl))
  have e1 : P '' sphere (1 : ℂ) (1 / 4) = A ∨ P '' sphere (1 : ℂ) (1 / 4) = B :=
    h.subset (Or.inr (Or.inr rfl))
  rcases e3 with a | a <;> rcases e0 with b | b <;> rcases e1 with c | c
  all_goals first
    | exact d30 (a.trans b.symm)
    | exact d31 (a.trans c.symm)
    | exact d01 (b.trans c.symm)

variable (C : Capping γ)

/-- **The disc of a handleslide.**  Pants bounded by two circles of a capping and the circle `c`,
and meeting no further circle, give a disc of the capped surface with the image of `c` as rim,
which holds the image of the pants, is made of it and centres, and has a centre inside. -/
theorem exists_pantsDisc {i j : Fin n} {c : Circle → X} {U : Set ℂ} {P : ℂ → X} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hdiff : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    (hdis : ∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (γ l)))
    (hbd : BP.boundaryImages P = {range (γ i), range (γ j), range c}) :
    Disjoint (range c) (⋃ l, range (γ l)) ∧
      ∃ g : ℂ → C.Surface, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
        g '' sphere 0 1 = C.incl '' range c ∧
        C.incl '' (P '' Manifold3.discWithHoles 2 \ ⋃ l, range (γ l)) ⊆ g '' closedBall 0 1 ∧
        g '' closedBall 0 1 ⊆
          C.incl '' (P '' Manifold3.discWithHoles 2 \ ⋃ l, range (γ l)) ∪ range C.centre ∧
        ∃ q, C.centre q ∈ g '' ball 0 1 := by
  classical
  set Γ := ⋃ l, range (γ l)
  set Q := Manifold3.discWithHoles 2
  have hcmem : range c ∈ BP.boundaryImages P := by simp [hbd]
  have hci : range c ≠ range (γ i) := fun e =>
    boundaryImages_ne hsub hinj (A := range (γ i)) (B := range (γ j)) (by rw [hbd, e]; aesop)
  have hcj : range c ≠ range (γ j) := fun e =>
    boundaryImages_ne hsub hinj (A := range (γ i)) (B := range (γ j)) (by rw [hbd, e]; aesop)
  have hopen : ∀ O ⊆ U, IsOpen O → IsOpen (P '' O) := fun O hOU hO =>
    isOpen_image_of_injective_mfderiv hU hP hdiff hOU hO
  obtain ⟨hQclosed, -, hbdry⟩ := BP.pants_image_topology hU hsub hinj hP hdiff
  obtain ⟨U', P', R, a, ρ, hU', hc', hi', ho', hρ, hin, hsep, -, hQU, hrange, hout, hhole,
    honly⟩ := BP.exists_pants_outer hU hP.continuousOn hinj hopen hsub hcmem
  have hR : 0 < R := (hρ 0).trans_le (by linarith [hin 0, norm_nonneg (a 0)])
  have hsphR : sphere (0 : ℂ) R ⊆ BP.holedDisc a ρ R := fun w hw =>
    ⟨(mem_sphere_zero_iff_norm.1 hw).le,
      fun k => (BP.lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hw).ge).le⟩
  have hapart : ∀ k l, k ≠ l → ρ k + ρ l < dist (a k) (a l) := fun k l hkl => by
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · exact hsep
    · simpa [dist_comm, add_comm (ρ 0)] using hsep
    · exact absurd rfl hkl
  have hsphk : ∀ k, sphere (a k) (ρ k) ⊆ BP.holedDisc a ρ R := fun k w hw => by
    refine ⟨?_, fun l => ?_⟩
    · have := norm_le_norm_add_norm_sub' w (a k)
      rw [← dist_eq_norm, mem_sphere.1 hw] at this
      linarith [hin k]
    · by_cases hkl : k = l
      · exact hkl ▸ (mem_sphere.1 hw).ge
      · have h := dist_triangle_left (a k) (a l) w
        rw [mem_sphere.1 hw] at h
        linarith [hapart k l hkl]
  -- each hole goes to a circle, the two to different ones
  have hholec : ∀ k, P' '' sphere (a k) (ρ k) ≠ range c := fun k h => by
    obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := a k)).2 (hρ k).le
    obtain ⟨v, hv, hvw⟩ := (h.trans hout.symm).subset (mem_image_of_mem P' hw)
    obtain rfl := hi' (hQU (hsphR hv)) (hQU (hsphk k hw)) hvw
    exact (BP.lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hv).ge).ne' (mem_sphere.1 hw)
  have hlab : ∀ k, ∃ l, (l = i ∨ l = j) ∧ P' '' sphere (a k) (ρ k) = range (γ l) := fun k => by
    rcases hbd.subset (hhole k) with h | h | h
    exacts [⟨i, Or.inl rfl, h⟩, ⟨j, Or.inr rfl, h⟩, absurd h (hholec k)]
  choose l hl hlr using hlab
  have hlinj : Injective l := fun k k' h => by
    by_contra hne
    obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := a k)).2 (hρ k).le
    obtain ⟨v, hv, hvw⟩ := ((hlr k).trans ((congrArg (fun l => range (γ l)) h).trans
      (hlr k').symm)).subset (mem_image_of_mem P' hw)
    obtain rfl := hi' (hQU (hsphk k' hv)) (hQU (hsphk k hw)) hvw
    have := dist_triangle_left (a k) (a k') v
    rw [mem_sphere.1 hw, mem_sphere.1 hv] at this
    linarith [hapart k k' hne]
  -- a point of the pants on a circle is on a hole
  have hmeet : ∀ x ∈ P '' Q, x ∈ Γ → ∃ k, x ∈ P' '' sphere (a k) (ρ k) := fun x hx hxΓ => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hxΓ
    obtain hm' | hm' : range (γ m) = range (γ i) ∨ range (γ m) = range (γ j) := by
      by_contra hne
      push Not at hne
      exact disjoint_left.1 (hdis m (fun e => hne.1 (e ▸ rfl)) fun e => hne.2 (e ▸ rfl)) hx hm
    · obtain ⟨k, hk⟩ := (honly _ (hbd.symm.subset (Or.inl rfl))).resolve_left hci.symm
      exact ⟨k, hk ▸ hm' ▸ hm⟩
    · obtain ⟨k, hk⟩ := (honly _ (hbd.symm.subset (Or.inr (Or.inl rfl)))).resolve_left hcj.symm
      exact ⟨k, hk ▸ hm' ▸ hm⟩
  have hholeΓ : ∀ k, P' '' sphere (a k) (ρ k) ⊆ Γ := fun k x hx =>
    mem_iUnion.2 ⟨l k, (hlr k).subset hx⟩
  have hcQ : range c ⊆ P '' Q := (hbdry _ hcmem).1
  have hcΓ : Disjoint (range c) Γ := disjoint_left.2 fun x hx hxΓ => by
    obtain ⟨k, w, hw, hwx⟩ := hmeet x (hcQ hx) hxΓ
    obtain ⟨v, hv, hvx⟩ := hout.symm.subset hx
    obtain rfl := hi' (hQU (hsphR hv)) (hQU (hsphk k hw)) (hvx.trans hwx.symm)
    exact (BP.lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hv).ge).ne' (mem_sphere.1 hw)
  -- the normalised pants are all of the pants
  have hfull : P '' Q ⊆ P' '' BP.holedDisc a ρ R := by
    have hemb : IsEmbedding fun z : Q => P z := by
      have : CompactSpace Q := isCompact_iff_compactSpace.1 (Manifold3.isCompact_discWithHoles 2)
      exact ((continuousOn_iff_continuous_domRestrict.1
        (hP.continuousOn.mono hsub)).isClosedEmbedding
        fun z w h => Subtype.ext (hinj (hsub z.2) (hsub w.2) h)).isEmbedding
    have himg : range (fun z : Q => P z) = P '' Q := (image_eq_range P Q).symm
    have hpre := MOV.isPreconnected_interior_pants (P := ⟨fun z : Q => P z, hemb.continuous⟩) hemb
    have hdense :=
      MOV.range_pants_subset_closure_interior (P := ⟨fun z : Q => P z, hemb.continuous⟩) hemb
    simp only [ContinuousMap.coe_mk, himg] at hpre hdense
    have hD : IsClosed (P' '' BP.holedDisc a ρ R) :=
      ((BP.isCompact_holedDisc R).image_of_continuousOn (hc'.mono hQU)).isClosed
    have hopenQ : BP.openHoledDisc a ρ R ⊆ BP.holedDisc a ρ R := fun w hw =>
      ⟨hw.1.le, fun k => (hw.2 k).le⟩
    have hO : IsOpen (P' '' BP.openHoledDisc a ρ R) :=
      ho' _ (hopenQ.trans hQU) (BP.isOpen_openHoledDisc R)
    have hOM : P' '' BP.openHoledDisc a ρ R ⊆ interior (P '' Q) :=
      interior_maximal (image_subset_iff.2 fun w hw => hrange w (hopenQ hw)) hO
    have hnotM : ∀ A ∈ BP.boundaryImages P, ∀ x ∈ A, x ∉ interior (P '' Q) := fun A hA x hx hxi =>
      mem_closure_iff.1 ((hbdry A hA).2.2 hx) _ isOpen_interior hxi |>.elim
        fun _ hy => hy.2 (interior_subset hy.1)
    have hsplit : interior (P '' Q) ⊆
        P' '' BP.openHoledDisc a ρ R ∪ (P' '' BP.holedDisc a ρ R)ᶜ := by
      intro x hx
      by_cases hxD : x ∈ P' '' BP.holedDisc a ρ R
      · obtain ⟨w, hw, rfl⟩ := hxD
        refine Or.inl (mem_image_of_mem P' ⟨lt_of_le_of_ne hw.1 fun e => ?_, fun k =>
          lt_of_le_of_ne (hw.2 k) fun e => ?_⟩)
        · exact hnotM _ hcmem _ (hout.subset (mem_image_of_mem P'
            (mem_sphere_zero_iff_norm.2 e))) hx
        · exact hnotM _ (hhole k) _ (mem_image_of_mem P' (mem_sphere.2 e.symm)) hx
      · exact Or.inr hxD
    obtain ⟨δ, hδ, hδR, hδin⟩ : ∃ δ, 0 < δ ∧ δ < R ∧ ∀ k, ‖a k‖ + ρ k < R - δ := by
      set d := min (R - ‖a 0‖ - ρ 0) (R - ‖a 1‖ - ρ 1)
      have hd : 0 < d := lt_min (by linarith [hin 0]) (by linarith [hin 1])
      have h0 : d ≤ R - ‖a 0‖ - ρ 0 := min_le_left _ _
      have h1 : d ≤ R - ‖a 1‖ - ρ 1 := min_le_right _ _
      refine ⟨d / 2, half_pos hd, ?_, fun k => ?_⟩
      · linarith [norm_nonneg (a 0), hρ 0]
      · fin_cases k
        · simp only [Fin.zero_eta]; linarith
        · simp only [Fin.mk_one]; linarith
    have hn : ‖((R - δ : ℝ) : ℂ)‖ = R - δ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hδR.le)]
    have hw₀ : P' ((R - δ : ℝ) : ℂ) ∈ P' '' BP.openHoledDisc a ρ R :=
      mem_image_of_mem P' ⟨by rw [hn]; linarith, fun k => BP.lt_dist_hole (hδin k) hn.ge⟩
    have hM := hpre.subset_left_of_subset_union hO hD.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono hopenQ)) hsplit ⟨_, hOM hw₀, hw₀⟩
    exact hdense.trans (closure_minimal (hM.trans (image_mono hopenQ)) hD)
  -- the expansion of the punctures
  obtain ⟨R', e, hRR', hec, hei, hemaps, heid, heimg, henear⟩ :=
    BP.exists_pantsExpansion hU' hρ hin hsep hQU
  have he : ∀ x ∈ closedBall (0 : ℂ) R \ range a,
      e x ∈ BP.holedDisc a ρ R ∧ P' (e x) ∈ P '' Q ∧ P' (e x) ∉ Γ := by
    intro x hx
    obtain ⟨h1, h2⟩ := heimg.subset (mem_image_of_mem e hx)
    have hh : e x ∈ BP.holedDisc a ρ R := ⟨h1, fun k => (h2 k).le⟩
    refine ⟨hh, hrange _ hh, fun hΓ => ?_⟩
    obtain ⟨k, w, hw, hwe⟩ := hmeet _ (hrange _ hh) hΓ
    obtain rfl := hi' (hQU (hsphk k hw)) (hQU hh) hwe
    exact (h2 k).ne' (mem_sphere.1 hw)
  -- near a puncture the values are near the centre of one side
  have hside : ∀ k, ∃ s : Bool, Tendsto (fun x => C.incl (P' (e x))) (𝓝[≠] a k)
      (𝓝 (C.centre (l k, s))) := by
    intro k
    have hcirc : ∀ w ∈ sphere (a k) (ρ k), P' w ∈ range (γ (l k)) := fun w hw =>
      (hlr k).subset (mem_image_of_mem P' hw)
    obtain ⟨W, hWn, hWo, hWγ⟩ : ∃ W, (∀ x ∈ W, x ∈ range (γ (l k)) ∨
        ∃ b, x ∈ C.side (l k, b)) ∧ IsOpen W ∧ range (γ (l k)) ⊆ W := by
      obtain ⟨W, hWo, hγW, hW⟩ := eventually_nhdsSet_iff_exists.1 <|
        (eventually_nhdsSet_iff_forall (p := fun y => y ∈ range (γ (l k)) ∨
          ∃ b, y ∈ C.side (l k, b))).2 fun x hx => C.eventually_mem_side hx
      exact ⟨W, hW, hWo, hγW⟩
    obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.mem_nhdsWithin_iff.1
      (henear k _ (hc'.isOpen_inter_preimage hU' hWo)
        fun w hw => ⟨hQU (hsphk k hw), hWγ (hcirc w hw)⟩)
    have hk' : a k ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (by linarith [hin k, hρ k])
    obtain ⟨r₁, hr₁, hr₁R⟩ := Metric.isOpen_iff.1
      ((isOpen_ball (x := (0 : ℂ)) (ε := R)).sdiff
        ((finite_range a).subset (sdiff_subset (t := {a k}))).isClosed) (a k)
      ⟨hk', fun h => h.2 rfl⟩
    set r := min r₀ r₁
    set B := ball (a k) r \ {a k}
    have hB : B ⊆ closedBall (0 : ℂ) R \ range a := fun x hx => by
      obtain ⟨h1, h2⟩ := hr₁R (ball_subset_ball (min_le_right _ _) hx.1)
      exact ⟨ball_subset_closedBall h1, fun h => h2 ⟨h, hx.2⟩⟩
    have hsides : ∀ x ∈ B, P' (e x) ∈ C.side (l k, true) ∨ P' (e x) ∈ C.side (l k, false) := by
      intro x hx
      rcases hWn _ (hr₀W ⟨ball_subset_ball (min_le_left _ _) hx.1, hx.2⟩).1.2 with h | ⟨b, hb⟩
      · exact absurd (mem_iUnion.2 ⟨l k, h⟩) (he x (hB hx)).2.2
      · cases b
        exacts [Or.inr hb, Or.inl hb]
    have hBpre : IsPreconnected B :=
      Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) isOpen_ball
        (convex_ball _ _).isPreconnected (fun _ _ => BoundarylessManifold.isInteriorPoint)
        (finite_singleton _)
    have hcont : ContinuousOn (fun x => P' (e x)) B :=
      hc'.comp (hec.mono fun x hx => (hB hx).2) fun x hx => hQU (he x (hB hx)).1
    obtain ⟨s, hs⟩ : ∃ s, ∀ x ∈ B, P' (e x) ∈ C.side (l k, s) := by
      rcases isPreconnected_iff_subset_of_disjoint.1 (hBpre.image _ hcont) _ _
          (C.isOpen_side (l k, true)) (C.isOpen_side (l k, false))
          (by rintro _ ⟨x, hx, rfl⟩; exact hsides x hx)
          (by rw [(C.disjoint_side (by simp)).inter_eq, inter_empty]) with h | h
      · exact ⟨true, fun x hx => h (mem_image_of_mem _ hx)⟩
      · exact ⟨false, fun x hx => h (mem_image_of_mem _ hx)⟩
    refine ⟨s, fun S hS => ?_⟩
    obtain ⟨η, hη, hηS⟩ := Metric.mem_nhds_iff.1
      ((C.contMDiff_cap (l k, s)).continuous.continuousAt.preimage_mem_nhds hS)
    have hthin := henear k _ (hc'.isOpen_inter_preimage hU'
        (C.isOpenMap_band (l k) _ (isOpen_univ.prod (isOpen_Ioo (a := -η) (b := η)))))
      fun w hw => by
        refine ⟨hQU (hsphk k hw), ?_⟩
        have h := hcirc w hw
        rw [← C.range_core] at h
        obtain ⟨t, ht⟩ := h
        exact ⟨(t, 0), ⟨mem_univ _, by simp [hη]⟩, ht⟩
    rw [mem_map]
    filter_upwards [hthin, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a k) (lt_min hr₀ hr₁))] with x hx hxne hxB
    obtain ⟨⟨t, h⟩, ⟨-, hh⟩, hq⟩ := hx.1.2
    obtain ⟨t', r', hr', hb⟩ := C.exists_of_mem_side (hs x ⟨hxB, hxne⟩)
    have hrη : r' < η := by
      obtain ⟨heq, -⟩ := C.injective_mod_band (l k) _ _ (hq.trans hb.symm)
      simp only [mem_Ioo] at hh
      cases s <;> simp at heq <;> linarith
    show C.incl (P' (e x)) ∈ S
    rw [← hb, C.incl_band (l k) s t' r' hr']
    exact hηS (mem_ball_zero_iff.2 (by rw [norm_capPolar, abs_of_pos hr']; exact hrη))
  choose s hs using hside
  -- the disc
  have hainj : Injective a := fun k k' h => by
    by_contra hne
    have := hapart k k' hne
    rw [h, dist_self] at this
    linarith [hρ k, hρ k']
  set G : ℂ → C.Surface := fun x =>
    if h : x ∈ range a then C.centre (l h.choose, s h.choose) else C.incl (P' (e x))
  have hGa : ∀ k, G (a k) = C.centre (l k, s k) := fun k => by
    have h : a k ∈ range a := mem_range_self k
    simp only [G, dif_pos h, hainj h.choose_spec]
  have hGo : ∀ x ∉ range a, G x = C.incl (P' (e x)) := fun x hx => dif_neg hx
  have hcent : ∀ k, ∀ x ∈ closedBall (0 : ℂ) R \ range a,
      C.incl (P' (e x)) ≠ C.centre (l k, s k) := fun k x hx h =>
    C.image_incl.subset (mem_image_of_mem C.incl (he x hx).2.2) ⟨_, h.symm⟩
  have hGc : ContinuousOn G (closedBall 0 R) := by
    intro x hx
    by_cases hxa : x ∈ range a
    · obtain ⟨k, rfl⟩ := hxa
      refine (continuousWithinAt_sdiff_self.1 ?_)
      rw [ContinuousWithinAt, hGa]
      refine ((hs k).mono_left (nhdsWithin_mono _ fun y hy => hy.2)).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (((finite_range a).subset
        (sdiff_subset (t := {a k}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
        self_mem_nhdsWithin] with y hy hy'
      exact (hGo y fun h => hy ⟨h, hy'.2⟩).symm
    · have hmem : closedBall (0 : ℂ) R \ range a ∈ 𝓝[closedBall 0 R] x :=
        inter_mem_nhdsWithin _ ((finite_range a).isClosed.isOpen_compl.mem_nhds hxa)
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
      refine ContinuousWithinAt.congr ?_ (fun y hy => hGo y hy.2) (hGo x hxa)
      exact (C.contMDiffOn_incl.continuousOn.comp
        (hc'.comp (hec.mono fun y hy => hy.2) fun y hy => hQU (he y hy).1)
        fun y hy => (he y hy).2.2) x ⟨hx, hxa⟩
  have hGi : InjOn G (closedBall 0 R) := by
    intro x hx y hy hxy
    by_cases hxa : x ∈ range a <;> by_cases hya : y ∈ range a
    · obtain ⟨k, rfl⟩ := hxa
      obtain ⟨k', rfl⟩ := hya
      rw [hGa, hGa] at hxy
      exact congrArg a (hlinj (congrArg Prod.fst (C.centre_injective hxy)))
    · obtain ⟨k, rfl⟩ := hxa
      rw [hGa, hGo y hya] at hxy
      exact absurd hxy.symm (hcent k y ⟨hy, hya⟩)
    · obtain ⟨k, rfl⟩ := hya
      rw [hGa, hGo x hxa] at hxy
      exact absurd hxy (hcent k x ⟨hx, hxa⟩)
    · rw [hGo x hxa, hGo y hya] at hxy
      exact hei hxa hya (hi' (hQU (he x ⟨hx, hxa⟩).1) (hQU (he y ⟨hy, hya⟩).1)
        (C.injOn_incl (he x ⟨hx, hxa⟩).2.2 (he y ⟨hy, hya⟩).2.2 hxy))
  have hscale : (fun w : ℂ => R • w) '' closedBall 0 1 = closedBall 0 R ∧
      (fun w : ℂ => R • w) '' sphere 0 1 = sphere 0 R ∧
      (fun w : ℂ => R • w) '' ball 0 1 = ball 0 R := by
    simp only [image_smul, smul_closedBall R (0 : ℂ) zero_le_one, smul_sphere' hR.ne',
      _root_.smul_ball hR.ne', smul_zero, Real.norm_of_nonneg hR.le, mul_one, and_self]
  refine ⟨hcΓ, fun w => G (R • w), hGc.comp (by fun_prop) ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => hscale.1.subset (mem_image_of_mem _ hw)
  · exact hGi.comp (smul_right_injective ℂ hR.ne').injOn
      fun w hw => hscale.1.subset (mem_image_of_mem _ hw)
  · rw [← image_image G, hscale.2.1, ← hout, image_image]
    refine image_congr fun x hx => ?_
    have hxa : x ∉ range a := fun ⟨k, hk⟩ => by
      have := BP.lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hx).ge
      rw [hk, dist_self] at this
      linarith [hρ k]
    rw [hGo x hxa, heid x hx]
  · rintro _ ⟨x, ⟨hxQ, hxΓ⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hfull hxQ
    obtain ⟨y, hy, rfl⟩ := heimg.symm.subset (show z ∈ {z | ‖z‖ ≤ R ∧ ∀ k, ρ k < dist z (a k)} from
      ⟨hz.1, fun k => lt_of_le_of_ne (hz.2 k) fun h => hxΓ (hholeΓ k
        (mem_image_of_mem P' (mem_sphere.2 h.symm)))⟩)
    rw [← image_image G, hscale.1]
    exact ⟨y, hy.1, hGo y hy.2⟩
  · rw [← image_image G, hscale.1]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxa : x ∈ range a
    · obtain ⟨k, rfl⟩ := hxa
      exact Or.inr ⟨_, (hGa k).symm⟩
    · exact Or.inl ⟨_, ⟨(he x ⟨hx, hxa⟩).2.1, (he x ⟨hx, hxa⟩).2.2⟩, (hGo x hxa).symm⟩
  · refine ⟨(l 0, s 0), ?_⟩
    rw [← image_image G, hscale.2.2]
    exact ⟨a 0, mem_ball_zero_iff.2 (by linarith [hin 0, hρ 0]), hGa 0⟩

end Sutured.Slides.Capping

end
