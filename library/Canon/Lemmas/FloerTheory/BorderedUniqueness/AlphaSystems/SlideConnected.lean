/-
The complement of circles stays connected across a handleslide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SlideDisc
import Canon.Lemmas.FloerAnalysis.BP.SlideComponents

/-!
# Connected complements across a handleslide

Let embedded pants meet a closed set only in one of their boundary circles.  If the set with a
second boundary circle does not cut the surface, neither does it with the third one: the pants
join the side beyond the third circle, which is connected, to that beyond the second.

## Main results

* `Sutured.Slides.isPreconnected_compl_slide`: the statement.
-/

open Set Function Filter Topology Metric FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]

omit [T2Space X] in
/-- Each boundary circle of embedded pants has next to it, outside of them and off a closed set
that misses it, a piece that is connected. -/
theorem exists_outerRing {U : Set ℂ} {P : ℂ → X} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hdiff : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {T : Set X} (hT : IsClosed T)
    {C : Set X} (hC : C ∈ BP.boundaryImages P) (hTC : Disjoint C T) :
    ∃ e₀, ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ (T ∪ P '' Manifold3.discWithHoles 2)ᶜ →
      y ∈ connectedComponentIn (T ∪ P '' Manifold3.discWithHoles 2)ᶜ e₀ := by
  set Q := Manifold3.discWithHoles 2
  set E := (T ∪ P '' Q)ᶜ
  have key : ∀ (w : ℂ) (r sgn : ℝ), 0 < r → (sgn = 1 ∨ sgn = -1) → sphere w r ⊆ Q →
      C = P '' sphere w r →
      (∀ ζ ∈ sphere w r, ∀ᶠ z in 𝓝 ζ, z ∉ Q ↔ 0 < sgn * (‖z - w‖ - r)) →
      ∃ e₀, ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ E → y ∈ connectedComponentIn E e₀ := by
    intro w r sgn hr hsgn hQ hCe hside
    obtain ⟨e₀, -, h, -⟩ := BP.exists_ringComponent hU hP hdiff (E := E) hr hsgn
      (hQ.trans hsub) (eventually_nhdsSet_iff_forall.2 fun ζ hζ => by
        have hPζ : P ζ ∉ T := disjoint_left.1 hTC (hCe ▸ mem_image_of_mem P hζ)
        have hζU : ζ ∈ U := hsub (hQ hζ)
        filter_upwards [hside ζ hζ, hU.mem_nhds hζU,
          (hP.continuousOn.continuousAt (hU.mem_nhds hζU)).preimage_mem_nhds
            (hT.isOpen_compl.mem_nhds hPζ)] with z hz hzU hzT
        rw [← hz]
        refine ⟨fun h hzQ => h (Or.inr (mem_image_of_mem P hzQ)), fun h => ?_⟩
        rintro (h' | ⟨z', hz', he⟩)
        · exact hzT h'
        · exact h (hinj (hsub hz') hzU he ▸ hz'))
    exact ⟨e₀, fun x hx => by
      obtain ⟨ζ, hζ, rfl⟩ := hCe.subset hx
      exact h ζ hζ⟩
  have hmem : ∀ z : ℂ, z ∈ Q ↔ ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := fun z =>
    mem_discWithHoles_two
  rcases hC with h | h | h
  · refine key 0 3 1 three_pos (Or.inl rfl) ?_ h fun ζ hζ => ?_
    · intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      exact (hmem z).2 ⟨hz.le, by linarith, by linarith⟩
    · rw [mem_sphere_zero_iff_norm] at hζ
      filter_upwards [continuous_norm.continuousAt.eventually_mem
        (Ioi_mem_nhds (show (2 : ℝ) < ‖ζ‖ by linarith))] with z hz
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      simp only [mem_Ioi] at hz
      rw [hmem, sub_zero, one_mul, sub_pos]
      exact ⟨fun h => lt_of_not_ge fun h3 => h ⟨h3, by linarith, by linarith⟩,
        fun h h' => h.not_ge h'.1⟩
  · refine key 0 (1 / 4) (-1) (by norm_num) (Or.inr rfl) ?_ h fun ζ hζ => ?_
    · intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have := norm_sub_norm_le 1 z
      rw [norm_one, norm_sub_rev] at this
      exact (hmem z).2 ⟨by linarith, hz.ge, by linarith⟩
    · rw [mem_sphere_zero_iff_norm] at hζ
      filter_upwards [continuous_norm.continuousAt.eventually_mem
        (Iio_mem_nhds (show ‖ζ‖ < (1 / 2 : ℝ) by linarith))] with z hz
      have := norm_sub_norm_le 1 z
      rw [norm_one, norm_sub_rev] at this
      simp only [mem_Iio] at hz
      rw [hmem, sub_zero, neg_one_mul, neg_pos, sub_neg]
      exact ⟨fun h => lt_of_not_ge fun h0 => h ⟨by linarith, h0, by linarith⟩,
        fun h h' => h.not_ge h'.2.1⟩
  · refine key 1 (1 / 4) (-1) (by norm_num) (Or.inr rfl) ?_ h fun ζ hζ => ?_
    · intro z hz
      rw [mem_sphere_iff_norm] at hz
      have h1 := norm_sub_norm_le 1 z
      have h2 := norm_sub_norm_le z 1
      rw [norm_one, norm_sub_rev] at h1
      rw [norm_one] at h2
      exact (hmem z).2 ⟨by linarith, by linarith, hz.ge⟩
    · rw [mem_sphere_iff_norm] at hζ
      filter_upwards [(continuous_norm.comp (continuous_id.sub
        continuous_const)).continuousAt.eventually_mem
          (Iio_mem_nhds (show ‖ζ - 1‖ < (1 / 2 : ℝ) by linarith))] with z hz
      have h1 := norm_sub_norm_le 1 z
      have h2 := norm_sub_norm_le z 1
      rw [norm_one, norm_sub_rev] at h1
      rw [norm_one] at h2
      simp only [mem_Iio, comp_apply, Pi.sub_apply, id_eq] at hz
      rw [hmem, neg_one_mul, neg_pos, sub_neg]
      exact ⟨fun h => lt_of_not_ge fun h0 => h ⟨by linarith, by linarith, h0⟩,
        fun h h' => h.not_ge h'.2.2⟩

/-- **Across a handleslide.**  If pants meet the closed set `T` in their boundary circle `A` only
and `T` with their circle `B` does not cut the surface, neither does `T` with their circle `C`. -/
theorem isPreconnected_compl_slide {U : Set ℂ} {P : ℂ → X} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hdiff : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {T A B C : Set X}
    (hT : IsClosed T) (hbd : BP.boundaryImages P = {A, B, C}) (hAT : A ⊆ T)
    (hTQ : T ∩ P '' Manifold3.discWithHoles 2 ⊆ A) (h : IsPreconnected (T ∪ B)ᶜ) :
    IsPreconnected (T ∪ C)ᶜ := by
  set Q := Manifold3.discWithHoles 2
  obtain ⟨hQc, hfront, hbdry⟩ := BP.pants_image_topology hU hsub hinj hP hdiff
  have hA : A ∈ BP.boundaryImages P := by simp [hbd]
  have hB : B ∈ BP.boundaryImages P := by simp [hbd]
  have hC : C ∈ BP.boundaryImages P := by simp [hbd]
  have hne : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact Capping.boundaryImages_ne hsub hinj (A := B) (B := C) (by rw [hbd, e]; simp)
    · exact Capping.boundaryImages_ne hsub hinj (A := C) (B := B)
        (by rw [hbd, e]; aesop)
    · exact Capping.boundaryImages_ne hsub hinj (A := A) (B := C) (by rw [hbd, e]; simp)
  -- different boundary images are disjoint
  have hsph : ∀ u ∈ ({sphere (0 : ℂ) 3, sphere 0 (1 / 4), sphere 1 (1 / 4)} : Set (Set ℂ)),
      u ⊆ Q ∧ u.Nonempty := by
    have hmem : ∀ z : ℂ, ‖z‖ ≤ 3 → 1 / 4 ≤ ‖z‖ → 1 / 4 ≤ ‖z - 1‖ → z ∈ Q := fun z a b c =>
      mem_discWithHoles_two.2 ⟨a, b, c⟩
    rintro u (rfl | rfl | rfl) <;>
      refine ⟨fun z hz => ?_, NormedSpace.sphere_nonempty.2 (by norm_num)⟩
    all_goals
      rw [mem_sphere_iff_norm] at hz
      try rw [sub_zero] at hz
      have h1 := norm_sub_norm_le z 1
      have h2 := norm_sub_norm_le 1 z
      rw [norm_one, norm_sub_rev] at h2
      rw [norm_one] at h1
      exact hmem z (by linarith) (by linarith) (by linarith)
  have hdisj : ∀ a ∈ BP.boundaryImages P, ∀ b ∈ BP.boundaryImages P, a ≠ b → Disjoint a b := by
    have hplane : ∀ u ∈ ({sphere (0 : ℂ) 3, sphere 0 (1 / 4), sphere 1 (1 / 4)} : Set (Set ℂ)),
        ∀ v ∈ ({sphere (0 : ℂ) 3, sphere 0 (1 / 4), sphere 1 (1 / 4)} : Set (Set ℂ)),
        u = v ∨ Disjoint u v := by
      have d : ∀ (a b : ℂ) (r r' : ℝ), ‖a - b‖ < |r - r'| ∨ r + r' < ‖a - b‖ →
          Disjoint (sphere a r) (sphere b r') := by
        intro a b r r' hab
        refine disjoint_left.2 fun z hz hz' => ?_
        rw [mem_sphere_iff_norm] at hz hz'
        have h1 := norm_sub_norm_le (z - a) (z - b)
        have h2 := norm_sub_norm_le (z - b) (z - a)
        have h3 := norm_sub_le (z - b) (z - a)
        rw [sub_sub_sub_cancel_left] at h1 h2 h3
        rw [norm_sub_rev b a] at h1
        rcases hab with hab | hab
        · rcases abs_cases (r - r') with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
        · linarith
      rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (d _ _ _ _ (by norm_num))
    rw [show BP.boundaryImages P = (image P) ''
      ({sphere (0 : ℂ) 3, sphere 0 (1 / 4), sphere 1 (1 / 4)} : Set (Set ℂ)) by
        simp [BP.boundaryImages, image_insert_eq]]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    refine disjoint_left.2 fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ => ?_
    obtain rfl := hinj (hsub ((hsph v hv).1 hy)) (hsub ((hsph u hu).1 hx)) (hye.trans hxe.symm)
    exact disjoint_left.1 ((hplane u hu v hv).resolve_left fun e => huv (e ▸ rfl)) hx hy
  have hnonempty : ∀ a ∈ BP.boundaryImages P, a.Nonempty := by
    rintro a (rfl | rfl | rfl) <;> exact (NormedSpace.sphere_nonempty.2 (by norm_num)).image P
  have hfront' : frontier (P '' Q) ⊆ A ∪ B ∪ C := fun x hx => by
    have hx' : ∃ a ∈ BP.boundaryImages P, x ∈ a := by
      rcases hfront hx with (h' | h') | h'
      exacts [⟨_, Or.inl rfl, h'⟩, ⟨_, Or.inr (Or.inl rfl), h'⟩, ⟨_, Or.inr (Or.inr rfl), h'⟩]
    obtain ⟨a, ha, hxa⟩ := hx'
    rw [hbd] at ha
    rcases ha with rfl | rfl | rfl
    exacts [Or.inl (Or.inl hxa), Or.inl (Or.inr hxa), Or.inr hxa]
  have hBc : IsClosed B := by
    have hcl : ∀ u : Set ℂ, IsCompact u → u ⊆ Q → IsClosed (P '' u) := fun u hu huQ =>
      (hu.image_of_continuousOn (hP.continuousOn.mono (huQ.trans hsub))).isClosed
    rcases hB with rfl | rfl | rfl
    exacts [hcl _ (isCompact_sphere _ _) (hsph _ (Or.inl rfl)).1,
      hcl _ (isCompact_sphere _ _) (hsph _ (Or.inr (Or.inl rfl))).1,
      hcl _ (isCompact_sphere _ _) (hsph _ (Or.inr (Or.inr rfl))).1]
  set M := interior (P '' Q)
  have hMpre : IsPreconnected M := by
    have hemb : IsEmbedding fun z : Q => P z := by
      have : CompactSpace Q := isCompact_iff_compactSpace.1 (Manifold3.isCompact_discWithHoles 2)
      exact ((continuousOn_iff_continuous_domRestrict.1
        (hP.continuousOn.mono hsub)).isClosedEmbedding
        fun z w h => Subtype.ext (hinj (hsub z.2) (hsub w.2) h)).isEmbedding
    have := MOV.isPreconnected_interior_pants (P := ⟨fun z : Q => P z, hemb.continuous⟩) hemb
    simpa only [ContinuousMap.coe_mk, (image_eq_range P Q).symm] using this
  have hbd' : ∀ a ∈ BP.boundaryImages P, a ⊆ P '' Q ∧ a ⊆ closure M ∧ a ⊆ closure (P '' Q)ᶜ ∧
      Disjoint a M := fun a ha =>
    ⟨(hbdry a ha).1, (hbdry a ha).2.1, (hbdry a ha).2.2, disjoint_left.2 fun x hx hxM =>
      (mem_closure_iff.1 ((hbdry a ha).2.2 hx) _ isOpen_interior hxM).elim
        fun _ hy => hy.2 (interior_subset hy.1)⟩
  have hBT : Disjoint B T := disjoint_left.2 fun x hx hxT =>
    disjoint_left.1 (hdisj A hA B hB hne.1) (hTQ ⟨hxT, (hbd' B hB).1 hx⟩) hx
  have hCT : Disjoint C T := disjoint_left.2 fun x hx hxT =>
    disjoint_left.1 (hdisj A hA C hC hne.2.1) (hTQ ⟨hxT, (hbd' C hC).1 hx⟩) hx
  have hMT : Disjoint M T := disjoint_left.2 fun x hx hxT =>
    disjoint_left.1 (hbd' A hA).2.2.2 (hTQ ⟨hxT, interior_subset hx⟩) hx
  set E := (T ∪ P '' Q)ᶜ
  have hEo : IsOpen E := (hT.union hQc).isOpen_compl
  have hdec : ∀ x ∉ T, x ∈ E ∨ x ∈ M ∨ x ∈ B ∨ x ∈ C := fun x hx => by
    by_cases hxQ : x ∈ P '' Q
    · by_cases hxM : x ∈ M
      · exact Or.inr (Or.inl hxM)
      · have hxf : x ∈ frontier (P '' Q) := by rw [hQc.frontier_eq]; exact ⟨hxQ, hxM⟩
        rcases hfront' hxf with (h' | h') | h'
        exacts [absurd (hAT h') hx, Or.inr (Or.inr (Or.inl h')), Or.inr (Or.inr (Or.inr h'))]
    · exact Or.inl fun h' => h'.elim hx hxQ
  have hEsub : ∀ a ∈ BP.boundaryImages P, E ⊆ (T ∪ a)ᶜ := fun a ha =>
    compl_subset_compl.2 (union_subset_union_right T (hbd' a ha).1)
  obtain ⟨e₀, he₀⟩ := exists_outerRing hU hsub hinj hP hdiff hT hC hCT
  set K := connectedComponentIn E e₀
  -- off `T` and the pants the surface stays in the piece that holds the ring
  have hside : ∀ O O' : Set X, IsOpen O → IsOpen O' → E ⊆ O ∪ O' → E ∩ (O ∩ O') = ∅ → K ⊆ O →
      E ⊆ O := by
    intro O O' hO hO' hcov hemp hKO
    set V := E ∩ O'
    set W := interior ((T ∪ B)ᶜ \ V)
    have hVW : Disjoint W V := disjoint_left.2 fun x hx hxV => (interior_subset hx).2 hxV
    have hCB : ∀ x ∈ C, x ∉ T ∪ B := fun x hx hx' => hx'.elim (disjoint_left.1 hCT hx)
      (disjoint_left.1 (hdisj C hC B hB hne.2.2.symm) hx)
    have hMB : ∀ x ∈ M, x ∉ T ∪ B := fun x hx hx' => hx'.elim (disjoint_left.1 hMT hx)
      fun hxB => disjoint_left.1 (hbd' B hB).2.2.2 hxB hx
    have hME : ∀ x ∈ M, x ∉ E := fun x hx hxE => hxE (Or.inr (interior_subset hx))
    have hUW : (T ∪ B)ᶜ ⊆ W ∪ V := fun x hx => by
      rcases hdec x (fun h' => hx (Or.inl h')) with hxE | hxM | hxB | hxC
      · rcases hcov hxE with hxO | hxO'
        · refine Or.inl (mem_interior.2 ⟨E ∩ O, fun y hy => ⟨hEsub B hB hy.1, fun hy' => ?_⟩,
            hEo.inter hO, hxE, hxO⟩)
          exact hemp.subset ⟨hy.1, hy.2, hy'.2⟩
        · exact Or.inr ⟨hxE, hxO'⟩
      · exact Or.inl (mem_interior.2 ⟨M, fun y hy => ⟨hMB y hy, fun hy' => hME y hy hy'.1⟩,
          isOpen_interior, hxM⟩)
      · exact absurd (Or.inr hxB) hx
      · refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
        filter_upwards [he₀ x hxC, (hT.union hBc).isOpen_compl.mem_nhds (hCB x hxC)] with y hy hy'
        exact ⟨hy', fun hyV => hemp.subset ⟨hyV.1, hKO (hy hyV.1), hyV.2⟩⟩
    obtain ⟨x, hxC⟩ := hnonempty C hC
    have hW : (T ∪ B)ᶜ ⊆ W := h.subset_left_of_subset_union isOpen_interior (hEo.inter hO') hVW hUW
      ⟨x, hCB x hxC, (hUW (hCB x hxC)).resolve_right fun hxV =>
        hxV.1 (Or.inr ((hbd' C hC).1 hxC))⟩
    intro y hy
    exact (hcov hy).resolve_right fun hy' => disjoint_left.1 hVW (hW (hEsub B hB hy)) ⟨hy, hy'⟩
  have hBC : ∀ x ∈ B, x ∉ T ∪ C := fun x hx hx' => hx'.elim (disjoint_left.1 hBT hx)
    (disjoint_left.1 (hdisj B hB C hC hne.2.2) hx)
  have hMC : ∀ x ∈ M, x ∉ T ∪ C := fun x hx hx' => hx'.elim (disjoint_left.1 hMT hx)
    fun hxC => disjoint_left.1 (hbd' C hC).2.2.2 hxC hx
  have hMB : IsPreconnected (M ∪ B) :=
    hMpre.subset_closure subset_union_left (union_subset subset_closure (hbd' B hB).2.1)
  have hall : ∀ O O' : Set X, IsOpen O → IsOpen O' → (T ∪ C)ᶜ ⊆ O ∪ O' →
      (T ∪ C)ᶜ ∩ (O ∩ O') = ∅ → M ∪ B ⊆ O → (T ∪ C)ᶜ ⊆ O := by
    intro O O' hO hO' hcov hemp hMO
    have hcovE := (hEsub C hC).trans hcov
    have hempE : E ∩ (O ∩ O') = ∅ :=
      subset_empty_iff.1 fun x hx => hemp.subset ⟨hEsub C hC hx.1, hx.2⟩
    have hK : K ⊆ E := connectedComponentIn_subset _ _
    have hEO : E ⊆ O := by
      rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn
          (F := E) (x := e₀)) O O' hO hO' (hK.trans hcovE)
          (subset_empty_iff.1 fun x hx => hempE.subset ⟨hK hx.1, hx.2⟩) with hKO | hKO
      · exact hside O O' hO hO' hcovE hempE hKO
      · have hEO' : E ⊆ O' := hside O' O hO' hO (union_comm O O' ▸ hcovE)
          (inter_comm O O' ▸ hempE) hKO
        obtain ⟨b, hb⟩ := hnonempty B hB
        obtain ⟨y, ⟨hyO, hyT⟩, hyQ⟩ := mem_closure_iff.1 ((hbd' B hB).2.2.1 hb) (O ∩ Tᶜ)
          (hO.inter hT.isOpen_compl) ⟨hMO (Or.inr hb), disjoint_left.1 hBT hb⟩
        have hyE : y ∈ E := fun h' => h'.elim hyT hyQ
        exact (hempE.subset ⟨hyE, hyO, hEO' hyE⟩).elim
    intro x hx
    rcases hdec x (fun h' => hx (Or.inl h')) with h' | h' | h' | h'
    exacts [hEO h', hMO (Or.inl h'), hMO (Or.inr h'), absurd (Or.inr h') hx]
  refine isPreconnected_iff_subset_of_disjoint.2 fun O O' hO hO' hcov hemp => ?_
  have hsubMB : M ∪ B ⊆ (T ∪ C)ᶜ := union_subset hMC hBC
  rcases isPreconnected_iff_subset_of_disjoint.1 hMB O O' hO hO' (hsubMB.trans hcov)
      (subset_empty_iff.1 fun x hx => hemp.subset ⟨hsubMB hx.1, hx.2⟩) with h' | h'
  · exact Or.inl (hall O O' hO hO' hcov hemp h')
  · exact Or.inr (hall O' O hO' hO (union_comm O O' ▸ hcov) (inter_comm O O' ▸ hemp) h')

end Sutured.Slides

end
