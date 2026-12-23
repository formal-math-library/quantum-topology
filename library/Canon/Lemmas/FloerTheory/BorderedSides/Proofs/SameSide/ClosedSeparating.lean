/-
One of the two candidates of a surgery separates, in a connected capped surface.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.SurgerySeparating
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ConnectedParity

/-!
# A separating candidate in a connected capped surface

When the capped surface is connected, as it is for a system of a closed surface, one candidate of
a surgery still separates the two centres of the circle: the charts next to the arc and next to the
parallel are shrunk off the closed pieces of the other rims, and the parity of a connected surface
applies.

## Main results

* `Sutured.Slides.Capping.ShiftedArc.exists_separating_connected`.
-/

open Set Filter Topology Function Metric Canon
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.Capping.ShiftedArc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]
  {n : ℕ} {γ : Fin n → Circle → X} {C : Capping γ}
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {ι : Type*}
  {g : ι → SimpleClosedCurve (𝓡 2) F} {b : SimpleClosedCurve (𝓡 2) F} {G : Type} [Group G]
  {ψ : C.Surface → C.Surface → G} (A : C.ShiftedArc d g b ψ)

/-- A plane chart shrunk into an open set about its origin, the line kept. -/
private theorem exists_shrunk_chart {Y : Type*} [TopologicalSpace Y] {h : ℝ × ℝ → Y}
    (hh : IsOpenEmbedding h) {V L : Set Y} (hV : IsOpen V) (hy : h (0, 0) ∈ V)
    (hL : range h ∩ L = h '' {q | q.2 = 0}) :
    ∃ h' : ℝ × ℝ → Y, IsOpenEmbedding h' ∧ h' (0, 0) = h (0, 0) ∧ range h' ⊆ V ∧
      range h' ∩ L = h' '' {q | q.2 = 0} := by
  obtain ⟨h', hh', h0, hsub, hline⟩ := exists_boxChart (χ := h) isOpen_univ
    hh.continuous.continuousOn hh.injective.injOn (fun U _ hU => hh.isOpenMap U hU)
    (mem_univ ((0 : ℝ), (0 : ℝ))) hV hy
  refine ⟨h', hh', h0, fun z hz => (hsub hz).1, ?_⟩
  rw [hline, univ_inter, ← hL, ← inter_assoc, inter_eq_left.2 fun z hz =>
    image_subset_range h univ (hsub hz).2]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold (𝓡 2) ∞ F] in
/-- **A separating candidate in a connected capped surface.** -/
theorem exists_separating_connected [PreconnectedSpace C.Surface] {u₀ u₁ r R : ℝ}
    (hu : u₀ < u₁) (hu' : u₁ < u₀ + 1) (hr : 0 ≤ r) (hrR : r < R) (hRh : R ≤ A.height)
    (hR : 2 * R < u₁ - u₀) (hR' : 2 * R < u₀ + 1 - u₁) (h₀ : A.parallel u₀ = b A.left)
    (h₁ : A.parallel u₁ = b A.right) {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f)
    (hfb : hf.parallel 0 = b) {D₀ D₁ : ℂ → C.Surface} (hD₀ : IsDiscMap D₀) (hD₁ : IsDiscMap D₁)
    (hrim₀ : (D₀ '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
      (A.arcImage ∪ A.levelImage u₀ u₁) \ A.cornerDiscs u₀ u₁ r)
    (hrim₁ : (D₁ '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
      (A.arcImage ∪ A.levelImage u₁ (u₀ + 1)) \ A.cornerDiscs u₀ u₁ r)
    (hc₀ : ∀ p, C.centre p ∉ D₀ '' sphere 0 1) (hc₁ : ∀ p, C.centre p ∉ D₁ '' sphere 0 1) :
    (∃ s, C.centre (A.index, s) ∈ D₀ '' ball 0 1 ∧ C.centre (A.index, !s) ∉ D₀ '' ball 0 1) ∨
      ∃ s, C.centre (A.index, s) ∈ D₁ '' ball 0 1 ∧ C.centre (A.index, !s) ∉ D₁ '' ball 0 1 := by
  set p : Fin n × Bool := (A.index, A.side) with hp
  set L : ℝ → C.Surface := fun t => C.level p (A.parallelPoint t) with hLdef
  set P : ℝ → C.Surface := fun t => C.incl (d.symm (b t)) with hPdef
  have hLc : Continuous L := (C.continuous_level p).comp
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hLeq : ∀ t w, L t = L w ↔ ∃ m : ℤ, w = t + m := fun t w => by
    simpa [L, parallelPoint] using C.level_eq_level_iff (p := p) (z := A.parallelPoint t)
      (w := A.parallelPoint w) A.height_pos A.height_pos
  have hLper : ∀ t (m : ℤ), L (t + m) = L t := fun t m => ((hLeq t _).2 ⟨m, rfl⟩).symm
  have hlev : ∀ t, d.symm (A.parallel t) ∉ ⋃ i, range (γ i) ∧
      C.incl (d.symm (A.parallel t)) = L t := fun t =>
    C.incl_symm_bandPoint d p (z := A.parallelPoint t) A.height_pos
  have hPL : ∀ t ∈ Icc A.left A.right, ∀ w, P t = L w → b t = A.parallel w := fun t ht w e =>
    d.symm.injective (C.injOn_incl (A.symm_notMem ht) (hlev w).1 (e.trans (hlev w).2.symm))
  -- the corners
  set u : Bool → ℝ := fun j => bif j then u₁ else u₀ with hudef
  set U : Bool → Set C.Surface := fun j => C.level p '' ball (A.parallelPoint (u j)) R
  set B : Bool → Set C.Surface := fun j => C.level p '' closedBall (A.parallelPoint (u j)) r
  have him : ∀ j, ∀ z ∈ ball (A.parallelPoint (u j)) R, 0 < z.im := fun j z hz =>
    (A.im_mem hRh hz).1
  have hpts : ∀ j k, ∀ z ∈ ball (A.parallelPoint (u j)) R, ∀ w ∈ ball (A.parallelPoint (u k)) R,
      C.level p z = C.level p w → j = k ∧ z = w := by
    intro j k z hz w hw e
    obtain ⟨h, m, hm⟩ := (C.level_eq_level_iff (him j z hz) (him k w hw)).1 e
    have hz' : |z.re - u j| < R := by
      simpa [parallelPoint] using
        (Complex.abs_re_le_norm (z - A.parallelPoint (u j))).trans_lt (mem_ball_iff_norm.1 hz)
    have hw' : |w.re - u k| < R := by
      simpa [parallelPoint] using
        (Complex.abs_re_le_norm (w - A.parallelPoint (u k))).trans_lt (mem_ball_iff_norm.1 hw)
    rw [abs_lt] at hz' hw'
    obtain ⟨rfl, hm0⟩ : j = k ∧ m = 0 := by
      rcases lt_trichotomy m 0 with hneg | rfl | hpos
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        cases j <;> cases k <;> simp only [u, cond_true, cond_false] at hz' hw' <;> exfalso <;>
          linarith
      · refine ⟨?_, rfl⟩
        cases j <;> cases k <;>
          simp only [u, cond_true, cond_false, Int.cast_zero] at hz' hw' hm <;>
          first | rfl | (exfalso; linarith)
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
        cases j <;> cases k <;> simp only [u, cond_true, cond_false] at hz' hw' <;> exfalso <;>
          linarith
    exact ⟨rfl, Complex.ext (by simpa [hm0] using hm.symm) h⟩
  have hBU : ∀ j, B j ⊆ U j := fun j => image_mono (closedBall_subset_ball hrR)
  have hBc : IsClosed (B false ∪ B true) :=
    ((isCompact_closedBall _ _).image (C.continuous_level p)).isClosed.union
      ((isCompact_closedBall _ _).image (C.continuous_level p)).isClosed
  have hB : ∀ {y}, (∀ j, y ∉ B j) → y ∉ B false ∪ B true := fun h h' => h'.elim (h _) (h _)
  have hWB : A.cornerDiscs u₀ u₁ r ⊆ B false ∪ B true := by
    rintro _ ⟨z, hz | hz, rfl⟩
    exacts [Or.inl ⟨z, ball_subset_closedBall hz, rfl⟩, Or.inr ⟨z, ball_subset_closedBall hz, rfl⟩]
  have hend : L u₀ ∈ B false ∧ L u₁ ∈ B true :=
    ⟨⟨_, mem_closedBall_self hr, rfl⟩, ⟨_, mem_closedBall_self hr, rfl⟩⟩
  -- the closed pieces
  have hPA : IsClosed (P '' Icc A.left A.right) :=
    (isCompact_Icc.image_of_continuousOn (C.contMDiffOn_incl.continuousOn.comp
      (d.symm.contMDiff.continuous.comp b.contMDiff_toFun.continuous).continuousOn
      fun t ht => A.symm_notMem ht)).isClosed
  have hLr : range L = L '' Icc 0 1 := by
    refine (image_subset_range _ _).antisymm' ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨t + (-⌊t⌋ : ℤ), ⟨by push_cast; linarith [Int.floor_le t],
      by push_cast; linarith [Int.lt_floor_add_one t]⟩, hLper t _⟩
  have hrim₂ := A.parallelDisc_sphere
  -- the pictures next to the arc and next to a piece of the parallel
  have hrimEq : ∀ {h : ℝ × ℝ → C.Surface} {D : ℂ → C.Surface} {S : Set C.Surface},
      range h ⊆ (B false ∪ B true)ᶜ →
      (D '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r = S \ A.cornerDiscs u₀ u₁ r →
      range h ∩ D '' sphere 0 1 = range h ∩ S := fun {h D S} hd e => by
    ext y
    exact ⟨fun ⟨hy, hy'⟩ => ⟨hy, (e.subset ⟨hy', fun hW => hd hy (hWB hW)⟩).1⟩,
      fun ⟨hy, hy'⟩ => ⟨hy, (e.symm.subset ⟨hy', fun hW => hd hy (hWB hW)⟩).1⟩⟩
  have harc : ∀ y ∈ A.arcImage, y ∉ B false ∪ B true →
      ∃ h : ℝ × ℝ → C.Surface, IsOpenEmbedding h ∧ h (0, 0) = y ∧ ∃ l : Fin 3,
        Disjoint (range h) (![D₀, D₁, A.parallelDisc] l '' sphere 0 1) ∧
          ∀ l', l' ≠ l → range h ∩ ![D₀, D₁, A.parallelDisc] l' '' sphere 0 1 =
            h '' {q | q.2 = 0} := by
    rintro _ ⟨t, ht, rfl⟩ hy
    obtain ⟨h, hh, h0, -, hline⟩ :=
      A.exists_arcChart hf hfb isClosed_empty ht (notMem_empty _)
    obtain ⟨h', hh', h0', hV, hl⟩ := exists_shrunk_chart hh
      (hBc.union (hLr ▸ (isCompact_Icc.image hLc).isClosed)).isOpen_compl
      (show h (0, 0) ∉ (B false ∪ B true) ∪ range L by
        rw [h0]
        rintro (h | ⟨w, e⟩)
        exacts [hy h, A.free t ht ⟨w, (hPL t (Ioo_subset_Icc_self ht) w e.symm).symm⟩])
      hline
    have hpiece : ∀ x₀ x₁, range h' ∩ (A.arcImage ∪ A.levelImage x₀ x₁) =
        h' '' {q | q.2 = 0} := fun x₀ x₁ => by
      rw [inter_union_distrib_left, hl, union_eq_left]
      rintro _ ⟨hz, w, -, rfl⟩
      exact absurd (Or.inr (mem_range_self w)) (hV hz)
    have hd : range h' ⊆ (B false ∪ B true)ᶜ := hV.trans (compl_subset_compl.2 subset_union_left)
    refine ⟨h', hh', h0'.trans h0, 2, ?_, fun l' hl' => ?_⟩
    · show Disjoint (range h') (A.parallelDisc '' sphere 0 1)
      rw [hrim₂]
      exact disjoint_left.2 fun z hz hz' => hV hz (Or.inr hz')
    · fin_cases l'
      · exact (hrimEq hd hrim₀).trans (hpiece _ _)
      · exact (hrimEq hd hrim₁).trans (hpiece _ _)
      · exact absurd rfl hl'
  have hhalf : ∀ (x₀ x₁ y₀ y₁ : ℝ) (D D' : ℂ → C.Surface), x₀ < x₁ → x₁ < x₀ + 1 →
      (L x₀ ∈ B false ∪ B true) → (L x₁ ∈ B false ∪ B true) →
      (D '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
        (A.arcImage ∪ A.levelImage x₀ x₁) \ A.cornerDiscs u₀ u₁ r →
      (D' '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
        (A.arcImage ∪ A.levelImage y₀ y₁) \ A.cornerDiscs u₀ u₁ r →
      A.levelImage y₀ y₁ ⊆ L '' Icc x₁ (x₀ + 1) →
      ∀ y ∈ A.levelImage x₀ x₁, y ∉ B false ∪ B true →
        ∃ h : ℝ × ℝ → C.Surface, IsOpenEmbedding h ∧ h (0, 0) = y ∧
          Disjoint (range h) (D' '' sphere 0 1) ∧
          range h ∩ D '' sphere 0 1 = h '' {q | q.2 = 0} ∧
          range h ∩ A.parallelDisc '' sphere 0 1 = h '' {q | q.2 = 0} := by
    intro x₀ x₁ y₀ y₁ D D' hx hx' hx₀ hx₁ hD hD' hsub
    rintro _ ⟨t, ht, rfl⟩ hy
    have hsep : L t ∉ L '' Icc x₁ (x₀ + 1) := by
      rintro ⟨w, hw, e⟩
      obtain ⟨m, rfl⟩ := (hLeq t w).1 e.symm
      have e₁ : (0 : ℝ) < m := by linarith [hw.1, ht.2]
      have e₂ : (m : ℝ) < 1 := by linarith [hw.2, ht.1]
      norm_cast at e₁ e₂
      omega
    have hbend : ∀ w ∈ Icc A.left A.right, P w ≠ L t := fun w hw e => by
      rcases hw.1.eq_or_lt with rfl | hw₀
      · exact hy (Or.inl (show L t ∈ B false by
          rw [← e]; simp only [P]; rw [← h₀, (hlev u₀).2]; exact hend.1))
      rcases hw.2.eq_or_lt with rfl | hw₁
      · exact hy (Or.inr (show L t ∈ B true by
          rw [← e]; simp only [P]; rw [← h₁, (hlev u₁).2]; exact hend.2))
      exact A.free w ⟨hw₀, hw₁⟩ ⟨t, (hPL w hw t e).symm⟩
    obtain ⟨h, hh, h0, -, hline⟩ := A.exists_parallelChart (x₀ := x₀) (x₁ := x₁) (t := t)
      (isCompact_Icc.image A.parallel.contMDiff_toFun.continuous).isClosed hx'.le
      (fun ⟨w, hw, e⟩ => hsep ⟨w, hw, by rw [← (hlev w).2, ← (hlev t).2, e]⟩) subset_rfl
    obtain ⟨h', hh', h0', hV, hl⟩ := exists_shrunk_chart hh
      ((hBc.union hPA).union (isCompact_Icc.image hLc).isClosed).isOpen_compl
      (show h (0, 0) ∉ (B false ∪ B true) ∪ P '' Icc A.left A.right ∪ L '' Icc x₁ (x₀ + 1) by
        rw [h0]
        rintro ((h | ⟨w, hw, e⟩) | h)
        exacts [hy h, hbend w hw e, hsep h])
      hline
    have hd : range h' ⊆ (B false ∪ B true)ᶜ :=
      hV.trans (compl_subset_compl.2 (subset_union_left.trans subset_union_left))
    have harc' : Disjoint (range h') A.arcImage := disjoint_left.2 fun z hz ⟨w, hw, e⟩ =>
      hV hz (Or.inl (Or.inr ⟨w, Ioo_subset_Icc_self hw, e⟩))
    refine ⟨h', hh', h0'.trans h0, disjoint_left.2 fun z hz hz' => ?_, ?_, ?_⟩
    · rcases (hD'.subset ⟨hz', fun hW => hd hz (hWB hW)⟩).1 with ha | hl'
      exacts [disjoint_left.1 harc' hz ha, hV hz (Or.inr (hsub hl'))]
    · rw [hrimEq hd hD, inter_union_distrib_left, harc'.inter_eq, empty_union, hl]
    · rw [hrim₂, ← hl]
      refine Set.ext fun z => ⟨fun ⟨hz, w, hw⟩ => ⟨hz, ?_⟩, fun ⟨hz, w, _, hw⟩ => ⟨hz, w, hw⟩⟩
      subst hw
      set w' := w + (-⌊w - x₀⌋ : ℤ) with hw'
      have he : L w' = L w := hLper w _
      have hmem : w' ∈ Ico x₀ (x₀ + 1) := by
        constructor <;> simp only [hw'] <;> push_cast <;>
          linarith [Int.floor_le (w - x₀), Int.lt_floor_add_one (w - x₀)]
      rcases lt_or_ge w' x₁ with h | h
      · rcases hmem.1.eq_or_lt with e | h'
        · exact absurd (show L w ∈ B false ∪ B true from he ▸ e ▸ hx₀) (hd hz)
        · exact ⟨w', ⟨h', h⟩, he⟩
      · exact absurd (Or.inr ⟨w', ⟨h, hmem.2.le⟩, he⟩) (hV hz)
  have hlocal : ∀ y, (∀ j, y ∉ B j) → (∃ l, y ∈ ![D₀, D₁, A.parallelDisc] l '' sphere 0 1) →
      ∃ h : ℝ × ℝ → C.Surface, IsOpenEmbedding h ∧ h (0, 0) = y ∧ ∃ l : Fin 3,
        Disjoint (range h) (![D₀, D₁, A.parallelDisc] l '' sphere 0 1) ∧
          ∀ l', l' ≠ l → range h ∩ ![D₀, D₁, A.parallelDisc] l' '' sphere 0 1 =
            h '' {q | q.2 = 0} := by
    intro y hy hyl
    replace hy := hB hy
    have hcases : y ∈ A.arcImage ∨ y ∈ A.levelImage u₀ u₁ ∨ y ∈ A.levelImage u₁ (u₀ + 1) := by
      obtain ⟨l, hl⟩ := hyl
      fin_cases l
      · exact (hrim₀.subset ⟨hl, fun hW => hy (hWB hW)⟩).1.imp_right Or.inl
      · exact (hrim₁.subset ⟨hl, fun hW => hy (hWB hW)⟩).1.imp_right Or.inr
      · obtain ⟨t, rfl⟩ := hrim₂.subset hl
        set t' := t + (-⌊t - u₀⌋ : ℤ) with ht'
        have he : L t' = L t := hLper t _
        have hmem : t' ∈ Ico u₀ (u₀ + 1) := by
          constructor <;> simp only [ht'] <;> push_cast <;>
            linarith [Int.floor_le (t - u₀), Int.lt_floor_add_one (t - u₀)]
        rcases hmem.1.eq_or_lt with e | h'
        · exact absurd (Or.inl (show L t ∈ B false by rw [← he, ← e]; exact hend.1)) hy
        rcases lt_trichotomy t' u₁ with h | h | h
        · exact Or.inr (Or.inl ⟨t', ⟨h', h⟩, he⟩)
        · exact absurd (Or.inr (show L t ∈ B true by rw [← he, h]; exact hend.2)) hy
        · exact Or.inr (Or.inr ⟨t', ⟨h, hmem.2⟩, he⟩)
    have hend₀ : L (u₀ + 1) ∈ B false ∪ B true := by
      rw [show u₀ + 1 = u₀ + ((1 : ℤ) : ℝ) by simp, hLper]; exact Or.inl hend.1
    rcases hcases with h | h | h
    · exact harc y h hy
    · obtain ⟨h, hh, h0, hd, hl₀, hl₂⟩ := hhalf u₀ u₁ u₁ (u₀ + 1) D₀ D₁ hu hu' (Or.inl hend.1)
        (Or.inr hend.2) hrim₀ hrim₁ (image_mono Ioo_subset_Icc_self) y h hy
      refine ⟨h, hh, h0, 1, hd, fun l' hl' => ?_⟩
      fin_cases l'
      exacts [hl₀, absurd rfl hl', hl₂]
    · obtain ⟨h, hh, h0, hd, hl₁, hl₂⟩ := hhalf u₁ (u₀ + 1) u₀ u₁ D₁ D₀ hu' (by linarith)
        (Or.inr hend.2) hend₀ hrim₁ hrim₀ (by
          rintro _ ⟨t, ht, rfl⟩
          exact ⟨t + ((1 : ℤ) : ℝ), ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩,
            hLper t 1⟩) y h hy
      refine ⟨h, hh, h0, 0, hd, fun l' hl' => ?_⟩
      fin_cases l'
      exacts [absurd rfl hl', hl₁, hl₂]
  -- the centres
  have hcap : ∀ s, s ≠ A.side → ∀ y, y ∈ range (C.cap p) → C.centre (A.index, s) ≠ y :=
    fun s hs y hy e => disjoint_left.1 (C.disjoint_cap (show (A.index, s) ≠ p from fun h =>
      hs (by simpa [hp] using congrArg Prod.snd h))) (mem_range_self 0)
      (show C.centre (A.index, s) ∈ range (C.cap p) from e.symm ▸ hy)
  have hcU : ∀ s j, C.centre (A.index, s) ∉ U j := by
    rintro s j ⟨z, hz, e⟩
    rcases eq_or_ne s A.side with rfl | hs
    · have h := congrArg (‖·‖) (C.injective_cap _ e)
      simp only [norm_capPolar, norm_zero, abs_eq_zero] at h
      exact (him j z hz).ne' h
    · exact hcap s hs _ (mem_range_self _) e.symm
  have hc₂ : ∀ s, C.centre (A.index, s) ∉ A.parallelDisc '' sphere 0 1 := by
    rintro s ⟨w, hw, e⟩
    rcases eq_or_ne s A.side with rfl | hs
    · have h := C.injective_cap _ e
      simp only [mul_eq_zero, Complex.ofReal_eq_zero, A.height_pos.ne', false_or] at h
      simp [h] at hw
    · exact hcap s hs _ (mem_range_self _) e.symm
  obtain ⟨l, hl, hsep⟩ := FloerTheory.BorderedSides.exists_disc_separating_connected C.hasPlaneCharts
    (g := ![D₀, D₁, A.parallelDisc]) (fun l => by
      fin_cases l
      exacts [hD₀, hD₁, A.isDiscMap_parallelDisc]) (U := U) (B := B)
    (fun j => C.isOpen_image_level p isOpen_ball (him j))
    (fun j => ((isCompact_closedBall _ _).image (C.continuous_level p)).isClosed) hBU
    (fun j k hjk => disjoint_left.2 fun y ⟨z, hz, e⟩ ⟨w, hw, e'⟩ =>
      hjk (hpts j k z hz w hw (e.trans e'.symm)).1)
    (fun j => by
      have hinj : InjOn (C.level p) (ball (A.parallelPoint (u j)) R) := fun z hz w hw e =>
        (hpts j j z hz w hw e).2
      rw [show U j \ B j = C.level p '' (ball (A.parallelPoint (u j)) R \
          closedBall (A.parallelPoint (u j)) r) from
        (hinj.image_sdiff_subset (closedBall_subset_ball hrR)).symm]
      exact (FloerAnalysis.BP.isPreconnected_ball_diff_closedBall _ hr).image _
        (C.continuous_level p).continuousOn)
    hlocal (p := C.centre p) (q := C.centre (A.index, !A.side)) (hcU _) (hcU _)
    (fun l => by fin_cases l; exacts [hc₀ _, hc₁ _, hc₂ _])
    (fun l => by fin_cases l; exacts [hc₀ _, hc₁ _, hc₂ _])
    ⟨0, by simp, by simp [parallelDisc, hp, centre]⟩
    (fun ⟨w, _, e⟩ => hcap _ (by simp) _ (mem_range_self _) e.symm)
  fin_cases l
  · exact Or.inl (hsep.elim (fun h => ⟨A.side, h⟩)
      fun h => ⟨!A.side, h.1, by simpa [hp] using h.2⟩)
  · exact Or.inr (hsep.elim (fun h => ⟨A.side, h⟩)
      fun h => ⟨!A.side, h.1, by simpa [hp] using h.2⟩)
  · exact absurd rfl hl

end Sutured.Slides.Capping.ShiftedArc

end
