import Canon.Lemmas.FurtherTheorems.AnnularNets.Bar
import Canon.Lemmas.FurtherTheorems.AnnularNets.Class
import Canon.Lemmas.FurtherTheorems.AnnularNets.Segments

/-!
# Nets with given strands across two radii
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

section Points

theorem re_eq_of_proj {z w : ℂ} (e : proj z = proj w) (h : z.re < w.re + 1)
    (h' : w.re < z.re + 1) : z.re = w.re := by
  obtain ⟨⟨m, hm⟩, -⟩ := proj_eq_iff.1 e
  have h1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  have h2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
  obtain rfl : m = 0 := by omega
  simpa [sub_eq_zero] using hm

theorem proj_ne_of_lt {z w : ℂ} (h : z.re < w.re) (h' : w.re < z.re + 1) : proj z ≠ proj w :=
  fun e => h.ne (re_eq_of_proj e (by linarith) h')

theorem proj_ne_of_im {z w : ℂ} (h : z.im ≠ w.im) : proj z ≠ proj w := fun e =>
  h (proj_eq_iff.1 e).2

theorem lineMap_re (z w : ℂ) (t : ℝ) :
    (AffineMap.lineMap z w t : ℂ).re = z.re + t * (w.re - z.re) := by
  simp [AffineMap.lineMap_apply_module']
  ring

theorem lineMap_im (z w : ℂ) (t : ℝ) :
    (AffineMap.lineMap z w t : ℂ).im = z.im + t * (w.im - z.im) := by
  simp [AffineMap.lineMap_apply_module']
  ring

end Points

/-- A segment across a column in which the others have no point. -/
theorem isBar_segments {L : List (ℂ × ℂ × C)} {a b a' b' : ℝ} {X : C}
    (hX : ((⟨a', 1 / 2⟩, ⟨b', 1 / 2⟩, X) : ℂ × ℂ × C) ∈ L) (ha : a' < a) (hab : a < b)
    (hb : b < b') (hL : ∀ p ∈ L, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a b, ∀ y : ℝ,
      proj (AffineMap.lineMap p.1 p.2.1 τ) = proj ⟨x, y⟩ → y = 1 / 2 ∧ τ ∈ Ioo (0 : ℝ) 1) :
    IsBar (segments L) a b X where
  strand := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hX
    have hba : 0 < b' - a' := by linarith
    refine ⟨⟨i, hi⟩, fun u => (a + u * (b - a) - a') / (b' - a'), congrArg (fun p => p.2.2) e,
      fun u _ v _ huv => div_lt_div_of_pos_right (by nlinarith) hba, by fun_prop,
      fun u hu => ⟨div_nonneg (by nlinarith [hu.1]) hba.le,
        (div_le_one hba).2 (by nlinarith [hu.2])⟩, fun u hu => ?_⟩
    change proj (AffineMap.lineMap L[i].1 L[i].2.1 _) = _
    rw [e]
    congr 1
    apply Complex.ext
    · rw [lineMap_re]
      field_simp
      ring
    · rw [lineMap_im]
      ring
  support x hx y hy := by
    obtain ⟨p, hp, τ, hτ, e⟩ := exists_of_mem_support_segments hy
    exact (hL p hp τ hτ x hx y e).1
  vertex x hx y v hv := by
    obtain ⟨p, hp, e | e⟩ := exists_vertex_segments L v
    · exact lt_irrefl _ (hL p hp 0 (by simp) x hx y (by
        rw [AffineMap.lineMap_apply_zero, ← e, hv])).2.1
    · exact lt_irrefl _ (hL p hp 1 (by simp) x hx y (by
        rw [AffineMap.lineMap_apply_one, ← e, hv])).2.2

/-- **Nets with given strands across two radii.** -/
theorem exists_twoBars {V W : CirclePoints C} {a₁ b₁ a₂ b₂ : ℝ} (h0 : 0 < a₁) (h₁ : a₁ < b₁)
    (h₁₂ : b₁ < a₂) (h₂ : a₂ < b₂) (hVW : IsBase V W b₂) (X Y : C) :
    ∃ N : Net V W, IsBar N.toGraphData a₁ b₁ X ∧ IsBar N.toGraphData a₂ b₂ Y := by
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, δ < a₁ ∧ δ < (a₂ - b₁) / 2 ∧ δ < 1 - b₂ := by
    obtain ⟨δ, h, h'⟩ := exists_between (show 0 < min a₁ (min ((a₂ - b₁) / 2) (1 - b₂)) from
      lt_min h0 (lt_min (by linarith) (by linarith [hVW.lt_one])))
    exact ⟨δ, h, (lt_min_iff.1 h').1, lt_min_iff.1 (lt_min_iff.1 h').2⟩
  obtain ⟨hδ₁, hδ₂, hδ₃⟩ := hδ'
  have hb1 := hVW.lt_one
  set A : List (ℂ × ℂ × C) := V.points.map fun x => (⟨x.1, 2⟩, ⟨x.1, 3 / 4⟩, x.2) with hA
  set B : List (ℂ × ℂ × C) := W.points.map fun x => (⟨x.1, 1 / 4⟩, ⟨x.1, -1⟩, x.2) with hB
  set P : ℂ × ℂ × C := (⟨a₁ - δ, 1 / 2⟩, ⟨b₁ + δ, 1 / 2⟩, X) with hP
  set Q : ℂ × ℂ × C := (⟨a₂ - δ, 1 / 2⟩, ⟨b₂ + δ, 1 / 2⟩, Y) with hQ
  -- the heights and the angles of the points of the segments
  have hA' : ∀ p ∈ A, ∃ x ∈ V.points, ∀ t, (AffineMap.lineMap p.1 p.2.1 t : ℂ).re = x.1 ∧
      (AffineMap.lineMap p.1 p.2.1 t : ℂ).im = 2 - t * (5 / 4) := by
    rintro _ hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact ⟨x, hx, fun t => ⟨by rw [lineMap_re]; ring, by rw [lineMap_im]; ring⟩⟩
  have hB' : ∀ p ∈ B, ∃ x ∈ W.points, ∀ t, (AffineMap.lineMap p.1 p.2.1 t : ℂ).re = x.1 ∧
      (AffineMap.lineMap p.1 p.2.1 t : ℂ).im = 1 / 4 - t * (5 / 4) := by
    rintro _ hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact ⟨x, hx, fun t => ⟨by rw [lineMap_re]; ring, by rw [lineMap_im]; ring⟩⟩
  have hP' : ∀ t, (AffineMap.lineMap P.1 P.2.1 t : ℂ).re = (a₁ - δ) + t * (b₁ - a₁ + 2 * δ) ∧
      (AffineMap.lineMap P.1 P.2.1 t : ℂ).im = 1 / 2 := fun t =>
    ⟨by rw [lineMap_re]; ring, by rw [lineMap_im]; ring⟩
  have hQ' : ∀ t, (AffineMap.lineMap Q.1 Q.2.1 t : ℂ).re = (a₂ - δ) + t * (b₂ - a₂ + 2 * δ) ∧
      (AffineMap.lineMap Q.1 Q.2.1 t : ℂ).im = 1 / 2 := fun t =>
    ⟨by rw [lineMap_re]; ring, by rw [lineMap_im]; ring⟩
  have hL : ∀ p ∈ (A ++ B) ++ [P, Q], p ∈ A ∨ p ∈ B ∨ p = P ∨ p = Q := fun p hp => by
    simpa [or_assoc] using hp
  have hpts : ∀ {L : List (ℝ × C)}, L.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ L, x.1 ∈ Ioo (0 : ℝ) 1) → ∀ u v : ℝ,
        (L.map fun x => ((⟨x.1, u⟩, ⟨x.1, v⟩, x.2) : ℂ × ℂ × C)).Pairwise fun p q =>
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            proj (AffineMap.lineMap p.1 p.2.1 s) ≠ proj (AffineMap.lineMap q.1 q.2.1 t) :=
    fun h hI u v => List.pairwise_map.2 (h.imp_of_mem fun {x y} hx hy hxy s _ t _ => by
      have e : ∀ (x : ℝ × C) (s : ℝ), (AffineMap.lineMap (⟨x.1, u⟩ : ℂ) ⟨x.1, v⟩ s : ℂ).re = x.1 :=
        fun x s => by rw [lineMap_re]; ring
      exact proj_ne_of_lt (by rwa [e, e]) (by rw [e, e]; linarith [(hI x hx).1, (hI y hy).2]))
  have hdisj : ((A ++ B) ++ [P, Q]).Pairwise fun p q => ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      proj (AffineMap.lineMap p.1 p.2.1 s) ≠ proj (AffineMap.lineMap q.1 q.2.1 t) := by
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hpts V.pairwise V.mem _ _,
      hpts W.pairwise W.mem _ _, fun p hp q hq s hs t ht => proj_ne_of_im ?_⟩,
      List.pairwise_pair.2 fun s hs t ht => proj_ne_of_lt ?_ ?_,
      fun p hp q hq s hs t ht => proj_ne_of_im ?_⟩
    · obtain ⟨x, -, hx⟩ := hA' p hp
      obtain ⟨y, -, hy⟩ := hB' q hq
      rw [(hx s).2, (hy t).2]
      intro e
      linarith [hs.2, ht.1]
    · rw [(hP' s).1, (hQ' t).1]
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · rw [(hP' s).1, (hQ' t).1]
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · have hq' : (AffineMap.lineMap q.1 q.2.1 t : ℂ).im = 1 / 2 := by
        rcases List.mem_pair.1 hq with rfl | rfl
        exacts [(hP' t).2, (hQ' t).2]
      rw [hq']
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨x, -, hx⟩ := hA' p hp
        rw [(hx s).2]
        intro e
        linarith [hs.2]
      · obtain ⟨x, -, hx⟩ := hB' p hp
        rw [(hx s).2]
        intro e
        linarith [hs.1]
  have hne : ∀ p ∈ (A ++ B) ++ [P, Q], p.1 ≠ p.2.1 ∧ |(p.2.1 - p.1).re| < 1 := fun p hp => by
    have e0 := AffineMap.lineMap_apply_zero (k := ℝ) p.1 p.2.1
    have e1 := AffineMap.lineMap_apply_one (k := ℝ) p.1 p.2.1
    have r0 := congrArg Complex.re e0
    have r1 := congrArg Complex.re e1
    have i0 := congrArg Complex.im e0
    have i1 := congrArg Complex.im e1
    rw [Complex.sub_re, abs_lt]
    rcases hL p hp with hp | hp | rfl | rfl
    · obtain ⟨x, -, hx⟩ := hA' p hp
      rw [(hx _).1] at r0 r1
      rw [(hx _).2] at i0 i1
      exact ⟨fun e => by rw [e] at i0; linarith, by linarith, by linarith⟩
    · obtain ⟨x, -, hx⟩ := hB' p hp
      rw [(hx _).1] at r0 r1
      rw [(hx _).2] at i0 i1
      exact ⟨fun e => by rw [e] at i0; linarith, by linarith, by linarith⟩
    · rw [(hP' _).1] at r0 r1
      exact ⟨fun e => by rw [e] at r0; linarith, by linarith, by linarith⟩
    · rw [(hQ' _).1] at r0 r1
      exact ⟨fun e => by rw [e] at r0; linarith, by linarith, by linarith⟩
  obtain ⟨G, hG⟩ := exists_segments ((A ++ B) ++ [P, Q]) (fun p hp => (hne p hp).1)
    (fun p hp => (hne p hp).2) hdisj
  have hin : ∀ {a b τ x : ℝ}, a < b → (a - δ) + τ * (b - a + 2 * δ) = x → x ∈ Icc a b →
      τ ∈ Ioo (0 : ℝ) 1 := fun hab h hx =>
    ⟨by by_contra h'; nlinarith [hx.1], by by_contra h'; nlinarith [hx.2]⟩
  have hcol : ∀ p ∈ (A ++ B) ++ [P, Q], ∀ a b : ℝ, (a = a₁ ∧ b = b₁ ∨ a = a₂ ∧ b = b₂) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a b, ∀ y : ℝ,
        proj (AffineMap.lineMap p.1 p.2.1 τ) = proj ⟨x, y⟩ → y = 1 / 2 ∧ τ ∈ Ioo (0 : ℝ) 1 := by
    intro p hp a b hab τ hτ x hx y e
    have h0x : 0 < x ∧ x ≤ b₂ := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx.1], hx.2⟩]
    rcases hL p hp with hp | hp | rfl | rfl
    · obtain ⟨z, hz, h⟩ := hA' p hp
      have h1 := hVW.top z hz
      have h2 := (V.mem z hz).2
      refine (proj_ne_of_lt (z := ⟨x, y⟩) ?_ ?_ e.symm).elim
      · rw [(h τ).1]; linarith
      · rw [(h τ).1]; linarith
    · obtain ⟨z, hz, h⟩ := hB' p hp
      have h1 := hVW.bottom z hz
      have h2 := (W.mem z hz).2
      refine (proj_ne_of_lt (z := ⟨x, y⟩) ?_ ?_ e.symm).elim
      · rw [(h τ).1]; linarith
      · rw [(h τ).1]; linarith
    · have hy := (proj_eq_iff.1 e).2
      rw [(hP' τ).2] at hy
      have h1 : (AffineMap.lineMap P.1 P.2.1 τ : ℂ).re ∈ Icc (a₁ - δ) (b₁ + δ) := by
        rw [(hP' τ).1]
        constructor <;> nlinarith [hτ.1, hτ.2]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h2 := re_eq_of_proj e (by simp only; linarith [h1.2, hx.1]) (by
          simp only; linarith [h1.1, hx.2])
        rw [(hP' τ).1] at h2
        exact ⟨hy.symm, hin h₁ h2 hx⟩
      · exact (proj_ne_of_lt (by simp only; linarith [h1.2, hx.1]) (by
          simp only; linarith [h1.1, hx.2]) e).elim
    · have hy := (proj_eq_iff.1 e).2
      rw [(hQ' τ).2] at hy
      have h1 : (AffineMap.lineMap Q.1 Q.2.1 τ : ℂ).re ∈ Icc (a₂ - δ) (b₂ + δ) := by
        rw [(hQ' τ).1]
        constructor <;> nlinarith [hτ.1, hτ.2]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (proj_ne_of_lt (by simp only; linarith [h1.1, hx.2]) (by
          simp only; linarith [h1.2, hx.1]) e.symm).elim
      · have h2 := re_eq_of_proj e (by simp only; linarith [h1.2, hx.1]) (by
          simp only; linarith [h1.1, hx.2])
        rw [(hQ' τ).1] at h2
        exact ⟨hy.symm, hin h₂ h2 hx⟩
  refine ⟨⟨G, 1 / 4, by norm_num, ?_⟩, ?_, ?_⟩
  · rw [hG]
    refine ⟨segments_occursOutside fun p hp => ?_, segments_occursOutside fun p hp => .inl ?_⟩
    · refine (List.mem_append.1 hp).imp_right fun hp t _ => ?_
      have h : height (proj (AffineMap.lineMap p.1 p.2.1 t)) = 1 / 2 := by
        rcases List.mem_pair.1 hp with rfl | rfl
        exacts [(hP' t).2, (hQ' t).2]
      rw [Set.mem_ofPred_eq, h]
      constructor <;> norm_num
    · exact List.mem_append_left _ hp
  · show IsBar G.toGraphData _ _ _
    rw [hG]
    exact isBar_segments (a' := a₁ - δ) (b' := b₁ + δ) (by simp [hP]) (by linarith) h₁ (by linarith)
      fun p hp => hcol p hp _ _ (.inl ⟨rfl, rfl⟩)
  · show IsBar G.toGraphData _ _ _
    rw [hG]
    exact isBar_segments (a' := a₂ - δ) (b' := b₂ + δ) (by simp [hQ]) (by linarith) h₂ (by linarith)
      fun p hp => hcol p hp _ _ (.inr ⟨rfl, rfl⟩)

end FurtherTheorems.AnnularNets
