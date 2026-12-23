import Canon.Lemmas.BordismPresentation.StringNet.Normal.BandWindow
import Canon.Lemmas.FurtherTheorems.AnnularNets.Collar

/-!
# The values of the columns of a net

All but finitely many columns of the annulus of width less than one have a value on their four
sides. The words on the bottom and on the top are those of the boundary points of the net there.

## Main results

* `FurtherTheorems.AnnularNets.Net.exists_column`: the values of the columns.
* `FurtherTheorems.AnnularNets.Net.column_words`: the words on the bottom and on the top.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The point between `a` and `b` at which a vertical line cuts the square. -/
theorem exists_patch_ratio {a m b : ℝ} (s t : ℝ) (ha : a < m) (hb : m < b) :
    (m - a) / (b - a) ∈ Ioo (0 : ℝ) 1 ∧
      patch a b s t ∘ stretchRe ((m - a) / (b - a)) 0 = patch a m s t ∧
      patch a b s t ∘ stretchRe (1 - (m - a) / (b - a)) ((m - a) / (b - a)) = patch m b s t := by
  have hba : 0 < b - a := by linarith
  have e : a + (b - a) * ((m - a) / (b - a)) = m := by
    rw [mul_div_cancel₀ _ hba.ne']
    ring
  obtain ⟨e₁, e₂⟩ := rectMap_comp_stretchRe a b s t ((m - a) / (b - a))
  rw [e] at e₁ e₂
  exact ⟨⟨div_pos (by linarith) hba, (div_lt_one hba).2 (by linarith)⟩,
    by rw [Function.comp_assoc, e₁], by rw [Function.comp_assoc, e₂]⟩

/-- Two columns side by side. -/
theorem hcomp_patch (G : ColouredGraph C orientation univ) {a m b s t : ℝ}
    (ha : a < m) (hb : m < b) (hab : b < a + 1) (hst : s < t)
    {b₁ X t₁ l b₂ r t₂ X' : List (C × Bool)} {c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l)))}
    {c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))}
    (H₁ : IsSquareValue G.toGraphData (patch a m s t) b₁ X t₁ l c₁)
    (H₂ : IsSquareValue G.toGraphData (patch m b s t) b₂ r t₂ X' c₂) :
    ∃ eX : X' = oppositeLine X, IsSquareValue G.toGraphData (patch a b s t) (b₁ ++ b₂) r
      (t₂ ++ t₁) l (hGlue eX c₁ c₂) := by
  obtain ⟨⟨h0, h1⟩, e₁, e₂⟩ := exists_patch_ratio s t ha hb
  rw [← e₁] at H₁
  rw [← e₂] at H₂
  exact IsSquareValue.hcomp G
    (isEmbeddedDisc_patch (U := univ) (ha.trans hb) hab hst fun _ _ _ _ => trivial) h0 h1 H₁ H₂

/-- All but finitely many vertical lines cut the value of a rectangle. -/
theorem exists_patch_columns (hC : IsUnitCentral C)
    (G : ColouredGraph C orientation univ) {a b s t : ℝ} (hab : a < b) (hb : b < a + 1)
    (hst : s < t) {w r t' l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t' ++ l)))}
    (H : IsSquareValue G.toGraphData (patch a b s t) w r t' l c) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ m ∉ B, a < m → m < b →
      ∃ (b₁ X t₁ b₂ t₂ X' : List (C × Bool)) (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l))))
        (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))) (eX : X' = oppositeLine X),
        IsSquareValue G.toGraphData (patch a m s t) b₁ X t₁ l c₁ ∧
        IsSquareValue G.toGraphData (patch m b s t) b₂ r t₂ X' c₂ ∧
        w = b₁ ++ b₂ ∧ t' = t₂ ++ t₁ ∧ HEq c (hGlue eX c₁ c₂) := by
  have hba : 0 < b - a := by linarith
  obtain ⟨B, hB, hcol⟩ := H.exists_columns hC G
    (isEmbeddedDisc_patch (U := univ) hab hb hst fun _ _ _ _ => trivial)
  refine ⟨(fun x => a + (b - a) * x) '' B, hB.image _, fun m hm ha hmb => ?_⟩
  obtain ⟨⟨h0, h1⟩, e₁, e₂⟩ := exists_patch_ratio s t ha hmb
  obtain ⟨b₁, X, t₁, _, b₂, _, t₂, X', c₁, c₂, eX, H₁, H₂, ew, rfl, et, rfl, hc⟩ :=
    hcol ((m - a) / (b - a)) (fun h => hm ⟨_, h, by simp [mul_div_cancel₀ _ hba.ne']⟩) h0 h1
  rw [e₁] at H₁
  rw [e₂] at H₂
  exact ⟨b₁, X, t₁, b₂, t₂, X', c₁, c₂, eX, H₁, H₂, ew, et, hc⟩

/-- All but finitely many rectangles in a rectangle have a value, if their corners are off the
graph. -/
theorem exists_patch_value (G : ColouredGraph C orientation univ) {p q s₀ t₀ : ℝ} (hpq : p < q)
    (hq : q < p + 1) (hst : s₀ < t₀) : ∃ B : Set ℂ, B.Finite ∧ ∀ a b s t, p < a → a < b → b < q →
      s₀ < s → s < t → t < t₀ → (∀ z ∈ B, (z.re ≠ a ∧ z.re ≠ b) ∧ z.im ≠ s ∧ z.im ≠ t) →
      (∀ x y : ℝ, (x = a ∨ x = b) → (y = s ∨ y = t) → proj ⟨x, y⟩ ∉ G.support) →
      ∃ b' r t' l c, IsSquareValue G.toGraphData (patch a b s t) b' r t' l c := by
  have hd := isEmbeddedDisc_patch (U := univ) hpq hq hst fun _ _ _ _ => trivial
  obtain ⟨T, hT⟩ := exists_isCuts G hd
  refine ⟨rectMap p q s₀ t₀ '' badPoints G.toGraphData (patch p q s₀ t₀) T,
    (finite_badPoints hd.injOn T).image _, fun a b s t ha hab hb hs hst' ht hB hcor => ?_⟩
  obtain ⟨R, hR, -⟩ := exists_affineEquiv (rectMap p q s₀ t₀)
    (by rw [det_rectMap]; exact mul_pos (by linarith) (by linarith))
  obtain ⟨R', hR', -⟩ := exists_affineEquiv (rectMap a b s t)
    (by rw [det_rectMap]; exact mul_pos (by linarith) (by linarith))
  have eR : ∀ z, R z = rectMap p q s₀ t₀ z := fun z => DFunLike.congr_fun hR z
  have eR' : ∀ z, R' z = rectMap a b s t z := fun z => DFunLike.congr_fun hR' z
  have hB' : ∀ w, rectMap p q s₀ t₀ ((R'.trans R.symm) w) = rectMap a b s t w := fun w => by
    rw [← eR, ← eR', AffineEquiv.trans_apply, R.apply_symm_apply]
  have hcomp : patch p q s₀ t₀ ∘ (R'.trans R.symm) = patch a b s t :=
    funext fun w => congrArg proj (hB' w)
  have htr : IsTransverse G.toGraphData (patch a b s t) unitSquare := by
    rw [← hcomp]
    refine IsTransverse.comp_affine _ (isTransverse_image_box G hd hT _ one_pos one_pos ?_ ?_ ?_)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := rectMap_mem hab.le hst'.le (show w ∈ unitSquare from hw)
      rw [← hB', rectMap_apply] at h1 h2 h3 h4
      simp only at h1 h2 h3 h4
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    · intro w hw
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hB _ (mem_image_of_mem _ hw)
      rw [hB', rectMap_apply] at h1 h2 h3 h4
      refine ⟨⟨fun e => h1 ?_, fun e => h2 ?_⟩, fun e => h3 ?_, fun e => h4 ?_⟩ <;> simp [e]
    · intro w h1 h2
      change proj _ ∉ _
      rw [hB', rectMap_apply]
      exact hcor _ _ (h1.imp (fun e => by simp [e]) fun e => by simp [e])
        (h2.imp (fun e => by simp [e]) fun e => by simp [e])
  have hd' := isEmbeddedDisc_patch (U := univ) hab (by linarith : b < a + 1) hst'
    fun _ _ _ _ => trivial
  obtain ⟨L, c, hv⟩ := exists_hasValue G hd' isPiece_unitSquare htr
  refine exists_isSquareValue G hd' hv fun z h1 h2 => ?_
  rw [patch_apply]
  exact hcor _ _ (h1.imp (fun e => by simp [e]) fun e => by simp [e])
    (h2.imp (fun e => by simp [e]) fun e => by simp [e])

variable [Preadditive C] {V W : CirclePoints C}

/-- **The columns of a net have values**: the legs on the bottom and on the top are the boundary
points of the net there. -/
theorem Net.exists_column (G : Net V W) {p q : ℝ} (hpq : p < q) (hq : q < p + 1) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ a b, a ∉ B → b ∉ B → p < a → a < b → b < q →
      ∀ {Q Q'}, IsPart V.points a b Q → IsPart W.points a b Q' → ∃ r l c,
        IsSquareValue G.toGraphData (patch a b 0 1) (downLine Q') r (oppositeLine (downLine Q)) l
          c := by
  obtain ⟨ε, hε, htop, hbot⟩ := G.exists_isStraight
  obtain ⟨B, hB, hval⟩ :=
    exists_patch_value G.toColouredGraph hpq hq (show (-1 : ℝ) < 2 by norm_num)
  obtain ⟨s, ⟨hs0, hs⟩, hsB⟩ := ((Ioo_infinite (lt_min hε (half_pos one_pos))).sdiff
    (hB.image Complex.im)).nonempty
  obtain ⟨t, ⟨ht, ht1⟩, htB⟩ := ((Ioo_infinite
    (show max (1 - ε) (1 / 2) < 1 from max_lt (by linarith) (by norm_num))).sdiff
    (hB.image Complex.im)).nonempty
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hs
  obtain ⟨ht1', ht2⟩ := max_lt_iff.1 ht
  refine ⟨Complex.re '' B, hB.image _, fun a b ha hb hpa hab hbq Q Q' hQ hQ' => ?_⟩
  have H₀ := hbot 0 s (by norm_num) hs0 hs1
  have H₁ := htop t 1 ht1' ht1 (by norm_num)
  obtain ⟨b', r, t', l, c, hc⟩ := hval a b s t hpa hab hbq (by linarith) (by linarith) (by linarith)
    (fun z hz => ⟨⟨fun e => ha ⟨z, hz, e⟩, fun e => hb ⟨z, hz, e⟩⟩, fun e => hsB ⟨z, hz, e⟩,
      fun e => htB ⟨z, hz, e⟩⟩) fun x y hx hy => by
        rcases hy with rfl | rfl
        · exact H₀.notMem_side hQ' hab hx ⟨hs0.le, le_rfl⟩
        · exact H₁.notMem_side hQ hab hx ⟨le_rfl, ht1.le⟩
  have hd : ∀ {y}, 0 < y → IsEmbeddedDisc orientation univ (patch a b 0 y) := fun hy =>
    isEmbeddedDisc_patch hab (by linarith) hy fun _ _ _ _ => trivial
  obtain ⟨e, h₁⟩ := IsSquareValue.vcomp_rectMap G.toColouredGraph (hd (show 0 < t by linarith))
    (p := s) (by
      rw [sub_zero, sub_zero]
      exact ⟨div_pos hs0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩)
    (H₀.isParallel G.toColouredGraph hs0 hab (by linarith) hQ') hc
  obtain ⟨e', h₂⟩ := IsSquareValue.vcomp_rectMap G.toColouredGraph (hd one_pos)
    (p := t) (by rw [sub_zero, sub_zero, div_one]; exact ⟨by linarith, ht1⟩) h₁
    (H₁.isParallel G.toColouredGraph ht1 hab (by linarith) hQ)
  exact ⟨_, _, _, h₂⟩

/-- **The words of a column** on its bottom and on its top are those of the boundary points. -/
theorem Net.column_words (hC : IsUnitCentral C) (G : Net V W) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) {w r t l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t ++ l)))}
    (H : IsSquareValue G.toGraphData (patch a b 0 1) w r t l c) {Q Q' : List (ℝ × C)}
    (hQ : IsPart V.points a b Q) (hQ' : IsPart W.points a b Q') :
    w = downLine Q' ∧ t = oppositeLine (downLine Q) := by
  obtain ⟨ε, hε, htop, hbot⟩ := G.exists_isStraight
  have hd : ∀ {x y}, x < y → IsEmbeddedDisc orientation univ (patch a b x y) := fun hy =>
    isEmbeddedDisc_patch hab hb hy fun _ _ _ _ => trivial
  obtain ⟨B, hB, hrow⟩ := H.exists_two_rows hC G.toColouredGraph (hd one_pos)
  obtain ⟨s, ⟨hs0, hs⟩, hsB⟩ := ((Ioo_infinite (lt_min hε one_pos)).sdiff hB).nonempty
  obtain ⟨t', ⟨ht, ht1⟩, htB⟩ := ((Ioo_infinite
    (show max (1 - ε) 0 < 1 from max_lt (by linarith) one_pos)).sdiff hB).nonempty
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hs
  obtain ⟨ht1', ht2⟩ := max_lt_iff.1 ht
  constructor
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, H₁, -, rfl, -⟩ := hrow s hsB hs0 hs2
    exact (H₁.eq hC G.toColouredGraph (hd hs0) ((hbot 0 s (by norm_num) hs0 hs1).isParallel
      G.toColouredGraph hs0 hab hb hQ')).1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, H₂, -, -, rfl, -⟩ := hrow t' htB ht2 ht1
    exact (H₂.eq hC G.toColouredGraph (hd ht1) ((htop t' 1 ht1' ht1 (by norm_num)).isParallel
      G.toColouredGraph ht1 hab hb hQ)).2.2.1

end FurtherTheorems.AnnularNets
