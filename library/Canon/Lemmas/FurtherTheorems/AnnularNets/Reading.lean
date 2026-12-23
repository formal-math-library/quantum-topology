import Canon.Lemmas.FurtherTheorems.AnnularNets.Box
import Canon.Lemmas.FurtherTheorems.AnnularNets.Columns

/-!
# Nets on the annulus cut along two radii

Two radii cut the annulus into two columns. The values of a net in them, glued along one radius and
read along the other one, are a morphism of the tube category. It does not depend on the radii, as
long as the first one is before all boundary points of the net.

## Main definitions and results

* `FurtherTheorems.AnnularNets.Cut`, `Cut.cls`: the values of two columns and their class.
* `FurtherTheorems.AnnularNets.Net.two_columns`: the words on the sides of two columns of a net.
* `FurtherTheorems.AnnularNets.Net.cls_eq`: the class does not depend on the radii.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {X X' Y Y' b₁ b₂ b₃ t₁ t₂ t₃ l r : List (C × Bool)}

/-- **Three squares side by side.** -/
theorem hGlue_assoc (e : X' = oppositeLine X) (e' : Y' = oppositeLine Y)
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l)))) (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (Y ++ (t₂ ++ X'))))
    (c₃ : 𝟙_ C ⟶ lineObj (b₃ ++ (r ++ (t₃ ++ Y')))) :
    HEq (hGlue e' (hGlue e c₁ c₂) c₃) (hGlue e c₁ (hGlue e' c₂ c₃)) := by
  have hX : X' ++ b₂ = revFlip opposite X ++ b₂ := by rw [e]; rfl
  set B : lineObj Y ⟶ lineObj (b₃ ++ (r ++ t₃)) :=
    linePairing.bend Y (show Y' ++ (b₃ ++ (r ++ t₃)) =
      revFlip opposite Y ++ (b₃ ++ (r ++ t₃)) by rw [e']; rfl)
      (linePairing.turn (b₃ ++ (r ++ t₃)) Y' (show b₃ ++ (r ++ (t₃ ++ Y')) =
        (b₃ ++ (r ++ t₃)) ++ Y' by simp) rfl c₃) with hB
  have e₁ : linePairing.turn ((b₂ ++ b₃) ++ (r ++ (t₃ ++ t₂))) X'
      (show (b₂ ++ b₃) ++ (r ++ ((t₃ ++ t₂) ++ X')) =
        ((b₂ ++ b₃) ++ (r ++ (t₃ ++ t₂))) ++ X' by simp)
      rfl (hGlue e' c₂ c₃) =
      linePairing.turn (b₂ ++ (Y ++ t₂)) X'
        (show b₂ ++ (Y ++ (t₂ ++ X')) = (b₂ ++ (Y ++ t₂)) ++ X' by simp) rfl c₂ ≫
        inWord (o := lineLetter) (X' ++ b₂) t₂ (by simp) (by simp) B :=
    LetterPairing.turn_comp_left linePairing_isCyclic (A := b₂) (S := t₂) _ rfl _ rfl
      _ _ rfl _ _ rfl (by simp) (by simp) c₂ B
  have e₂ : hGlue e c₁ (hGlue e' c₂ c₃) = (c₁ ≫ inWord (o := lineLetter) b₁ (t₁ ++ l) rfl
      (show b₁ ++ ((b₂ ++ (Y ++ t₂)) ++ (t₁ ++ l)) =
        b₁ ++ ((b₂ ++ (Y ++ t₂)) ++ (t₁ ++ l)) from rfl)
      (linePairing.bend X (show X' ++ (b₂ ++ (Y ++ t₂)) = revFlip opposite X ++ (b₂ ++ (Y ++ t₂)) by
        rw [e]; rfl) (linePairing.turn (b₂ ++ (Y ++ t₂)) X' (by simp) rfl c₂))) ≫
      inWord (o := lineLetter) (b₁ ++ b₂) (t₂ ++ (t₁ ++ l)) (by simp) (by simp) B := by
    rw [hGlue, e₁, linePairing.bend_comp (U := b₂) (W := t₂) (by rw [e]; rfl) (by rw [e]; rfl)
      hX _ _ rfl (by simp), inWord_of_comp, inWord_nest, Category.assoc]
  rw [e₂, hGlue, hGlue]
  refine comp_heq (by simp) (by simp) (comp_heq rfl (by simp) HEq.rfl
    (inWord_heq _ _ rfl (by simp) rfl rfl _ _ _ _ _)) ?_
  exact inWord_heq _ _ (by simp) (by simp) rfl (by simp) _ _ _ _ _

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The values of the two columns into which the radii at `a` and `b` cut the annulus, with the
lines `V` above and `W` below. -/
structure Cut (G : GraphData C Cylinder) (V W : List (C × Bool)) (a b : ℝ) where
  /-- The line below the first column. -/
  b₁ : List (C × Bool)
  /-- The line on the radius at `b`. -/
  M : List (C × Bool)
  /-- The line above the first column. -/
  t₁ : List (C × Bool)
  /-- The line on the radius at `a`, from its other side. -/
  l : List (C × Bool)
  /-- The line below the second column. -/
  b₂ : List (C × Bool)
  /-- The line on the radius at `a`. -/
  r : List (C × Bool)
  /-- The line above the second column. -/
  t₂ : List (C × Bool)
  /-- The line on the radius at `b`, from its other side. -/
  M' : List (C × Bool)
  /-- The value of the first column. -/
  c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (M ++ (t₁ ++ l)))
  /-- The value of the second column. -/
  c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ M')))
  isValue₁ : IsSquareValue G (patch a b 0 1) b₁ M t₁ l c₁
  isValue₂ : IsSquareValue G (patch b (a + 1) 0 1) b₂ r t₂ M' c₂
  eq_M : M' = oppositeLine M
  eq_l : l = oppositeLine r
  eq_W : b₁ ++ b₂ = W
  eq_V : t₂ ++ t₁ = oppositeLine V

variable {G : GraphData C Cylinder} {V W : List (C × Bool)} {a b : ℝ}

theorem Cut.lines (K : Cut G V W a b) : (K.b₁ ++ K.b₂) ++ (K.r ++ ((K.t₂ ++ K.t₁) ++ K.l)) =
    (W ++ K.r) ++ oppositeLine (K.r ++ V) := by
  rw [K.eq_W, K.eq_V, K.eq_l, oppositeLine_append, List.append_assoc]

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C]

/-- The class of a net cut along two radii. -/
noncomputable def Cut.cls (K : Cut G V W a b) : TensorCat.Tube.Hom k (lineObj V) (lineObj W) :=
  cutClass k K.r V W K.lines (hGlue K.eq_M K.c₁ K.c₂)

/-- The class does not see equalities of the lists. -/
theorem cutClass_congr {X X' V W L L' : List (C × Bool)} (eX : X = X') (eL : L = L')
    (h : L = (W ++ X) ++ oppositeLine (X ++ V)) (h' : L' = (W ++ X') ++ oppositeLine (X' ++ V))
    {c : 𝟙_ C ⟶ lineObj L} {c' : 𝟙_ C ⟶ lineObj L'} (hc : HEq c c') :
    cutClass k X V W h c = cutClass k X' V W h' c' := by
  subst eX eL
  obtain rfl := eq_of_heq hc
  rfl

/-- The radii determine the class. -/
theorem Cut.cls_eq (hC : IsUnitCentral C) {G : ColouredGraph C orientation (univ : Set Cylinder)}
    (hab : a < b) (hb : b < a + 1) (K K' : Cut G.toGraphData V W a b) : K.cls k = K'.cls k := by
  have hd := isEmbeddedDisc_patch (U := univ) hab hb one_pos fun _ _ _ _ => trivial
  have hd' := isEmbeddedDisc_patch (U := univ) hb (show a + 1 < b + 1 by linarith) one_pos
    fun _ _ _ _ => trivial
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := K.isValue₁.eq hC G hd K'.isValue₁
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := K.isValue₂.eq hC G hd' K'.isValue₂
  refine cutClass_congr k f₂ ?_ _ _ (hGlue_heq e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ _ _ e₅ f₅)
  rw [K.lines, K'.lines, f₂]

/-- The second radius moved to the left. -/
theorem Cut.exists_left (hC : IsUnitCentral C)
    {G : ColouredGraph C orientation (univ : Set Cylinder)} (hab : a < b) (hb : b < a + 1)
    (K : Cut G.toGraphData V W a b) : ∃ B : Set ℝ, B.Finite ∧ ∀ m ∉ B, a < m → m < b →
      ∃ K' : Cut G.toGraphData V W a m, K'.cls k = K.cls k := by
  obtain ⟨B, hB, hcol⟩ := exists_patch_columns hC G hab hb one_pos K.isValue₁
  refine ⟨B, hB, fun m hm ha hmb => ?_⟩
  obtain ⟨b₁, X, t₁, b₂, t₂, X', c₁, c₂, eX, H₁, H₂, ew, et, hc⟩ := hcol m hm ha hmb
  obtain ⟨_, H₃⟩ := hcomp_patch G hmb hb (by linarith) one_pos H₂ K.isValue₂
  let K' : Cut G.toGraphData V W a m :=
    { b₁ := b₁
      M := X
      t₁ := t₁
      l := K.l
      b₂ := b₂ ++ K.b₂
      r := K.r
      t₂ := K.t₂ ++ t₂
      M' := X'
      c₁ := c₁
      c₂ := hGlue K.eq_M c₂ K.c₂
      isValue₁ := H₁
      isValue₂ := H₃
      eq_M := eX
      eq_l := K.eq_l
      eq_W := by rw [← List.append_assoc, ← ew, K.eq_W]
      eq_V := by rw [List.append_assoc, ← et, K.eq_V] }
  refine ⟨K', cutClass_congr k rfl (K'.lines.trans K.lines.symm) _ _ ?_⟩
  exact (hGlue_assoc eX K.eq_M c₁ c₂ K.c₂).symm.trans
    (hGlue_heq ew.symm rfl et.symm rfl rfl rfl rfl rfl _ _ hc.symm HEq.rfl)

/-- The second radius moved to the right. -/
theorem Cut.exists_right (hC : IsUnitCentral C)
    {G : ColouredGraph C orientation (univ : Set Cylinder)} (hab : a < b) (hb : b < a + 1)
    (K : Cut G.toGraphData V W a b) : ∃ B : Set ℝ, B.Finite ∧ ∀ m ∉ B, b < m → m < a + 1 →
      ∃ K' : Cut G.toGraphData V W a m, K'.cls k = K.cls k := by
  obtain ⟨B, hB, hcol⟩ := exists_patch_columns hC G hb (by linarith) one_pos K.isValue₂
  refine ⟨B, hB, fun m hm hbm hma => ?_⟩
  obtain ⟨b₁, X, t₁, b₂, t₂, X', c₁, c₂, eX, H₁, H₂, ew, et, hc⟩ := hcol m hm hbm hma
  obtain ⟨_, H₃⟩ := hcomp_patch G hab hbm hma one_pos K.isValue₁ H₁
  let K' : Cut G.toGraphData V W a m :=
    { b₁ := K.b₁ ++ b₁
      M := X
      t₁ := t₁ ++ K.t₁
      l := K.l
      b₂ := b₂
      r := K.r
      t₂ := t₂
      M' := X'
      c₁ := hGlue K.eq_M K.c₁ c₁
      c₂ := c₂
      isValue₁ := H₃
      isValue₂ := H₂
      eq_M := eX
      eq_l := K.eq_l
      eq_W := by rw [List.append_assoc, ← ew, K.eq_W]
      eq_V := by rw [← List.append_assoc, ← et, K.eq_V] }
  refine ⟨K', cutClass_congr k rfl (K'.lines.trans K.lines.symm) _ _ ?_⟩
  exact (hGlue_assoc K.eq_M eX K.c₁ c₁ c₂).trans
    (hGlue_heq rfl rfl rfl rfl ew.symm rfl et.symm rfl _ _ HEq.rfl hc.symm)

/-- **The first radius moved to the right** across no legs. -/
theorem Cut.exists_slide (hC : IsUnitCentral C)
    {G : ColouredGraph C orientation (univ : Set Cylinder)} (hab : a < b) (hb : b < a + 1)
    (K : Cut G.toGraphData V W a b) : ∃ B : Set ℝ, B.Finite ∧ ∀ m ∉ B, a < m → m < b →
      (∀ {w r t l c}, IsSquareValue G.toGraphData (patch a m 0 1) w r t l c → w = [] ∧ t = []) →
      ∃ K' : Cut G.toGraphData V W m b, K'.cls k = K.cls k := by
  obtain ⟨b₁, M, t₁, l, b₂, r, t₂, M', c₁, c₂, H₁, H₂, eM, el, rfl, eV⟩ := K
  obtain ⟨B, hB, hcol⟩ := exists_patch_columns hC G hab hb one_pos H₁
  refine ⟨B, hB, fun m hm ha hmb h0 => ?_⟩
  obtain ⟨_, X, _, p, q, X', d₁, d₂, eX, K₁, K₂, rfl, rfl, hc⟩ := hcol m hm ha hmb
  obtain ⟨rfl, rfl⟩ := h0 K₁
  obtain ⟨_, K₃⟩ := hcomp_patch G hb (show a + 1 < m + 1 by linarith) (by linarith) one_pos
    H₂ (patch_add_one a m 0 1 ▸ K₁)
  refine ⟨⟨p, M, q, X', b₂ ++ [], X, [] ++ t₂, M', d₂, hGlue el c₂ d₁, K₂, K₃, eM, eX,
    by simp, by simpa using eV⟩, ?_⟩
  have hV : t₂ ++ q = oppositeLine V := by simpa using eV
  refine (cutClass_congr k rfl (by simp) _ (by simp [hV, eX, oppositeLine_append]) ?_).trans
    ((cutClass_slide k (b := p ++ b₂) eX el hV (by simp [hV, el, oppositeLine_append])
      (by simp [hV, eX, oppositeLine_append]) d₁ (hGlue eM d₂ c₂)).symm.trans
      (cutClass_congr k rfl (by simp) _ _ ?_))
  · exact (hGlue_assoc eM el d₂ c₂ d₁).symm
  · exact (hGlue_assoc eX eM d₁ d₂ c₂).symm.trans
      (hGlue_heq rfl rfl rfl rfl rfl rfl rfl rfl _ _ hc.symm HEq.rfl)

/-- **The second radius moved.** -/
theorem Cut.exists_second (hC : IsUnitCentral C)
    {G : ColouredGraph C orientation (univ : Set Cylinder)} (hab : a < b) (hb : b < a + 1)
    (K : Cut G.toGraphData V W a b) : ∃ B : Set ℝ, B.Finite ∧ ∀ m ∉ B, a < m → m < a + 1 →
      ∃ K' : Cut G.toGraphData V W a m, K'.cls k = K.cls k := by
  obtain ⟨B, hB, hl⟩ := K.exists_left k hC hab hb
  obtain ⟨B', hB', hr⟩ := K.exists_right k hC hab hb
  refine ⟨B ∪ B', hB.union hB', fun m hm ha ha' => ?_⟩
  simp only [mem_union, not_or] at hm
  rcases lt_trichotomy m b with h | rfl | h
  exacts [hl m hm.1 ha h, ⟨K, rfl⟩, hr m hm.2 h ha']

section Points

variable {C : Type u} {V : CirclePoints C} {a b : ℝ}

/-- No boundary points before a radius. -/
theorem isPart_nil (h0 : 0 < a) (hb : ∀ x ∈ V.points, b < x.1) : IsPart V.points a b [] where
  pairwise := .nil
  mem x hx := absurd hx List.not_mem_nil
  of_mem p hp m hm := by
    have h3 : (-1 : ℝ) < m := by linarith [hm.1, (V.mem p hp).2]
    have h4 : (m : ℝ) < 0 := by linarith [hm.2, hb p hp]
    norm_cast at h3 h4
    omega

/-- The boundary points before a radius. -/
theorem isPart_before (h0 : 0 < a) (ha : ∀ x ∈ V.points, a < x.1) (hb : b < a + 1)
    (hV : ∀ x ∈ V.points, x.1 ≠ b) :
    IsPart V.points a b (V.points.filter fun x => x.1 < b) where
  pairwise := V.pairwise.filter _
  mem x hx := by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.1, ha x hx.1, hx.2⟩
  of_mem p hp m hm := by
    obtain rfl : m = 0 := by
      have h3 : (-1 : ℝ) < m := by linarith [hm.1, (V.mem p hp).2]
      have h4 : (m : ℝ) < 1 := by linarith [hm.2, ha p hp]
      norm_cast at h3 h4
      omega
    exact ⟨rfl, List.mem_filter.2 ⟨hp, decide_eq_true
      (lt_of_le_of_ne (by simpa using hm.2) (hV p hp))⟩⟩

/-- The boundary points after a radius. -/
theorem isPart_after (h0 : 0 < a) (ha : ∀ x ∈ V.points, a < x.1) (hab : a < b)
    (hV : ∀ x ∈ V.points, x.1 ≠ b) :
    IsPart V.points b (a + 1) (V.points.filter fun x => b < x.1) where
  pairwise := V.pairwise.filter _
  mem x hx := by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.1, hx.2, by linarith [(V.mem x hx.1).2]⟩
  of_mem p hp m hm := by
    obtain rfl : m = 0 := by
      have h3 : (-1 : ℝ) < m := by linarith [hm.1, (V.mem p hp).2]
      have h4 : (m : ℝ) < 1 := by linarith [hm.2, ha p hp]
      norm_cast at h3 h4
      omega
    exact ⟨rfl, List.mem_filter.2 ⟨hp, decide_eq_true
      (lt_of_le_of_ne (by simpa using hm.1) (hV p hp).symm)⟩⟩

/-- An ordered list cut at a value that does not occur. -/
theorem filter_append_filter : ∀ {L : List (ℝ × C)}, L.Pairwise (fun x y => x.1 < y.1) →
    (∀ x ∈ L, x.1 ≠ b) → (L.filter fun x => x.1 < b) ++ (L.filter fun x => b < x.1) = L
  | [], _, _ => rfl
  | x :: L, ho, hb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 ho
    have hxb := hb x List.mem_cons_self
    have ih := filter_append_filter h2 fun y hy => hb y (List.mem_cons_of_mem _ hy)
    rcases lt_or_gt_of_ne hxb with h | h
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h.le),
        List.cons_append, ih]
    · rw [List.filter_cons_of_neg (by simpa using h.le), List.filter_cons_of_pos (by simpa using h),
        List.filter_eq_nil_iff.2 fun y hy => by simpa using (h.trans (h1 y hy)).le,
        List.filter_eq_self.2 fun y hy => by simpa using h.trans (h1 y hy), List.nil_append]

end Points

section Net

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {V W : CirclePoints C} {a a' b b' : ℝ}

omit [PivotalCategoryB C] in
/-- The boundary points of a net on the upper circle are on the net. -/
theorem Net.top_mem_support (G : Net V W) {x : ℝ × C} (hx : x ∈ V.points) :
    proj ⟨x.1, 1⟩ ∈ G.support := by
  obtain ⟨ε, hε, H, -⟩ := G.exists_isStraight
  exact (H (1 - ε / 2) (3 / 2) (by linarith) (by linarith) (by norm_num)).mem_support
    (by linarith) hx ⟨by linarith, by norm_num⟩

omit [PivotalCategoryB C] in
/-- The boundary points of a net on the lower circle are on the net. -/
theorem Net.bottom_mem_support (G : Net V W) {x : ℝ × C} (hx : x ∈ W.points) :
    proj ⟨x.1, 0⟩ ∈ G.support := by
  obtain ⟨ε, hε, -, H⟩ := G.exists_isStraight
  exact (H (-1 / 2) (ε / 2) (by norm_num) (by linarith) (by linarith)).mem_support
    (by linarith) hx ⟨by norm_num, by linarith⟩

/-- A column with a value has no boundary points on its right side. -/
theorem Net.ne_of_value (G : Net V W) (hab : a < b) (hb : b < a + 1) {w r t l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t ++ l)))}
    (H : IsSquareValue G.toGraphData (patch a b 0 1) w r t l c) :
    (∀ x ∈ V.points, x.1 ≠ b) ∧ ∀ x ∈ W.points, x.1 ≠ b := by
  have hd := isEmbeddedDisc_patch (U := univ) hab hb one_pos fun _ _ _ _ => trivial
  refine ⟨fun x hx e => ?_, fun x hx e => ?_⟩
  · refine H.corner_notMem G.toColouredGraph hd (z := ⟨1, 1⟩) (.inr rfl) (.inr rfl) ?_
    rw [patch_apply]
    simpa [e] using G.top_mem_support hx
  · refine H.corner_notMem G.toColouredGraph hd (z := ⟨1, 0⟩) (.inr rfl) (.inl rfl) ?_
    rw [patch_apply]
    simpa [e] using G.bottom_mem_support hx

/-- The radius at `a` is in the part of the annulus before all boundary points. -/
structure IsBase (V W : CirclePoints C) (a : ℝ) : Prop where
  pos : 0 < a
  lt_one : a < 1
  top : ∀ x ∈ V.points, a < x.1
  bottom : ∀ x ∈ W.points, a < x.1

/-- **The words of two columns** round the annulus. -/
theorem Net.two_columns (hC : IsUnitCentral C) (G : Net V W) (ha : IsBase V W a) (hab : a < b)
    (hb : b < a + 1) {b₁ M t₁ l b₂ r t₂ M' : List (C × Bool)}
    {c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (M ++ (t₁ ++ l)))} {c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ M')))}
    (H₁ : IsSquareValue G.toGraphData (patch a b 0 1) b₁ M t₁ l c₁)
    (H₂ : IsSquareValue G.toGraphData (patch b (a + 1) 0 1) b₂ r t₂ M' c₂) :
    M' = oppositeLine M ∧ l = oppositeLine r ∧ b₁ ++ b₂ = downLine W.points ∧
      t₂ ++ t₁ = oppositeLine (downLine V.points) := by
  obtain ⟨B, hB, hcol⟩ := exists_patch_columns hC G.toColouredGraph hb (by linarith) one_pos H₂
  obtain ⟨m, ⟨hbm, hma⟩, hm⟩ := ((Ioo_infinite hb).sdiff hB).nonempty
  obtain ⟨_, _, _, _, _, _, _, _, _, K₁, K₂, -⟩ := hcol m hm hbm hma
  obtain ⟨eM, -⟩ := hcomp_patch G.toColouredGraph hab hbm hma one_pos H₁ K₁
  obtain ⟨el, -⟩ := hcomp_patch G.toColouredGraph hma (show a + 1 < b + 1 by linarith) (by linarith)
    one_pos K₂ (patch_add_one a b 0 1 ▸ H₁)
  obtain ⟨hV, hW⟩ := G.ne_of_value hab hb H₁
  obtain ⟨rfl, rfl⟩ := G.column_words hC hab hb H₁ (isPart_before ha.pos ha.top hb hV)
    (isPart_before ha.pos ha.bottom hb hW)
  obtain ⟨rfl, rfl⟩ := G.column_words hC hb (by linarith) H₂ (isPart_after ha.pos ha.top hab hV)
    (isPart_after ha.pos ha.bottom hab hW)
  exact ⟨eM, el, by rw [← List.map_append, filter_append_filter W.pairwise hW],
    by rw [← oppositeLine_append, ← List.map_append, filter_append_filter V.pairwise hV]⟩

/-- All but finitely many points after a point. -/
theorem eventually_notMem {B : Set ℝ} (hB : B.Finite) (a : ℝ) : ∀ᶠ x in 𝓝[>] a, x ∉ B :=
  (nhdsGT_le_nhdsNE a).trans (nhdsNE_le_cofinite a) hB.compl_mem_cofinite

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- A radius before all boundary points can be moved a little. -/
theorem IsBase.eventually (ha : IsBase V W a) : ∀ᶠ m in 𝓝[>] a, IsBase V W m := by
  have h : ∀ L : List (ℝ × C), (∀ x ∈ L, a < x.1) → ∀ᶠ m in 𝓝[>] a, ∀ x ∈ L, m < x.1 := fun L hL =>
    (Filter.eventually_all_finite L.finite_toSet).2 fun x hx =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (hL x hx)) fun _ h => h.2
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ha.lt_one, h _ ha.top, h _ ha.bottom]
    with m h1 h2 h3 h4 using ⟨ha.pos.trans h1, h2.2, h3, h4⟩

variable (k : Type w) [CommRing k] [Linear k C]

/-- **The class of a net does not depend on the radii.** -/
theorem Net.cls_eq (hC : IsUnitCentral C) (G : Net V W) (ha : IsBase V W a) (ha' : IsBase V W a')
    (hab : a < b) (hb : b < a + 1) (hab' : a' < b') (hb' : b' < a' + 1)
    (K : Cut G.toGraphData (downLine V.points) (downLine W.points) a b)
    (K' : Cut G.toGraphData (downLine V.points) (downLine W.points) a' b') :
    K.cls k = K'.cls k := by
  obtain ⟨B, hB, h⟩ := K.exists_second k hC hab hb
  obtain ⟨B', hB', h'⟩ := K'.exists_second k hC hab' hb'
  have hc : IsBase V W (max a a') := max_rec (fun _ => ha) fun _ => ha'
  have h1 := le_max_left a a'
  have h2 := le_max_right a a'
  have h3 : max a a' < min a a' + 1 := by
    rcases le_total a a' with e | e <;> simp only [e, max_eq_left, max_eq_right, min_eq_left,
      min_eq_right] <;> linarith [ha.pos, ha.lt_one, ha'.pos, ha'.lt_one]
  obtain ⟨β, hβ, hβ', hcβ, hβ1⟩ := ((eventually_notMem hB _).and ((eventually_notMem hB' _).and
    (Ioo_mem_nhdsGT h3))).exists
  have h4 := min_le_left a a'
  have h5 := min_le_right a a'
  obtain ⟨K₁, e₁⟩ := h β hβ (by linarith) (by linarith)
  obtain ⟨K₂, e₂⟩ := h' β hβ' (by linarith) (by linarith)
  obtain ⟨B₁, hB₁, h₁⟩ := K₁.exists_slide k hC (by linarith) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := K₂.exists_slide k hC (by linarith) (by linarith)
  obtain ⟨m, hm₁, hm₂, hm, hcm, hmβ⟩ := ((eventually_notMem hB₁ _).and
    ((eventually_notMem hB₂ _).and (hc.eventually.and (Ioo_mem_nhdsGT hcβ)))).exists
  have words : ∀ {x}, IsBase V W x → x < m → ∀ {w r t l c},
      IsSquareValue G.toGraphData (patch x m 0 1) w r t l c → w = [] ∧ t = [] :=
    fun hx hxm _ _ _ _ _ H => G.column_words hC hxm (by linarith [hx.pos, hm.lt_one]) H
      (isPart_nil hx.pos hm.top) (isPart_nil hx.pos hm.bottom)
  obtain ⟨K₃, e₃⟩ := h₁ m hm₁ (by linarith) hmβ (words ha (by linarith))
  obtain ⟨K₄, e₄⟩ := h₂ m hm₂ (by linarith) hmβ (words ha' (by linarith))
  rw [← e₁, ← e₃, ← e₂, ← e₄]
  exact K₃.cls_eq k hC hmβ (by linarith) K₄

end Net

end FurtherTheorems.AnnularNets
