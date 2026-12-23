import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetUnionCaps
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Tower

/-!
# Open vertices of six words and their layers

Six words of points, three bundles in both sheets and three corners, with a matching of the word
round the vertex give an open vertex. Two such vertices, one pushed in after the other, are the
open vertex of the words into which theirs interleave; the left words are those of the outer one.
So the vertices of finitely many classes of points, the later ones outside, are the open vertex of
all the points, up to interleavings that depend only on the words of each bundle.

## Main definitions

* `LatticeConjectures.Modular.VertexWords`: the words at a vertex.
* `LatticeConjectures.Modular.wordFamily`: their open vertex.
* `LatticeConjectures.Modular.bundleShuffle`: the interleaving of two bundles.
* `LatticeConjectures.Modular.towerShuffle`: the interleaving of the layers of a bundle.

## Main results

* `LatticeConjectures.Modular.wordFamily_union`: two layers at a vertex as one.
* `LatticeConjectures.Modular.wordFamily_tower`: finitely many layers at a vertex as one.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures

/-- Changing the inner of two layers changes their composite. -/
theorem SplitFamily.comp_app_intertwines {M : Type u} [Fintype M] [DecidableEq M]
    {T : FusionTheory M} {Xr X₁ X₂ Yr Y₁ Y₂ Zr Z₁ Z₂ : T.Obj} (ν : SplitFamily Xr X₁ X₂)
    {μ : SplitFamily Yr Y₁ Y₂} {μ' : SplitFamily Zr Z₁ Z₂} {g : Yr ⟶ Zr} {g₁ : Y₁ ⟶ Z₁}
    {g₂ : Y₂ ⟶ Z₂}
    (h : ∀ A B, g ▷ (A ⊗ B) ≫ μ'.app A B = μ.app A B ≫ ((g₁ ▷ A) ⊗ₘ (g₂ ▷ B))) (A B : T.Obj) :
    (Xr ◁ g) ▷ (A ⊗ B) ≫ (ν.comp μ').app A B =
      (ν.comp μ).app A B ≫ (((X₁ ◁ g₁) ▷ A) ⊗ₘ ((X₂ ◁ g₂) ▷ B)) := by
  simp only [SplitFamily.comp, associator_naturality_middle_assoc, Category.assoc,
    ← whiskerLeft_comp_assoc, h]
  rw [whiskerLeft_comp_assoc, reassoc_of% ν.naturality (g₁ ▷ A) (g₂ ▷ B)]
  simp only [tensorHom_comp_tensorHom, associator_inv_naturality_middle]

/-- Changes of bundles that carry one family to a second and it to a third compose. -/
theorem SplitFamily.app_intertwines_trans {M : Type u} [Fintype M] [DecidableEq M]
    {T : FusionTheory M} {Xr X₁ X₂ Yr Y₁ Y₂ Zr Z₁ Z₂ A B : T.Obj}
    {F : Xr ⊗ (A ⊗ B) ⟶ (X₁ ⊗ A) ⊗ (X₂ ⊗ B)} {G : Yr ⊗ (A ⊗ B) ⟶ (Y₁ ⊗ A) ⊗ (Y₂ ⊗ B)}
    {H : Zr ⊗ (A ⊗ B) ⟶ (Z₁ ⊗ A) ⊗ (Z₂ ⊗ B)} {g : Xr ⟶ Yr} {g₁ : X₁ ⟶ Y₁} {g₂ : X₂ ⟶ Y₂}
    {h : Yr ⟶ Zr} {h₁ : Y₁ ⟶ Z₁} {h₂ : Y₂ ⟶ Z₂}
    (e : g ▷ (A ⊗ B) ≫ G = F ≫ ((g₁ ▷ A) ⊗ₘ (g₂ ▷ B)))
    (e' : h ▷ (A ⊗ B) ≫ H = G ≫ ((h₁ ▷ A) ⊗ₘ (h₂ ▷ B))) :
    (g ≫ h) ▷ (A ⊗ B) ≫ H = F ≫ (((g₁ ≫ h₁) ▷ A) ⊗ₘ ((g₂ ≫ h₂) ▷ B)) := by
  rw [comp_whiskerRight_assoc, e', reassoc_of% e, tensorHom_comp_tensorHom, ← comp_whiskerRight,
    ← comp_whiskerRight]

namespace Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}

/-- Two words interleave to a third: they are the points of it with a property and those
without. -/
def Splits (l r w : List α) : Prop :=
  ∃ q : α → Bool, l = w.filter q ∧ r = w.filter fun x => !q x

open Classical in
/-- The interleaving of two words of points to a third, zero if there is none. -/
noncomputable def wordShuffle [BraidedCategory T.Obj] (pt : α → M × Bool) (l r w : List α) :
    pointsObj T pt l ⊗ pointsObj T pt r ⟶ pointsObj T pt w :=
  if h : ∃ h, IsShuffle (fun a => pointObj T (pt a)) l r w h then h.choose else 0

/-- Where there is an interleaving, the interleaving of the words is one. -/
theorem isShuffle_wordShuffle [BraidedCategory T.Obj] {pt : α → M × Bool} {l r w : List α}
    (h : ∃ h, IsShuffle (fun a => pointObj T (pt a)) l r w h) :
    IsShuffle (fun a => pointObj T (pt a)) l r w (wordShuffle pt l r w) := by
  classical
  rw [wordShuffle, dif_pos h]
  exact h.choose_spec

/-- Words that split a word interleave to it. -/
theorem Splits.isShuffle [BraidedCategory T.Obj] {pt : α → M × Bool} {l r w : List α}
    (h : Splits l r w) : IsShuffle (fun a => pointObj T (pt a)) l r w (wordShuffle pt l r w) := by
  obtain ⟨q, rfl, rfl⟩ := h
  exact isShuffle_wordShuffle (exists_isShuffle_filter q w)

/-- A word of six parts read as the product of the parts, as an isomorphism. -/
theorem sixSplit_eq {C : Type*} [Category C] [MonoidalCategory C] (obj : α → C)
    (l₁ l₂ l₃ l₄ l₅ l₆ : List α) :
    sixSplit obj l₁ l₂ l₃ l₄ l₅ l₆ = (sixIso obj l₁ l₂ l₃ l₄ l₅ l₆).hom := by
  simp [sixSplit, sixIso]

/-- Two sheeted words merged by morphisms that are unitary in both sheets: an isometry. -/
theorem sheeted_comp_adjointHom (B : T.Braiding) {p q w : T.Obj × T.Obj} (f : p ⊗ q ⟶ w)
    (hb : f.1 ≫ adjointHom f.1 = 𝟙 _) (ht : f.2 ≫ adjointHom f.2 = 𝟙 _) :
    letI := B.braidedCategory
    (μ (tensor T.Obj) p q ≫ (tensor T.Obj).map f) ≫
      adjointHom (μ (tensor T.Obj) p q ≫ (tensor T.Obj).map f) = 𝟙 _ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h : f ≫ ((adjointHom f.1, adjointHom f.2) : w ⟶ p ⊗ q) = 𝟙 _ := Prod.ext hb ht
  rw [adjointHom_comp, adjointHom_tensor_map, adjointHom_μ B, Category.assoc,
    ← Functor.map_comp_assoc, h, CategoryTheory.Functor.map_id, Category.id_comp,
    Functor.Monoidal.μ_δ]

/-- Two sheeted words merged by morphisms that are unitary in both sheets: a coisometry. -/
theorem adjointHom_comp_sheeted (B : T.Braiding) {p q w : T.Obj × T.Obj} (f : p ⊗ q ⟶ w)
    (hb : adjointHom f.1 ≫ f.1 = 𝟙 _) (ht : adjointHom f.2 ≫ f.2 = 𝟙 _) :
    letI := B.braidedCategory
    adjointHom (μ (tensor T.Obj) p q ≫ (tensor T.Obj).map f) ≫
      μ (tensor T.Obj) p q ≫ (tensor T.Obj).map f = 𝟙 _ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h : ((adjointHom f.1, adjointHom f.2) : w ⟶ p ⊗ q) ≫ f = 𝟙 _ := Prod.ext hb ht
  rw [adjointHom_comp, adjointHom_tensor_map, adjointHom_μ B, Category.assoc,
    Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]

/-! ### Bundles -/

variable (T) in
/-- The strings of a pair of words, one in each sheet. -/
noncomputable def wordBundle (pt : α → M × Bool) (w : Bool → List α) : T.Obj :=
  (tensor T.Obj).obj (pointsPair T pt w)

/-- The interleaving of two bundles, the first one over in the top sheet and under in the
bottom one. -/
noncomputable def bundleShuffle (B : T.Braiding) (pt : α → M × Bool) (l r w : Bool → List α) :
    wordBundle T pt l ⊗ wordBundle T pt r ⟶ wordBundle T pt w :=
  letI := B.braidedCategory
  μ (tensor T.Obj) (pointsPair T pt l) (pointsPair T pt r) ≫
    (tensor T.Obj).map (X := pointsPair T pt l ⊗ pointsPair T pt r) (Y := pointsPair T pt w)
      (@wordShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _, wordShuffle pt _ _ _)

/-- The interleaving of two bundles that split a third is unitary. -/
theorem bundleShuffle_unitary (B : T.Braiding) (pt : α → M × Bool) {l r w : Bool → List α}
    (h : ∀ top, Splits (l top) (r top) (w top)) :
    bundleShuffle B pt l r w ≫ adjointHom (bundleShuffle B pt l r w) = 𝟙 _ ∧
      adjointHom (bundleShuffle B pt l r w) ≫ bundleShuffle B pt l r w = 𝟙 _ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hb := @IsShuffle.unitary _ _ _ T _ (reverseBraiding T.Obj)
    (fun X Y => adjointHom_braiding_inv B Y X) _ _ _ _ _
    (@Splits.isShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _ (h false))
  have ht := ((h true).isShuffle (T := T) (pt := pt)).unitary (adjointHom_braiding_hom B)
  exact ⟨sheeted_comp_adjointHom B _ hb.1 ht.1, adjointHom_comp_sheeted B _ hb.2 ht.2⟩

/-! ### Open vertices of words -/

/-- The words at a vertex: of the root, read on its edge, and of the two legs, in each sheet, and
of the three corners in the bottom sheet. -/
structure VertexWords (α : Type*) where
  /-- The bundle of the root edge. -/
  root : Bool → List α
  /-- The bundle of the first leg. -/
  fst : Bool → List α
  /-- The bundle of the second leg. -/
  snd : Bool → List α
  /-- The corners. -/
  corner : Fin 3 → List α

namespace VertexWords

variable (W : VertexWords α) (σ : α → α)

/-- A corner in one sheet, the top one seen across the rim. -/
def cornerIn (i : Fin 3) (top : Bool) : List α :=
  bif top then (W.corner i).map σ else W.corner i

/-- The word round the vertex in one sheet. -/
def word (top : Bool) : List α :=
  ((W.root top).map σ).reverse ++ (W.cornerIn σ 0 top ++ (W.fst top ++
    (W.cornerIn σ 1 top ++ (W.snd top ++ W.cornerIn σ 2 top))))

/-- The points with a property on each bundle and on the corners. -/
def select (qr q₁ q₂ qc : α → Bool) : VertexWords α where
  root top := (W.root top).filter qr
  fst top := (W.fst top).filter q₁
  snd top := (W.snd top).filter q₂
  corner i := (W.corner i).filter qc

/-- Selecting by one property of the points of the word round the vertex selects in that word. -/
theorem word_select {q qr q₁ q₂ qc : α → Bool}
    (hr : ∀ top, ∀ x ∈ W.root top, qr x = q (σ x)) (h₁ : ∀ top, ∀ x ∈ W.fst top, q₁ x = q x)
    (h₂ : ∀ top, ∀ x ∈ W.snd top, q₂ x = q x)
    (hc : ∀ i, ∀ x ∈ W.corner i, qc x = q x ∧ qc x = q (σ x)) (top : Bool) :
    (W.select qr q₁ q₂ qc).word σ top = (W.word σ top).filter q := by
  have hk : ∀ i, (W.select qr q₁ q₂ qc).cornerIn σ i top = (W.cornerIn σ i top).filter q := by
    intro i
    cases top
    · exact List.filter_congr fun x hx => (hc i x hx).1
    · simp only [cornerIn, select, cond_true, List.filter_map]
      exact congrArg _ (List.filter_congr fun x hx => (hc i x hx).2)
  simp only [word, List.filter_append, List.filter_reverse, List.filter_map, hk]
  simp only [select, List.filter_congr (hr top), List.filter_congr (h₁ top),
    List.filter_congr (h₂ top)]
  rfl

end VertexWords

variable {pt : α → M × Bool} {σ τ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))
  (hτ : ∀ a, pt (τ a) = opposite (pt a))

/-- The open vertex of six words, its cups those of `τ`, the rims folded along `σ`. -/
noncomputable def wordFamily (B : T.Braiding) (W : VertexWords α) :
    SplitFamily (wordBundle T pt W.root) (wordBundle T pt W.fst) (wordBundle T pt W.snd) :=
  letI := B.braidedCategory
  openFamily B _ (bundleCap hσ B W.root)
    (R := pointsPair T pt fun top => ((W.root top).map σ).reverse)
    (K₀ := pointsPair T pt (W.cornerIn σ 0)) (A := pointsPair T pt W.fst)
    (K₁ := pointsPair T pt (W.cornerIn σ 1)) (B' := pointsPair T pt W.snd)
    (K₂ := pointsPair T pt (W.cornerIn σ 2))
    (wordCups hτ (W.word σ false) ≫ sixSplit _ _ _ _ _ _ _,
      wordCups hτ (W.word σ true) ≫ sixSplit _ _ _ _ _ _ _)
    (rimCap hσ B (W.corner 0)) (rimCap hσ B (W.corner 1)) (rimCap hσ B (W.corner 2))

variable (T σ) in
/-- The word round the vertex has no point twice and has cups. -/
def VertexWords.HasCups (W : VertexWords α) : Prop :=
  ∀ top, (W.word σ top).Nodup ∧
    ∃ f, IsCups (C := T.Obj) (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) (W.word σ top) f

/-- The points with a property that the chords keep have cups. -/
theorem VertexWords.HasCups.select (B : T.Braiding) {W : VertexWords α}
    (hW : W.HasCups T σ hτ) (hτi : Function.Involutive τ) {q qr q₁ q₂ qc : α → Bool}
    (hr : ∀ top, ∀ x ∈ W.root top, qr x = q (σ x)) (h₁ : ∀ top, ∀ x ∈ W.fst top, q₁ x = q x)
    (h₂ : ∀ top, ∀ x ∈ W.snd top, q₂ x = q x)
    (hc : ∀ i, ∀ x ∈ W.corner i, qc x = q x ∧ qc x = q (σ x)) (hq : ∀ x, q (τ x) = q x) :
    (W.select qr q₁ q₂ qc).HasCups T σ hτ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  intro top
  obtain ⟨hn, f, hf⟩ := hW top
  rw [W.word_select σ hr h₁ h₂ hc]
  refine ⟨hn.filter _, ?_⟩
  obtain ⟨h, hs⟩ := exists_isShuffle_filter (obj := fun a => pointObj T (pt a)) q (W.word σ top)
  obtain ⟨f', -, hf', -, -⟩ := hf.exists_stack hτi hn hs
    (fun x hx => List.mem_filter.2 ⟨hf.mem_partner hτi x (List.mem_filter.1 hx).1,
      (hq x).trans (List.mem_filter.1 hx).2⟩)
    (fun x hx => List.mem_filter.2 ⟨hf.mem_partner hτi x (List.mem_filter.1 hx).1,
      (congrArg not (hq x)).trans (List.mem_filter.1 hx).2⟩)
  exact ⟨f', hf'⟩

/-- **Two layers at a vertex.** The open vertices of two parts, the first one outside, are the
open vertex of the whole, up to the interleavings of the bundles. -/
theorem wordFamily_union (hτi : Function.Involutive τ) (B : T.Braiding)
    {Wl Wr W : VertexWords α} (hl : Wl.HasCups T σ hτ) (hr : Wr.HasCups T σ hτ)
    (hw : W.HasCups T σ hτ) (sR : ∀ top, Splits (Wl.root top) (Wr.root top) (W.root top))
    (s₁ : ∀ top, Splits (Wl.fst top) (Wr.fst top) (W.fst top))
    (s₂ : ∀ top, Splits (Wl.snd top) (Wr.snd top) (W.snd top))
    (sC : ∀ i, Splits (Wl.corner i) (Wr.corner i) (W.corner i)) (A A' : T.Obj) :
    bundleShuffle B pt Wl.root Wr.root W.root ▷ (A ⊗ A') ≫ (wordFamily hσ hτ B W).app A A' =
      ((wordFamily hσ hτ B Wl).comp (wordFamily hσ hτ B Wr)).app A A' ≫
        ((bundleShuffle B pt Wl.fst Wr.fst W.fst ▷ A) ⊗ₘ
          (bundleShuffle B pt Wl.snd Wr.snd W.snd ▷ A')) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  -- the interleavings on the sides
  have sb := fun {a b c : List α} (h : Splits a b c) =>
    @Splits.isShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _ h
  have st := fun {a b c : List α} (h : Splits a b c) => h.isShuffle (T := T) (pt := pt)
  obtain ⟨Hb, Ht, hHb, hHt, eR⟩ := exists_shuffle_bundleCap hσ B
    (l := Wl.root) (r := Wr.root) (w := W.root) (sb (sR false)) (st (sR true))
  obtain ⟨H₀, hH₀, e₀⟩ := exists_shuffle_rimCap hσ B (sb (sC 0))
  obtain ⟨H₁, hH₁, e₁⟩ := exists_shuffle_rimCap hσ B (sb (sC 1))
  obtain ⟨H₂, hH₂, e₂⟩ := exists_shuffle_rimCap hσ B (sb (sC 2))
  have bot := @IsCups.sixShuffle_eq _ T.Obj _ _ (reverseBraiding T.Obj) _ _ _ hτi
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hl false).1 (hr false).1 (hw false).1 (isCups_wordCups hτ (hl false).2)
    (isCups_wordCups hτ (hr false).2) (isCups_wordCups hτ (hw false).2)
    hHb (sb (sC 0)) (sb (s₁ false)) (sb (sC 1)) (sb (s₂ false)) (sb (sC 2))
  have top := IsCups.sixShuffle_eq hτi
    (hl true).1 (hr true).1 (hw true).1 (isCups_wordCups hτ (hl true).2)
    (isCups_wordCups hτ (hr true).2) (isCups_wordCups hτ (hw true).2)
    hHt hH₀ (st (s₁ true)) hH₁ (st (s₂ true)) hH₂
  refine openVertex_union _ _ (Prod.ext ?_ ?_) eR e₀ e₁ e₂ A A'
  · dsimp
    simp only [vertexShuffle_fst, sixSplit_eq, Iso.prod_inv, Category.assoc]
    exact bot
  · dsimp
    simp only [vertexShuffle_snd, sixSplit_eq, Iso.prod_inv, Category.assoc]
    exact top

/-! ### Layers -/

/-- The points of class `j` of the classes `i` in a pair of words. -/
def layerWords (w : Bool → List α) (i : α → ℕ) (j : ℕ) (top : Bool) : List α :=
  (w top).filter fun x => decide (i x = j)

/-- The points of the classes below `k`. -/
def belowWords (w : Bool → List α) (i : α → ℕ) (k : ℕ) (top : Bool) : List α :=
  (w top).filter fun x => decide (i x < k)

/-- There is no point below the first class. -/
theorem belowWords_zero (w : Bool → List α) (i : α → ℕ) : belowWords w i 0 = fun _ => [] :=
  funext fun _ => List.filter_eq_nil_iff.2 fun x _ => by simp

/-- A class and the classes below it split the classes below the next. -/
theorem splits_succ (l : List α) (i : α → ℕ) (k : ℕ) :
    Splits (l.filter fun x => decide (i x = k)) (l.filter fun x => decide (i x < k))
      (l.filter fun x => decide (i x < k + 1)) := by
  refine ⟨fun x => decide (i x = k), ?_, ?_⟩ <;>
  · rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [Bool.eq_iff_iff]
    simp
    omega

/-- The change from empty strings to an empty bundle. -/
noncomputable def emptyBundle (pt : α → M × Bool) {w : Bool → List α} (h : w = fun _ => []) :
    𝟙_ T.Obj ⟶ wordBundle T pt w :=
  (λ_ _).inv ≫ eqToHom (by subst h; rfl)

/-- The change to an empty bundle is unitary. -/
theorem emptyBundle_unitary (pt : α → M × Bool) {w : Bool → List α} (h : w = fun _ => []) :
    emptyBundle (T := T) pt h ≫ adjointHom (emptyBundle pt h) = 𝟙 _ ∧
      adjointHom (emptyBundle (T := T) pt h) ≫ emptyBundle pt h = 𝟙 _ := by
  have key : ∀ {X : T.Obj} (h : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj = X),
      ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom h) ≫ adjointHom ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom h) = 𝟙 _ ∧
      adjointHom ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom h) ≫ (λ_ (𝟙_ T.Obj)).inv ≫ eqToHom h = 𝟙 _ := by
    rintro _ rfl
    simp only [eqToHom_refl, Category.comp_id, adjointHom_leftUnitor_inv, Iso.inv_hom_id,
      Iso.hom_inv_id, and_self]
  exact key _

/-- The interleaving of the first `k` layers of a bundle, the later ones outside. -/
noncomputable def towerShuffle (B : T.Braiding) (pt : α → M × Bool) (w : Bool → List α)
    (i : α → ℕ) :
    ∀ k, towerObj (fun j : Fin k => wordBundle T pt (layerWords w i j)) ⟶
      wordBundle T pt (belowWords w i k)
  | 0 => emptyBundle pt (belowWords_zero w i)
  | k + 1 => _ ◁ towerShuffle B pt w i k ≫
      bundleShuffle B pt (layerWords w i k) (belowWords w i k) (belowWords w i (k + 1))

/-- The interleaving of layers is unitary. -/
theorem towerShuffle_unitary (B : T.Braiding) (pt : α → M × Bool) (w : Bool → List α)
    (i : α → ℕ) : ∀ k, towerShuffle B pt w i k ≫ adjointHom (towerShuffle B pt w i k) = 𝟙 _ ∧
      adjointHom (towerShuffle B pt w i k) ≫ towerShuffle B pt w i k = 𝟙 _
  | 0 => emptyBundle_unitary pt _
  | k + 1 => by
    have key : ∀ {X Y Z Z' : T.Obj} {f : Y ⟶ Z} {g : X ⊗ Z ⟶ Z'},
        (f ≫ adjointHom f = 𝟙 Y ∧ adjointHom f ≫ f = 𝟙 Z) →
        (g ≫ adjointHom g = 𝟙 (X ⊗ Z) ∧ adjointHom g ≫ g = 𝟙 Z') →
        (X ◁ f ≫ g) ≫ adjointHom (X ◁ f ≫ g) = 𝟙 (X ⊗ Y) ∧
          adjointHom (X ◁ f ≫ g) ≫ X ◁ f ≫ g = 𝟙 Z' := fun hf hg => by
      simp only [adjointHom_comp, adjointHom_whiskerLeft, Category.assoc]
      exact ⟨by rw [reassoc_of% hg.1, ← MonoidalCategory.whiskerLeft_comp, hf.1,
          MonoidalCategory.whiskerLeft_id],
        by rw [← whiskerLeft_comp_assoc, hf.2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          hg.2]⟩
    exact key (towerShuffle_unitary B pt w i k)
      (bundleShuffle_unitary B pt fun top => splits_succ (w top) i k)

/-- The open vertex of empty words is that of empty strings. -/
theorem wordFamily_empty (B : T.Braiding) {W : VertexWords α} (hr : W.root = fun _ => [])
    (h₁ : W.fst = fun _ => []) (h₂ : W.snd = fun _ => []) (hc : W.corner = fun _ => [])
    (A A' : T.Obj) :
    emptyBundle pt hr ▷ (A ⊗ A') ≫ (wordFamily hσ hτ B W).app A A' =
      unitFamily.app A A' ≫ ((emptyBundle pt h₁ ▷ A) ⊗ₘ (emptyBundle pt h₂ ▷ A')) := by
  let := B.braidedCategory
  obtain rfl : W = ⟨fun _ => [], fun _ => [], fun _ => [], fun _ => []⟩ := by
    cases W
    simp_all
  have hn : (wordCups (T := T) hτ [] ≫ sixSplit (fun x => pointObj T (pt x)) [] [] [] [] [] [],
      wordCups (T := T) hτ [] ≫ sixSplit (fun x => pointObj T (pt x)) [] [] [] [] [] []) =
      ((λ_ (𝟙_ (T.Obj × T.Obj))).inv ≫ _ ◁ ((λ_ (𝟙_ (T.Obj × T.Obj))).inv ≫ _ ◁
        ((λ_ (𝟙_ (T.Obj × T.Obj))).inv ≫ _ ◁ ((λ_ (𝟙_ (T.Obj × T.Obj))).inv ≫ _ ◁
          (λ_ (𝟙_ (T.Obj × T.Obj))).inv)))) := by
    rw [wordCups_nil]
    refine Prod.ext ?_ ?_ <;> exact Category.id_comp _
  have h := openVertex_tensorUnit (C := T.Obj) A A'
  rw [← hn] at h
  have he : ∀ e : (fun _ : Bool => ([] : List α)) = fun _ => [],
      emptyBundle (T := T) pt e = (λ_ (𝟙_ T.Obj)).inv := fun _ => Category.comp_id _
  simp only [wordFamily, openFamily, unitFamily, he]
  refine (congrArg (fun f => _ ≫ _ ◁ f ≫ _) h).trans ?_
  simp only [bundleCap, nestedCap, wordBundle, pointsPair, wordPair, tensor_obj,
    tensor_map, tensor_ε, tensor_η, tensor_μ, tensorμ, prodMonoidal_tensorUnit,
    braiding_tensorUnit_left, pointsObj, wordObj]
  monoidal

namespace VertexWords

variable (W : VertexWords α) (iR i₁ i₂ ic : α → ℕ)

/-- The words of the class `j`. -/
def layer (j : ℕ) : VertexWords α :=
  W.select (fun x => decide (iR x = j)) (fun x => decide (i₁ x = j)) (fun x => decide (i₂ x = j))
    fun x => decide (ic x = j)

/-- The words of the classes below `k`. -/
def below (k : ℕ) : VertexWords α :=
  W.select (fun x => decide (iR x < k)) (fun x => decide (i₁ x < k)) (fun x => decide (i₂ x < k))
    fun x => decide (ic x < k)

end VertexWords

/-- **Layers at a vertex.** Classes of points that the chords keep: the open vertices of the
first `k` classes, the later ones outside, are the open vertex of their points, up to the
interleavings of the bundles. -/
theorem wordFamily_tower (hτi : Function.Involutive τ) (B : T.Braiding) {W : VertexWords α}
    (hW : W.HasCups T σ hτ) (i : α → ℕ) {iR i₁ i₂ ic : α → ℕ}
    (hR : ∀ top, ∀ x ∈ W.root top, iR x = i (σ x)) (h₁ : ∀ top, ∀ x ∈ W.fst top, i₁ x = i x)
    (h₂ : ∀ top, ∀ x ∈ W.snd top, i₂ x = i x)
    (hc : ∀ j, ∀ x ∈ W.corner j, ic x = i x ∧ ic x = i (σ x)) (hi : ∀ x, i (τ x) = i x) :
    ∀ (k : ℕ) (A A' : T.Obj),
      towerShuffle B pt W.root iR k ▷ (A ⊗ A') ≫
          (wordFamily hσ hτ B (W.below iR i₁ i₂ ic k)).app A A' =
        (towerFamily fun j : Fin k => wordFamily hσ hτ B (W.layer iR i₁ i₂ ic j)).app A A' ≫
          ((towerShuffle B pt W.fst i₁ k ▷ A) ⊗ₘ (towerShuffle B pt W.snd i₂ k ▷ A'))
  | 0, A, A' => wordFamily_empty hσ hτ B (belowWords_zero _ _) (belowWords_zero _ _)
      (belowWords_zero _ _) (funext fun j => List.filter_eq_nil_iff.2 fun x _ => by simp) A A'
  | k + 1, A, A' => by
    have hsel : ∀ q : ℕ → Bool, (W.select (fun x => q (iR x)) (fun x => q (i₁ x))
        (fun x => q (i₂ x)) fun x => q (ic x)).HasCups T σ hτ := fun q =>
      hW.select hτ B hτi (q := fun x => q (i x)) (fun t x hx => congrArg q (hR t x hx))
        (fun t x hx => congrArg q (h₁ t x hx)) (fun t x hx => congrArg q (h₂ t x hx))
        (fun j x hx => ⟨congrArg q (hc j x hx).1, congrArg q (hc j x hx).2⟩)
        fun x => congrArg q (hi x)
    have step := wordFamily_union hσ hτ hτi B (Wl := W.layer iR i₁ i₂ ic k)
      (Wr := W.below iR i₁ i₂ ic k) (W := W.below iR i₁ i₂ ic (k + 1))
      (hsel fun n => decide (n = k)) (hsel fun n => decide (n < k))
      (hsel fun n => decide (n < k + 1)) (fun t => splits_succ _ iR k)
      (fun t => splits_succ _ i₁ k) (fun t => splits_succ _ i₂ k)
      (fun j => splits_succ _ ic k) A A'
    have ih := (wordFamily hσ hτ B (W.layer iR i₁ i₂ ic k)).comp_app_intertwines
      (wordFamily_tower hτi B hW i hR h₁ h₂ hc hi k) A A'
    exact SplitFamily.app_intertwines_trans ih step

end Modular

end LatticeConjectures
