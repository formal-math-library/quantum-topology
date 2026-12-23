/-
The category of slices with local moves is braided.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.SliceCategory
import Canon.Lemmas.FloerLinks.Webster.Isotopy.SliceMoves
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of the category of slices

The crossings of two ends give a crossing of any two rows.  When the local moves hold, every
generated morphism slides through these crossings, so the category of slices is braided.

## Main definitions

* `FloerLinks.Webster.SliceValues.SliceRow.braiding`: the crossing of two rows.
* `FloerLinks.Webster.SliceValues.SliceRow.braidedCategory`: the braided category.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace FloerLinks.Webster.SliceValues

variable {P : Type w} {W : Type u} [Category.{v} W] {S : SliceValues P W}

/-- Members of two commuting families in disjoint places, in any way of writing the places. -/
theorem Fam.Commutes.between_swap {X Y X' Y' : List (P × Bool)} {f : S.Fam X Y} {g : S.Fam X' Y'}
    (hfg : f.Commutes g) {K₁ K₂ K₃ K₄ : List (P × Bool)} {L M R L₁ R₁ L₂ R₂ : List (P × Bool)}
    {hf : K₁ = L ++ (X ++ R₁)} {hf' : K₂ = L ++ (Y ++ R₁)} {hg : K₂ = L₁ ++ (X' ++ R)}
    {hg' : K₄ = L₁ ++ (Y' ++ R)} {hg₂ : K₁ = L₂ ++ (X' ++ R)} {hg₂' : K₃ = L₂ ++ (Y' ++ R)}
    {hf₂ : K₃ = L ++ (X ++ R₂)} {hf₂' : K₄ = L ++ (Y ++ R₂)}
    (e₁ : R₁ = M ++ (X' ++ R)) (e₂ : L₁ = L ++ (Y ++ M)) (e₃ : L₂ = L ++ (X ++ M))
    (e₄ : R₂ = M ++ (Y' ++ R)) :
    f.between L R₁ hf hf' ≫ g.between L₁ R hg hg' =
      g.between L₂ R hg₂ hg₂' ≫ f.between L R₂ hf₂ hf₂' := by
  subst e₁ e₂ e₃ e₄
  exact hfg L M R K₁ K₂ K₃ K₄ hf hf' hf₂ hf₂'

namespace SliceRow

section Crossings

variable {hS : S.IsExchangeable}

/-- The positive crossing of two ends. -/
def cross (a b : P × Bool) : (⟨[a, b]⟩ : SliceRow S hS) ≅ ⟨[b, a]⟩ where
  hom := ⟨S.crossingFam a b, .basic (.crossing a b)⟩
  inv := ⟨S.crossingInvFam a b, .crossingInv a b⟩
  hom_inv_id := Subtype.ext (S.crossingFam_comp_inv a b)
  inv_hom_id := Subtype.ext (S.crossingInvFam_comp a b)

/-- The crossing of one end with a row. -/
def braidingOne (a : P × Bool) :
    ∀ Y : List (P × Bool), (⟨[a] ++ Y⟩ : SliceRow S hS) ≅ ⟨Y ++ [a]⟩
  | [] => Iso.refl (⟨[a]⟩ : SliceRow S hS)
  | b :: Y =>
    Iso.trans (X := (⟨[a] ++ b :: Y⟩ : SliceRow S hS)) (Y := (⟨[b] ++ ([a] ++ Y)⟩ : SliceRow S hS))
      (Z := (⟨(b :: Y) ++ [a]⟩ : SliceRow S hS))
      (whiskerRightIso (cross a b) ⟨Y⟩)
      (whiskerLeftIso (⟨[b]⟩ : SliceRow S hS) (braidingOne a Y))

/-- The crossing of two rows given by lists. -/
def braidingList : ∀ X Y : List (P × Bool), (⟨X ++ Y⟩ : SliceRow S hS) ≅ ⟨Y ++ X⟩
  | [], Y => castIso (by simp)
  | a :: X, Y =>
    Iso.trans (X := (⟨(a :: X) ++ Y⟩ : SliceRow S hS))
      (Y := (⟨([a] ++ Y) ++ X⟩ : SliceRow S hS)) (Z := (⟨Y ++ (a :: X)⟩ : SliceRow S hS))
      (whiskerLeftIso (⟨[a]⟩ : SliceRow S hS) (braidingList X Y))
      (Iso.trans (X := (⟨([a] ++ Y) ++ X⟩ : SliceRow S hS))
        (Y := (⟨(Y ++ [a]) ++ X⟩ : SliceRow S hS)) (Z := (⟨Y ++ (a :: X)⟩ : SliceRow S hS))
        (whiskerRightIso (braidingOne a Y) ⟨X⟩) (castIso (List.append_assoc Y [a] X)))

/-- The crossing of two rows. -/
def braiding (X Y : SliceRow S hS) : X ⊗ Y ≅ Y ⊗ X :=
  braidingList X.ends Y.ends

/-- The member of the crossing of an end with no end. -/
theorem between_braidingOne_nil (a : P × Bool) {K K' : List (P × Bool)} (L R : List (P × Bool))
    (h : K = L ++ (([a] ++ []) ++ R)) (h' : K' = L ++ (([] ++ [a]) ++ R)) :
    (braidingOne (hS := hS) a []).hom.1.between L R h h' =
      eqToHom (congrArg S.obj (h.trans (by simp [h']))) :=
  Fam.between_cast rfl L R h h'

/-- The member of the crossing of an end with a longer row. -/
theorem between_braidingOne_cons (a b : P × Bool) (Y : List (P × Bool)) {K K₁ K' : List (P × Bool)}
    (L R : List (P × Bool)) (h : K = L ++ (([a] ++ b :: Y) ++ R))
    (h' : K' = L ++ (((b :: Y) ++ [a]) ++ R)) (h₁ : K₁ = L ++ ([b, a] ++ (Y ++ R))) :
    (braidingOne (hS := hS) a (b :: Y)).hom.1.between L R h h' =
      (S.crossingFam a b).between L (Y ++ R) (h.trans (by simp)) h₁ ≫
        (braidingOne (hS := hS) a Y).hom.1.between (L ++ [b]) R (h₁.trans (by simp))
          (h'.trans (by simp)) := by
  refine (Fam.between_comp (K' := K₁) ((S.crossingFam a b).whiskerRight Y)
    ((braidingOne (hS := hS) a Y).hom.1.whiskerLeft [b]) L R h (h₁.trans (by simp)) h').trans ?_
  rw [Fam.between_whiskerRight, Fam.between_whiskerLeft]

/-- The member of the crossing of no end with a row. -/
theorem between_braidingList_nil (Y : List (P × Bool)) {K K' : List (P × Bool)}
    (L R : List (P × Bool)) (h : K = L ++ (([] ++ Y) ++ R)) (h' : K' = L ++ ((Y ++ []) ++ R)) :
    (braidingList (hS := hS) [] Y).hom.1.between L R h h' =
      eqToHom (congrArg S.obj (h.trans (by simp [h']))) :=
  Fam.between_cast (by simp) L R h h'

/-- The member of the crossing of a longer row with a row. -/
theorem between_braidingList_cons (a : P × Bool) (X Y : List (P × Bool))
    {K K₁ K' : List (P × Bool)} (L R : List (P × Bool)) (h : K = L ++ (((a :: X) ++ Y) ++ R))
    (h' : K' = L ++ ((Y ++ a :: X) ++ R)) (h₁ : K₁ = L ++ (([a] ++ Y) ++ (X ++ R))) :
    (braidingList (hS := hS) (a :: X) Y).hom.1.between L R h h' =
      (braidingList (hS := hS) X Y).hom.1.between (L ++ [a]) R (h.trans (by simp))
          (h₁.trans (by simp)) ≫
        (braidingOne (hS := hS) a Y).hom.1.between L (X ++ R) h₁ (h'.trans (by simp)) := by
  refine (Fam.between_comp (K' := K₁) ((braidingList (hS := hS) X Y).hom.1.whiskerLeft [a])
    (((braidingOne (hS := hS) a Y).hom.1.whiskerRight X).comp
      (Fam.cast (List.append_assoc Y [a] X))) L R h (h₁.trans (by simp)) h').trans ?_
  rw [Fam.between_whiskerLeft, Fam.between_comp _ _ L R (h₁.trans (by simp))
    (h'.trans (by simp)) h', Fam.between_whiskerRight, Fam.between_cast, eqToHom_refl,
    Category.comp_id]

/-- The crossing of one end with two rows side by side, member by member. -/
theorem between_braidingOne_append (a : P × Bool) :
    ∀ (Y Z : List (P × Bool)) {K K₁ K' : List (P × Bool)} (L R : List (P × Bool))
      (h : K = L ++ (([a] ++ (Y ++ Z)) ++ R)) (h' : K' = L ++ (((Y ++ Z) ++ [a]) ++ R))
      (h₁ : K₁ = (L ++ Y) ++ (([a] ++ Z) ++ R)),
      (braidingOne (hS := hS) a (Y ++ Z)).hom.1.between L R h h' =
        (braidingOne (hS := hS) a Y).hom.1.between L (Z ++ R) (h.trans (by simp))
            (h₁.trans (by simp)) ≫
          (braidingOne (hS := hS) a Z).hom.1.between (L ++ Y) R h₁ (h'.trans (by simp))
  | [], Z, K, K₁, K', L, R, h, h', h₁ => by
    obtain rfl : K = K₁ := h.trans (by simp [h₁])
    rw [between_braidingOne_nil, eqToHom_refl, Category.id_comp,
      Fam.between_congr (braidingOne (hS := hS) a Z).hom.1 (List.append_nil L) rfl]
    rfl
  | b :: Y, Z, K, K₁, K', L, R, h, h', h₁ => by
    rw [between_braidingOne_cons (K₁ := L ++ ([b, a] ++ (Y ++ (Z ++ R)))) a b Y L (Z ++ R)
        (h.trans (by simp)) (h₁.trans (by simp)) rfl,
      Category.assoc]
    refine (between_braidingOne_cons (K₁ := L ++ ([b, a] ++ (Y ++ (Z ++ R)))) a b (Y ++ Z) L R
      h h' (by simp)).trans ?_
    rw [between_braidingOne_append a Y Z (K₁ := K₁) (L ++ [b]) R _ _ (h₁.trans (by simp)),
      Fam.between_congr (S.crossingFam a b) rfl (List.append_assoc Y Z R),
      Fam.between_congr (braidingOne (hS := hS) a Z).hom.1
        (show L ++ [b] ++ Y = L ++ b :: Y by simp) rfl]

/-- The crossing of two rows side by side with a row, member by member. -/
theorem between_braidingList_append :
    ∀ (X X' Y : List (P × Bool)) {K K₁ K' : List (P × Bool)} (L R : List (P × Bool))
      (h : K = L ++ (((X ++ X') ++ Y) ++ R)) (h' : K' = L ++ ((Y ++ (X ++ X')) ++ R))
      (h₁ : K₁ = (L ++ X) ++ ((Y ++ X') ++ R)),
      (braidingList (hS := hS) (X ++ X') Y).hom.1.between L R h h' =
        (braidingList (hS := hS) X' Y).hom.1.between (L ++ X) R (h.trans (by simp)) h₁ ≫
          (braidingList (hS := hS) X Y).hom.1.between L (X' ++ R) (h₁.trans (by simp))
            (h'.trans (by simp))
  | [], X', Y, K, K₁, K', L, R, h, h', h₁ => by
    obtain rfl : K₁ = K' := h₁.trans (by simp [h'])
    rw [between_braidingList_nil, eqToHom_refl, Category.comp_id,
      Fam.between_congr (braidingList (hS := hS) X' Y).hom.1 (List.append_nil L) rfl]
    rfl
  | a :: X, X', Y, K, K₁, K', L, R, h, h', h₁ => by
    rw [between_braidingList_cons (K₁ := L ++ (([a] ++ Y) ++ (X ++ (X' ++ R)))) a X Y L (X' ++ R)
      (h₁.trans (by simp)) (h'.trans (by simp)) rfl, ← Category.assoc]
    refine (between_braidingList_cons (K₁ := L ++ (([a] ++ Y) ++ (X ++ (X' ++ R)))) a (X ++ X') Y
      L R h h' (by simp)).trans ?_
    rw [between_braidingList_append X X' Y (K₁ := K₁) (L ++ [a]) R _ _ (h₁.trans (by simp)),
      Fam.between_congr (braidingOne (hS := hS) a Y).hom.1 rfl (List.append_assoc X X' R),
      Fam.between_congr (braidingList (hS := hS) X' Y).hom.1
        (show L ++ [a] ++ X = L ++ a :: X by simp) rfl]

/-- The crossing of a row with two rows side by side, member by member. -/
theorem between_braidingList_append_right :
    ∀ (X Y Z : List (P × Bool)) {K K₁ K' : List (P × Bool)} (L R : List (P × Bool))
      (h : K = L ++ ((X ++ (Y ++ Z)) ++ R)) (h' : K' = L ++ (((Y ++ Z) ++ X) ++ R))
      (h₁ : K₁ = (L ++ Y) ++ ((X ++ Z) ++ R)),
      (braidingList (hS := hS) X (Y ++ Z)).hom.1.between L R h h' =
        (braidingList (hS := hS) X Y).hom.1.between L (Z ++ R) (h.trans (by simp))
            (h₁.trans (by simp)) ≫
          (braidingList (hS := hS) X Z).hom.1.between (L ++ Y) R h₁ (h'.trans (by simp))
  | [], Y, Z, K, K₁, K', L, R, h, h', h₁ => by
    rw [between_braidingList_nil, between_braidingList_nil, between_braidingList_nil,
      eqToHom_trans]
  | a :: X, Y, Z, K, K₁, K', L, R, h, h', h₁ => by
    rw [between_braidingList_cons (K₁ := (L ++ [a]) ++ ((Y ++ X) ++ (Z ++ R))) a X Y L (Z ++ R)
        (h.trans (by simp)) (h₁.trans (by simp)) (by simp),
      between_braidingList_cons (K₁ := (L ++ Y) ++ (([a] ++ Z) ++ (X ++ R))) a X Z (L ++ Y) R
        h₁ (h'.trans (by simp)) rfl, Category.assoc]
    refine (between_braidingList_cons (K₁ := L ++ (([a] ++ (Y ++ Z)) ++ (X ++ R))) a X (Y ++ Z)
      L R h h' rfl).trans ?_
    rw [between_braidingList_append_right X Y Z (K₁ := (L ++ [a]) ++ ((Y ++ X) ++ (Z ++ R)))
        (L ++ [a]) R _ _ (by simp),
      between_braidingOne_append a Y Z (K₁ := (L ++ Y) ++ (([a] ++ Z) ++ (X ++ R))) L (X ++ R) _ _
        rfl, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact ((Generated.commutes hS (braidingOne (hS := hS) a Y).hom.2
      (braidingList (hS := hS) X Z).hom.2).between_swap (M := []) (by simp) (by simp) (by simp)
      (by simp)).symm

/-- The member of the crossing of one end, as a row, with a row. -/
theorem between_braidingList_one (a : P × Bool) (Y : List (P × Bool)) {K K' : List (P × Bool)}
    (L R : List (P × Bool)) (h : K = L ++ (([a] ++ Y) ++ R)) (h' : K' = L ++ ((Y ++ [a]) ++ R)) :
    (braidingList (hS := hS) [a] Y).hom.1.between L R h h' =
      (braidingOne (hS := hS) a Y).hom.1.between L R h h' := by
  refine (between_braidingList_cons (K₁ := K) a [] Y L R h h' h).trans ?_
  rw [between_braidingList_nil, eqToHom_refl, Category.id_comp]
  rfl

/-- The member of the crossing of a row with no end. -/
theorem between_braidingList_nil_right : ∀ (X : List (P × Bool)) {K K' : List (P × Bool)}
    (L R : List (P × Bool)) (h : K = L ++ ((X ++ []) ++ R)) (h' : K' = L ++ (([] ++ X) ++ R)),
    (braidingList (hS := hS) X []).hom.1.between L R h h' =
      eqToHom (congrArg S.obj (h.trans (by simp [h'])))
  | [], K, K', L, R, h, h' => between_braidingList_nil [] L R h h'
  | a :: X, K, K', L, R, h, h' => by
    rw [between_braidingList_cons (K₁ := L ++ (([a] ++ []) ++ (X ++ R))) a X [] L R h h' rfl,
      between_braidingList_nil_right X, between_braidingOne_nil, eqToHom_trans]

/-- The member of the crossing of an end with two ends. -/
theorem between_braidingOne_pair (a b d : P × Bool) {K K₁ K' : List (P × Bool)}
    (L R : List (P × Bool)) (h : K = L ++ (([a] ++ [b, d]) ++ R))
    (h' : K' = L ++ (([b, d] ++ [a]) ++ R)) (h₁ : K₁ = L ++ ([b, a] ++ ([d] ++ R))) :
    (braidingOne (hS := hS) a [b, d]).hom.1.between L R h h' =
      (S.crossingFam a b).between L ([d] ++ R) (h.trans (by simp)) h₁ ≫
        (S.crossingFam a d).between (L ++ [b]) R (h₁.trans (by simp)) (h'.trans (by simp)) := by
  rw [between_braidingOne_cons (K₁ := K₁) a b [d] L R h h' h₁,
    between_braidingOne_cons (K₁ := K') a d [] (L ++ [b]) R _ _ (h'.trans (by simp)),
    between_braidingOne_nil, eqToHom_refl, Category.comp_id]
  rfl

/-- The member of the crossing of two ends with one. -/
theorem between_braidingList_pair (x y d : P × Bool) {K K₁ K' : List (P × Bool)}
    (L R : List (P × Bool)) (h : K = L ++ (([x, y] ++ [d]) ++ R))
    (h' : K' = L ++ (([d] ++ [x, y]) ++ R)) (h₁ : K₁ = L ++ ([x, d] ++ ([y] ++ R))) :
    (braidingList (hS := hS) [x, y] [d]).hom.1.between L R h h' =
      (S.crossingFam y d).between (L ++ [x]) R (h.trans (by simp)) (h₁.trans (by simp)) ≫
        (S.crossingFam x d).between L ([y] ++ R) h₁ (h'.trans (by simp)) := by
  rw [between_braidingList_cons (K₁ := K₁) x [y] [d] L R h h' (h₁.trans (by simp)),
    between_braidingList_one,
    between_braidingOne_cons (K₁ := K₁) y d [] (L ++ [x]) R _ _ (h₁.trans (by simp)),
    between_braidingOne_nil, eqToHom_refl, Category.comp_id,
    between_braidingOne_cons (K₁ := K') x d [] L ([y] ++ R) _ _ (h'.trans (by simp)),
    between_braidingOne_nil, eqToHom_refl, Category.comp_id]
  rfl

/-- A family slides through the crossing of the end `a` on its left. -/
def SlidesRight (hS : S.IsExchangeable) (a : P × Bool) {Y Y' : List (P × Bool)} (g : S.Fam Y Y') :
    Prop :=
  ∀ (L R K₁ K₂ K₃ K₄ : List (P × Bool)) (h₁ : K₁ = L ++ (([a] ++ Y) ++ R))
    (h₂ : K₂ = L ++ (([a] ++ Y') ++ R)) (h₃ : K₃ = L ++ ((Y ++ [a]) ++ R))
    (h₄ : K₄ = L ++ ((Y' ++ [a]) ++ R)),
    g.between (L ++ [a]) R (h₁.trans (by simp)) (h₂.trans (by simp)) ≫
        (braidingOne (hS := hS) a Y').hom.1.between L R h₂ h₄ =
      (braidingOne (hS := hS) a Y).hom.1.between L R h₁ h₃ ≫
        g.between L ([a] ++ R) (h₃.trans (by simp)) (h₄.trans (by simp))

/-- A family slides through the crossing of the end `a` on its right. -/
def SlidesLeft (hS : S.IsExchangeable) (a : P × Bool) {X X' : List (P × Bool)} (f : S.Fam X X') :
    Prop :=
  ∀ (L R K₁ K₂ K₃ K₄ : List (P × Bool)) (h₁ : K₁ = L ++ ((X ++ [a]) ++ R))
    (h₂ : K₂ = L ++ ((X' ++ [a]) ++ R)) (h₃ : K₃ = L ++ (([a] ++ X) ++ R))
    (h₄ : K₄ = L ++ (([a] ++ X') ++ R)),
    f.between L ([a] ++ R) (h₁.trans (by simp)) (h₂.trans (by simp)) ≫
        (braidingList (hS := hS) X' [a]).hom.1.between L R h₂ h₄ =
      (braidingList (hS := hS) X [a]).hom.1.between L R h₁ h₃ ≫
        f.between (L ++ [a]) R (h₃.trans (by simp)) (h₄.trans (by simp))

/-- An inverse slides as well. -/
theorem SlidesRight.inv {a : P × Bool} {Y Y' : List (P × Bool)} {g : S.Fam Y Y'} {g' : S.Fam Y' Y}
    (hgg' : g.comp g' = Fam.cast rfl) (hg'g : g'.comp g = Fam.cast rfl)
    (hg : SlidesRight hS a g) : SlidesRight hS a g' := by
  intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
  have h := hg L R K₂ K₁ K₄ K₃ h₂ h₁ h₄ h₃
  have e₁ : g'.between (K := K₁) (K' := K₂) (L ++ [a]) R (h₁.trans (by simp)) (h₂.trans (by simp)) ≫
      g.between (K' := K₁) (L ++ [a]) R (h₂.trans (by simp)) (h₁.trans (by simp)) = 𝟙 _ := by
    rw [← Fam.between_comp, hg'g, Fam.between_cast, eqToHom_refl]
  have e₂ : g.between (K := K₄) (K' := K₃) L ([a] ++ R) (h₄.trans (by simp)) (h₃.trans (by simp)) ≫
      g'.between (K' := K₄) L ([a] ++ R) (h₃.trans (by simp)) (h₄.trans (by simp)) = 𝟙 _ := by
    rw [← Fam.between_comp, hgg', Fam.between_cast, eqToHom_refl]
  have := congrArg (fun z => g'.between (K := K₁) (L ++ [a]) R (h₁.trans (by simp)) (h₂.trans
    (by simp)) ≫ z ≫ g'.between (K' := K₄) L ([a] ++ R) (h₃.trans (by simp)) (h₄.trans (by simp))) h
  simp only [Category.assoc, e₂, Category.comp_id] at this
  rw [← Category.assoc (g'.between _ _ _ _) (g.between _ _ _ _), e₁, Category.id_comp] at this
  exact this.symm

/-- An inverse slides as well. -/
theorem SlidesLeft.inv {a : P × Bool} {X X' : List (P × Bool)} {f : S.Fam X X'} {f' : S.Fam X' X}
    (hff' : f.comp f' = Fam.cast rfl) (hf'f : f'.comp f = Fam.cast rfl)
    (hf : SlidesLeft hS a f) : SlidesLeft hS a f' := by
  intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
  have h := hf L R K₂ K₁ K₄ K₃ h₂ h₁ h₄ h₃
  have e₁ : f'.between (K := K₁) (K' := K₂) L ([a] ++ R) (h₁.trans (by simp)) (h₂.trans (by simp)) ≫
      f.between (K' := K₁) L ([a] ++ R) (h₂.trans (by simp)) (h₁.trans (by simp)) = 𝟙 _ := by
    rw [← Fam.between_comp, hf'f, Fam.between_cast, eqToHom_refl]
  have e₂ : f.between (K := K₄) (K' := K₃) (L ++ [a]) R (h₄.trans (by simp)) (h₃.trans (by simp)) ≫
      f'.between (K' := K₄) (L ++ [a]) R (h₃.trans (by simp)) (h₄.trans (by simp)) = 𝟙 _ := by
    rw [← Fam.between_comp, hff', Fam.between_cast, eqToHom_refl]
  have := congrArg (fun z => f'.between (K := K₁) L ([a] ++ R) (h₁.trans (by simp)) (h₂.trans
    (by simp)) ≫ z ≫ f'.between (K' := K₄) (L ++ [a]) R (h₃.trans (by simp)) (h₄.trans (by simp))) h
  simp only [Category.assoc, e₂, Category.comp_id] at this
  rw [← Category.assoc (f'.between _ _ _ _) (f.between _ _ _ _), e₁, Category.id_comp] at this
  exact this.symm

end Crossings

section Moves

variable (hI : S.HasLocalMoves)

include hI

/-- A slice slides through the crossing of an end on its left. -/
theorem slidesRight_of_basic (a : P × Bool) {Y Y' : List (P × Bool)} {g : S.Fam Y Y'}
    (hg : S.Basic g) : SlidesRight hI.exchange a g := by
  intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
  cases hg with
  | crossing b d =>
    rw [between_braidingOne_pair (K₁ := L ++ ([d, a] ++ ([b] ++ R))) a d b L R h₂ h₄ rfl,
      between_braidingOne_pair (K₁ := L ++ ([b, a] ++ ([d] ++ R))) a b d L R h₁ h₃ rfl,
      Category.assoc]
    have h := congrArg (fun f : S.Fam [a, b, d] [d, b, a] =>
      f.between (K := K₁) (K' := K₄) L R (h₁.trans (by simp)) (h₄.trans (by simp)))
      (hI.braid a b d)
    beta_reduce at h
    rw [Fam.between_comp _ _ L R _ (h₂.trans (by simp)) _,
      Fam.between_comp _ _ L R _ ((by simp) : L ++ ([d, a] ++ ([b] ++ R)) = _) _,
      Fam.between_comp _ _ L R _ ((by simp) : L ++ ([b, a] ++ ([d] ++ R)) = _) _,
      Fam.between_comp _ _ L R _ (h₃.trans (by simp)) _] at h
    simpa only [Fam.between_whiskerLeft, Fam.between_whiskerRight] using h
  | cup c e =>
    rw [between_braidingOne_pair (K₁ := L ++ ([(c, !e), a] ++ ([(c, e)] ++ R))) a (c, !e) (c, e)
      L R h₂ h₄ rfl, between_braidingOne_nil]
    obtain rfl : K₁ = K₃ := h₁.trans (by simp [h₃])
    rw [eqToHom_refl, Category.id_comp]
    have h := congrArg (fun f : S.Fam [a] [(c, !e), (c, e), a] =>
      f.between (K := K₁) (K' := K₄) L R (h₁.trans (by simp)) (h₄.trans (by simp)))
      (hI.slide_cup_left a c e)
    beta_reduce at h
    rw [Fam.between_comp _ _ L R _ (h₂.trans (by simp)) _,
      Fam.between_comp _ _ L R _
        ((by simp) : L ++ ([(c, !e), a] ++ ([(c, e)] ++ R)) = _) _] at h
    simpa only [Fam.between_whiskerLeft, Fam.between_whiskerRight] using h
  | cap c e =>
    rw [between_braidingOne_pair (K₁ := L ++ ([(c, !e), a] ++ ([(c, e)] ++ R))) a (c, !e) (c, e)
      L R h₁ h₃ rfl, between_braidingOne_nil]
    obtain rfl : K₂ = K₄ := h₂.trans (by simp [h₄])
    rw [eqToHom_refl, Category.comp_id, Category.assoc]
    have h := congrArg (fun f : S.Fam [a, (c, !e), (c, e)] [a] =>
      f.between (K := K₁) (K' := K₂) L R (h₁.trans (by simp)) (h₂.trans (by simp)))
      (hI.slide_cap_left a c e)
    beta_reduce at h
    rw [Fam.between_comp _ _ L R _
        ((by simp) : L ++ ([(c, !e), a] ++ ([(c, e)] ++ R)) = _) _,
      Fam.between_comp _ _ L R _ (h₃.trans (by simp)) _] at h
    simpa only [Fam.between_whiskerLeft, Fam.between_whiskerRight] using h.symm

/-- A slice slides through the crossing of an end on its right. -/
theorem slidesLeft_of_basic (d : P × Bool) {X X' : List (P × Bool)} {f : S.Fam X X'}
    (hf : S.Basic f) : SlidesLeft hI.exchange d f := by
  intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
  cases hf with
  | crossing a b =>
    rw [between_braidingList_pair (K₁ := L ++ ([b, d] ++ ([a] ++ R))) b a d L R h₂ h₄ rfl,
      between_braidingList_pair (K₁ := L ++ ([a, d] ++ ([b] ++ R))) a b d L R h₁ h₃ rfl,
      Category.assoc]
    have h := congrArg (fun f : S.Fam [a, b, d] [d, b, a] =>
      f.between (K := K₁) (K' := K₄) L R (h₁.trans (by simp)) (h₄.trans (by simp)))
      (hI.braid a b d)
    beta_reduce at h
    rw [Fam.between_comp _ _ L R _ ((by simp) : L ++ ([a, d] ++ ([b] ++ R)) = _) _,
      Fam.between_comp _ _ L R _ (h₃.trans (by simp)) _,
      Fam.between_comp _ _ L R _ (h₂.trans (by simp)) _,
      Fam.between_comp _ _ L R _ ((by simp) : L ++ ([b, d] ++ ([a] ++ R)) = _) _] at h
    simpa only [Fam.between_whiskerLeft, Fam.between_whiskerRight] using h.symm
  | cup c e =>
    rw [between_braidingList_pair (K₁ := L ++ ([(c, !e), d] ++ ([(c, e)] ++ R))) (c, !e) (c, e) d
      L R h₂ h₄ rfl, between_braidingList_nil]
    obtain rfl : K₁ = K₃ := h₁.trans (by simp [h₃])
    rw [eqToHom_refl, Category.id_comp]
    have h := congrArg (fun f : S.Fam [d] [d, (c, !e), (c, e)] =>
      f.between (K := K₁) (K' := K₄) L R (h₁.trans (by simp)) (h₄.trans (by simp)))
      (hI.slide_cup_right d c e)
    beta_reduce at h
    rw [Fam.between_comp _ _ L R _ (h₂.trans (by simp)) _,
      Fam.between_comp _ _ L R _
        ((by simp) : L ++ ([(c, !e), d] ++ ([(c, e)] ++ R)) = _) _] at h
    simpa only [Fam.between_whiskerLeft, Fam.between_whiskerRight] using h
  | cap c e =>
    rw [between_braidingList_pair (K₁ := L ++ ([(c, !e), d] ++ ([(c, e)] ++ R))) (c, !e) (c, e) d
      L R h₁ h₃ rfl, between_braidingList_nil]
    obtain rfl : K₂ = K₄ := h₂.trans (by simp [h₄])
    rw [eqToHom_refl, Category.comp_id, Category.assoc]
    have h := congrArg (fun f : S.Fam [(c, !e), (c, e), d] [d] =>
      f.between (K := K₁) (K' := K₂) L R (h₁.trans (by simp)) (h₂.trans (by simp)))
      (hI.slide_cap_right d c e)
    beta_reduce at h
    rw [Fam.between_comp _ _ L R _
        ((by simp) : L ++ ([(c, !e), d] ++ ([(c, e)] ++ R)) = _) _,
      Fam.between_comp _ _ L R _ (h₃.trans (by simp)) _] at h
    simpa only [Fam.between_whiskerLeft, Fam.between_whiskerRight] using h.symm

/-- Every generated family slides through the crossing of an end on its left. -/
theorem slidesRight (a : P × Bool) {Y Y' : List (P × Bool)} {g : S.Fam Y Y'}
    (hg : S.Generated g) : SlidesRight hI.exchange a g := by
  induction hg with
  | @cast Y Y' e =>
    intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
    subst e
    obtain rfl : K₂ = K₁ := h₂.trans h₁.symm
    obtain rfl : K₄ = K₃ := h₄.trans h₃.symm
    simp [Fam.between_cast]
  | basic hg => exact slidesRight_of_basic hI a hg
  | crossingInv b d =>
    exact (slidesRight_of_basic hI a (.crossing b d)).inv (S.crossingFam_comp_inv b d)
      (S.crossingInvFam_comp b d)
  | @comp Y Y₁ Y' f g _ _ ihf ihg =>
    intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
    rw [Fam.between_comp f g (L ++ [a]) R _ ((by simp) : L ++ (([a] ++ Y₁) ++ R) = _) _,
      Fam.between_comp f g L ([a] ++ R) _ ((by simp) : L ++ ((Y₁ ++ [a]) ++ R) = _) _,
      Category.assoc, ihg L R _ K₂ _ K₄ rfl h₂ rfl h₄, ← Category.assoc,
      ihf L R K₁ _ K₃ _ h₁ rfl h₃ rfl, Category.assoc]
  | @whiskerLeft Y Y' A f hf ih =>
    intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
    rw [between_braidingOne_append (K₁ := (L ++ A) ++ (([a] ++ Y') ++ R)) a A Y' L R h₂ h₄ rfl,
      between_braidingOne_append (K₁ := (L ++ A) ++ (([a] ++ Y) ++ R)) a A Y L R h₁ h₃ rfl,
      Fam.between_whiskerLeft, Fam.between_whiskerLeft, Category.assoc,
      ← ih (L ++ A) R _ ((L ++ A) ++ (([a] ++ Y') ++ R)) K₃ K₄ rfl rfl (h₃.trans (by simp))
        (h₄.trans (by simp)), ← Category.assoc, ← Category.assoc]
    congr 1
    exact ((Generated.commutes hI.exchange (braidingOne (hS := hI.exchange) a A).hom.2
      hf).between_swap (M := []) (by simp) (by simp) (by simp) (by simp)).symm
  | @whiskerRight Y Y' f hf A ih =>
    intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
    rw [between_braidingOne_append (K₁ := (L ++ Y') ++ (([a] ++ A) ++ R)) a Y' A L R h₂ h₄ rfl,
      between_braidingOne_append (K₁ := (L ++ Y) ++ (([a] ++ A) ++ R)) a Y A L R h₁ h₃ rfl,
      Fam.between_whiskerRight, Fam.between_whiskerRight, Category.assoc, ← Category.assoc,
      ih L (A ++ R) K₁ K₂ ((L ++ Y) ++ (([a] ++ A) ++ R)) _ (h₁.trans (by simp))
        (h₂.trans (by simp)) (by simp) (by simp), Category.assoc]
    congr 1
    exact (Generated.commutes hI.exchange hf
      (braidingOne (hS := hI.exchange) a A).hom.2).between_swap (M := []) (by simp) (by simp)
      (by simp) (by simp)

/-- Every generated family slides through the crossing of an end on its right. -/
theorem slidesLeft (a : P × Bool) {X X' : List (P × Bool)} {f : S.Fam X X'}
    (hf : S.Generated f) : SlidesLeft hI.exchange a f := by
  induction hf with
  | @cast X X' e =>
    intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
    subst e
    obtain rfl : K₂ = K₁ := h₂.trans h₁.symm
    obtain rfl : K₄ = K₃ := h₄.trans h₃.symm
    simp [Fam.between_cast]
  | basic hf => exact slidesLeft_of_basic hI a hf
  | crossingInv b d =>
    exact (slidesLeft_of_basic hI a (.crossing b d)).inv (S.crossingFam_comp_inv b d)
      (S.crossingInvFam_comp b d)
  | @comp X X₁ X' f g _ _ ihf ihg =>
    intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
    rw [Fam.between_comp f g L ([a] ++ R) _ ((by simp) : L ++ ((X₁ ++ [a]) ++ R) = _) _,
      Fam.between_comp f g (L ++ [a]) R _ ((by simp) : L ++ (([a] ++ X₁) ++ R) = _) _,
      Category.assoc, ihg L R _ K₂ _ K₄ rfl h₂ rfl h₄, ← Category.assoc,
      ihf L R K₁ _ K₃ _ h₁ rfl h₃ rfl, Category.assoc]
  | @whiskerLeft X X' A f hf ih =>
    intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
    rw [between_braidingList_append (K₁ := (L ++ A) ++ (([a] ++ X') ++ R)) A X' [a] L R h₂ h₄ rfl,
      between_braidingList_append (K₁ := (L ++ A) ++ (([a] ++ X) ++ R)) A X [a] L R h₁ h₃ rfl,
      Fam.between_whiskerLeft, Fam.between_whiskerLeft, Category.assoc, ← Category.assoc,
      ih (L ++ A) R K₁ K₂ ((L ++ A) ++ (([a] ++ X) ++ R)) _ (h₁.trans (by simp))
        (h₂.trans (by simp)) rfl rfl, Category.assoc]
    congr 1
    exact ((Generated.commutes hI.exchange (braidingList (hS := hI.exchange) A [a]).hom.2
      hf).between_swap (M := []) (by simp) (by simp) (by simp) (by simp)).symm
  | @whiskerRight X X' f hf A ih =>
    intro L R K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄
    rw [between_braidingList_append (K₁ := (L ++ X') ++ (([a] ++ A) ++ R)) X' A [a] L R h₂ h₄ rfl,
      between_braidingList_append (K₁ := (L ++ X) ++ (([a] ++ A) ++ R)) X A [a] L R h₁ h₃ rfl,
      Fam.between_whiskerRight, Fam.between_whiskerRight, Category.assoc,
      ← ih L (A ++ R) _ ((L ++ X') ++ (([a] ++ A) ++ R)) K₃ K₄ (by simp) (by simp)
        (h₃.trans (by simp)) (h₄.trans (by simp)), ← Category.assoc, ← Category.assoc]
    congr 1
    exact (Generated.commutes hI.exchange hf
      (braidingList (hS := hI.exchange) A [a]).hom.2).between_swap (M := []) (by simp) (by simp)
      (by simp) (by simp)

/-- Every generated family slides through the crossing of a row on its left. -/
theorem between_braidingList_natural_right :
    ∀ (X : List (P × Bool)) {Y Y' : List (P × Bool)} (g : S.Fam Y Y'), S.Generated g →
      ∀ (L R K₁ K₂ K₃ K₄ : List (P × Bool)) (h₁ : K₁ = L ++ ((X ++ Y) ++ R))
        (h₂ : K₂ = L ++ ((X ++ Y') ++ R)) (h₃ : K₃ = L ++ ((Y ++ X) ++ R))
        (h₄ : K₄ = L ++ ((Y' ++ X) ++ R)),
        g.between (L ++ X) R (h₁.trans (by simp)) (h₂.trans (by simp)) ≫
            (braidingList (hS := hI.exchange) X Y').hom.1.between L R h₂ h₄ =
          (braidingList (hS := hI.exchange) X Y).hom.1.between L R h₁ h₃ ≫
            g.between L (X ++ R) (h₃.trans (by simp)) (h₄.trans (by simp))
  | [], Y, Y', g, _, L, R, K₁, K₂, K₃, K₄, h₁, h₂, h₃, h₄ => by
    obtain rfl : K₁ = K₃ := h₁.trans (by simp [h₃])
    obtain rfl : K₂ = K₄ := h₂.trans (by simp [h₄])
    rw [between_braidingList_nil, between_braidingList_nil, eqToHom_refl, eqToHom_refl,
      Category.comp_id, Category.id_comp, Fam.between_congr g (List.append_nil L) rfl]
    rfl
  | x :: X, Y, Y', g, hg, L, R, K₁, K₂, K₃, K₄, h₁, h₂, h₃, h₄ => by
    rw [between_braidingList_cons (K₁ := L ++ (([x] ++ Y') ++ (X ++ R))) x X Y' L R h₂ h₄ rfl,
      between_braidingList_cons (K₁ := L ++ (([x] ++ Y) ++ (X ++ R))) x X Y L R h₁ h₃ rfl,
      Fam.between_congr g (show L ++ x :: X = L ++ [x] ++ X by simp) rfl, ← Category.assoc,
      between_braidingList_natural_right X g hg (L ++ [x]) R K₁ K₂
        (L ++ (([x] ++ Y) ++ (X ++ R))) _ (h₁.trans (by simp)) (h₂.trans (by simp)) (by simp)
        (by simp), Category.assoc, Category.assoc]
    congr 1
    exact slidesRight hI x hg L (X ++ R) _ _ K₃ K₄ rfl rfl (h₃.trans (by simp))
      (h₄.trans (by simp))

/-- Every generated family slides through the crossing of a row on its right. -/
theorem between_braidingList_natural_left :
    ∀ (Z : List (P × Bool)) {X X' : List (P × Bool)} (f : S.Fam X X'), S.Generated f →
      ∀ (L R K₁ K₂ K₃ K₄ : List (P × Bool)) (h₁ : K₁ = L ++ ((X ++ Z) ++ R))
        (h₂ : K₂ = L ++ ((X' ++ Z) ++ R)) (h₃ : K₃ = L ++ ((Z ++ X) ++ R))
        (h₄ : K₄ = L ++ ((Z ++ X') ++ R)),
        f.between L (Z ++ R) (h₁.trans (by simp)) (h₂.trans (by simp)) ≫
            (braidingList (hS := hI.exchange) X' Z).hom.1.between L R h₂ h₄ =
          (braidingList (hS := hI.exchange) X Z).hom.1.between L R h₁ h₃ ≫
            f.between (L ++ Z) R (h₃.trans (by simp)) (h₄.trans (by simp))
  | [], X, X', f, _, L, R, K₁, K₂, K₃, K₄, h₁, h₂, h₃, h₄ => by
    obtain rfl : K₁ = K₃ := h₁.trans (by simp [h₃])
    obtain rfl : K₂ = K₄ := h₂.trans (by simp [h₄])
    rw [between_braidingList_nil_right, between_braidingList_nil_right, eqToHom_refl,
      eqToHom_refl, Category.comp_id, Category.id_comp,
      Fam.between_congr f (List.append_nil L) rfl]
    rfl
  | z :: Z, X, X', f, hf, L, R, K₁, K₂, K₃, K₄, h₁, h₂, h₃, h₄ => by
    refine (congrArg (_ ≫ ·) (between_braidingList_append_right
      (K₁ := (L ++ [z]) ++ ((X' ++ Z) ++ R)) X' [z] Z L R h₂ h₄ rfl)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (between_braidingList_append_right
        (K₁ := (L ++ [z]) ++ ((X ++ Z) ++ R)) X [z] Z L R h₁ h₃ rfl)).symm)
    rw [Fam.between_congr f rfl (show z :: Z ++ R = [z] ++ (Z ++ R) from rfl), ← Category.assoc,
      slidesLeft hI z hf L (Z ++ R) K₁ K₂ ((L ++ [z]) ++ ((X ++ Z) ++ R)) _ (h₁.trans (by simp))
        (h₂.trans (by simp)) (by simp) (by simp), Category.assoc, Category.assoc]
    congr 1
    rw [between_braidingList_natural_left Z f hf (L ++ [z]) R _ _ K₃ K₄ rfl rfl
        (h₃.trans (by simp)) (h₄.trans (by simp)),
      Fam.between_congr f (show (L ++ [z]) ++ Z = L ++ z :: Z by simp) rfl]

/-- **The category of slices with local moves is braided.** -/
@[instance_reducible]
def braidedCategory : BraidedCategory (SliceRow S hI.exchange) where
  braiding := braiding
  braiding_naturality_right X Y Z g := hom_ext fun L R K K' h h' => by
    rw [between_comp (X ◁ g) (braiding X Z).hom L R h
        (rfl : L ++ ((X.ends ++ Z.ends) ++ R) = _) h',
      between_comp (braiding X Y).hom (g ▷ X) L R h
        (rfl : L ++ ((Y.ends ++ X.ends) ++ R) = _) h',
      between_whiskerLeft, between_whiskerRight]
    exact between_braidingList_natural_right hI X.ends g.1 g.2 L R K _ _ K' h rfl rfl h'
  braiding_naturality_left {X Y} f Z := hom_ext fun L R K K' h h' => by
    rw [between_comp (f ▷ Z) (braiding Y Z).hom L R h
        (rfl : L ++ ((Y.ends ++ Z.ends) ++ R) = _) h',
      between_comp (braiding X Z).hom (Z ◁ f) L R h
        (rfl : L ++ ((Z.ends ++ X.ends) ++ R) = _) h',
      between_whiskerLeft, between_whiskerRight]
    exact between_braidingList_natural_left hI Z.ends f.1 f.2 L R K _ _ K' h rfl rfl h'
  hexagon_forward X Y Z := hom_ext fun L R K K' h h' => by
    rw [between_comp _ _ L R h
        ((h.trans (by simp)) : K = L ++ ((X.ends ++ (Y.ends ++ Z.ends)) ++ R)) h',
      between_comp _ _ L R _
        ((h'.trans (by simp)) : K' = L ++ (((Y.ends ++ Z.ends) ++ X.ends) ++ R)) h',
      between_comp _ _ L R h (rfl : L ++ (((Y.ends ++ X.ends) ++ Z.ends) ++ R) = _) h',
      between_comp _ _ L R rfl
        ((by simp) : L ++ (((Y.ends ++ X.ends) ++ Z.ends) ++ R) =
          L ++ ((Y.ends ++ (X.ends ++ Z.ends)) ++ R)) h',
      between_whiskerLeft, between_whiskerRight]
    simp only [MonoidalCategoryStruct.associator, between_castIso_hom, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    exact between_braidingList_append_right X.ends Y.ends Z.ends L R (h.trans (by simp))
      (h'.trans (by simp)) (by simp)
  hexagon_reverse X Y Z := hom_ext fun L R K K' h h' => by
    rw [between_comp _ _ L R h
        ((h.trans (by simp)) : K = L ++ (((X.ends ++ Y.ends) ++ Z.ends) ++ R)) h',
      between_comp _ _ L R _
        ((h'.trans (by simp)) : K' = L ++ ((Z.ends ++ (X.ends ++ Y.ends)) ++ R)) h',
      between_comp _ _ L R h (rfl : L ++ ((X.ends ++ (Z.ends ++ Y.ends)) ++ R) = _) h',
      between_comp _ _ L R rfl
        ((by simp) : L ++ ((X.ends ++ (Z.ends ++ Y.ends)) ++ R) =
          L ++ (((X.ends ++ Z.ends) ++ Y.ends) ++ R)) h',
      between_whiskerLeft, between_whiskerRight]
    simp only [MonoidalCategoryStruct.associator, between_castIso_inv, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    exact between_braidingList_append X.ends Y.ends Z.ends L R (h.trans (by simp))
      (h'.trans (by simp)) (by simp)

end Moves

/-- The braiding, when the local moves are a standing fact. -/
instance instBraidedCategory [hI : Fact S.HasLocalMoves] {hS : S.IsExchangeable} :
    BraidedCategory (SliceRow S hS) :=
  braidedCategory hI.out

end SliceRow

end FloerLinks.Webster.SliceValues
