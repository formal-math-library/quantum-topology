import Canon.Lemmas.BordismPresentation.StringNet.Normal.SquareGlue
import Canon.Lemmas.BordismPresentation.StringNet.Words.BendRight
import Canon.TensorCat.TubeCategory

/-!
# The morphism in a rectangle

A rectangle with legs on its four sides has a value, and this value is the same as a morphism from
the line on its left and the line above to the line below and the line on its right. For two
rectangles side by side, or one above the other, the two morphisms act one after the other. If the
left and the right side carry the same line, they may be glued, and the morphism becomes a cut net
on the annulus.

## Main definitions and results

* `FurtherTheorems.AnnularNets.squareVal`, `FurtherTheorems.AnnularNets.squareHom`: the value of a
  rectangle with a given morphism, and the morphism of a rectangle with a given value.
* `FurtherTheorems.AnnularNets.squareHom_hGlue`, `FurtherTheorems.AnnularNets.squareHom_vGlue`: two
  rectangles.
* `FurtherTheorems.AnnularNets.cutClass`: the net on the annulus of a rectangle.
* `FurtherTheorems.AnnularNets.cutClass_slide`, `FurtherTheorems.AnnularNets.cutClass_vGlue`: sliding a
  column across the radius, and stacking.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Autonomous
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

section Letter

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {L L' X Y : List ι}

/-- A morphism on the first part of a word, as a whiskered morphism. -/
theorem inWord_nil_left (V : List ι) (h : L = [] ++ (X ++ V)) (h' : L' = [] ++ (Y ++ V))
    (f : listObj o X ⟶ listObj o Y) :
    inWord [] V h h' f = (castIso o h).hom ≫ ((appIso o X V).hom ≫ f ▷ listObj o V ≫
      (appIso o Y V).inv) ≫ (castIso o h'.symm).hom := by
  rw [inWord, onRight_nil]
  rfl

/-- A morphism on the last part of a word, as a whiskered morphism. -/
theorem inWord_nil_right (U : List ι) (h : L = U ++ (X ++ [])) (h' : L' = U ++ (Y ++ []))
    (f : listObj o X ⟶ listObj o Y) :
    inWord U [] h h' f = (castIso o (show L = U ++ X by simp [h])).hom ≫
      ((appIso o U X).hom ≫ listObj o U ◁ f ≫ (appIso o U Y).inv) ≫
        (castIso o (show U ++ Y = L' by simp [h'])).hom := by
  rw [inWord, onLeft_nil, onRight_comp, onRight_comp, onRight_castIso, onRight_castIso, onRight]
  simp only [Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans]

/-- Two ways to split a word in three, from the left one to the right one. -/
@[reassoc]
theorem appIso_inv_comp_hom (X Y Z : List ι) (h : (X ++ Y) ++ Z = X ++ (Y ++ Z)) :
    (appIso o (X ++ Y) Z).inv ≫ (castIso o h).hom ≫ (appIso o X (Y ++ Z)).hom =
      (appIso o X Y).hom ▷ listObj o Z ≫ (α_ _ _ _).hom ≫ listObj o X ◁ (appIso o Y Z).inv := by
  rw [Iso.inv_comp_eq, ← cancel_mono (listObj o X ◁ (appIso o Y Z).hom)]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]
  exact (appIso_assoc o X Y Z).symm

/-- Two ways to split a word in three, from the right one to the left one. -/
@[reassoc]
theorem appIso_inv_comp_hom' (X Y Z : List ι) (h : X ++ (Y ++ Z) = (X ++ Y) ++ Z) :
    (appIso o X (Y ++ Z)).inv ≫ (castIso o h).hom ≫ (appIso o (X ++ Y) Z).hom =
      listObj o X ◁ (appIso o Y Z).hom ≫ (α_ _ _ _).inv ≫ (appIso o X Y).inv ▷ listObj o Z := by
  have e := appIso_inv_comp_hom (o := o) X Y Z h.symm
  rw [← cancel_epi ((appIso o (X ++ Y) Z).inv ≫ (castIso o h.symm).hom ≫
    (appIso o X (Y ++ Z)).hom)]
  conv_rhs => rw [e]
  simp

/-- A morphism between two words, each cut in two. -/
def splitHom (X V W Y : List ι) (f : listObj o (X ++ V) ⟶ listObj o (W ++ Y)) :
    listObj o X ⊗ listObj o V ⟶ listObj o W ⊗ listObj o Y :=
  (appIso o X V).inv ≫ f ≫ (appIso o W Y).hom

/-- A morphism on the left followed by one on the right. -/
theorem splitHom_left_right {X M Y V₁ V₂ W₁ W₂ N : List ι}
    (k : X ++ (V₁ ++ V₂) = [] ++ ((X ++ V₁) ++ V₂)) (k' : N = [] ++ ((W₁ ++ M) ++ V₂))
    (m : N = W₁ ++ ((M ++ V₂) ++ [])) (m' : (W₁ ++ W₂) ++ Y = W₁ ++ ((W₂ ++ Y) ++ []))
    (f₁ : listObj o (X ++ V₁) ⟶ listObj o (W₁ ++ M))
    (f₂ : listObj o (M ++ V₂) ⟶ listObj o (W₂ ++ Y)) :
    splitHom X (V₁ ++ V₂) (W₁ ++ W₂) Y (inWord [] V₂ k k' f₁ ≫ inWord W₁ [] m m' f₂) =
      listObj o X ◁ (appIso o V₁ V₂).hom ≫ ((α_ _ _ _).inv ≫ splitHom X V₁ W₁ M f₁ ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ splitHom M V₂ W₂ Y f₂ ≫ (α_ _ _ _).inv) ≫
          (appIso o W₁ W₂).inv ▷ listObj o Y := by
  rw [splitHom, inWord_nil_left, inWord_nil_right]
  simp only [Category.assoc, castIso_hom_trans_assoc]
  rw [appIso_inv_comp_hom'_assoc, appIso_inv_comp_hom_assoc, appIso_inv_comp_hom']
  simp only [splitHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A morphism on the right followed by one on the left. -/
theorem splitHom_right_left {M V W X₁ X₂ Y₁ Y₂ N : List ι}
    (k : (X₁ ++ X₂) ++ V = X₁ ++ ((X₂ ++ V) ++ [])) (k' : N = X₁ ++ ((M ++ Y₂) ++ []))
    (m : N = [] ++ ((X₁ ++ M) ++ Y₂)) (m' : W ++ (Y₁ ++ Y₂) = [] ++ ((W ++ Y₁) ++ Y₂))
    (f₁ : listObj o (X₁ ++ M) ⟶ listObj o (W ++ Y₁))
    (f₂ : listObj o (X₂ ++ V) ⟶ listObj o (M ++ Y₂)) :
    splitHom (X₁ ++ X₂) V W (Y₁ ++ Y₂) (inWord X₁ [] k k' f₂ ≫ inWord [] Y₂ m m' f₁) =
      (appIso o X₁ X₂).hom ▷ listObj o V ≫ ((α_ _ _ _).hom ≫ _ ◁ splitHom X₂ V M Y₂ f₂ ≫
        (α_ _ _ _).inv ≫ splitHom X₁ M W Y₁ f₁ ▷ _ ≫ (α_ _ _ _).hom) ≫
          listObj o W ◁ (appIso o Y₁ Y₂).inv := by
  rw [splitHom, inWord_nil_left, inWord_nil_right]
  simp only [Category.assoc, castIso_hom_trans_assoc]
  rw [appIso_inv_comp_hom_assoc, appIso_inv_comp_hom'_assoc, appIso_inv_comp_hom]
  simp only [splitHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Letter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The line seen from the other side twice. -/
theorem revFlip_oppositeLine (X : List (C × Bool)) : X = revFlip opposite (oppositeLine X) :=
  (revFlip_revFlip opposite_opposite X).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A concatenation seen from the other side. -/
theorem oppositeLine_append (X Y : List (C × Bool)) :
    oppositeLine (X ++ Y) = oppositeLine Y ++ oppositeLine X := by
  simp

/-- The value of a rectangle with the morphism `f` from the line `X` on its left and the line `V`
above to the line `W` below and the line `Y` on its right: parallel strands followed by `f`. -/
def squareVal (X V W Y : List (C × Bool)) {L : List (C × Bool)}
    (h : L = (W ++ Y) ++ oppositeLine (X ++ V)) (f : lineObj (X ++ V) ⟶ lineObj (W ++ Y)) :
    𝟙_ C ⟶ lineObj L :=
  linePairing.unbendRight (oppositeLine (X ++ V)) (revFlip_oppositeLine _) h f

/-- The morphism of a rectangle with the value `c`, from the line `X` on its left and the line `V`
above to the line `W` below and the line `Y` on its right. -/
def squareHom (X V W Y : List (C × Bool)) {L : List (C × Bool)}
    (h : L = (W ++ Y) ++ oppositeLine (X ++ V)) (c : 𝟙_ C ⟶ lineObj L) :
    lineObj (X ++ V) ⟶ lineObj (W ++ Y) :=
  linePairing.bendRight (W ++ Y) (oppositeLine (X ++ V)) (revFlip_oppositeLine _) h c

section

variable {X V W Y L : List (C × Bool)} (h : L = (W ++ Y) ++ oppositeLine (X ++ V))

@[simp]
theorem squareHom_squareVal (f : lineObj (X ++ V) ⟶ lineObj (W ++ Y)) :
    squareHom X V W Y h (squareVal X V W Y h f) = f :=
  linePairing.bendRight_unbendRight _ h f

@[simp]
theorem squareVal_squareHom (c : 𝟙_ C ⟶ lineObj L) :
    squareVal X V W Y h (squareHom X V W Y h c) = c :=
  linePairing.unbendRight_bendRight _ h c

theorem squareHom_injective :
    Function.Injective (squareHom X V W Y h : (𝟙_ C ⟶ lineObj L) → _) :=
  Function.LeftInverse.injective (squareVal_squareHom h)

/-- The morphism of a rectangle along equal lines. -/
theorem squareHom_eq {Z : List (C × Bool)} (eZ : Z = oppositeLine (X ++ V))
    (hA : X ++ V = revFlip opposite Z) (h' : L = (W ++ Y) ++ Z) (c : 𝟙_ C ⟶ lineObj L) :
    squareHom X V W Y h c = linePairing.bendRight (W ++ Y) Z hA h' c := by
  subst eZ
  rfl

/-- Parallel strands. -/
theorem squareVal_castIso (e : X ++ V = W ++ Y)
    (k : revFlip opposite (oppositeLine (X ++ V)) ++ oppositeLine (X ++ V) = L) :
    squareVal X V W Y h (castIso lineLetter e).hom =
      linePairing.cup (oppositeLine (X ++ V)) ≫ castLine k := by
  refine squareHom_injective h ?_
  have key := linePairing.bendRight_cup (revFlip_oppositeLine (X ++ V)) (by rw [h, e]) k
  rw [squareHom_squareVal, squareHom, linePairing.bendRight_congr e.symm rfl rfl _ _
    (revFlip_oppositeLine _) (by rw [h, e])]
  refine Eq.trans ?_ (congrArg (fun f => _ ≫ f ≫ _) key).symm
  simp

end

variable {b₁ b₂ r t₁ t₂ l M M' b t r₁ r₂ l₁ l₂ : List (C × Bool)}

/-- Two rectangles side by side: the left one acts first, then the right one. -/
theorem squareHom_hGlue (eM : M' = oppositeLine M) {X V₁ V₂ N : List (C × Bool)}
    (h₁ : b₁ ++ (M ++ (t₁ ++ l)) = (b₁ ++ M) ++ oppositeLine (X ++ V₁))
    (h₂ : b₂ ++ (r ++ (t₂ ++ M')) = (b₂ ++ r) ++ oppositeLine (M ++ V₂))
    (h : (b₁ ++ b₂) ++ (r ++ ((t₂ ++ t₁) ++ l)) =
      ((b₁ ++ b₂) ++ r) ++ oppositeLine (X ++ (V₁ ++ V₂)))
    (k : X ++ (V₁ ++ V₂) = [] ++ ((X ++ V₁) ++ V₂)) (k' : N = [] ++ ((b₁ ++ M) ++ V₂))
    (m : N = b₁ ++ ((M ++ V₂) ++ [])) (m' : (b₁ ++ b₂) ++ r = b₁ ++ ((b₂ ++ r) ++ []))
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (M ++ (t₁ ++ l)))) (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ M')))) :
    squareHom X (V₁ ++ V₂) (b₁ ++ b₂) r h (hGlue eM c₁ c₂) =
      inWord (o := lineLetter) [] V₂ k k' (squareHom X V₁ b₁ M h₁ c₁) ≫
        inWord (o := lineLetter) b₁ [] m m' (squareHom M V₂ b₂ r h₂ c₂) := by
  have eM' : oppositeLine M' = M := by rw [eM]; exact (revFlip_oppositeLine M).symm
  obtain rfl : t₂ = oppositeLine V₂ := by
    rw [← List.append_assoc b₂, oppositeLine_append, ← eM] at h₂
    exact List.append_cancel_right (List.append_cancel_left h₂)
  have e₁ : t₁ ++ l = oppositeLine (X ++ V₁) := by
    rw [← List.append_assoc b₁] at h₁
    exact List.append_cancel_left h₁
  have e₁' : X ++ V₁ = revFlip opposite (t₁ ++ l) := by rw [e₁]; exact revFlip_oppositeLine _
  have e₂ : M ++ V₂ = revFlip opposite (oppositeLine V₂ ++ M') := by
    rw [eM, ← oppositeLine_append]; exact revFlip_oppositeLine _
  rw [squareHom, hGlue, linePairing.bendRight_congr (B' := b₁ ++ (b₂ ++ r))
    (Z' := oppositeLine V₂ ++ (t₁ ++ l)) (A' := (X ++ V₁) ++ V₂) (by simp)
      (by rw [e₁]; simp) (by simp) _ _
        (by rw [e₁, ← oppositeLine_append]; exact revFlip_oppositeLine _) (by simp),
    linePairing.bend_turn_eq_bendRight linePairing_isCyclic eM _ _ _
      (show M = revFlip opposite M' from eM'.symm),
    linePairing.bendRight_glue_right (N := N) _ _ (by simp) _ _ _ _ e₁' (by simp) e₂ (by simp)
      (revFlip_oppositeLine _) (by simp) (by simp [k']) (by simp [m]) (by simp),
    squareHom_eq h₁ e₁ e₁' (by simp),
    squareHom_eq h₂ (by rw [oppositeLine_append, eM]) e₂ (by simp), Category.assoc,
    inWord_comp_castIso, ← Category.assoc, castIso_comp_inWord]

/-- Two rectangles one above the other: the upper one acts first, then the lower one. -/
theorem squareHom_vGlue (eM : M' = oppositeLine M) {X₁ X₂ V N : List (C × Bool)}
    (h₁ : b ++ (r₁ ++ (M ++ l₁)) = (b ++ r₁) ++ oppositeLine (X₁ ++ M'))
    (h₂ : M' ++ (r₂ ++ (t ++ l₂)) = (M' ++ r₂) ++ oppositeLine (X₂ ++ V))
    (h : b ++ ((r₁ ++ r₂) ++ (t ++ (l₂ ++ l₁))) =
      (b ++ (r₁ ++ r₂)) ++ oppositeLine ((X₁ ++ X₂) ++ V))
    (k : (X₁ ++ X₂) ++ V = X₁ ++ ((X₂ ++ V) ++ [])) (k' : N = X₁ ++ ((M' ++ r₂) ++ []))
    (m : N = [] ++ ((X₁ ++ M') ++ r₂)) (m' : b ++ (r₁ ++ r₂) = [] ++ ((b ++ r₁) ++ r₂))
    (c₁ : 𝟙_ C ⟶ lineObj (b ++ (r₁ ++ (M ++ l₁)))) (c₂ : 𝟙_ C ⟶ lineObj (M' ++ (r₂ ++ (t ++ l₂)))) :
    squareHom (X₁ ++ X₂) V b (r₁ ++ r₂) h (vGlue eM c₁ c₂) =
      inWord (o := lineLetter) X₁ [] k k' (squareHom X₂ V M' r₂ h₂ c₂) ≫
        inWord (o := lineLetter) [] r₂ m m' (squareHom X₁ M' b r₁ h₁ c₁) := by
  have eM' : oppositeLine M' = M := by rw [eM]; exact (revFlip_oppositeLine M).symm
  obtain rfl : l₁ = oppositeLine X₁ := by
    rw [← List.append_assoc b, oppositeLine_append, eM'] at h₁
    exact List.append_cancel_left (List.append_cancel_left h₁)
  have e₂ : t ++ l₂ = oppositeLine (X₂ ++ V) := by
    rw [← List.append_assoc M'] at h₂
    exact List.append_cancel_left h₂
  have e₁' : X₁ ++ M' = revFlip opposite (M ++ oppositeLine X₁) := by
    rw [← eM', ← oppositeLine_append]; exact revFlip_oppositeLine _
  have e₂' : X₂ ++ V = revFlip opposite (t ++ l₂) := by rw [e₂]; exact revFlip_oppositeLine _
  rw [squareHom, vGlue, linePairing.bendRight_congr (B' := (b ++ r₁) ++ r₂)
    (Z' := (t ++ l₂) ++ oppositeLine X₁) (A' := X₁ ++ (X₂ ++ V)) (by simp)
      (by rw [e₂]; simp) (by simp) _ _
        (by rw [e₂, ← oppositeLine_append]; exact revFlip_oppositeLine _) (by simp),
    linePairing.bendRight_glue_left (B := b ++ r₁) (N := N) _ _ _ _ _ e₁' e₂' eM (by simp)
      (revFlip_oppositeLine _) (by simp) (by simp [k']) (by simp [m]) rfl,
    squareHom_eq h₂ e₂ e₂' (by simp),
    squareHom_eq h₁ (by rw [oppositeLine_append, eM']) e₁' (by simp), Category.assoc,
    inWord_comp_castIso, ← Category.assoc, castIso_comp_inWord]

/-- The morphism of a rectangle for equal lines. -/
theorem splitHom_squareHom_congr {X V V' W W' Y L : List (C × Bool)} (eV : V = V') (eW : W = W')
    (h : L = (W ++ Y) ++ oppositeLine (X ++ V)) (h' : L = (W' ++ Y) ++ oppositeLine (X ++ V'))
    (c : 𝟙_ C ⟶ lineObj L) :
    splitHom X V W Y (squareHom X V W Y h c) = lineObj X ◁ (castIso lineLetter eV).hom ≫
      splitHom X V' W' Y (squareHom X V' W' Y h' c) ≫
        (castIso lineLetter eW.symm).hom ▷ lineObj Y := by
  subst eV eW
  simp

section Slide

variable {r₀ l₀ V : List (C × Bool)}
  (h₀ : ([] : List (C × Bool)) ++ (r₀ ++ ([] ++ l₀)) = ([] ++ r₀) ++ oppositeLine (r ++ []))
  (hc : b ++ (r ++ (t ++ l)) = (b ++ r) ++ oppositeLine (r₀ ++ V))
  (c₀ : 𝟙_ C ⟶ lineObj ([] ++ (r₀ ++ ([] ++ l₀)))) (c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l))))

/-- The morphism of a rectangle without legs below and above, from the line on its left to the line
on its right. -/
def strandsHom : lineObj r ⟶ lineObj r₀ :=
  (ρ_ (lineObj r)).inv ≫ splitHom r [] [] r₀ (squareHom r [] [] r₀ h₀ c₀) ≫ (λ_ (lineObj r₀)).hom

/-- A rectangle without legs below and above on the left of another one. -/
theorem splitHom_hGlue_left (e : l = oppositeLine r₀)
    (h : ([] ++ b) ++ (r ++ ((t ++ []) ++ l₀)) = (b ++ r) ++ oppositeLine (r ++ V)) :
    splitHom r V b r (squareHom r V b r h (hGlue e c₀ c)) =
      strandsHom h₀ c₀ ▷ lineObj V ≫ splitHom r₀ V b r (squareHom r₀ V b r hc c) := by
  refine (congrArg (splitHom r V b r) (squareHom_hGlue e h₀ hc h (by simp) rfl (by simp)
    (by simp) c₀ c)).trans ((splitHom_left_right (V₁ := []) (W₁ := []) _ _ _ _ _ _).trans ?_)
  rw [appIso_nil_hom, appIso_nil_inv, strandsHom]
  generalize splitHom r [] [] r₀ (squareHom r [] [] r₀ h₀ c₀) = g
  generalize splitHom r₀ V b r (squareHom r₀ V b r hc c) = f
  change _ ◁ (λ_ (lineObj V)).inv ≫ ((α_ _ (𝟙_ C) _).inv ≫
    (g : lineObj r ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ lineObj r₀) ▷ _ ≫ (α_ (𝟙_ C) _ _).hom ≫ 𝟙_ C ◁ f ≫
      (α_ (𝟙_ C) _ _).inv) ≫ (λ_ (lineObj b)).hom ▷ lineObj r = _
  monoidal

/-- A rectangle without legs below and above on the right of another one. -/
theorem splitHom_hGlue_right (e₀ : l₀ = oppositeLine r)
    (h' : (b ++ []) ++ (r₀ ++ (([] ++ t) ++ l)) = (b ++ r₀) ++ oppositeLine (r₀ ++ V)) :
    splitHom r₀ V b r₀ (squareHom r₀ V b r₀ h' (hGlue e₀ c c₀)) =
      splitHom r₀ V b r (squareHom r₀ V b r hc c) ≫ lineObj b ◁ strandsHom h₀ c₀ := by
  rw [splitHom_squareHom_congr (List.append_nil V).symm (List.append_nil b).symm h'
    (h'.trans (by rw [List.append_nil, List.append_nil])),
    squareHom_hGlue e₀ hc h₀ _ (by simp) rfl (by simp) (by simp), splitHom_left_right, strandsHom]
  generalize splitHom r [] [] r₀ (squareHom r [] [] r₀ h₀ c₀) = g
  generalize splitHom r₀ V b r (squareHom r₀ V b r hc c) = f
  have u₁ : (castIso lineLetter (List.append_nil V).symm).hom ≫ (appIso lineLetter V []).hom =
      (ρ_ _).inv := by
    rw [appIso_nil_right, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp]
  have u₂ := appIso_nil_right_inv lineLetter b
  simp only [Category.assoc, ← comp_whiskerRight, u₂]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, u₁]
  change _ ◁ (ρ_ (lineObj V)).inv ≫ (α_ _ _ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (α_ _ _ (𝟙_ C)).hom ≫
    lineObj b ◁ (g : lineObj r ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ lineObj r₀) ≫ (α_ _ (𝟙_ C) _).inv ≫
      (ρ_ (lineObj b)).hom ▷ lineObj r₀ = _
  monoidal

end Slide

section Cut

variable {r₀ l₀ V : List (C × Bool)} (k : Type w) [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The values of a rectangle and its morphisms correspond linearly. -/
def squareEquiv (X V W Y : List (C × Bool)) {L : List (C × Bool)}
    (h : L = (W ++ Y) ++ oppositeLine (X ++ V)) :
    (𝟙_ C ⟶ lineObj L) ≃ₗ[k] (lineObj (X ++ V) ⟶ lineObj (W ++ Y)) where
  toFun := squareHom X V W Y h
  map_add' c c' := linePairing.bendRight_add _ _ _ h c c'
  map_smul' x c := linePairing.bendRight_smul _ _ _ h x c
  invFun := squareVal X V W Y h
  left_inv := squareVal_squareHom h
  right_inv := squareHom_squareVal h

/-- The net on the annulus that a rectangle with the value `c` gives when its left and its right
side, which carry the same line `X`, are glued. -/
noncomputable def cutClass (X V W : List (C × Bool)) {L : List (C × Bool)}
    (h : L = (W ++ X) ++ oppositeLine (X ++ V)) (c : 𝟙_ C ⟶ lineObj L) :
    TensorCat.Tube.Hom k (lineObj V) (lineObj W) :=
  TensorCat.Tube.mk k (lineObj X) (splitHom X V W X (squareHom X V W X h c))

/-- **Stacking**: two nets cut along one radius, one above the other. -/
theorem cutClass_vGlue (eM : M' = oppositeLine M) (X₁ X₂ V : List (C × Bool))
    (h₁ : b ++ (X₁ ++ (M ++ l₁)) = (b ++ X₁) ++ oppositeLine (X₁ ++ M'))
    (h₂ : M' ++ (X₂ ++ (t ++ l₂)) = (M' ++ X₂) ++ oppositeLine (X₂ ++ V))
    (h : b ++ ((X₁ ++ X₂) ++ (t ++ (l₂ ++ l₁))) =
      (b ++ (X₁ ++ X₂)) ++ oppositeLine ((X₁ ++ X₂) ++ V))
    (c₁ : 𝟙_ C ⟶ lineObj (b ++ (X₁ ++ (M ++ l₁)))) (c₂ : 𝟙_ C ⟶ lineObj (M' ++ (X₂ ++ (t ++ l₂)))) :
    cutClass k (X₁ ++ X₂) V b h (vGlue eM c₁ c₂) =
      TensorCat.Tube.comp k _ _ _ (cutClass k X₂ V M' h₂ c₂) (cutClass k X₁ M' b h₁ c₁) := by
  rw [cutClass, cutClass, cutClass, TensorCat.Tube.comp_mk_mk,
    squareHom_vGlue eM h₁ h₂ h (by simp) rfl (by simp) (by simp)]
  erw [splitHom_right_left (o := lineLetter)]
  rw [← TensorCat.Tube.mk_conj k (appIso lineLetter X₁ X₂).symm]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Sliding across the radius**: a column cut off on the left may be glued back on the right. -/
theorem cutClass_slide (e : l = oppositeLine r₀) (e₀ : l₀ = oppositeLine r)
    (eV : t = oppositeLine V)
    (h : ([] ++ b) ++ (r ++ ((t ++ []) ++ l₀)) = (b ++ r) ++ oppositeLine (r ++ V))
    (h' : (b ++ []) ++ (r₀ ++ (([] ++ t) ++ l)) = (b ++ r₀) ++ oppositeLine (r₀ ++ V))
    (c₀ : 𝟙_ C ⟶ lineObj ([] ++ (r₀ ++ ([] ++ l₀)))) (c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))) :
    cutClass k r V b h (hGlue e c₀ c) = cutClass k r₀ V b h' (hGlue e₀ c c₀) := by
  have h₀ : ([] : List (C × Bool)) ++ (r₀ ++ ([] ++ l₀)) =
      ([] ++ r₀) ++ oppositeLine (r ++ []) := by simp [e₀]
  have hc : b ++ (r ++ (t ++ l)) = (b ++ r) ++ oppositeLine (r₀ ++ V) := by
    rw [oppositeLine_append, e, eV, List.append_assoc]
  rw [cutClass, cutClass, splitHom_hGlue_left h₀ hc, splitHom_hGlue_right h₀ hc,
    TensorCat.Tube.mk_slide]

end Cut

end FurtherTheorems.AnnularNets
