/-
A change of the colours of coloured ribbon tangles.
-/
import Canon.FoamCategories.Webster.Diagram

/-!
# Changing the colours of tangles

A map `g` of colours changes every expression without coupons into one with the new colours and
keeps isotopy, as only the relations between such expressions occur in an isotopy of them. For
diagrams this says that the relation of isotopy does not depend on the category in which ribbon
graphs are taken, as long as different colours go to different objects.

## Main results

* `FoamCat.Webster.Diagram.isotopic_comp`: isotopic diagrams stay isotopic after a change of
  colours.
* `FoamCat.Webster.Diagram.isotopic_iff_of_bijective`: isotopy is the same for all bijective
  choices of the objects of the colours.
* `FoamCat.Webster.Diagram.exists_recoloured_tangle`: every tangle has a recoloured tangle, drawn
  by all the diagrams that draw it.
-/

universe v v' u u' w

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace FoamCat.Webster

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {W : Type u'} [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W]

/-- The functor of rows that changes the colours by `g`. -/
abbrev recolourFunctor (g : V → W) :
    FreeMonoidalCategory (V × Bool) ⥤ FreeMonoidalCategory (W × Bool) :=
  FreeMonoidalCategory.project fun e : V × Bool => FreeMonoidalCategory.of (g e.1, e.2)

/-- A row of the category of ribbon graphs with its colours changed by `g`. -/
abbrev recolourRow (g : V → W) (X : GraphCat V) : GraphCat W := (recolourFunctor g).obj X

/-- An expression without coupons with its colours changed by `g`. -/
def recolourExpr (g : V → W) : {X Y : FreeMonoidalCategory (V × Bool)} →
    (T : RibbonDiagramB V X Y) → T.IsTangle →
      RibbonDiagramB W ((recolourFunctor g).obj X) ((recolourFunctor g).obj Y)
  | _, _, RibbonDiagramB.id X, _ => .id _
  | _, _, RibbonDiagramB.comp f f', h => (recolourExpr g f h.1).comp (recolourExpr g f' h.2)
  | _, _, RibbonDiagramB.tensor f f', h => (recolourExpr g f h.1).tensor (recolourExpr g f' h.2)
  | _, _, RibbonDiagramB.struct s, _ => .struct ((recolourFunctor g).map s)
  | _, _, RibbonDiagramB.crossing _ _, _ => .crossing _ _
  | _, _, RibbonDiagramB.crossingInv _ _, _ => .crossingInv _ _
  | _, _, RibbonDiagramB.twist _, _ => .twist _
  | _, _, RibbonDiagramB.twistInv _, _ => .twistInv _
  | _, _, RibbonDiagramB.cup c, _ => .cup (g c)
  | _, _, RibbonDiagramB.cap c, _ => .cap (g c)
  | _, _, RibbonDiagramB.coupon _ _ _, h => h.elim

/-- Isotopic expressions both have coupons or both have none. -/
theorem isTangle_congr {X Y : FreeMonoidalCategory (V × Bool)} {T T' : RibbonDiagramB V X Y}
    (h : IsotopicB T T') : T.IsTangle ↔ T'.IsTangle := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [IsTangle, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp only [IsTangle, ih₁, ih₂]
  | _ => simp only [IsTangle] <;> tauto

/-- A change of colours keeps the isotopies of expressions without coupons. -/
theorem recolourExpr_sound (g : V → W) {X Y : FreeMonoidalCategory (V × Bool)}
    {T T' : RibbonDiagramB V X Y} (h : IsotopicB T T') (hT : T.IsTangle) (hT' : T'.IsTangle) :
    IsotopicB (recolourExpr g T hT) (recolourExpr g T' hT') := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact (ih hT' hT).symm
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hT ((isTangle_congr h₁).1 hT)).trans (ih₂ ((isTangle_congr h₁).1 hT) hT')
  | comp _ _ ih₁ ih₂ => exact .comp (ih₁ hT.1 hT'.1) (ih₂ hT.2 hT'.2)
  | tensor _ _ ih₁ ih₂ => exact .tensor (ih₁ hT.1 hT'.1) (ih₂ hT.2 hT'.2)
  | id_comp => exact .id_comp _
  | comp_id => exact .comp_id _
  | assoc => exact .assoc _ _ _
  | tensor_id => exact .tensor_id _ _
  | tensor_comp => exact .tensor_comp _ _ _ _
  | struct_id X =>
    show IsotopicB (RibbonDiagramB.struct _) _
    rw [CategoryTheory.Functor.map_id]
    exact .struct_id _
  | struct_comp s s' =>
    show IsotopicB (RibbonDiagramB.struct _) _
    rw [CategoryTheory.Functor.map_comp]
    exact .struct_comp _ _
  | struct_tensor s s' =>
    obtain ⟨s⟩ := s
    obtain ⟨s'⟩ := s'
    exact .struct_tensor _ _
  | alpha_naturality => exact .alpha_naturality _ _ _
  | lambda_naturality => exact .lambda_naturality _
  | rho_naturality => exact .rho_naturality _
  | coupon_struct => exact hT'.elim
  | crossing_crossingInv => exact .crossing_crossingInv _ _
  | crossingInv_crossing => exact .crossingInv_crossing _ _
  | crossing_naturality => exact .crossing_naturality _ _
  | hexagon_forward => exact .hexagon_forward _ _ _
  | hexagon_reverse => exact .hexagon_reverse _ _ _
  | twist_twistInv => exact .twist_twistInv _
  | twistInv_twist => exact .twistInv_twist _
  | twist_naturality => exact .twist_naturality _
  | twist_tensor => exact .twist_tensor _ _
  | cup_cap => exact .cup_cap _
  | cap_cup => exact .cap_cup _
  | twist_cup => exact .twist_cup _

/-- The morphism `f'` is `f` with the colours changed by `g`, up to an equality of rows. -/
def RecoloursTo (g : V → W) {X Y : GraphCat V} {X' Y' : GraphCat W} (f : X ⟶ Y) (f' : X' ⟶ Y') :
    Prop :=
  ∃ (hX : recolourRow g X = X') (hY : recolourRow g Y = Y')
    (T : RibbonDiagramB V X Y) (hT : T.IsTangle), GraphCat.homMk T = f ∧
      f' = eqToHom hX.symm ≫
        GraphCat.homMk (X := recolourRow g X) (Y := recolourRow g Y) (recolourExpr g T hT) ≫
          eqToHom hY

namespace RecoloursTo

variable {g : V → W}

/-- The class of an expression recolours to the class of the recoloured expression. -/
theorem ofExpr {X Y : GraphCat V} (T : RibbonDiagramB V X Y) (hT : T.IsTangle) :
    RecoloursTo g (GraphCat.homMk T)
      (GraphCat.homMk (X := recolourRow g X) (Y := recolourRow g Y) (recolourExpr g T hT)) :=
  ⟨rfl, rfl, T, hT, rfl, by simp⟩

/-- A class has one recoloured class. -/
theorem unique {X Y : GraphCat V} {X' Y' : GraphCat W} {f : X ⟶ Y} {f₁ f₂ : X' ⟶ Y'}
    (h₁ : RecoloursTo g f f₁) (h₂ : RecoloursTo g f f₂) : f₁ = f₂ := by
  obtain ⟨hX, hY, T₁, hT₁, e₁, rfl⟩ := h₁
  obtain ⟨-, -, T₂, hT₂, e₂, rfl⟩ := h₂
  have := GraphCat.Hom.sound (recolourExpr_sound g (Quotient.exact (s := GraphCat.isotopy X Y)
    (e₁.trans e₂.symm)) hT₁ hT₂)
  exact congrArg (fun a => eqToHom hX.symm ≫ a ≫ eqToHom hY) this

/-- The recoloured class is that of an expression without coupons. -/
theorem tangles {X Y : GraphCat V} {X' Y' : GraphCat W} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : RecoloursTo g f f') : GraphCat.tangles W f' := by
  obtain ⟨hX, hY, T, hT, -, rfl⟩ := h
  subst hX hY
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  refine ⟨_, ?_, rfl⟩
  clear * -
  induction T with
  | comp f f' ih ih' => exact ⟨ih hT.1, ih' hT.2⟩
  | tensor f f' ih ih' => exact ⟨ih hT.1, ih' hT.2⟩
  | coupon => exact hT.elim
  | _ => trivial

/-- Every tangle has a recoloured one between the recoloured rows. -/
theorem exists_of_tangles (g : V → W) {X Y : GraphCat V} {X' Y' : GraphCat W} {f : X ⟶ Y}
    (hf : GraphCat.tangles V f) (hX : recolourRow g X = X')
    (hY : recolourRow g Y = Y') : ∃ f' : X' ⟶ Y', RecoloursTo g f f' := by
  obtain ⟨T, hT, e⟩ := hf
  exact ⟨_, hX, hY, T, hT, e, rfl⟩

/-- The identity recolours to the identity. -/
theorem id (X : GraphCat V) {X' : GraphCat W} (hX : recolourRow g X = X') :
    RecoloursTo g (𝟙 X) (𝟙 X') := by
  subst hX
  exact ofExpr (RibbonDiagramB.id X) trivial

/-- An equality of rows recolours to an equality of rows. -/
theorem eqToHom {X Y : GraphCat V} {X' Y' : GraphCat W} (h : X = Y) (h' : X' = Y')
    (hX : recolourRow g X = X') :
    RecoloursTo g (CategoryTheory.eqToHom h) (CategoryTheory.eqToHom h') := by
  subst h h'
  exact id X hX

/-- Composites recolour to composites. -/
theorem comp {X Y Z : GraphCat V} {X' Y' Z' : GraphCat W} {f : X ⟶ Y} {k : Y ⟶ Z}
    {f' : X' ⟶ Y'} {k' : Y' ⟶ Z'} (hf : RecoloursTo g f f') (hk : RecoloursTo g k k') :
    RecoloursTo g (f ≫ k) (f' ≫ k') := by
  obtain ⟨hX, hY, T, hT, rfl, rfl⟩ := hf
  obtain ⟨-, hZ, T', hT', rfl, rfl⟩ := hk
  subst hX hY hZ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact ofExpr (T.comp T') ⟨hT, hT'⟩

/-- Juxtapositions recolour to juxtapositions. -/
theorem tensorHom {X₁ Y₁ X₂ Y₂ : GraphCat V} {X₁' Y₁' X₂' Y₂' : GraphCat W} {f : X₁ ⟶ Y₁}
    {k : X₂ ⟶ Y₂} {f' : X₁' ⟶ Y₁'} {k' : X₂' ⟶ Y₂'} (hf : RecoloursTo g f f')
    (hk : RecoloursTo g k k') : RecoloursTo g (f ⊗ₘ k) (f' ⊗ₘ k') := by
  obtain ⟨hX, hY, T, hT, rfl, rfl⟩ := hf
  obtain ⟨hX₂, hY₂, T', hT', rfl, rfl⟩ := hk
  subst hX hY hX₂ hY₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact ofExpr (T.tensor T') ⟨hT, hT'⟩

/-- Rebracketings recolour to rebracketings. -/
theorem rebracket {X Y : FreeMonoidalCategory (V × Bool)}
    {X' Y' : FreeMonoidalCategory (W × Bool)} (s : X ⟶ Y) (s' : X' ⟶ Y')
    (hX : recolourRow g X = X') (hY : recolourRow g Y = Y') :
    RecoloursTo g (GraphCat.rebracket s) (GraphCat.rebracket s') := by
  subst hX hY
  rw [Subsingleton.elim s' ((recolourFunctor g).map s)]
  exact ofExpr (RibbonDiagramB.struct s) trivial

end RecoloursTo

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Category.{v'} W]
  [MonoidalCategory W] [RightRigidCategory W] in
/-- The recoloured row of a list. -/
theorem recolourFunctor_listRow (g : V → W) : ∀ L : List (V × Bool),
    recolourRow g (listRow L) = listRow (L.map fun e => (g e.1, e.2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => congrArg ((FreeMonoidalCategory.of (g a.1, a.2)).tensor ·)
      (recolourFunctor_listRow g (b :: L))

variable {P : Type w} {obj : P → V} {g : V → W} {n m : ℕ}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Category.{v'} W]
  [MonoidalCategory W] [RightRigidCategory W] in
/-- The row of the changed colours is the recoloured row. -/
theorem recolourFunctor_rowObj (r : Fin n → P × Bool) :
    recolourRow g (rowObj obj r) = rowObj (g ∘ obj) r := by
  refine (recolourFunctor_listRow g _).trans ?_
  show listRow _ = listRow _
  simp [rowList, List.map_ofFn, Function.comp_def]

/-- A slice recolours to the slice of the recoloured graph. -/
theorem RecoloursTo.slice {K K' L R M M' : List (V × Bool)} {K₁ K₁' L₁ R₁ M₁ M₁' : List (W × Bool)}
    {f : graphRow M ⟶ graphRow M'} {f₁ : graphRow M₁ ⟶ graphRow M₁'} (hf : RecoloursTo g f f₁)
    (hM : M.map (fun e => (g e.1, e.2)) = M₁) (hM' : M'.map (fun e => (g e.1, e.2)) = M₁')
    (hL : L.map (fun e => (g e.1, e.2)) = L₁) (hR : R.map (fun e => (g e.1, e.2)) = R₁)
    (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R))
    (h₁ : K₁ = L₁ ++ (M₁ ++ R₁)) (h₁' : K₁' = L₁ ++ (M₁' ++ R₁)) :
    RecoloursTo g (Webster.slice f hK hK') (Webster.slice f₁ h₁ h₁') := by
  subst hM hM' hL hR hK hK' h₁ h₁'
  have row : ∀ A : List (V × Bool), recolourRow g (graphRow A) =
      graphRow (A.map fun e => (g e.1, e.2)) := recolourFunctor_listRow g
  have row₂ : ∀ A B : List (V × Bool), recolourRow g (graphRow (A ++ B)) =
      graphRow ((A.map fun e => (g e.1, e.2)) ++ B.map fun e => (g e.1, e.2)) := fun A B => by
    rw [row, List.map_append]
  have pair : ∀ A B : List (V × Bool),
      recolourRow g ((listRow A).tensor (listRow B)) =
        (listRow (A.map fun e => (g e.1, e.2))).tensor (listRow (B.map fun e => (g e.1, e.2))) :=
    fun A B => congrArg₂ FreeMonoidalCategory.tensor (row A) (row B)
  have row₃ : ∀ A B C : List (V × Bool), recolourRow g (graphRow (A ++ (B ++ C))) =
      graphRow ((A.map fun e => (g e.1, e.2)) ++
        ((B.map fun e => (g e.1, e.2)) ++ C.map fun e => (g e.1, e.2))) := fun A B C => by
    rw [row, List.map_append, List.map_append]
  have outer : ∀ B : List (V × Bool),
      recolourRow g ((listRow L).tensor (listRow (B ++ R))) =
        (listRow (L.map fun e => (g e.1, e.2))).tensor
          (listRow ((B.map fun e => (g e.1, e.2)) ++ R.map fun e => (g e.1, e.2))) :=
    fun B => congrArg₂ FreeMonoidalCategory.tensor (row L) (row₂ B R)
  exact .comp (.eqToHom _ _ (row₃ L M R))
    (.comp (.comp (.rebracket _ _ (row₃ L M R) (outer M))
      (.comp (.tensorHom (.id _ (row L))
          (.comp (.rebracket _ _ (row₂ M R) (pair M R))
            (.comp (.tensorHom hf (.id _ (row R))) (.rebracket _ _ (pair M' R) (row₂ M' R)))))
        (.rebracket _ _ (outer M') (row₃ L M' R))))
      (.eqToHom _ _ (row₃ L M' R)))

/-- The cups recolour to cups. -/
theorem recoloursTo_cupClass (c : V) (b : Bool) :
    RecoloursTo g (cupClass c b) (cupClass (g c) b) := by
  cases b <;> exact RecoloursTo.ofExpr _ (by simp [RibbonDiagramB.IsTangle])

/-- The caps recolour to caps. -/
theorem recoloursTo_capClass (c : V) (b : Bool) :
    RecoloursTo g (capClass c b) (capClass (g c) b) := by
  cases b <;> exact RecoloursTo.ofExpr _ (by simp [RibbonDiagramB.IsTangle])

namespace Diagram

/-- The class of a diagram recolours to its class for the changed colours. -/
theorem recoloursTo_tangleClass {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T : Diagram r s) : RecoloursTo g (T.tangleClass obj) (T.tangleClass (g ∘ obj)) := by
  have hmap : ∀ {n : ℕ} (r : Fin n → P × Bool),
      (rowList obj r).map (fun e => (g e.1, e.2)) = rowList (g ∘ obj) r := fun r => by
    simp [rowList, List.map_ofFn, Function.comp_def]
  induction T with
  | nil r => exact .id _ (recolourFunctor_rowObj r)
  | positive r i T ih =>
    exact .comp (.slice
      (.ofExpr (RibbonDiagramB.crossing _ _) (by simp [RibbonDiagramB.IsTangle])) rfl rfl
      (by rw [List.map_take, hmap]) (by rw [List.map_drop, hmap]) _ _ _ _) ih
  | negative r i T ih =>
    exact .comp (.slice
      (.ofExpr (RibbonDiagramB.crossingInv _ _) (by simp [RibbonDiagramB.IsTangle])) rfl rfl
      (by rw [List.map_take, hmap]) (by rw [List.map_drop, hmap]) _ _ _ _) ih
  | cup r j h T ih =>
    exact .comp (.slice (recoloursTo_cupClass _ _) rfl rfl
      (by rw [List.map_take, hmap]) (by rw [List.map_drop, hmap]) _ _ _ _) ih
  | cap r j h T ih =>
    exact .comp (.slice (recoloursTo_capClass _ _) rfl rfl
      (by rw [List.map_take, hmap]) (by rw [List.map_drop, hmap]) _ _ _ _) ih

/-- Isotopic diagrams stay isotopic when the colours are changed. -/
theorem isotopic_comp (g : V → W) {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    {T T' : Diagram r s} (h : T.Isotopic obj T') : T.Isotopic (g ∘ obj) T' := by
  have h₁ := T.recoloursTo_tangleClass (g := g) (obj := obj)
  rw [show T.tangleClass obj = T'.tangleClass obj from h] at h₁
  exact h₁.unique T'.recoloursTo_tangleClass

/-- Isotopy is the same for all bijective choices of the objects of the colours, in any
categories. -/
theorem isotopic_iff_of_bijective {obj' : P → W} (h : Function.Bijective obj)
    (h' : Function.Bijective obj') {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T T' : Diagram r s) : T.Isotopic obj T' ↔ T.Isotopic obj' T' := by
  have e : (obj' ∘ (Equiv.ofBijective obj h).symm) ∘ obj = obj' := funext fun x =>
    congrArg obj' ((Equiv.ofBijective obj h).symm_apply_apply x)
  have e' : (obj ∘ (Equiv.ofBijective obj' h').symm) ∘ obj' = obj := funext fun x =>
    congrArg obj ((Equiv.ofBijective obj' h').symm_apply_apply x)
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · rw [← e]; exact isotopic_comp _ hi
  · rw [← e']; exact isotopic_comp _ hi

/-- Every tangle has a recoloured tangle, drawn by all the diagrams that draw it. -/
theorem exists_recoloured_tangle (g : V → W) {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (f : Tangle obj r s) :
    ∃ f' : Tangle (g ∘ obj) r s, ∀ T : Diagram r s, T.Draws obj f → T.Draws (g ∘ obj) f' := by
  obtain ⟨k, hk⟩ := RecoloursTo.exists_of_tangles g f.2 (recolourFunctor_rowObj r)
    (recolourFunctor_rowObj s)
  refine ⟨⟨k, hk.tangles⟩, fun T hT => ?_⟩
  have h := T.recoloursTo_tangleClass (g := g) (obj := obj)
  rw [show T.tangleClass obj = f.1 from hT] at h
  exact h.unique hk

end Diagram

end FoamCat.Webster
