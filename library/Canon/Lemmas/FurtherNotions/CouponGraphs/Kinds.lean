/-
Ribbon graphs whose coupons are of given kinds.
-/
import Canon.Lemmas.FurtherNotions.CouponGraphs.OneColour
import Canon.Lemmas.RibbonDiagram.DrawnParts

/-!
# Ribbon graphs with coupons of given kinds

Let `ι` be a set of kinds. In the ribbon graphs with colours in `FurtherNotions.CouponGraphs.Plain ι`
the ribbons have no colours, and the colour of a coupon is a multiset of kinds. A coupon of the kind
`i` has the colour `{i}`.

If every coupon of a diagram is of a kind `i` and has the rows of signs `dom i` and `cod i` at its
two sides, the diagram is a framed tangle with the coupons `dom i ⟶ cod i`.

## Main definitions and results

* `FurtherNotions.CouponGraphs.Plain`: the colours.
* `FurtherNotions.CouponGraphs.IsKind`: the rows and the colour of a coupon of a kind.
* `FurtherNotions.CouponGraphs.part`: a framed tangle with labelled coupons as a framed tangle with the
  given coupons, if it has no others.
-/

open CategoryTheory MonoidalCategory TangleB RibbonDiagramB TensorCat TensorCat.WithCoupons

noncomputable section

universe w

namespace FurtherNotions.CouponGraphs

/-! ### The colours -/

/-- The colours of the ribbon graphs with coupons of the kinds `ι`: there is one colour of ribbons.
The colours of coupons are the morphisms, which are multisets of kinds. -/
inductive Plain (ι : Type w) : Type
  /-- The one colour of ribbons. -/
  | ribbon

namespace Plain

variable {ι : Type w}

instance : Subsingleton (Plain ι) := ⟨fun | ribbon, ribbon => rfl⟩

instance : Nonempty (Plain ι) := ⟨ribbon⟩

/-- The colours of coupons are the multisets of kinds, and composites are sums. -/
instance category : Category (Plain ι) where
  Hom _ _ := Multiset ι
  id _ := 0
  comp f g := f + g
  id_comp _ := zero_add _
  comp_id _ := add_zero _
  assoc _ _ _ := add_assoc _ _ _

/-- Any two colours of ribbons are isomorphic, by the empty multiset of kinds. -/
def iso (V W : Plain ι) : V ≅ W :=
  ⟨(0 : Multiset ι), (0 : Multiset ι), add_zero (0 : Multiset ι), add_zero (0 : Multiset ι)⟩

/-- The tensor product of colours of coupons is their sum. -/
instance monoidalCategory : MonoidalCategory (Plain ι) where
  tensorObj _ _ := ribbon
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := show Multiset ι from (show Multiset ι from f) + (show Multiset ι from g)
  tensorUnit := ribbon
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := add_zero (0 : Multiset ι)
  tensorHom_comp_tensorHom _ _ _ _ := add_add_add_comm (G := Multiset ι) _ _ _ _
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ :=
    (add_zero (M := Multiset ι) _).trans ((add_assoc (G := Multiset ι) _ _ _).trans
      (zero_add (M := Multiset ι) _).symm)
  leftUnitor_naturality _ :=
    (add_zero (M := Multiset ι) _).trans (zero_add (M := Multiset ι) _).symm
  rightUnitor_naturality _ :=
    (add_zero (M := Multiset ι) _).trans (zero_add (M := Multiset ι) _).symm
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The colour of ribbons is its own dual. -/
instance rightRigidCategory : RightRigidCategory (Plain ι) where
  rightDual _ :=
    { rightDual := ribbon
      exact :=
        { coevaluation' := (0 : Multiset ι)
          evaluation' := (0 : Multiset ι)
          coevaluation_evaluation' := show (0 : Multiset ι) + (0 + 0) = 0 + 0 from rfl
          evaluation_coevaluation' := show (0 : Multiset ι) + (0 + 0) = 0 + 0 from rfl } }

/-- The kinds that make up the colour of a coupon. -/
def kinds {V W : Plain ι} (f : V ⟶ W) : Multiset ι := f

/-- An isomorphism has no kinds. -/
theorem kinds_iso_hom {V W : Plain ι} (e : V ≅ W) : kinds e.hom = 0 :=
  (add_eq_zero.1 (show kinds e.hom + kinds e.inv = 0 from e.hom_inv_id)).1

/-- A rebracketing has no kinds. -/
theorem kinds_project_map {X Y : FreeMonoidalCategory (Plain ι × Bool)} (s : X ⟶ Y) :
    kinds ((FreeMonoidalCategory.project signedObj).map s) = 0 :=
  kinds_iso_hom ((FreeMonoidalCategory.project signedObj).mapIso (asIso s))

variable (ι) in
/-- The label of a coupon consists of the kinds of its colour. -/
def labelling : Labelling (Multiset ι) (Plain ι) where
  label _ _ f := kinds f
  label_struct s f s' := by
    refine (congrArg₂ (fun a b : Multiset ι => a + (kinds f + b)) (kinds_project_map s)
      (kinds_project_map s')).trans ?_
    exact (zero_add _).trans (add_zero _)

/-- The colours of coupons are all multisets of kinds. -/
theorem labelling_bijective (X Y : FreeMonoidalCategory (Plain ι × Bool)) :
    Function.Bijective ((labelling ι).label X Y) :=
  Function.bijective_id

end Plain

/-! ### Coupons of given kinds -/

section Part

variable {ι : Type w} (dom cod : ι → FT)

/-- The framed tangles with coupons `dom i ⟶ cod i` among those with all coupons: the coupon `i` has
the label `{i}`. -/
def kindOf (i : ι) : List Bool × List Bool × Multiset ι := (dom i, cod i, {i})

variable {dom cod}

theorem kindOf_injective : Function.Injective (kindOf dom cod) := fun _ _ h =>
  Multiset.singleton_inj.1 (congrArg (fun j => j.2.2) h)

open Classical in
/-- The coupon with given rows and a given label, if it is a coupon `dom i ⟶ cod i`. -/
def couponPart (j : List Bool × List Bool × Multiset ι) :
    Option ((inclusion.obj (FT.of j.1) : WithCoupons dom cod) ⟶ inclusion.obj (FT.of j.2.1)) :=
  if h : ∃ i, kindOf dom cod i = j then
    some (eqToHom (congrArg (fun j => inclusion.obj (FT.of j.1)) h.choose_spec.symm) ≫
      coupon h.choose ≫ eqToHom (congrArg (fun j => inclusion.obj (FT.of j.2.1)) h.choose_spec))
  else none

theorem couponPart_kindOf (i : ι) : couponPart (kindOf dom cod i) = some (coupon i) := by
  have h : ∃ i', kindOf dom cod i' = kindOf dom cod i := ⟨i, rfl⟩
  have key : ∀ (i' : ι) (h' : kindOf dom cod i' = kindOf dom cod i),
      eqToHom (congrArg (fun j => (inclusion.obj (FT.of j.1) : WithCoupons dom cod)) h'.symm) ≫
        coupon i' ≫ eqToHom (congrArg (fun j => inclusion.obj (FT.of j.2.1)) h') = coupon i := by
    intro i' h'
    obtain rfl := kindOf_injective h'
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact (dif_pos h).trans (congrArg some (key _ h.choose_spec))

theorem exists_couponPart_eq_iff {j : List Bool × List Bool × Multiset ι} :
    (∃ g, couponPart (dom := dom) (cod := cod) j = some g) ↔ ∃ i, kindOf dom cod i = j := by
  refine ⟨fun ⟨g, hg⟩ => ?_, fun ⟨i, hi⟩ => hi ▸ ⟨_, couponPart_kindOf i⟩⟩
  by_contra h
  exact absurd ((dif_neg h).symm.trans hg) (Option.some_ne_none _).symm

/-- An expression as a framed tangle with the coupons `dom i ⟶ cod i`, if it has no others. -/
def exprPart : ∀ {X Y : FT},
    CouponExpr (fun i : List Bool × List Bool × Multiset ι => FT.of i.1)
        (fun i => FT.of i.2.1) X Y →
      Option ((inclusion.obj X : WithCoupons dom cod) ⟶ inclusion.obj Y)
  | _, _, .of f => some (inclusion.map f)
  | _, _, .coupon j => couponPart j
  | _, _, .comp f g => Option.map₂ (· ≫ ·) (exprPart f) (exprPart g)
  | _, _, .tensor f g =>
    Option.map₂ (tensorHom (C := WithCoupons dom cod)) (exprPart f) (exprPart g)

/-- Isotopic expressions are the same framed tangle with the coupons `dom i ⟶ cod i`. -/
theorem exprPart_eq_of_isotopic {X Y : FT}
    {f g : CouponExpr (fun i : List Bool × List Bool × Multiset ι => FT.of i.1)
      (fun i => FT.of i.2.1) X Y} (h : CouponExpr.Isotopic FT.twist f g) :
    exprPart (dom := dom) (cod := cod) f = exprPart g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact congrArg₂ _ ih ih'
  | tensor_congr _ _ ih ih' => exact congrArg₂ _ ih ih'
  | of_comp f g => exact congrArg some (inclusion.map_comp f g)
  | of_tensor f g => exact congrArg some (of_tensorHom (X := inclusion.obj _) (Y := inclusion.obj _)
      (X' := inclusion.obj _) (Y' := inclusion.obj _) f g).symm
  | id_comp f =>
    change Option.map₂ _ _ (exprPart f) = exprPart f
    rcases exprPart (dom := dom) (cod := cod) f with _ | f
    exacts [rfl, congrArg some (Category.id_comp f)]
  | comp_id f =>
    change Option.map₂ _ (exprPart f) _ = exprPart f
    rcases exprPart (dom := dom) (cod := cod) f with _ | f
    exacts [rfl, congrArg some (Category.comp_id f)]
  | assoc f g h =>
    change Option.map₂ _ (Option.map₂ _ (exprPart f) (exprPart g)) (exprPart h) =
      Option.map₂ _ (exprPart f) (Option.map₂ _ (exprPart g) (exprPart h))
    exact Option.map₂_assoc Category.assoc
  | tensor_comp f g f' g' =>
    change Option.map₂ _ (Option.map₂ _ (exprPart f) (exprPart f'))
      (Option.map₂ _ (exprPart g) (exprPart g')) = Option.map₂ _
        (Option.map₂ _ (exprPart f) (exprPart g)) (Option.map₂ _ (exprPart f') (exprPart g'))
    rcases exprPart (dom := dom) (cod := cod) f with _ | f
    · rfl
    rcases exprPart (dom := dom) (cod := cod) g with _ | g
    · rcases exprPart (dom := dom) (cod := cod) f' with _ | f' <;> rfl
    rcases exprPart (dom := dom) (cod := cod) f' with _ | f'
    · rfl
    rcases exprPart (dom := dom) (cod := cod) g' with _ | g'
    exacts [rfl, congrArg some (tensorHom_comp_tensorHom f f' g g')]
  | associator_naturality f g h =>
    change Option.map₂ _ (Option.map₂ _ (Option.map₂ _ (exprPart f) (exprPart g)) (exprPart h)) _ =
      Option.map₂ _ _ (Option.map₂ _ (exprPart f) (Option.map₂ _ (exprPart g) (exprPart h)))
    rcases exprPart (dom := dom) (cod := cod) f with _ | f
    · rfl
    rcases exprPart (dom := dom) (cod := cod) g with _ | g
    · rfl
    rcases exprPart (dom := dom) (cod := cod) h with _ | h
    exacts [rfl, congrArg some (associator_naturality f g h)]
  | leftUnitor_naturality f =>
    change Option.map₂ _ (Option.map₂ _ _ (exprPart f)) _ = Option.map₂ _ _ (exprPart f)
    rcases exprPart (dom := dom) (cod := cod) f with _ | f
    exacts [rfl, congrArg some ((congrArg (· ≫ _) (id_tensorHom _ f)).trans
      (leftUnitor_naturality f))]
  | rightUnitor_naturality f =>
    change Option.map₂ _ (Option.map₂ _ (exprPart f) _) _ = Option.map₂ _ _ (exprPart f)
    rcases exprPart (dom := dom) (cod := cod) f with _ | f
    exacts [rfl, congrArg some ((congrArg (· ≫ _) (tensorHom_id f _)).trans
      (rightUnitor_naturality f))]
  | braiding_naturality f g =>
    change Option.map₂ _ (Option.map₂ _ (exprPart f) (exprPart g)) _ =
      Option.map₂ _ _ (Option.map₂ _ (exprPart g) (exprPart f))
    rcases exprPart (dom := dom) (cod := cod) f with _ | f
    · rcases exprPart (dom := dom) (cod := cod) g with _ | g <;> rfl
    rcases exprPart (dom := dom) (cod := cod) g with _ | g
    exacts [rfl, congrArg some (BraidedCategory.braiding_naturality f g)]
  | twist_naturality f =>
    change Option.map₂ _ (exprPart f) _ = Option.map₂ _ _ (exprPart f)
    rcases exprPart (dom := dom) (cod := cod) f with _ | f
    exacts [rfl, congrArg some (WithCoupons.twist.hom.naturality f)]

variable (dom cod) in
/-- A framed tangle with labelled coupons as a framed tangle with the coupons `dom i ⟶ cod i`, if it
has no others. -/
def part {A B : AllGraphs (Multiset ι)} (h : A ⟶ B) :
    Option ((inclusion.obj (ends A) : WithCoupons dom cod) ⟶ inclusion.obj (ends B)) :=
  Quotient.liftOn h exprPart fun _ _ => exprPart_eq_of_isotopic

theorem part_comp {A B C : AllGraphs (Multiset ι)} (f : A ⟶ B) (g : B ⟶ C) :
    part dom cod (f ≫ g) = Option.map₂ (· ≫ ·) (part dom cod f) (part dom cod g) :=
  Quotient.inductionOn₂ f g fun _ _ => rfl

theorem part_tensor {A B A' B' : AllGraphs (Multiset ι)} (f : A ⟶ B) (g : A' ⟶ B') :
    part dom cod (f ⊗ₘ g) =
      Option.map₂ (tensorHom (C := WithCoupons dom cod)) (part dom cod f) (part dom cod g) :=
  Quotient.inductionOn₂ f g fun _ _ => rfl

variable (dom cod) in
/-- The framed tangles with the coupons `dom i ⟶ cod i` as framed tangles with labelled coupons. -/
def withLabels : WithCoupons dom cod ⥤ AllGraphs (Multiset ι) :=
  lift inclusion (fun i => coupon (kindOf dom cod i)) (θ' := WithCoupons.twist) fun _ => rfl

theorem withLabels_map_tensor {A B A' B' : WithCoupons dom cod} (f : A ⟶ B) (g : A' ⟶ B') :
    (withLabels dom cod).map (f ⊗ₘ g) = (withLabels dom cod).map f ⊗ₘ (withLabels dom cod).map g :=
  Quotient.inductionOn₂ f g fun _ _ => (Category.id_comp _).trans (Category.comp_id _)

/-- A framed tangle with the coupons `dom i ⟶ cod i` and labels is found again. -/
theorem part_withLabels {A B : WithCoupons dom cod} (f : A ⟶ B) :
    part dom cod ((withLabels dom cod).map f) = some f := by
  induction f using hom_induction with
  | of f => rfl
  | coupon i => exact couponPart_kindOf i
  | comp f g hf hg =>
    rw [Functor.map_comp, part_comp]
    exact congrArg₂ (Option.map₂ _) hf hg
  | tensor f g hf hg =>
    rw [withLabels_map_tensor]
    exact (part_tensor _ _).trans (congrArg₂ (Option.map₂ _) hf hg)

/-- A framed tangle with labelled coupons that is one with the coupons `dom i ⟶ cod i` is determined
by it. -/
theorem withLabels_map_eq {A B : AllGraphs (Multiset ι)} {h : A ⟶ B}
    {f : (inclusion.obj (ends A) : WithCoupons dom cod) ⟶ inclusion.obj (ends B)}
    (hf : part dom cod h = some f) : (withLabels dom cod).map f = h := by
  induction h using hom_induction with
  | of g =>
    obtain rfl := Option.some_injective _ hf
    rfl
  | coupon j =>
    obtain ⟨i, rfl⟩ := exists_couponPart_eq_iff.1 ⟨f, hf⟩
    obtain rfl := Option.some_injective _ ((couponPart_kindOf i).symm.trans hf)
    rfl
  | comp g g' ih ih' =>
    obtain ⟨f, f', h, h', rfl⟩ := Option.map₂_eq_some_iff.1 ((part_comp _ _).symm.trans hf)
    exact (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (ih h) (ih' h'))
  | tensor g g' ih ih' =>
    obtain ⟨f, f', h, h', rfl⟩ := Option.map₂_eq_some_iff.1 ((part_tensor _ _).symm.trans hf)
    exact (withLabels_map_tensor _ _).trans (congrArg₂ (· ⊗ₘ ·) (ih h) (ih' h'))

variable (dom cod) in
/-- The coupon with the given rows of signed colours below and above it and with the given colour is
of the kind `i`: the signs of the rows are `dom i` and `cod i`, and its colour is `{i}`. A strand
that is directed upwards is `true` in a row of signed colours and `false` in a framed tangle
(`ends_signs`), hence the negations. -/
def IsKind (x : List (Plain ι × Bool) × List (Plain ι × Bool) × Arrow (Plain ι)) (i : ι) : Prop :=
  dom i = x.1.map (fun a => !a.2) ∧ cod i = x.2.1.map (fun a => !a.2) ∧ Plain.kinds x.2.2.hom = {i}

/-- The signs of a row, read off its entries. -/
theorem ends_signs {K : Type*} : ∀ X : FreeMonoidalCategory (Plain ι × Bool),
    (ends (signs K X) : FT) = (RibbonDiagramB.ends X).map fun a => !a.2
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => (congrArg₂ (fun l m : List Bool => l ++ m) (ends_signs X) (ends_signs Y)).trans
      List.map_append.symm

/-- A partial operation has a value exactly when both arguments have one. -/
theorem exists_map₂_eq_some_iff {α β γ : Type*} {op : α → β → γ} {o : Option α} {o' : Option β} :
    (∃ c, Option.map₂ op o o' = some c) ↔ (∃ a, o = some a) ∧ ∃ b, o' = some b := by
  cases o <;> cases o' <;> simp

theorem part_eqToHom {A B : AllGraphs (Multiset ι)} (h : A = B) :
    ∃ f, part dom cod (eqToHom h) = some f := by
  subst h
  exact ⟨_, rfl⟩

/-- A diagram is a framed tangle with the coupons `dom i ⟶ cod i` exactly when every coupon is of
some kind. -/
theorem exists_part_graphOf_eq_iff {X Y : FreeMonoidalCategory (Plain ι × Bool)}
    (T : RibbonDiagramB (Plain ι) X Y) :
    (∃ f, part dom cod ((Plain.labelling ι).graphOf T) = some f) ↔
      ∀ x ∈ couponRows T, ∃ i, IsKind dom cod x i := by
  induction T with
  | comp f g hf hg =>
    refine Iff.trans (exists_congr fun c => Eq.congr_left (part_comp _ _)) ?_
    exact exists_map₂_eq_some_iff.trans
      ((and_congr hf hg).trans (by simp [couponRows, or_imp, forall_and]))
  | tensor f g hf hg =>
    refine Iff.trans (exists_congr fun c => Eq.congr_left (part_tensor _ _)) ?_
    exact exists_map₂_eq_some_iff.trans
      ((and_congr hf hg).trans (by simp [couponRows, or_imp, forall_and]))
  | struct s =>
    obtain ⟨h, e⟩ := exists_signsFunctor_map_eq (K := Multiset ι) s
    exact iff_of_true ((exists_congr fun f => Eq.congr_left (congrArg (part dom cod) e)).2
      (part_eqToHom h)) fun _ h => h.elim
  | coupon X Y f =>
    refine Iff.trans (exists_couponPart_eq_iff (j := (ends (signs (Multiset ι) X),
      ends (signs (Multiset ι) Y), Plain.kinds f))) (Iff.trans (exists_congr fun i => ?_)
        (forall_eq (p := fun x => ∃ i, IsKind dom cod x i)).symm)
    have hf : Plain.kinds ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) = Plain.kinds f :=
      (congrArg₂ (fun a b : Multiset ι => a + (Plain.kinds f + b)) (Plain.kinds_iso_hom (rowIso X))
        (Plain.kinds_iso_hom (rowIso Y).symm)).trans ((zero_add _).trans (add_zero _))
    simp only [IsKind, ← ends_signs (K := Multiset ι), Arrow.mk_hom, hf]
    exact Prod.mk_inj.trans (and_congr_right' (Prod.mk_inj.trans (and_congr_right' eq_comm)))
  | _ => exact iff_of_true ⟨_, rfl⟩ (fun _ h => h.elim)

end Part

end FurtherNotions.CouponGraphs
