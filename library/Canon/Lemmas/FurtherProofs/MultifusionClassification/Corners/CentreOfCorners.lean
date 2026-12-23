/-
The central endomorphisms of a linear Gray monoid are determined by its corners.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Copy
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CutDown

/-!
# The centre is determined by the corners

Orthogonal idempotents of the identity of the unit of a multifusion 2-category with sum `1` cut it
into corners.  Central endomorphisms have classes in the corners, and this functor is full and
faithful: a 2-morphism is given by its classes, and it commutes with half-braidings if they do,
because the objects of the corners generate.  So the central functor is an equivalence to the
central endomorphisms if that of the corners is one.

* `FurtherProofs.MultifusionClassification.cornerEnd`: the functor between the central
  endomorphisms.
* `FurtherProofs.MultifusionClassification.Framed.isEquivalence_lift_of_corners`: the central
  functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k (Fin 1)}
  {e : ι → (𝟙 (D.unit 0) ⟶ 𝟙 (D.unit 0))}

section

variable [Fintype ι] {x y : D.hom 0 0} {f g : x ⟶ y}

/-- 2-morphisms with equal classes in all corners are equal. -/
theorem eq_of_proj (h : ∑ a, e a = 𝟙 _) {θ θ' : f ⟶ g}
    (hθ : ∀ a, (killed D (e a) 0).proj θ = (killed D (e a) 0).proj θ') : θ = θ' := by
  have := locallyPreadditive (D.hom 0 0)
  have h' : ∑ a, scaled D (e a) f = 𝟙 _ := by
    simp only [scaled, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← LocallyPreadditive.sum_whiskerRight, sum_scalar h]
    simp
  rw [← sub_eq_zero, ← Category.id_comp (θ - θ'), ← h', Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun a _ => (mem_killed D (e a)).1 ((Submodule.Quotient.eq _).1 (hθ a))

/-- There is a 2-morphism with given classes in all corners. -/
theorem exists_proj (h : ∀ a, e a ≫ e a = e a) (h' : ∀ a b, a ≠ b → e a ≫ e b = 0)
    (v : ∀ a, (killed D (e a) 0).Hom₂ f g) : ∃ θ : f ⟶ g, ∀ a, (killed D (e a) 0).proj θ = v a := by
  have := locallyPreadditive (D.hom 0 0)
  choose u hu using fun a => Submodule.Quotient.mk_surjective _ (v a)
  refine ⟨∑ a, scaled D (e a) f ≫ u a, fun a => ?_⟩
  rw [← hu]
  refine (Submodule.Quotient.eq _).2 ((mem_killed D (e a)).2 ?_)
  rw [Preadditive.comp_sub, Preadditive.comp_sum, Finset.sum_eq_single a, ← Category.assoc,
    scaled_comp_scaled, h, sub_self]
  · intro b _ hb
    rw [← Category.assoc, scaled_comp_scaled, h' a b hb.symm]
    simp [scaled, scalar, zero_whiskerRight]
  · simp

end

attribute [local instance] uliftCategory uliftPreadditive uliftLinear uliftMonoidal uliftSymmetric

variable (D e) in
/-- Central endomorphisms of a linear Gray monoid give central endomorphisms of its corners. -/
noncomputable def cornerEnd : ULift.{u + 1} D.CentralEnd ⥤ (cornerPart D e).toGrayCat.CentralEnd :=
  (Cells.partCore (cornerPart D e) centralCopy).toCentralFunctor.lift

/-- A 2-morphism commutes with the half-braidings at an object of a corner if its classes do. -/
theorem comm_of_corner {z z' : D.CentralEnd} {θ : z.app 0 ⟶ z'.app 0} {a b : ι} {x : D.hom 0 0}
    (hx : scalar D (e a) x = 𝟙 _) (hx' : coscalar D (e b) x = 𝟙 _)
    {v : (cornerEnd D e).obj ⟨z⟩ ⟶ (cornerEnd D e).obj ⟨z'⟩}
    (hv : ∀ a, (killed D (e a) 0).proj θ = v.app a) :
    (D.actRight x).map θ ≫ (z'.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ (D.actLeft x).map θ := by
  let R := cornerPart D e
  let y : R.toGrayCat.hom a b := ⟨x, cornerPart_obj_iff.2 (hx.trans hx'.symm)⟩
  let c := Cells.classes (R.ideal a b) (R.obj (i := a) (j := b))
  have hc {f g : x ⟶ x} (η : f ⟶ g) : c (Cells.cell η) =
      Cells.cell ((R.ideal a b).cls (x := y) (y := y) η) :=
    Cells.classes_cell (R.ideal a b) _ (x := y) (y := y) η
  have hr : c (Cells.cell ((D.actRight x).map θ)) =
      Cells.cell ((R.toGrayCat.actRight y).map (v.app a)) := by
    rw [← hv a, Cells.cell_actRight]
    exact (Cells.classes_tensorRight R (a := R.toGrayCat.unit a) (a' := R.toGrayCat.unit a) (b := y)
      θ).trans (Cells.cell_actRight R.toGrayCat y _).symm
  have hl : c (Cells.cell ((D.actLeft x).map θ)) =
      Cells.cell ((R.toGrayCat.actLeft y).map (v.app b)) := by
    rw [← hv b, Cells.cell_actLeft]
    exact (Cells.classes_tensorLeft R (a := y) (b := R.toGrayCat.unit b) (b' := R.toGrayCat.unit b)
      θ).trans (Cells.cell_actLeft R.toGrayCat y _).symm
  have hz (z : D.CentralEnd) : c (Cells.cell (z.halfBraiding x).hom) =
      Cells.cell (((cornerEnd D e).obj ⟨z⟩).halfBraiding y).hom :=
    (hc _).trans (Cells.cell_partHalf R centralCopy ⟨z⟩ y).symm
  have h := congrArg Cells.cell (v.comm y)
  rw [Cells.cell_comp, Cells.cell_comp, ← hr, ← hl, ← hz, ← hz] at h
  have h : c (Cells.cell ((D.actRight x).map θ ≫ (z'.halfBraiding x).hom)) =
      c (Cells.cell ((z.halfBraiding x).hom ≫ (D.actLeft x).map θ)) := by
    rw [Cells.cell_comp, Cells.cell_comp, map_mul, map_mul]
    exact h
  rw [hc, hc] at h
  have h : scaled D (e a) ((D.actRight x).obj (z.app 0)) ≫ ((D.actRight x).map θ ≫
      (z'.halfBraiding x).hom - (z.halfBraiding x).hom ≫ (D.actLeft x).map θ) = 0 :=
    (mem_killed D (e a)).1 ((Submodule.Quotient.eq _).1 (Cells.cell_injective h))
  exact eq_of_sub_eq_zero (by simpa [scaled, hx] using h)

variable [Fintype ι]

/-- Morphisms of central endomorphisms are determined by those of the corners. -/
theorem faithful_cornerEnd (h : ∑ a, e a = 𝟙 _) : (cornerEnd D e).Faithful where
  map_injective hθ := CentralEnd.hom_ext fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact eq_of_proj h fun a => congrFun (congrArg LinearGrayCat.CentralEnd.Hom.app hθ) a

/-- Morphisms of central endomorphisms of the corners come from those of the whole. -/
theorem full_cornerEnd (hD : D.IsMultifusion) (h : ∀ a, e a ≫ e a = e a)
    (h' : ∀ a b, a ≠ b → e a ≫ e b = 0) (h'' : ∑ a, e a = 𝟙 _) : (cornerEnd D e).Full where
  map_surjective {z z'} v := by
    obtain ⟨θ, hθ⟩ := exists_proj (f := z.down.app 0) (g := z'.down.app 0) h h' v.app
    let m : ∀ i : Fin 1, z.down.app i ⟶ z'.down.app i := fun | 0 => θ
    have hm := CentralEnd.comm_of_generates m (generates_cutDown hD.isFiniteSemisimpleTwoCategory
      h h'' h h'') fun ⟨y, a, b, hy, hy'⟩ => comm_of_corner hy hy' hθ
    refine ⟨{ app := m, comm := fun {i j} => ?_ }, CentralEnd.hom_ext hθ⟩
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact hm

/-- **The centre is determined by the corners**: the central functor of a multifusion 2-category is
an equivalence to the central endomorphisms if that of its corners is one. -/
theorem Framed.isEquivalence_lift_of_corners {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X : Framed.{w, u} k ι E}
    (hX : X.toCentralCat.toGrayCat.IsMultifusion) (h₁ : ∀ i, X.frame i ≫ X.frame i = X.frame i)
    (h₂ : ∀ i j, i ≠ j → X.frame i ≫ X.frame j = 0) (h₃ : ∑ i, X.frame i = 𝟙 _)
    (h : (Framed.corners.obj X).central.lift.IsEquivalence) :
    X.toCentralCat.central.lift.IsEquivalence := by
  have := faithful_cornerEnd h₃
  have := full_cornerEnd hX h₁ h₂ h₃
  let F := copyUp ⋙ cornerEnd X.toCentralCat.toGrayCat X.frame
  have : (X.toCentralCat.central.lift ⋙ F).IsEquivalence := h
  have : F.EssSurj := ⟨fun z => ⟨_, ⟨(X.toCentralCat.central.lift ⋙ F).objObjPreimageIso z⟩⟩⟩
  have : F.IsEquivalence := { }
  exact Functor.isEquivalence_of_comp_right _ F

end FurtherProofs.MultifusionClassification
