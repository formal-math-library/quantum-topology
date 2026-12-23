import Canon.Lemmas.CategoryTheory.FourierMukai.Inversion
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors

/-!
# Fourier inversion for functors of infinity-categories

For pullbacks, pushforwards and tensor products of quasicategories `D X` that satisfy the axioms of
a kernel theory, the isomorphisms of the calculus of kernels on functors out of `K` are natural
equivalences of functors.  Read at the identity of `D A` they give Fourier inversion, and at the
two projections of `D A × D A` the convolution formula.  So the integral functor of a kernel that
is multiplicative in both factors, with invertible objects supported at the origins as its
pushforwards, is an equivalence.

## Main definitions and results

* `InfinityCat.KernelFunctors.kernelFunctor`, `kernelFunctorBack`: the integral functors.
* `InfinityCat.KernelFunctors.inversion`, `inversionExchange`: Fourier inversion.
* `InfinityCat.KernelFunctors.transformPushMul`: convolution becomes the tensor product.
* `InfinityCat.KernelFunctors.isEquivalence_kernelFunctor`: the equivalence.
-/

universe u v₁ u₁

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  FourierMukai

noncomputable section

namespace InfinityCat.KernelFunctors

variable {S : Type u₁} [Category.{v₁} S] {W : MorphismProperty S} {D : S → SSet.{u}}
  [∀ X, Quasicategory (D X)] {K : SSet.{u}} (T : KernelFunctors W D)

/-- Pullback of the object of a functor. -/
theorem theory_pull_obj {X Y : S} (f : X ⟶ Y) (g : K ⟶ D Y) :
    ((T.theory K).pull f).obj (mapHoObj K g) = mapHoObj K (g ≫ T.pull f) :=
  hoOfMap_obj_mapHoObj K _ g

/-- Pushforward of the object of a functor. -/
theorem theory_push_obj {X Y : S} (f : X ⟶ Y) (g : K ⟶ D X) :
    ((T.theory K).push f).obj (mapHoObj K g) = mapHoObj K (g ≫ T.push f) :=
  hoOfMap_obj_mapHoObj K _ g

/-- Tensor product of the objects of two functors. -/
theorem theory_tensor_obj (X : S) (g h : K ⟶ D X) :
    ((T.theory K).tensor X).obj (mapHoObj K g, mapHoObj K h) =
      mapHoObj K (lift g h ≫ T.tensor X) :=
  pointwiseHo_obj K _ g h

omit [Category.{v₁} S] [∀ X, Quasicategory (D X)] in
/-- An invertible edge gives an isomorphism of constant objects. -/
theorem nonempty_iso_const {X : S} [Quasicategory (D X)] {x y : (D X) _⦋0⦌}
    (h : ∃ e : SSet.Edge x y, IsInvertibleEdge e) :
    Nonempty (mapHoObj K (SSet.const (X := K) x) ≅ mapHoObj K (SSet.const (X := K) y)) :=
  (nonempty_mapHoObj_iso_iff K).2
    (areNaturallyEquivalent_const_of_edge h.choose h.choose_spec)

/-- Pullback of a constant object. -/
theorem theory_pull_const {X Y : S} (f : X ⟶ Y) (y : (D Y) _⦋0⦌) :
    ((T.theory K).pull f).obj (mapHoObj K (SSet.const y)) =
      mapHoObj K (SSet.const ((T.pull f).app _ y)) :=
  (T.theory_pull_obj f _).trans (congrArg (mapHoObj K) (SSet.const_comp _ _))

/-- A multiplicative kernel stays one as a constant object. -/
theorem nonempty_iso_bx {X N : S} {p p₁ p₂ : N ⟶ X} {c : (D X) _⦋0⦌}
    (h : ∃ e : SSet.Edge ((T.pull p).app _ c)
      ((T.tensor N).app _ ((T.pull p₁).app _ c, (T.pull p₂).app _ c)), IsInvertibleEdge e) :
    Nonempty (((T.theory K).pull p).obj (mapHoObj K (SSet.const c)) ≅
      ((T.theory K).tensor N).obj (((T.theory K).pull p₁).obj (mapHoObj K (SSet.const c)),
        ((T.theory K).pull p₂).obj (mapHoObj K (SSet.const c)))) := by
  rw [theory_pull_const, theory_pull_const, theory_pull_const, theory_tensor_obj]
  refine ⟨(nonempty_iso_const h).some ≪≫ eqToIso (congrArg (mapHoObj K) ?_)⟩
  exact (SSet.const_comp (X := K) (Y := D N ⊗ D N) _ (T.tensor N)).symm

/-- A pushforward given up to an invertible edge stays so as a constant object. -/
theorem nonempty_iso_sigma {X Y Z : S} {f : X ⟶ Z} {g : Y ⟶ Z} {c : (D X) _⦋0⦌}
    {e : (D Y) _⦋0⦌}
    (h : ∃ a : SSet.Edge ((T.push f).app _ c) ((T.push g).app _ e), IsInvertibleEdge a) :
    Nonempty (((T.theory K).push f).obj (mapHoObj K (SSet.const c)) ≅
      ((T.theory K).push g).obj (mapHoObj K (SSet.const e))) := by
  rw [theory_push_obj, theory_push_obj, SSet.const_comp, SSet.const_comp]
  exact nonempty_iso_const h

variable [CartesianMonoidalCategory S] {A B : S}

/-- The integral functor of a kernel on `A ⊗ B`, from the first factor to the second. -/
abbrev kernelFunctor (A B : S) (c : (D (A ⊗ B)) _⦋0⦌) : D A ⟶ D B :=
  lift (T.pull (fst A B)) (SSet.const c) ≫ T.tensor (A ⊗ B) ≫ T.push (snd A B)

/-- The integral functor of a kernel on `A ⊗ B`, from the second factor to the first. -/
abbrev kernelFunctorBack (A B : S) (c : (D (A ⊗ B)) _⦋0⦌) : D B ⟶ D A :=
  lift (T.pull (snd A B)) (SSet.const c) ≫ T.tensor (A ⊗ B) ≫ T.push (fst A B)

/-- The transform of a constant kernel is the integral functor. -/
theorem kernelTransform_obj (c : (D (A ⊗ B)) _⦋0⦌) (g : K ⟶ D A) :
    ((T.theory K).kernelTransform (mapHoObj K (SSet.const c))).obj (mapHoObj K g) =
      mapHoObj K (g ≫ T.kernelFunctor A B c) := by
  simp only [KernelTheory.kernelTransform, KernelTheory.transform, Functor.comp_obj,
    Functor.prod'_obj, Functor.id_obj, Functor.const_obj_obj, theory_pull_obj, theory_tensor_obj,
    theory_push_obj, comp_lift_assoc, SSet.comp_const, Category.assoc]

/-- The transform in the other direction is the other integral functor. -/
theorem back_obj (c : (D (A ⊗ B)) _⦋0⦌) (g : K ⟶ D B) :
    ((T.theory K).pull (snd A B) ⋙ (T.theory K).tenRight (mapHoObj K (SSet.const c)) ⋙
        (T.theory K).push (fst A B)).obj (mapHoObj K g) =
      mapHoObj K (g ≫ T.kernelFunctorBack A B c) := by
  simp only [KernelTheory.tenRight, Functor.comp_obj, Functor.prod'_obj, Functor.id_obj,
    Functor.const_obj_obj, theory_pull_obj, theory_tensor_obj, theory_push_obj, comp_lift_assoc,
    SSet.comp_const, Category.assoc]

variable [GrpObj A]

/-- Inversion twisted by an object from the base. -/
theorem inversionTwist_obj (e : (D (𝟙_ S)) _⦋0⦌) (g : K ⟶ D A) :
    ((T.theory K).pull ι[A] ⋙ (T.theory K).tenRight
        (((T.theory K).pull (toUnit A)).obj (mapHoObj K (SSet.const e)))).obj (mapHoObj K g) =
      mapHoObj K (g ≫ T.pull ι[A] ≫
        lift (𝟙 (D A)) (SSet.const ((T.pull (toUnit A)).app _ e)) ≫ T.tensor A) := by
  simp only [KernelTheory.tenRight, Functor.comp_obj, Functor.prod'_obj, Functor.id_obj,
    Functor.const_obj_obj, theory_pull_obj, theory_tensor_obj, SSet.const_comp, comp_lift_assoc,
    SSet.comp_const, Category.comp_id]

variable (hW : ProjectionsIn W) (hm : W μ[A])
include hW hm

/-- **Fourier inversion as a natural equivalence.** -/
theorem inversion (c : (D (A ⊗ B)) _⦋0⦌) (e : (D (𝟙_ S)) _⦋0⦌)
    (bx : ∃ a : SSet.Edge ((T.pull (μ[A] ▷ B)).app _ c) ((T.tensor _).app _
      ((T.pull (fst A A ▷ B)).app _ c, (T.pull (snd A A ▷ B)).app _ c)), IsInvertibleEdge a)
    (sigma : ∃ a : SSet.Edge ((T.push (fst A B)).app _ c) ((T.push η[A]).app _ e),
      IsInvertibleEdge a) :
    AreNaturallyEquivalent (T.kernelFunctor A B c ≫ T.kernelFunctorBack A B c)
      (T.pull ι[A] ≫ lift (𝟙 (D A)) (SSet.const ((T.pull (toUnit A)).app _ e)) ≫ T.tensor A) := by
  have i := ((T.theory (D A)).inversion hW hm _ _ (T.nonempty_iso_bx bx).some
    (T.nonempty_iso_sigma sigma).some).app (mapHoObj (D A) (𝟙 (D A)))
  rw [Functor.comp_obj, kernelTransform_obj, back_obj, inversionTwist_obj, Category.id_comp,
    Category.id_comp] at i
  exact (nonempty_mapHoObj_iso_iff _).1 ⟨i⟩

/-- **Fourier inversion on the other side, as a natural equivalence.** -/
theorem inversionExchange (c : (D (B ⊗ A)) _⦋0⦌) (e : (D (𝟙_ S)) _⦋0⦌)
    (bx : ∃ a : SSet.Edge ((T.pull (B ◁ μ[A])).app _ c) ((T.tensor _).app _
      ((T.pull (B ◁ fst A A)).app _ c, (T.pull (B ◁ snd A A)).app _ c)), IsInvertibleEdge a)
    (sigma : ∃ a : SSet.Edge ((T.push (snd B A)).app _ c) ((T.push η[A]).app _ e),
      IsInvertibleEdge a) :
    AreNaturallyEquivalent (T.kernelFunctorBack B A c ≫ T.kernelFunctor B A c)
      (T.pull ι[A] ≫ lift (𝟙 (D A)) (SSet.const ((T.pull (toUnit A)).app _ e)) ≫ T.tensor A) := by
  have i := ((T.theory (D A)).inversionExchange hW hm _ _ (T.nonempty_iso_bx bx).some
    (T.nonempty_iso_sigma sigma).some).app (mapHoObj (D A) (𝟙 (D A)))
  rw [Functor.comp_obj, back_obj, kernelTransform_obj, inversionTwist_obj, Category.id_comp,
    Category.id_comp] at i
  exact (nonempty_mapHoObj_iso_iff _).1 ⟨i⟩

omit hm in
/-- **The transform turns convolution into tensor product, as a natural equivalence.** -/
theorem transformPushMul (c : (D (A ⊗ B)) _⦋0⦌)
    (bx : ∃ a : SSet.Edge ((T.pull (μ[A] ▷ B)).app _ c) ((T.tensor _).app _
      ((T.pull (fst A A ▷ B)).app _ c, (T.pull (snd A A ▷ B)).app _ c)), IsInvertibleEdge a) :
    AreNaturallyEquivalent
      (((T.pull (fst A A) ⊗ₘ T.pull (snd A A)) ≫ T.tensor (A ⊗ A)) ≫ T.push μ[A] ≫
        T.kernelFunctor A B c)
      ((T.kernelFunctor A B c ⊗ₘ T.kernelFunctor A B c) ≫ T.tensor B) := by
  let F := (Functor.const (Discrete PUnit.{1})).obj (mapHoObj (D A ⊗ D A) (fst (D A) (D A)))
  let G := (Functor.const (Discrete PUnit.{1})).obj (mapHoObj (D A ⊗ D A) (snd (D A) (D A)))
  have i := ((T.theory (D A ⊗ D A)).transformPushMul hW (mapHoObj _ (SSet.const c))
    (T.nonempty_iso_bx bx).some F G).app ⟨PUnit.unit⟩
  simp only [KernelTheory.transform, Functor.comp_obj, Functor.prod'_obj, Functor.const_obj_obj, F,
    G, theory_pull_obj, theory_tensor_obj, theory_push_obj] at i
  refine (nonempty_mapHoObj_iso_iff _).1 ⟨eqToIso (congrArg _ ?_) ≪≫ i ≪≫
    eqToIso (congrArg _ ?_)⟩
  · simp [comp_lift_assoc, SSet.comp_const]
  · simp only [← lift_fst_comp_snd_comp, comp_lift_assoc, SSet.comp_const, Category.assoc]

omit [GrpObj A] hW hm

omit [CartesianMonoidalCategory S] in
/-- Tensoring with `x` and then with `x'` is the identity when `x ⊗ x'` is the unit. -/
theorem areNaturallyEquivalent_tensor_const_comp {X : S} {x x' : (D X) _⦋0⦌}
    (h : AreNaturallyEquivalent (SSet.const (X := D X) ((T.tensor X).app _ (x, x')))
      (SSet.const (T.unit X))) :
    AreNaturallyEquivalent
      ((lift (𝟙 (D X)) (SSet.const x) ≫ T.tensor X) ≫
        lift (𝟙 (D X)) (SSet.const x') ≫ T.tensor X) (𝟙 (D X)) := by
  have h₁ := (T.assoc X).comp_left (lift (lift (𝟙 (D X)) (SSet.const x)) (SSet.const x'))
  rw [lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc] at h₁
  have h₃ : lift (SSet.const x) (SSet.const x') ≫ T.tensor X =
      (SSet.const ((T.tensor X).app _ (x, x')) : D X ⟶ D X) :=
    SSet.const_comp (X := D X) (Y := D X ⊗ D X) (x, x') (T.tensor X)
  rw [h₃] at h₁
  have h₄ := (T.comm X).comp_left (lift (𝟙 (D X)) (SSet.const (T.unit X)))
  rw [lift_braiding_hom_assoc] at h₄
  rw [Category.assoc, comp_lift_assoc (T.tensor X), Category.comp_id, SSet.comp_const,
    comp_lift_assoc, SSet.comp_const]
  exact ((h₁.trans (((areNaturallyEquivalent_refl _).prod_lift h).comp_right _)).trans h₄).trans
    (T.leftUnit X)

/-- Inversion of a group object is an equivalence of its quasicategory. -/
theorem isEquivalence_pull_inv (X : S) [GrpObj X] : IsEquivalence (T.pull ι[X]) := by
  have h := T.pullComp ι[X] ι[X]
  rw [GrpObj.inv_comp_inv] at h
  have h' := h.trans (T.pullId X)
  exact ⟨inferInstance, inferInstance, _, h'.symm, h'⟩

/-- Tensoring with the pullbacks of inverse objects of the base are inverse to each other. -/
theorem areNaturallyEquivalent_tensor_pull_comp (X : S) {e e' : (D (𝟙_ S)) _⦋0⦌}
    (h : AreNaturallyEquivalent (SSet.const (X := D X) ((T.tensor (𝟙_ S)).app _ (e, e')))
      (SSet.const (T.unit (𝟙_ S)))) :
    AreNaturallyEquivalent
      ((lift (𝟙 (D X)) (SSet.const ((T.pull (toUnit X)).app _ e)) ≫ T.tensor X) ≫
        lift (𝟙 (D X)) (SSet.const ((T.pull (toUnit X)).app _ e')) ≫ T.tensor X) (𝟙 (D X)) := by
  obtain ⟨s, hs⟩ := ((T.pullTensor (toUnit X)).symm).exists_edge (e, e')
  obtain ⟨t, ht⟩ := T.pullUnit (toUnit X)
  have h₂ := h.comp_right (T.pull (toUnit X))
  rw [SSet.const_comp, SSet.const_comp] at h₂
  exact T.areNaturallyEquivalent_tensor_const_comp
    (((areNaturallyEquivalent_const_of_edge s hs).trans h₂).trans
      (areNaturallyEquivalent_const_of_edge t ht))

/-- Tensoring with the pullback of an invertible object of the base is an equivalence. -/
theorem isEquivalence_tensor_pull_toUnit (X : S) {e e' : (D (𝟙_ S)) _⦋0⦌}
    (h : ∃ a : SSet.Edge ((T.tensor (𝟙_ S)).app _ (e, e')) (T.unit (𝟙_ S)),
      IsInvertibleEdge a) :
    IsEquivalence (lift (𝟙 (D X)) (SSet.const ((T.pull (toUnit X)).app _ e)) ≫ T.tensor X) := by
  obtain ⟨s, hs⟩ := (T.comm (𝟙_ S)).exists_edge (e', e)
  have he := areNaturallyEquivalent_const_of_edge (P := D X) h.choose h.choose_spec
  exact ⟨inferInstance, inferInstance, _,
    (T.areNaturallyEquivalent_tensor_pull_comp X he).symm,
    T.areNaturallyEquivalent_tensor_pull_comp X
      ((areNaturallyEquivalent_const_of_edge s hs).trans he)⟩

/-- **The integral functor of a biextension with invertible pushforwards at the origins is an
equivalence.** -/
theorem isEquivalence_kernelFunctor [GrpObj A] [GrpObj B] (hW : ProjectionsIn W) (hA : W μ[A])
    (hB : W μ[B]) (c : (D (A ⊗ B)) _⦋0⦌) {eA eA' eB eB' : (D (𝟙_ S)) _⦋0⦌}
    (hAe : ∃ a : SSet.Edge ((T.tensor (𝟙_ S)).app _ (eA, eA')) (T.unit (𝟙_ S)),
      IsInvertibleEdge a)
    (hBe : ∃ a : SSet.Edge ((T.tensor (𝟙_ S)).app _ (eB, eB')) (T.unit (𝟙_ S)),
      IsInvertibleEdge a)
    (bxA : ∃ a : SSet.Edge ((T.pull (μ[A] ▷ B)).app _ c) ((T.tensor _).app _
      ((T.pull (fst A A ▷ B)).app _ c, (T.pull (snd A A ▷ B)).app _ c)), IsInvertibleEdge a)
    (sigmaA : ∃ a : SSet.Edge ((T.push (fst A B)).app _ c) ((T.push η[A]).app _ eA),
      IsInvertibleEdge a)
    (bxB : ∃ a : SSet.Edge ((T.pull (A ◁ μ[B])).app _ c) ((T.tensor _).app _
      ((T.pull (A ◁ fst B B)).app _ c, (T.pull (A ◁ snd B B)).app _ c)), IsInvertibleEdge a)
    (sigmaB : ∃ a : SSet.Edge ((T.push (snd A B)).app _ c) ((T.push η[B]).app _ eB),
      IsInvertibleEdge a) :
    IsEquivalence (T.kernelFunctor A B c) :=
  IsEquivalence.of_two_out_of_six
    (((T.isEquivalence_pull_inv B).comp
      (T.isEquivalence_tensor_pull_toUnit B hBe)).of_areNaturallyEquivalent
        (T.inversionExchange hW hB c eB bxB sigmaB).symm)
    (((T.isEquivalence_pull_inv A).comp
      (T.isEquivalence_tensor_pull_toUnit A hAe)).of_areNaturallyEquivalent
        (T.inversion hW hA c eA bxA sigmaA).symm)

end InfinityCat.KernelFunctors
