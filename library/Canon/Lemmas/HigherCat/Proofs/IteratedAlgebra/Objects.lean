import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.ChainFactorization.Powers.FullCurrying
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Basic

/-!
# The objects of the iterated algebras

The objects of `Alg^(n)(C)` are the maps from the nerve of `(Δⁿ)ᵒᵖ` to `C^⊗` over the cut functor
that send inert edges to coCartesian edges, and the object of `C` underlying such an algebra is the
value at `([1], …, [1])`.

## Main definitions and results

* `HigherCat.algebraSections C n`: the maps of this kind
* `HigherCat.exists_iteratedAlgebras_objects_isIso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FieldTheoryResults.DefectTriple

noncomputable section

namespace HigherCat

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The smash product with a point on the right. -/
theorem smash_one_right {J : Type*} [Category J] (A B : J ⥤ FinPtd.{u})
    (hB : B = (Functor.const J).obj (FinPtd.of 1)) : Functor.prod' A B ⋙ FinPtd.smash = A := by
  subst hB
  have hobj : ∀ i, (Functor.prod' A ((Functor.const J).obj (FinPtd.of 1)) ⋙ FinPtd.smash).obj i =
      A.obj i := fun i => congrArg FinPtd.of (mul_one _)
  refine CategoryTheory.Functor.hext hobj fun i j f => FinPtd.heq_of_forall (hobj i) (hobj j) ?_
  intro (x : Fin ((A.obj i).card * 1)) (y : Fin (A.obj i).card) hxy
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain rfl : b = 0 := Subsingleton.elim _ _
  obtain rfl : a = y := Fin.ext (Eq.trans (by simp) hxy)
  refine (congrArg (Option.map Fin.val) (smash_map_apply (A.map f) (𝟙 (FinPtd.of 1)) a 0)).trans ?_
  rcases A.map f a with _ | a'
  · rfl
  · exact congrArg some ((finProdFinEquiv_apply_val (a', (0 : Fin 1))).trans (by simp))

/-- The smash product with a point on the left. -/
theorem smash_one_left {J : Type*} [Category J] (A B : J ⥤ FinPtd.{u})
    (hB : B = (Functor.const J).obj (FinPtd.of 1)) : Functor.prod' B A ⋙ FinPtd.smash = A := by
  subst hB
  have hobj : ∀ i, (Functor.prod' ((Functor.const J).obj (FinPtd.of 1)) A ⋙ FinPtd.smash).obj i =
      A.obj i := fun i => congrArg FinPtd.of (one_mul _)
  refine CategoryTheory.Functor.hext hobj fun i j f => FinPtd.heq_of_forall (hobj i) (hobj j) ?_
  intro (x : Fin (1 * (A.obj i).card)) (y : Fin (A.obj i).card) hxy
  obtain ⟨⟨b, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain rfl : b = 0 := Subsingleton.elim _ _
  obtain rfl : a = y := Fin.ext (Eq.trans (by simp) hxy)
  refine (congrArg (Option.map Fin.val) (smash_map_apply (𝟙 (FinPtd.of 1)) (A.map f) 0 a)).trans ?_
  change Option.map Fin.val ((A.map f a).map fun y' => finProdFinEquiv ((0 : Fin 1), y')) = _
  rcases A.map f a with _ | a'
  · rfl
  · exact congrArg some ((finProdFinEquiv_apply_val ((0 : Fin 1), a')).trans (by simp))

/-- The constant chains at `{*, 1}`. -/
theorem const_pt_one_app {X : SSet.{u}} {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    (SSet.const (NFin.pt 1) : X ⟶ NFin.{u}).app d x =
      (Functor.const (Fin (d.unop.len + 1))).obj (FinPtd.of.{u} 1) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The cut functor sends `([1], …, [1])` to `{*, 1}`. -/
theorem NDelta.cut_app_corolla (n : ℕ) :
    (NDelta.cut.{u} n).app _ (NDelta.corolla n) = NFin.pt 1 :=
  ComposableArrows.ext₀ (congrArg FinPtd.of (Finset.prod_eq_one fun _ _ => rfl))

/-- The underlying objects of a family of algebras form a family with the same members. -/
theorem associativeAlgebras.forget_comp :
    associativeAlgebras.forget C ≫ C.proj = (associativeAlgebras C).proj := by
  refine (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) (powers.eval_comp _ _)).trans ?_)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine smash_one_right _ _ (Eq.trans ?_ (const_pt_one_app x))
  rw [← NDelta.cut_app_corolla 1, ← const_comp]
  rfl

/-- The object underlying an iterated algebra lies over the same pointed set. -/
theorem iteratedAlgebras.forget_comp (n : ℕ) :
    iteratedAlgebras.forget C n ≫ C.proj = (iteratedAlgebras C n).proj := by
  induction n with
  | zero => exact Category.id_comp _
  | succ n ih => exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ih).trans
      (associativeAlgebras.forget_comp _))

/-- The slice of the pairing at `{*, 1}` is the cut functor. -/
theorem lift_smashPairing_cut (n : ℕ) :
    lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ smashPairing (NDelta.cut.{u} n) = NDelta.cut n := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact smash_one_left _ _ (const_pt_one_app x)

/-- An isomorphism over the base restricts to the fibres. -/
theorem exists_fibre_map_isIso {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (φ : X ⟶ Y) [IsIso φ]
    (h : φ ≫ q = p) (z : S _⦋0⦌) :
    ∃ f : (fibre p z : SSet.{u}) ⟶ (fibre q z : SSet.{u}),
      f ≫ (fibre q z).ι = (fibre p z).ι ≫ φ ∧ IsIso f := by
  have h' : inv φ ≫ p = q := by rw [← h, IsIso.inv_hom_id_assoc]
  refine ⟨Subcomplex.lift ((fibre p z).ι ≫ φ) (range_le_fibre _ _ _
      (by rw [Category.assoc, h, fibre_ι_comp])), Subcomplex.lift_ι _ _,
    Subcomplex.lift ((fibre q z).ι ≫ inv φ) (range_le_fibre _ _ _
      (by rw [Category.assoc, h', fibre_ι_comp])), ?_, ?_⟩
  · rw [← cancel_mono (fibre p z).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (fibre q z).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The maps from the nerve of `(Δⁿ)ᵒᵖ` to `C^⊗` over the cut functor that send inert edges to
coCartesian edges. -/
abbrev algebraSections (n : ℕ) : ((ihom (NDelta.{u} n)).obj C.total).Subcomplex :=
  fullSections C.proj (NDelta.cut n) {a | ∀ e, NDelta.IsInertEdge e →
    IsCoCartesianEdge C.proj (((homVertexEquiv _ C.total).symm a).app (op ⦋1⦌) e)}

/-- **The objects of `Alg^(n)(C)`** are the maps from the nerve of `(Δⁿ)ᵒᵖ` to `C^⊗` over the cut
functor that send inert edges to coCartesian edges, and the object of `C` that underlies such an
algebra is its value at `([1], …, [1])`. -/
theorem exists_iteratedAlgebras_objects_isIso (n : ℕ) :
    ∃ φ : (underlying (iteratedAlgebras C (n + 1)).proj : SSet.{u}) ⟶
        (algebraSections C (n + 1) : SSet.{u}),
      φ ≫ (algebraSections C (n + 1)).ι ≫ evalVertex C.total (NDelta.corolla (n + 1)) =
        (underlying (iteratedAlgebras C (n + 1)).proj).ι ≫ iteratedAlgebras.forget C (n + 1) ∧
      IsIso φ := by
  obtain ⟨φ, hφ, hφE, hφi⟩ := exists_iteratedAlgebras_isIso C n
  obtain ⟨f, hf, hfi⟩ := exists_fibre_map_isIso φ hφ (NFin.pt 1)
  let W := markedPowers C.proj (smashPairing (NDelta.cut (n + 1))) {e | NDelta.IsInertEdge e}
  let F := fibre (markedPowers.proj C.proj (smashPairing (NDelta.cut (n + 1)))
    {e | NDelta.IsInertEdge e}) (NFin.pt 1)
  obtain ⟨g, hg, hgi⟩ : ∃ g : (algebraSections C (n + 1) : SSet.{u}) ⟶ (F : SSet.{u}),
      _ ◁ (g ≫ F.ι ≫ W.ι) ≫ powers.eval C.proj (smashPairing (NDelta.cut (n + 1))) =
        MonoidalClosed.uncurry (algebraSections C (n + 1)).ι ∧ IsIso g := by
    have key := exists_fibreCurrying_isIso (q := C.proj)
      (β := smashPairing (NDelta.cut (n + 1))) (M := {e | NDelta.IsInertEdge e}) (NFin.pt 1)
    rw [lift_smashPairing_cut] at key
    exact key
  have e₁ : (algebraSections C (n + 1)).ι ≫ evalVertex C.total (NDelta.corolla (n + 1)) =
      lift (SSet.const (NDelta.corolla (n + 1))) (g ≫ F.ι ≫ W.ι) ≫
        powers.eval C.proj (smashPairing (NDelta.cut (n + 1))) := by
    rw [← Category.id_comp (g ≫ F.ι ≫ W.ι), ← lift_whiskerLeft_assoc, hg, evalVertex,
      MonoidalClosed.uncurry_eq, comp_lift_assoc, lift_whiskerLeft_assoc, comp_const,
      Category.comp_id, Category.id_comp]
  refine ⟨f ≫ inv g, ?_, IsIso.comp_isIso' hfi inferInstance⟩
  rw [e₁, Category.assoc, comp_lift_assoc, comp_lift_assoc, IsIso.inv_hom_id_assoc, comp_const,
    comp_const, reassoc_of% hf, ← hφE, comp_lift_assoc, comp_const]

end HigherCat

end
