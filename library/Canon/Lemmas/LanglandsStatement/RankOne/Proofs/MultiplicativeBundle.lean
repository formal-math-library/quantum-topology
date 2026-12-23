import Canon.Lemmas.DerivedGeometry.Proofs.LineBundleTensor
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareMultiplicative

/-!
# Bundles multiplicative along the Picard stack

A sheaf on `S × Pic_dR` is multiplicative if its pullback along the tensor product of line
bundles is the tensor product of those along the two projections.  Pullbacks in the first factor
and tensor products of multiplicative sheaves are multiplicative, and a multiplicative line bundle
on a model of the local systems restricting to the universal one gives a Poincaré bundle.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, Section 0.3.

## Main definitions and results

* `LanglandsStatement.RankOne.IsMultiplicativeBundle m P`;
* `LanglandsStatement.RankOne.IsMultiplicativeBundle.pullback`,
  `LanglandsStatement.RankOne.IsMultiplicativeBundle.of_iso_tensor`;
* `LanglandsStatement.RankOne.exists_hasPoincareLaws_of_model`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
  InfinityCat.Operators MonoidalCategory

namespace DerivedGeometry.Prestack

open PerfectStacks

variable {k : Type u} [CommRing k] {W W' X X' X'' Y Y' Y'' : Prestack k}

/-- Composites of products of maps are products of composites. -/
theorem prod.map_map (α : X ⟶ X') (β : Y ⟶ Y') (α' : X' ⟶ X'') (β' : Y' ⟶ Y'') :
    prod.map α β ≫ prod.map α' β' = prod.map (α ≫ α') (β ≫ β') :=
  (prod.lift_map _ _ _ _).trans
    (congrArg₂ prod.lift (Category.assoc _ _ _) (Category.assoc _ _ _))

variable [Algebra ℚ k] (hW : IsSymmetricMonoidal (qcohProj W))
  (hW' : IsSymmetricMonoidal (qcohProj W'))

/-- Classes of tensor products pull back to tensor products. -/
theorem nonempty_homotopyClass_pullback_iso_tensor (f : W ⟶ W')
    {x y t : (QCoh W' : SSet.{u + 1}) _⦋0⦌}
    (i : homotopyClass hW' t ≅ homotopyClass hW' x ⊗ homotopyClass hW' y) :
    Nonempty (homotopyClass hW ((underlyingPullback f).app (op ⦋0⦌) t) ≅
      homotopyClass hW ((underlyingPullback f).app (op ⦋0⦌) x) ⊗
        homotopyClass hW ((underlyingPullback f).app (op ⦋0⦌) y)) := by
  have := quasicategory_dgAlgebra k
  have h : IsTensorOf (qcohProj W') (fun j => (![x, y] j).1) t.1 := by
    convert (isTensorOf_pair_iff (C := qcohTensorCategory W' hW')).2 ⟨i⟩ using 1
    funext j
    fin_cases j <;> rfl
  refine (isTensorOf_pair_iff (C := qcohTensorCategory W hW)).1 ?_
  convert isTensorOf_underlyingPullback f h using 1
  funext j
  fin_cases j <;> rfl

end DerivedGeometry.Prestack

namespace LanglandsStatement.RankOne

open ClassicalLanglands DerivedGeometry.Prestack DerivedGeometry.PerfectStacks

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
  {S S' : Prestack k}

/-- The pullback of a sheaf on `S × Pic_dR` along a map of pairs of line bundles. -/
abbrev pullAlong (F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (P : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.QCoh (Prestack.prod S (picardSquare X).deRham) : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (Prestack.prod.map (𝟙 S)
    (ClassicalPrestack.deRhamMap F))).app (op ⦋0⦌) P

/-- A sheaf on `S × Pic_dR` is multiplicative if its pullback along `m` is the tensor product of
those along the two projections. -/
def IsMultiplicativeBundle
    (P : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsTensorOf (Prestack.qcohProj _)
    ![(pullAlong (picardSquareFst X) P).1, (pullAlong (picardSquareSnd X) P).1]
    (pullAlong m P).1

variable {m}
  {P Q T : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}

/-- Multiplicativity in the monoidal homotopy category. -/
theorem isMultiplicativeBundle_iff
    (hY : IsSymmetricMonoidal (qcohProj (Prestack.prod S (picardSquare X).deRham))) :
    IsMultiplicativeBundle m P ↔ Nonempty (homotopyClass hY (pullAlong m P) ≅
      homotopyClass hY (pullAlong (picardSquareFst X) P) ⊗
        homotopyClass hY (pullAlong (picardSquareSnd X) P)) :=
  isTensorOf_pair_iff (C := qcohTensorCategory _ hY)

/-- Pullback in the first factor keeps multiplicativity. -/
theorem IsMultiplicativeBundle.pullback (hP : IsMultiplicativeBundle m P) (e : S' ⟶ S) :
    IsMultiplicativeBundle m ((Prestack.underlyingPullback (Prestack.prod.map e
      (𝟙 (picardPrestack X).deRham))).app (op ⦋0⦌) P) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨i⟩ := (isMultiplicativeBundle_iff (isSymmetricMonoidal_qcohProj hq _)).1 hP
  refine (isMultiplicativeBundle_iff (isSymmetricMonoidal_qcohProj hq _)).2 ?_
  have key : ∀ F, pullAlong F ((Prestack.underlyingPullback (Prestack.prod.map e
      (𝟙 (picardPrestack X).deRham))).app (op ⦋0⦌) P) =
        (Prestack.underlyingPullback (Prestack.prod.map e (𝟙 (picardSquare X).deRham))).app
          (op ⦋0⦌) (pullAlong F P) := fun F =>
    (underlyingPullback_underlyingPullback _ _ P).trans ((congrArg
      (fun t => (Prestack.underlyingPullback t).app (op ⦋0⦌) P)
      ((prod.map_map _ _ _ _).trans (Eq.trans (by simp) (prod.map_map _ _ _ _).symm))).trans
        (underlyingPullback_underlyingPullback _ _ P).symm)
  rw [key, key, key]
  exact nonempty_homotopyClass_pullback_iso_tensor _ _ _ i

/-- **A tensor product of multiplicative sheaves is multiplicative.** -/
theorem IsMultiplicativeBundle.of_iso_tensor (hP : IsMultiplicativeBundle m P)
    (hQ : IsMultiplicativeBundle m Q)
    (hY : IsSymmetricMonoidal (qcohProj (Prestack.prod S (picardPrestack X).deRham)))
    (i : homotopyClass hY T ≅ homotopyClass hY P ⊗ homotopyClass hY Q) :
    IsMultiplicativeBundle m T := by
  have := quasicategory_dgAlgebra k
  have hY₂ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (Prestack.prod S (picardSquare X).deRham)
  obtain ⟨a⟩ := (isMultiplicativeBundle_iff hY₂).1 hP
  obtain ⟨b⟩ := (isMultiplicativeBundle_iff hY₂).1 hQ
  have h := fun F => nonempty_homotopyClass_pullback_iso_tensor hY₂ hY
    (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap F)) i
  obtain ⟨t⟩ := h m
  obtain ⟨t₁⟩ := h (picardSquareFst X)
  obtain ⟨t₂⟩ := h (picardSquareSnd X)
  exact (isMultiplicativeBundle_iff hY₂).2 ⟨t ≪≫ tensorIso a b ≪≫
    ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, by simp, by simp⟩ ≪≫ (tensorIso t₁ t₂).symm⟩

/-- A sheaf isomorphic to a multiplicative one is multiplicative. -/
theorem IsMultiplicativeBundle.of_iso (hP : IsMultiplicativeBundle m P)
    (i : hoObj Q ≅ hoObj P) : IsMultiplicativeBundle m Q := by
  have := quasicategory_dgAlgebra k
  have hY₂ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (Prestack.prod S (picardSquare X).deRham)
  obtain ⟨a⟩ := (isMultiplicativeBundle_iff hY₂).1 hP
  have h : ∀ F, Nonempty (homotopyClass hY₂ (pullAlong F Q) ≅ homotopyClass hY₂ (pullAlong F P)) :=
    fun F => (nonempty_hoObj_iso_iff hY₂).1 (ZeroOnPoint.map_iso
      (Prestack.underlyingPullback (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap F))) ⟨i⟩)
  obtain ⟨t⟩ := h m
  obtain ⟨t₁⟩ := h (picardSquareFst X)
  obtain ⟨t₂⟩ := h (picardSquareSnd X)
  exact (isMultiplicativeBundle_iff hY₂).2 ⟨t ≪≫ a ≪≫ (tensorIso t₁ t₂).symm⟩

variable {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **A Poincaré bundle from a model of the local systems**: a multiplicative line bundle on
`S × Pic_dR` whose pullback to `LS × X_dR` along a map to the model and the Abel–Jacobi map is the
universal local system pulls back to a Poincaré bundle. -/
theorem exists_hasPoincareLaws_of_model (e : localSystems X Z ⟶ S)
    (hP : IsLineBundle _ P) (hm : IsMultiplicativeBundle m P)
    (ha : Nonempty (hoObj ((Prestack.underlyingPullback (Prestack.prod.map e
      (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _))).app (op ⦋0⦌) P) ≅
        hoObj (universalBundle L))) :
    ∃ P', HasPoincareLaws L a m P' := by
  refine ⟨_, hP.pullback (Prestack.prod.map e (𝟙 (picardPrestack X).deRham)), ?_, hm.pullback e⟩
  rw [underlyingPullback_underlyingPullback, prod.map_map]
  simpa using ha

end LanglandsStatement.RankOne

end
