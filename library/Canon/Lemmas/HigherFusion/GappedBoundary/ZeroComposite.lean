/-
Zero 1-morphisms and zero 2-morphisms of the Morita 3-category of finitely cocomplete
categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.Lemmas.TensorCat.ZeroCat
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.Lemmas.TensorCat.DegenerateMonoidal

/-!
# Zero cells of `Alg₁(Cat_k)`

* `HigherFusion.BimodCatC.zero A B`: the zero 1-morphism.
* `HigherFusion.BimodCatC.zeroMor M N`: the zero 2-morphism.
* `HigherFusion.BimodCatC.Composite.ofIsZero`: a zero 1-morphism is the composite of two
  1-morphisms one of which is zero.
* 2-morphisms with zero values are isomorphic, and composition along an object and
  associativity equivalences into a zero 1-morphism are arbitrary.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction ZeroObject

universe w

namespace BimodCatC

variable {k : Type w} [Field k] {A B : TensorCatC k}

/-- The zero 1-morphism between two tensor categories: the zero category, on which every
object acts as the identity. -/
noncomputable def zero (A B : TensorCatC k) : BimodCatC k A B :=
  letI : MonoidalLeftAction B.carrier ZeroCat.{w, w + 1} := trivialLeftAction B.carrier ZeroCat
  letI : MonoidalRightAction A.carrier ZeroCat.{w, w + 1} :=
    trivialRightAction A.carrier ZeroCat
  haveI : EssentiallySmall.{w} ZeroCat.{w, w + 1} :=
    (essentiallySmall_iff _).2
      ⟨small_of_surjective
          (f := fun _ : PUnit.{w + 1} => toSkeleton (default : ZeroCat.{w, w + 1}))
          fun x => ⟨PUnit.unit,
            Quotient.inductionOn x fun _ => congrArg toSkeleton (Subsingleton.elim _ _)⟩,
        inferInstance⟩
  { carrier := ZeroCat.{w, w + 1}
    bimodule :=
      { middleAssocIso := fun _ m _ => Iso.refl m
        middleAssocIso_hom_naturality := fun _ _ _ => Subsingleton.elim _ _
        pentagon_left := fun _ _ _ _ => Subsingleton.elim _ _
        pentagon_right := fun _ _ _ _ => Subsingleton.elim _ _
        triangle_left := fun _ _ => Subsingleton.elim _ _
        triangle_right := fun _ _ => Subsingleton.elim _ _ }
    leftAction_bilinear :=
      ⟨fun _ => isRightExactLinear_toZeroCat _, fun _ => isRightExactLinear_toZeroCat _⟩
    rightAction_bilinear :=
      ⟨fun _ => isRightExactLinear_toZeroCat _, fun _ => isRightExactLinear_toZeroCat _⟩ }

/-- The objects of the zero 1-morphism are zero. -/
theorem isZero_zero_obj (A B : TensorCatC k) (x : (zero A B).carrier) : IsZero x :=
  ZeroCat.isZero x

/-- The zero 2-morphism between two 1-morphisms. -/
noncomputable def zeroMor (M N : BimodCatC k A B) : M ⟶ N :=
  haveI : HasZeroObject N.carrier := hasZeroObject_of_hasInitial_object
  let F : M.carrier ⥤ N.carrier := (Functor.const _).obj 0
  have hz : ∀ m, IsZero (F.obj m) := fun _ => isZero_zero _
  have hl : ∀ (c : B.carrier) (m : M.carrier), IsZero (c ⊙ₗ F.obj m) := fun c m => by
    have := (N.leftAction_bilinear.1 c).1
    exact ((MonoidalLeftAction.curriedAction B.carrier N.carrier).obj c).map_isZero (hz m)
  have hr : ∀ (m : M.carrier) (c : A.carrier), IsZero (F.obj m ⊙ᵣ c) := fun m c => by
    have := (N.rightAction_bilinear.1 c).1
    exact ((MonoidalRightAction.curriedAction A.carrier N.carrier).obj c).map_isZero (hz m)
  letI : F.LeftLinear B.carrier := FiniteModules.leftLinearOfLineator F
    (fun c m => (hl c m).iso (hz _))
    (fun _ _ => (hz _).eq_of_tgt _ _) (fun _ _ _ _ => (hz _).eq_of_tgt _ _)
    (fun _ _ _ => (hz _).eq_of_tgt _ _) (fun _ => (hz _).eq_of_tgt _ _)
  letI : F.RightLinear A.carrier := FiniteModules.rightLinearOfLineator F
    (fun m c => (hr m c).iso (hz _))
    (fun _ _ _ _ => (hz _).eq_of_tgt _ _) (fun _ _ => (hz _).eq_of_tgt _ _)
    (fun _ _ _ => (hz _).eq_of_tgt _ _) (fun _ => (hz _).eq_of_tgt _ _)
  { toFunctor := F
    isRightExactLinear := isRightExactLinear_const_of_isZero (isZero_zero _)
    middle := fun _ _ _ => (hz _).eq_of_src _ _ }

/-- The values of the zero 2-morphism are zero. -/
theorem isZero_zeroMor_obj (M N : BimodCatC k A B) (m : M.carrier) :
    IsZero ((zeroMor M N).toFunctor.obj m) :=
  haveI : HasZeroObject N.carrier := hasZeroObject_of_hasInitial_object
  isZero_zero _

/-- Two 2-morphisms with zero values are isomorphic. -/
theorem nonempty_iso_of_isZero {M N : BimodCatC k A B} {f g : M ⟶ N}
    (hf : ∀ m, IsZero (f.toFunctor.obj m)) (hg : ∀ m, IsZero (g.toFunctor.obj m)) :
    Nonempty (f ≅ g) := by
  refine ⟨⟨⟨{ app := fun m => ((hf m).iso (hg m)).hom, naturality := ?_ }, ?_, ?_⟩,
    ⟨{ app := fun m => ((hf m).iso (hg m)).inv, naturality := ?_ }, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact fun _ _ _ => (hf _).eq_of_src _ _
  · exact fun _ _ => (hf _).eq_of_src _ _
  · exact fun _ _ => (hf _).eq_of_src _ _
  · exact fun _ _ _ => (hg _).eq_of_src _ _
  · exact fun _ _ => (hg _).eq_of_src _ _
  · exact fun _ _ => (hg _).eq_of_src _ _
  · exact BimoduleFunctor.hom_ext (by ext m; exact (hf m).eq_of_src _ _)
  · exact BimoduleFunctor.hom_ext (by ext m; exact (hg m).eq_of_src _ _)

namespace Composite

variable {C : TensorCatC k}

/-- Example: the product with a zero 1-morphism is the zero 1-morphism. -/
noncomputable def ofIsZero {M : BimodCatC k A B} {N : BimodCatC k B C} {P : BimodCatC k A C}
    (h : (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n)
    (hP : ∀ p : P.carrier, IsZero p) : Composite M N P :=
  haveI : HasZeroObject P.carrier := hasZeroObject_of_hasInitial_object
  { functor :=
      { functor := (Functor.const _).obj ((Functor.const _).obj 0)
        isRightExactBilinear := isRightExactBilinear_of_forall_isZero _ fun _ _ => hP _
        balancing := fun _ _ _ => Iso.refl _
        balancing_naturality := fun _ _ _ => (hP _).eq_of_src _ _
        pentagon := fun _ _ _ _ => (hP _).eq_of_src _ _
        triangle := fun _ _ => (hP _).eq_of_src _ _ }
    isRelativeDeligneKellyProduct := by
      refine ⟨inferInstance, fun L _ _ _ _ => ?_⟩
      have : HasZeroObject L := hasZeroObject_of_hasInitial_object
      have hX : ∀ (G : P.carrier ⥤ L) (_ : IsRightExactLinear k G) (p : P.carrier),
          IsZero (G.obj p) := fun G hG p => by
        have := hG.1
        exact G.map_isZero (hP p)
      refine ⟨⟨fun {X Y} f g _ => ObjectProperty.hom_ext _ ?_⟩, ⟨fun {X Y} φ => ?_⟩,
        ⟨fun G => ?_⟩⟩
      · ext p
        exact (hX _ X.property p).eq_of_src _ _
      · refine ⟨ObjectProperty.homMk
          { app := fun _ => 0
            naturality := fun _ _ _ => (hX _ X.property _).eq_of_src _ _ },
          BalancedFunctor.Hom.ext ?_⟩
        ext n m
        exact (hX _ X.property _).eq_of_src _ _
      · have hG : ∀ n m, IsZero ((G.functor.obj n).obj m) := fun n m => by
          have := (G.isRightExactBilinear.1 n).1
          have := (G.isRightExactBilinear.2 m).1
          rcases h with h | h
          · exact (G.functor.obj n).map_isZero (h m)
          · exact (G.functor.flip.obj m).map_isZero (h n)
        refine ⟨⟨(Functor.const _).obj 0, isRightExactLinear_const_of_isZero (isZero_zero _)⟩,
          ⟨BalancedFunctor.isoMk
            (NatIso.ofComponents (fun n => NatIso.ofComponents
              (fun m => (isZero_zero L).iso (hG n m))
              fun _ => (isZero_zero L).eq_of_src _ _)
              fun _ => by ext m; exact (isZero_zero L).eq_of_src _ _)
            fun _ _ _ => (isZero_zero L).eq_of_src _ _⟩⟩
    leftLinear := fun m => FiniteModules.leftLinearOfLineator _
      (fun _ _ => (hP _).iso (hP _))
      (fun _ _ => (hP _).eq_of_src _ _) (fun _ _ _ _ => (hP _).eq_of_src _ _)
      (fun _ _ _ => (hP _).eq_of_src _ _) (fun _ => (hP _).eq_of_src _ _)
    rightLinear := fun n => FiniteModules.rightLinearOfLineator _
      (fun _ _ => (hP _).iso (hP _))
      (fun _ _ _ _ => (hP _).eq_of_src _ _) (fun _ _ => (hP _).eq_of_src _ _)
      (fun _ _ _ => (hP _).eq_of_src _ _) (fun _ => (hP _).eq_of_src _ _)
    isBimoduleBalanced :=
      ⟨fun _ _ _ _ _ => (hP _).eq_of_src _ _, fun _ _ _ => (hP _).eq_of_src _ _,
        fun _ _ _ _ => (hP _).eq_of_src _ _, fun _ _ _ _ => (hP _).eq_of_src _ _,
        fun _ _ _ _ => (hP _).eq_of_src _ _⟩ }

/-- Every 2-morphism into a zero composite is induced by any two 2-morphisms. -/
theorem isInduced_of_isZero {M M' : BimodCatC k A B} {N N' : BimodCatC k B C}
    {P P' : BimodCatC k A C} (c : Composite M N P) (c' : Composite M' N' P')
    (h : ∀ p : P'.carrier, IsZero p) (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') :
    c.IsInduced c' F G H :=
  ⟨fun _ _ => (h _).iso (h _), fun _ _ => (h _).eq_of_src _ _,
    fun _ _ _ => (h _).eq_of_src _ _, fun _ _ _ => (h _).eq_of_src _ _,
    fun _ _ _ => (h _).eq_of_src _ _⟩

/-- Every 2-morphism into a zero composite of three 1-morphisms is an associativity
equivalence. -/
theorem isAssociator_of_isZero {D : TensorCatC k} {M : BimodCatC k A B} {N : BimodCatC k B C}
    {L : BimodCatC k C D} {R : BimodCatC k B D} {Q : BimodCatC k A C} {X Y : BimodCatC k A D}
    (cR : Composite N L R) (cX : Composite M R X) (cQ : Composite M N Q) (cY : Composite Q L Y)
    (h : ∀ y : Y.carrier, IsZero y) (a : X ⟶ Y) : IsAssociator cR cX cQ cY a :=
  ⟨cR.isBimoduleBalanced, cX.isBimoduleBalanced, cQ.isBimoduleBalanced, cY.isBimoduleBalanced,
    fun _ _ _ => (h _).iso (h _), fun _ _ _ => (h _).eq_of_src _ _,
    fun _ _ _ _ => (h _).eq_of_src _ _, fun _ _ _ _ => (h _).eq_of_src _ _,
    fun _ _ _ _ => (h _).eq_of_src _ _, fun _ _ _ _ => (h _).eq_of_src _ _⟩

end Composite

end BimodCatC

end HigherFusion
