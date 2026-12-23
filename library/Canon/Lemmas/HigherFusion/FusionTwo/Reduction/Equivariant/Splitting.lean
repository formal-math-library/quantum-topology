/-
Separable monads split among equivariant objects.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Adjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.SplitObject
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Sections

/-!
# Separable monads split among equivariant objects

For a weak action on a 2-category in which separable monads split and whose categories of
1-morphisms are idempotent complete, separable monads split among the equivariant objects: the
structure descends to the splitting object downstairs and the adjunction, the identification with
the monad and the section of the counit are compatible.

* `HigherFusion.Reduction.MergeData.Equivariant.separableMonadsSplit`: separable monads split.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.MergeData.Equivariant

variable {K : Type} [Mul K] {M : Type u} [Bicategory.{w, v} M] {D : MergeData K M}

variable (D) in
/-- **Separable monads split among equivariant objects.** -/
theorem separableMonadsSplit [∀ x y : M, IsIdempotentComplete (x ⟶ y)]
    (hM : SeparableMonadsSplit M) : SeparableMonadsSplit D.Equivariant := by
  intro a P _ hP
  let : MonObj P.1.hom :=
    { one := (monadUnit P).1
      mul := (monadMul P).1
      one_mul := congrArg Subtype.val (MonObj.one_mul P)
      mul_one := congrArg Subtype.val (MonObj.mul_one P)
      mul_assoc := congrArg Subtype.val (MonObj.mul_assoc P) }
  obtain ⟨sec, h₁, h₂, h₃⟩ := hP
  obtain ⟨c, l, r, T, hT⟩ := hM a.obj P.1.hom ⟨sec.1, congrArg Subtype.val h₁,
    congrArg Subtype.val h₂, congrArg Subtype.val h₃⟩
  let S : Codescent (monadMul P).1 (monadUnit P).1 l := Codescent.ofMonadSplitting T
  let b := splitObject P S
  let F : a ⟶ b := splitFree P S
  have i (g : K) := @isIso_mateEquiv _ _ _ _ _ _ _ _ _ _ _ _ T.adj ((D.T g).mapAdjunction T.adj)
    (a.pt_isEquivalence g) (b.pt_isEquivalence g) (F.1.sq g).inv (Iso.isIso_inv _)
  let R : b.toPointed ⟶ a.toPointed := ⟨r, fun g ↦ @asIso _ _ _ _ _ (i g)⟩
  have hR (g : K) : Bicategory.mateEquiv T.adj ((D.T g).mapAdjunction T.adj) (F.1.sq g).inv =
      (R.sq g).hom :=
    rfl
  let U : b ⟶ a := ⟨R, (mem_iff_of_mate F.1 R T.adj hR).1 F.2⟩
  let A : F ⊣ U := adjunctionMk (Pointed.adjunction F.1 R T.adj hR)
  let θ : P.1 ⟶ (F ≫ U).1 :=
    (ρ_ P).inv ≫ P ◁ A.unit ≫ (α_ P F U).inv ≫ splitAct P S ▷ U
  have hθ : θ.1 = T.ψ.inv := by
    change (ρ_ P.1.hom).inv ≫ P.1.hom ◁ T.adj.unit ≫ (α_ P.1.hom l r).inv ≫
      (T.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ T.adj.counit ≫ (ρ_ l).hom) ▷ r = T.ψ.inv
    calc _ = 𝟙 _ ⊗≫ (P.1.hom ◁ T.adj.unit ≫ T.ψ.inv ▷ (l ≫ r)) ⊗≫
          l ◁ T.adj.counit ▷ r ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ T.ψ.inv ▷ 𝟙 a.obj ⊗≫ l ◁ rightZigzag T.adj.unit T.adj.counit ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, rightZigzag]; bicategory
      _ = _ := by rw [T.adj.right_triangle]; bicategory
  have hψ : Pointed.IsCompat P.1 (F ≫ U).1 T.ψ.inv := hθ ▸ θ.2
  let Ψ : F ≫ U ≅ P := (isoMk (Pointed.isoMk T.ψ.symm hψ)).symm
  obtain ⟨t, ht, htε⟩ := S.exists_section (congrArg Subtype.val (MonObj.one_mul P))
    (congrArg Subtype.val (MonObj.mul_one P)) sec.1 (congrArg Subtype.val h₃)
    (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
  let Θ : F ≫ 𝟙 b ⟶ F ≫ U ≫ F :=
    (ρ_ F).hom ≫ (λ_ F).inv ≫ monadUnit P ▷ F ≫ sec ▷ F ≫ (α_ P P F).hom ≫
      P ◁ splitAct P S ≫ Ψ.inv ▷ F ≫ (α_ F U F).hom
  have hΘ : Θ.1 = l ◁ t := ht.symm
  have ht' : Pointed.IsCompat (𝟙 b.toPointed) (R ≫ F.1) t :=
    Pointed.isCompat_of_whiskerLeft (fun _ : Unit ↦ F.1)
      (fun h ↦ S.whiskerLeft_injective (h ())) fun _ ↦ hΘ ▸ Θ.2
  refine ⟨b, F, U,
    { adj := A
      ψ := Ψ
      unit_ψ := Pointed.hom₂_ext T.unit_ψ
      mul_ψ := Pointed.hom₂_ext T.mul_ψ }, ?_⟩
  exact IsSplitEpi.mk' ⟨(⟨t, ht'⟩ : 𝟙 b.toPointed ⟶ R ≫ F.1), Pointed.hom₂_ext htε⟩

end HigherFusion.Reduction.MergeData.Equivariant
