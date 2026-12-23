import Canon.Lemmas.LanglandsTheory.ChainMoves.Push
import Canon.Lemmas.LanglandsTheory.Spherical.NodeMaps
import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.LanglandsTheory.UnitLocus.Connected

/-!
# Chains with one move have a morphism

Two chains each of whose nodes restricts from one of two nodes, with sections there whose move on
the common disc is the image of that of the other chain, are related by a morphism that takes the
sections to the sections.  So a bundle with a trivialisation is determined by its loop.

## Main results

* `LanglandsTheory.LoopFamilies.exists_chainHom_of_moves`: the morphism.
* `LanglandsTheory.LoopFamilies.exists_isMove_push`: the image of a move along a morphism.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement
open LanglandsTheory.ChainMoves
open scoped MonObj

namespace LanglandsTheory.LoopFamilies

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}

/-- A map of discs of equal nodes over the identity is the identity on functions. -/
theorem functionsTestHom_eq_id {n : ChainNode A.operation} (d : n.disc A.points ⟶ n.disc A.points)
    (hd : d.map = 𝟙 _) : functionsTestHom X d = 𝟙 _ :=
  (ChainPoint.functionsTestHom_congr (g := 𝟙 _) hd).trans (by
    rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id])

variable {o : A.operation ⟶ B.operation} {g : A.algebra ⟶ B.algebra}

/-- **A morphism of chains from sections with one move.** -/
theorem exists_chainHom_of_moves
    (hp : ∀ i, B.points i = testHom g ≫ A.points (FactorisationOperation.labelMap o i)) {N₀ N₁ N : ChainNode B.operation} {h₀ : N₀ ≤ N} {h₁ : N₁ ≤ N}
    (hcover : ∀ n, N₀ ≤ n ∨ N₁ ≤ n) (hboth : ∀ n, N₀ ≤ n → N₁ ≤ n → N ≤ n)
    {M₀ M₁ M : ChainNode A.operation} (e₀ : N₀.lift o = M₀) (e₁ : N₁.lift o = M₁)
    (e : N.lift o = M) {hM₀ : M₀ ≤ M} {hM₁ : M₁ ≤ M}
    (d₀ : M₀.disc A.points ⟶ N₀.disc B.points) (hd₀ : d₀.map = g)
    (d : M.disc A.points ⟶ N.disc B.points) (hd : d.map = g)
    {sA : Disc A M₀ ⟶ (A.torsor M₀).tot} {hsA : sA ≫ (A.torsor M₀).proj = 𝟙 _}
    {tA : Disc A M₁ ⟶ (A.torsor M₁).tot} {htA : tA ≫ (A.torsor M₁).proj = 𝟙 _}
    {sB : Disc B N₀ ⟶ (B.torsor N₀).tot} {hsB : sB ≫ (B.torsor N₀).proj = 𝟙 _}
    {tB : Disc B N₁ ⟶ (B.torsor N₁).tot} {htB : tB ≫ (B.torsor N₁).proj = 𝟙 _}
    {bA : Disc A M ⟶ hopfGroup k H} (hA : IsMove hM₀ hM₁ hsA htA bA)
    (hB : IsMove h₀ h₁ hsB htB (functionsTestHom X d ≫ bA)) :
    ∃ f : ChainPoint.Hom A B, f.map = g ∧ f.operation = o ∧
      ∀ hM : M₀ ≤ N₀.lift f.operation,
        sB ≫ (f.torsor N₀).hom ≫ (A.restrict hM).hom = functionsTestHom X d₀ ≫ sA := by
  subst e₀ e₁ e
  rw [show functionsTestHom X d = functionsTestHom X (ChainPoint.liftDiscHom o g hp N) from
    ChainPoint.functionsTestHom_congr hd] at hB
  obtain ⟨θ₀, hθ₀⟩ := exists_mapOver_of_section sB hsB
    (functionsTestHom X (ChainPoint.liftDiscHom o g hp N₀) ≫ sA)
    (by rw [Category.assoc, hsA, Category.comp_id])
  obtain ⟨θ₁, hθ₁⟩ := exists_mapOver_of_section tB htB
    (functionsTestHom X (ChainPoint.liftDiscHom o g hp N₁) ≫ tA)
    (by rw [Category.assoc, htA, Category.comp_id])
  obtain ⟨θ, hθ⟩ := exists_mapOver_of_section (sectionAt h₀ sB hsB) (sectionAt_proj _ _ _)
    (functionsTestHom X (ChainPoint.liftDiscHom o g hp N) ≫ sectionAt hM₀ sA hsA)
    (by rw [Category.assoc, sectionAt_proj, Category.comp_id])
  have hθ' : sectionAt h₁ tB htB ≫ θ.hom =
      functionsTestHom X (ChainPoint.liftDiscHom o g hp N) ≫ sectionAt hM₁ tA htA := by
    rw [IsMove] at hA hB
    rw [← hB, ← hA, Category.assoc, θ.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, hθ,
      comp_lift_assoc]
  obtain ⟨f, hf, eo, ef, -⟩ := exists_chainHom_of_nodes h₀ h₁ hcover hboth θ₀ θ₁ θ
    (UnitLocus.restrict_comm_of_sections h₀ (sectionAt_proj _ _ _) hθ₀ hθ
      (sectionAt_restrict _ _ _) (sectionAt_restrict _ _ _))
    (UnitLocus.restrict_comm_of_sections h₁ (sectionAt_proj _ _ _) hθ₁ hθ'
      (sectionAt_restrict _ _ _) (sectionAt_restrict _ _ _))
  refine ⟨f, hf, eo, fun hM => ?_⟩
  refine (congrArg (sB ≫ ·) ef).trans (hθ₀.trans ?_)
  exact congrArg (· ≫ sA) (ChainPoint.functionsTestHom_congr hd₀.symm)

variable (f : ChainPoint.Hom A B) {N₀ N₁ N : ChainNode B.operation}
  {M₀ M₁ M : ChainNode A.operation}

/-- **The image of a move along a morphism of chains**, read at nodes equal to the lifts. -/
theorem exists_isMove_push {h₀ : N₀ ≤ N} {h₁ : N₁ ≤ N} (e₀ : N₀.lift f.operation = M₀)
    (e₁ : N₁.lift f.operation = M₁) (e : N.lift f.operation = M) {hM₀ : M₀ ≤ M} {hM₁ : M₁ ≤ M}
    (d₀ : M₀.disc A.points ⟶ N₀.disc B.points) (hd₀ : d₀.map = f.map)
    (d : M.disc A.points ⟶ N.disc B.points) (hd : d.map = f.map)
    {sA : Disc A M₀ ⟶ (A.torsor M₀).tot} {hsA : sA ≫ (A.torsor M₀).proj = 𝟙 _}
    {tA : Disc A M₁ ⟶ (A.torsor M₁).tot} {htA : tA ≫ (A.torsor M₁).proj = 𝟙 _}
    {sB : Disc B N₀ ⟶ (B.torsor N₀).tot} {hsB : sB ≫ (B.torsor N₀).proj = 𝟙 _}
    (hM : M₀ ≤ N₀.lift f.operation)
    (hs : sB ≫ (f.torsor N₀).hom ≫ (A.restrict hM).hom = functionsTestHom X d₀ ≫ sA)
    {bA : Disc A M ⟶ hopfGroup k H} (hA : IsMove hM₀ hM₁ hsA htA bA) :
    ∃ (tB : Disc B N₁ ⟶ (B.torsor N₁).tot) (htB : tB ≫ (B.torsor N₁).proj = 𝟙 _),
      IsMove h₀ h₁ hsB htB (functionsTestHom X d ≫ bA) := by
  subst e₀ e₁ e
  rw [show (A.restrict hM).hom = 𝟙 _ from A.restrict_refl _, Category.comp_id] at hs
  obtain rfl : sB = pushSection f hsA := (f.torsor N₀).isPullback.hom_ext
    ((hs.trans (congrArg (· ≫ sA) (ChainPoint.functionsTestHom_congr hd₀))).trans
      (pushSection_torsor f hsA).symm)
    (hsB.trans (pushSection_proj f hsA).symm)
  refine ⟨pushSection f htA, pushSection_proj f htA, ?_⟩
  rw [show functionsTestHom X d = pushMap f N from ChainPoint.functionsTestHom_congr hd]
  exact IsMove.push f hsA hA

end LanglandsTheory.LoopFamilies

end
