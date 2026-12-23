import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Chains

/-!
# Chains with the same moves at the cuts have a morphism

Sections of two chains at the cuts whose moves on the disc with all labels punctured correspond
give a morphism taking the ones to the others.  For a chain of two steps at one point this says
that the class of the loop of the first step, with the loop of the whole, determines the chain.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 5.1.4.

## Main results

* `LanglandsTheory.LoopFamilies.exists_chainHom_of_cutMoves`: the morphism.
* `LanglandsTheory.LoopFamilies.exists_chainHom_of_middle_class`: from the class of the first loop.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode exists_chainHom_of_cuts mapOver_eq_of_topNode)
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  (h' : (FactorisationOperation.colour B.operation).isHecke = true)
  {o : A.operation ⟶ B.operation} {g : A.algebra ⟶ B.algebra}
  (hp : ∀ i, B.points i = testHom g ≫ A.points (FactorisationOperation.labelMap o i))

/-- The disc with all labels punctured in that of the lift. -/
abbrev topMap : Disc B (topNode h') ⟶ Disc A ((topNode h').lift o) :=
  functionsTestHom X (ChainPoint.liftDiscHom o g hp (topNode h'))

/-- The disc of a cut in that of its lift. -/
abbrev cutMap (c : ChainNode B.operation) :
    Disc B (aroundAll c ∅) ⟶ Disc A ((aroundAll c ∅).lift o) :=
  functionsTestHom X (ChainPoint.liftDiscHom o g hp (aroundAll c ∅))

variable {h' hp}

/-- **A morphism from corresponding moves at the cuts**, taking corresponding sections to one
another. -/
theorem exists_chainHom_of_cutMoves {c₀ : ChainNode B.operation}
    {sA₀ : Disc A ((aroundAll c₀ ∅).lift o) ⟶ (A.torsor ((aroundAll c₀ ∅).lift o)).tot}
    {hsA₀ : sA₀ ≫ (A.torsor ((aroundAll c₀ ∅).lift o)).proj = 𝟙 _}
    {sB₀ : Disc B (aroundAll c₀ ∅) ⟶ (B.torsor (aroundAll c₀ ∅)).tot}
    {hsB₀ : sB₀ ≫ (B.torsor (aroundAll c₀ ∅)).proj = 𝟙 _}
    (h : ∀ c, ∃ (sA : Disc A ((aroundAll c ∅).lift o) ⟶ (A.torsor ((aroundAll c ∅).lift o)).tot)
      (hsA : sA ≫ (A.torsor ((aroundAll c ∅).lift o)).proj = 𝟙 _)
      (sB : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot)
      (hsB : sB ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _)
      (b : Disc A ((topNode h').lift o) ⟶ hopfGroup k H),
      IsMove (ChainNode.lift_monotone o (le_topNode h' c₀ ∅))
          (ChainNode.lift_monotone o (le_topNode h' c ∅)) hsA₀ hsA b ∧
        IsMove (le_topNode h' c₀ ∅) (le_topNode h' c ∅) hsB₀ hsB (topMap h' hp ≫ b)) :
    ∃ f : ChainPoint.Hom A B, f.map = g ∧ ∃ e : f.operation = o,
      ∀ (c : ChainNode B.operation)
        (sA : Disc A ((aroundAll c ∅).lift o) ⟶ (A.torsor ((aroundAll c ∅).lift o)).tot)
        (hsA : sA ≫ (A.torsor ((aroundAll c ∅).lift o)).proj = 𝟙 _)
        (sB : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot)
        (hsB : sB ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _)
        (b : Disc A ((topNode h').lift o) ⟶ hopfGroup k H),
        IsMove (ChainNode.lift_monotone o (le_topNode h' c₀ ∅))
            (ChainNode.lift_monotone o (le_topNode h' c ∅)) hsA₀ hsA b →
          IsMove (le_topNode h' c₀ ∅) (le_topNode h' c ∅) hsB₀ hsB (topMap h' hp ≫ b) →
          sB ≫ (f.torsor (aroundAll c ∅)).hom ≫
              (A.restrict (congrArg (ChainNode.lift · (aroundAll c ∅)) e.symm).le).hom =
            cutMap hp c ≫ sA := by
  obtain ⟨θ, hθ⟩ := exists_mapOver_of_section (sectionAt (le_topNode h' c₀ ∅) sB₀ hsB₀)
    (sectionAt_proj _ _ _)
    (topMap h' hp ≫ sectionAt (ChainNode.lift_monotone o (le_topNode h' c₀ ∅)) sA₀ hsA₀)
    (by rw [Category.assoc, sectionAt_proj, Category.comp_id])
  -- corresponding sections at a cut give a map that fits with the one at the top
  have key : ∀ (c : ChainNode B.operation)
      {sA : Disc A ((aroundAll c ∅).lift o) ⟶ (A.torsor ((aroundAll c ∅).lift o)).tot}
      {hsA : sA ≫ (A.torsor ((aroundAll c ∅).lift o)).proj = 𝟙 _}
      {sB : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot}
      {hsB : sB ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _}
      {b : Disc A ((topNode h').lift o) ⟶ hopfGroup k H},
      IsMove (ChainNode.lift_monotone o (le_topNode h' c₀ ∅))
          (ChainNode.lift_monotone o (le_topNode h' c ∅)) hsA₀ hsA b →
        IsMove (le_topNode h' c₀ ∅) (le_topNode h' c ∅) hsB₀ hsB (topMap h' hp ≫ b) →
        ∀ m : SchemeTorsor.MapOver (cutMap hp c) (B.torsor (aroundAll c ∅))
          (A.torsor ((aroundAll c ∅).lift o)), sB ≫ m.hom = cutMap hp c ≫ sA →
        (B.restrict (le_topNode h' c ∅)).hom ≫ m.hom =
          θ.hom ≫ (A.restrict (ChainNode.lift_monotone o (le_topNode h' c ∅))).hom := by
    intro c sA hsA sB hsB b hA hB m hm
    have hθ' : sectionAt (le_topNode h' c ∅) sB hsB ≫ θ.hom =
        topMap h' hp ≫ sectionAt (ChainNode.lift_monotone o (le_topNode h' c ∅)) sA hsA := by
      rw [IsMove] at hA hB
      rw [← hB, ← hA, Category.assoc, θ.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, hθ,
        comp_lift_assoc]
    exact (UnitLocus.restrict_comm_of_sections (le_topNode h' c ∅) (sectionAt_proj _ _ _) hm hθ'
      (sectionAt_restrict _ _ _) (sectionAt_restrict _ _ _)).symm
  choose sA hsA sB hsB b hA hB using h
  have hm : ∀ c, ∃ m : SchemeTorsor.MapOver (cutMap hp c) (B.torsor (aroundAll c ∅))
      (A.torsor ((aroundAll c ∅).lift o)), sB c ≫ m.hom = cutMap hp c ≫ sA c := fun c =>
    exists_mapOver_of_section (sB c) (hsB c) _
      (by rw [Category.assoc, hsA c, Category.comp_id])
  choose m hm using hm
  obtain ⟨f, ho, hg, htop⟩ := exists_chainHom_of_cuts h' o g hp θ m
    fun c => key c (hA c) (hB c) (m c) (hm c)
  subst ho hg
  refine ⟨f, rfl, rfl, fun c sA' hsA' sB' hsB' b' hA' hB' => ?_⟩
  rw [show (A.restrict _).hom = 𝟙 _ from A.restrict_refl _, Category.comp_id] at htop
  rw [show (A.restrict _).hom = 𝟙 _ from A.restrict_refl _, Category.comp_id]
  obtain ⟨m', hm'⟩ := exists_mapOver_of_section sB' hsB' (cutMap hp c ≫ sA')
    (by rw [Category.assoc, hsA', Category.comp_id])
  have e : f.torsor (aroundAll c ∅) = m' := mapOver_eq_of_topNode (le_topNode h' c ∅) rfl
    ((f.naturality (le_topNode h' c ∅)).trans ((congrArg (· ≫ _) htop).trans
      (key c hA' hB' m' hm').symm))
  rw [e]
  exact hm'

/-- **The class of the first loop determines a chain of two steps.** When all cuts are three, the
first, a middle one with power series for functions and a last one, chains whose moves to the last
correspond and whose moves to the middle have one class are related by a morphism taking the first
and last sections to the first and last. -/
theorem exists_chainHom_of_middle_class {c₀ c₁ c₂ : ChainNode B.operation}
    (hcuts : ∀ c, aroundAll c ∅ = aroundAll c₀ ∅ ∨ aroundAll c ∅ = aroundAll c₁ ∅ ∨
      aroundAll c ∅ = aroundAll c₂ ∅)
    (φ : (functionsFunctor.obj ((aroundAll c₁ ∅).disc B.points) : Type u) ≃ₐ[k] k⟦X⟧)
    (ψ : (functionsFunctor.obj ((topNode h').disc B.points) : Type u) ≃ₐ[k] k⸨X⸩)
    (hres : ∀ r, ψ ((functionsFunctor.map
        (ChainNode.discHom B.disjoint (le_topNode h' c₁ ∅))).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k k (φ r))
    {sA₀ : Disc A ((aroundAll c₀ ∅).lift o) ⟶ (A.torsor ((aroundAll c₀ ∅).lift o)).tot}
    {hsA₀ : sA₀ ≫ (A.torsor ((aroundAll c₀ ∅).lift o)).proj = 𝟙 _}
    {sB₀ : Disc B (aroundAll c₀ ∅) ⟶ (B.torsor (aroundAll c₀ ∅)).tot}
    {hsB₀ : sB₀ ≫ (B.torsor (aroundAll c₀ ∅)).proj = 𝟙 _}
    {tA : Disc A ((aroundAll c₁ ∅).lift o) ⟶ (A.torsor ((aroundAll c₁ ∅).lift o)).tot}
    {htA : tA ≫ (A.torsor ((aroundAll c₁ ∅).lift o)).proj = 𝟙 _}
    {tB : Disc B (aroundAll c₁ ∅) ⟶ (B.torsor (aroundAll c₁ ∅)).tot}
    {htB : tB ≫ (B.torsor (aroundAll c₁ ∅)).proj = 𝟙 _}
    {rA : Disc A ((aroundAll c₂ ∅).lift o) ⟶ (A.torsor ((aroundAll c₂ ∅).lift o)).tot}
    {hrA : rA ≫ (A.torsor ((aroundAll c₂ ∅).lift o)).proj = 𝟙 _}
    {rB : Disc B (aroundAll c₂ ∅) ⟶ (B.torsor (aroundAll c₂ ∅)).tot}
    {hrB : rB ≫ (B.torsor (aroundAll c₂ ∅)).proj = 𝟙 _}
    {b₁ b : Disc A ((topNode h').lift o) ⟶ hopfGroup k H}
    {b₁' : Disc B (topNode h') ⟶ hopfGroup k H}
    (hA₁ : IsMove (ChainNode.lift_monotone o (le_topNode h' c₀ ∅))
      (ChainNode.lift_monotone o (le_topNode h' c₁ ∅)) hsA₀ htA b₁)
    (hA : IsMove (ChainNode.lift_monotone o (le_topNode h' c₀ ∅))
      (ChainNode.lift_monotone o (le_topNode h' c₂ ∅)) hsA₀ hrA b)
    (hB₁ : IsMove (le_topNode h' c₀ ∅) (le_topNode h' c₁ ∅) hsB₀ htB b₁')
    (hB : IsMove (le_topNode h' c₀ ∅) (le_topNode h' c₂ ∅) hsB₀ hrB (topMap h' hp ≫ b))
    (hclass : loopQuotientPoint k H (CommAlgCat.of k k)
        (pointMap ψ.toAlgHom (topMap h' hp ≫ b₁)) =
      loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ.toAlgHom b₁')) :
    ∃ f : ChainPoint.Hom A B, f.map = g ∧ ∃ e : f.operation = o,
      sB₀ ≫ (f.torsor (aroundAll c₀ ∅)).hom ≫
          (A.restrict (congrArg (ChainNode.lift · (aroundAll c₀ ∅)) e.symm).le).hom =
        cutMap hp c₀ ≫ sA₀ ∧
      rB ≫ (f.torsor (aroundAll c₂ ∅)).hom ≫
          (A.restrict (congrArg (ChainNode.lift · (aroundAll c₂ ∅)) e.symm).le).hom =
        cutMap hp c₂ ≫ rA := by
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hclass
  let a := (testPointsEquiv φ).symm c⁻¹
  have hba : b₁' * (discMap (le_topNode h' c₁ ∅) ≫ a) = topMap h' hp ≫ b₁ := by
    refine mul_testHom_eq_of_arc φ ψ hres b₁' (topMap h' hp ≫ b₁) ?_
    rwa [← pointMap_toAlgHom, ← pointMap_toAlgHom]
  have hB₁' := hB₁.act_right a
  rw [hba] at hB₁'
  have h₀A := isMove_one (ChainNode.lift_monotone o (le_topNode h' c₀ ∅)) hsA₀
  have h₀B : IsMove (le_topNode h' c₀ ∅) (le_topNode h' c₀ ∅) hsB₀ hsB₀ (topMap h' hp ≫ 1) :=
    (MonObj.comp_one (topMap h' hp) : topMap h' hp ≫ (1 : _ ⟶ hopfGroup k H) = 1).symm ▸
      isMove_one (le_topNode h' c₀ ∅) hsB₀
  have key : ∀ (n : ChainNode B.operation) (hn : n ≤ topNode h'),
      n = aroundAll c₀ ∅ ∨ n = aroundAll c₁ ∅ ∨ n = aroundAll c₂ ∅ →
      ∃ (sA : Disc A (n.lift o) ⟶ (A.torsor (n.lift o)).tot)
        (hsA : sA ≫ (A.torsor (n.lift o)).proj = 𝟙 _)
        (sB : Disc B n ⟶ (B.torsor n).tot) (hsB : sB ≫ (B.torsor n).proj = 𝟙 _)
        (b : Disc A ((topNode h').lift o) ⟶ hopfGroup k H),
        IsMove (ChainNode.lift_monotone o (le_topNode h' c₀ ∅))
            (ChainNode.lift_monotone o hn) hsA₀ hsA b ∧
          IsMove (le_topNode h' c₀ ∅) hn hsB₀ hsB (topMap h' hp ≫ b) := by
    rintro n hn (rfl | rfl | rfl)
    · exact ⟨_, _, _, _, _, h₀A, h₀B⟩
    · exact ⟨_, _, _, _, _, hA₁, hB₁'⟩
    · exact ⟨_, _, _, _, _, hA, hB⟩
  obtain ⟨f, hf, e, hs⟩ :=
    exists_chainHom_of_cutMoves fun c' => key _ (le_topNode h' c' ∅) (hcuts c')
  exact ⟨f, hf, e, hs c₀ sA₀ hsA₀ sB₀ hsB₀ _ h₀A h₀B, hs c₂ rA hrA rB hrB _ hA hB⟩

end LanglandsTheory.LoopFamilies

end
