import Canon.Lemmas.InfinityCat.VerticalPrecompositionFibre
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Precomposition with pointwise invertible families of arrows

An arrow at a point acts on the arrows at that point out of its target by precomposition.  As
identity arrows are units, precomposition with a family of arrows that has inverses at a point is
a weak equivalence of the fibres at that point.  So precomposition with an invertible
transformation is a weak equivalence of the fibres, and of the spaces of maps over the points
when the families of arrows are left fibrations over them.

## Main results

* `InfinityCat.sectionArrows.isWeakEquivalence_fibre_precomposition`: inverses give weak
  equivalences of fibres.
* `InfinityCat.sectionArrows.isWeakEquivalence_fibre_precomposition_of_invertible`: the case of
  an invertible transformation.
* `InfinityCat.sectionArrows.isWeakEquivalence_postcomp_precomposition`: the spaces of maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.sectionArrows

variable {E S Z : SSet.{u}} {q : E ⟶ S} [InnerFibration q] {a b c : Z ⟶ E} (z : Z _⦋0⦌)

/-- An arrow at a vertex acts on the arrows at that vertex by precomposition. -/
theorem exists_fibre_precomposition (hab : a ≫ q = b ≫ q) {η : Δ[0] ⟶ sectionArrows q a b}
    (hη : η ≫ proj q a b = SSet.const z) :
    ∃ g : fibreAt q b c z ⟶ fibreAt q a c z,
      IsComposite (stdSimplex.isTerminalObj₀.from _ ≫ η) (pullback.fst _ _)
        (g ≫ pullback.fst _ _) := by
  obtain ⟨r, hr⟩ := exists_isComposite hab (stdSimplex.isTerminalObj₀.from (fibreAt q b c z) ≫ η)
    (pullback.fst (proj q b c) (SSet.const z : Δ[0] ⟶ Z))
    (by rw [Category.assoc, hη, fibreAt_fst_proj])
  refine ⟨pullback.lift r (stdSimplex.isTerminalObj₀.from _) (by
    rw [hr.proj_comp, Category.assoc, hη]), ?_⟩
  rw [pullback.lift_fst]
  exact hr

/-- Two successive precompositions with inverse arrows are homotopic to the identity. -/
theorem homotopyClass_precomp_comp_eq_id (hab : a ≫ q = b ≫ q)
    {η : Δ[0] ⟶ sectionArrows q a b} {θ : Δ[0] ⟶ sectionArrows q b a}
    {i : Δ[0] ⟶ sectionArrows q a a} (hi : i ≫ proj q a a = SSet.const z)
    (hi' : cylinder i = fst _ _ ≫ SSet.const z ≫ a) (h : IsComposite η θ i)
    {f : fibreAt q a c z ⟶ fibreAt q b c z} {g : fibreAt q b c z ⟶ fibreAt q a c z}
    (hf : IsComposite (stdSimplex.isTerminalObj₀.from _ ≫ θ) (pullback.fst _ _)
      (f ≫ pullback.fst _ _))
    (hg : IsComposite (stdSimplex.isTerminalObj₀.from _ ≫ η) (pullback.fst _ _)
      (g ≫ pullback.fst _ _)) :
    HigherCat.HomotopyClass.mk (f ≫ g) = HigherCat.HomotopyClass.mk (𝟙 (fibreAt q a c z)) := by
  let X := fibreAt q a c z
  let t : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
  have hfg : IsComposite (t ≫ η) (f ≫ pullback.fst _ _) ((f ≫ g) ≫ pullback.fst _ _) := by
    have h' := hg.comp f
    rw [← Category.assoc f (stdSimplex.isTerminalObj₀.from _) η,
      stdSimplex.isTerminalObj₀.hom_ext (f ≫ stdSimplex.isTerminalObj₀.from _) t] at h'
    rwa [Category.assoc]
  have hti : (t ≫ i) ≫ proj q a a =
      pullback.fst (proj q a c) (SSet.const z : Δ[0] ⟶ Z) ≫ proj q a c := by
    rw [Category.assoc, hi, fibreAt_fst_proj]
  have hunit : IsComposite (t ≫ i) (pullback.fst (proj q a c) (SSet.const z : Δ[0] ⟶ Z))
      (pullback.fst _ _) :=
    isComposite_identity_left _ hti
      (by rw [cylinder_comp, hi', whiskerRight_fst_assoc, fibreAt_fst_proj, Category.assoc])
  obtain ⟨H, hH, h₀, h₁⟩ := ((h.comp t).assoc hab hf hfg).exists_homotopy_of_eq rfl hunit
  exact homotopyClass_eq_id_of_homotopy z H
    (hH.trans (congrArg (snd _ _ ≫ ·) (hti.trans (fibreAt_fst_proj z)))) h₀ h₁

/-- **Precomposition with a family that has inverses at a vertex** is a weak equivalence of the
fibres at that vertex. -/
theorem isWeakEquivalence_fibre_precomposition (hab : a ≫ q = b ≫ q)
    (η : Z ⟶ sectionArrows q a b) (hη : η ≫ proj q a b = 𝟙 Z)
    {f : sectionArrows q b c ⟶ sectionArrows q a c} (hf : f ≫ proj q a c = proj q b c)
    (hfη : IsComposite (proj q b c ≫ η) (𝟙 _) f)
    {θ θ' : Δ[0] ⟶ sectionArrows q b a} {i : Δ[0] ⟶ sectionArrows q a a}
    {i' : Δ[0] ⟶ sectionArrows q b b}
    (hi : i ≫ proj q a a = SSet.const z) (hi' : cylinder i = fst _ _ ≫ SSet.const z ≫ a)
    (hic : i' ≫ proj q b b = SSet.const z) (hic' : cylinder i' = fst _ _ ≫ SSet.const z ≫ b)
    (hθ : IsComposite (SSet.const z ≫ η) θ i) (hθ' : IsComposite θ' (SSet.const z ≫ η) i') :
    HigherCat.IsWeakEquivalence
      (pullback.map (proj q b c) (SSet.const z : Δ[0] ⟶ Z) (proj q a c) (SSet.const z) f (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let ψ := pullback.map (proj q b c) (SSet.const z : Δ[0] ⟶ Z) (proj q a c) (SSet.const z) f (𝟙 _)
    (𝟙 _) ((Category.comp_id _).trans hf.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hηz : ((SSet.const z : Δ[0] ⟶ Z) ≫ η) ≫ proj q a b = SSet.const z := by
    rw [Category.assoc, hη, Category.comp_id]
  have hψ : IsComposite (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const z ≫ η)
      (pullback.fst (proj q b c) (SSet.const z : Δ[0] ⟶ Z)) (ψ ≫ pullback.fst _ _) := by
    have h := hfη.comp (pullback.fst (proj q b c) (SSet.const z : Δ[0] ⟶ Z))
    rw [Category.comp_id, ← Category.assoc, fibreAt_fst_proj, Category.assoc] at h
    rwa [show ψ ≫ pullback.fst _ _ = pullback.fst (proj q b c) (SSet.const z : Δ[0] ⟶ Z) ≫ f from
      pullback.lift_fst _ _ _]
  obtain ⟨g, hg⟩ := exists_fibre_precomposition (c := c) z hab.symm (hθ.proj_snd.trans hηz)
  obtain ⟨l, hl⟩ := exists_fibre_precomposition (c := c) z hab.symm
    (hθ'.proj_snd.symm.trans hηz)
  have h₁ := homotopyClass_precomp_comp_eq_id z hab hi hi' hθ hg hψ
  have h₂ := homotopyClass_precomp_comp_eq_id z hab.symm hic hic' hθ' hψ hl
  intro W _
  have b₁ := HigherCat.HomotopyClass.precomp_eq_of_mk_eq h₁ W
  have b₂ := HigherCat.HomotopyClass.precomp_eq_of_mk_eq h₂ W
  rw [HigherCat.HomotopyClass.precomp_comp, HigherCat.HomotopyClass.precomp_id] at b₁ b₂
  exact ⟨(Function.LeftInverse.injective (congrFun b₁)),
    fun x => ⟨_, congrFun b₂ x⟩⟩

/-- **Precomposition with an invertible transformation** is a weak equivalence of fibres. -/
theorem isWeakEquivalence_fibre_precomposition_of_invertible (hab : a ≫ q = b ≫ q)
    (η : Z ⟶ sectionArrows q a b) (hη : η ≫ proj q a b = 𝟙 Z)
    {f : sectionArrows q b c ⟶ sectionArrows q a c} (hf : f ≫ proj q a c = proj q b c)
    (hfη : IsComposite (proj q b c ≫ η) (𝟙 _) f)
    (hinv : IsInvertibleTransformation (cylinder η)) :
    HigherCat.IsWeakEquivalence
      (pullback.map (proj q b c) (SSet.const z : Δ[0] ⟶ Z) (proj q a c) (SSet.const z) f (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  obtain ⟨θ, θ', i, i', hi, hi', hic, hic', hθ, hθ'⟩ := exists_inverse_arrows z hab η hη hinv
  exact isWeakEquivalence_fibre_precomposition z hab η hη hf hfη hi hi' hic hic' hθ hθ'

/-- **Precomposition with an invertible transformation** is a weak equivalence of the spaces of
maps over the points, when the families of arrows are left fibrations. -/
theorem isWeakEquivalence_postcomp_precomposition {K : SSet.{u}} (p : K ⟶ Z)
    (h₁ : leftFibrations (proj q b c)) (h₂ : leftFibrations (proj q a c))
    (hab : a ≫ q = b ≫ q) (η : Z ⟶ sectionArrows q a b) (hη : η ≫ proj q a b = 𝟙 Z)
    {f : sectionArrows q b c ⟶ sectionArrows q a c} (hf : f ≫ proj q a c = proj q b c)
    (hfη : IsComposite (proj q b c ≫ η) (𝟙 _) f)
    (hinv : IsInvertibleTransformation (cylinder η)) :
    HigherCat.IsWeakEquivalence (mapOver.postcomp p f hf) :=
  mapOver.isWeakEquivalence_postcomp_of_fibrewise p h₁ h₂ f hf fun _ =>
    isWeakEquivalence_fibre_precomposition_of_invertible _ hab η hη hf hfη hinv

end InfinityCat.sectionArrows
