import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.InfinityCat.PathFibreProductComparison

/-!
# Loops at a point with a contractible parameter space

Let `π : T ⟶ V` be a map of left fibrations over `B` such that `T` lies over `B` by a trivial
fibration, and `τ` a section of `T`.  Then the loops of `V` at `τ ≫ π` are linked by trivial
fibrations to the fibre product by paths of `π` with itself.  When `π` is a left fibration the
latter is equivalent to the strict fibre product, so the loops are corepresented by the same
vertices.

## Main results

* `InfinityCat.pathFibreProduct.exists_trivialSpan_loops_of_section`
* `InfinityCat.pathFibreProduct.isEquivalence_ofStrict`
* `InfinityCat.pathFibreProduct.exists_isStronglyInitial_loops_of_section`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {T V : Over B} (π : T ⟶ V) (τ : Over.mk (𝟙 B) ⟶ T)

/-- **Loops at a point with contractible parameters.** -/
theorem exists_trivialSpan_loops_of_section (hV : leftFibrations V.hom)
    (hT : (MorphismProperty.monomorphisms SSet.{u}).rlp T.hom) :
    ∃ (Q : Over B) (p : Q ⟶ pathFibreProduct (τ ≫ π) (τ ≫ π)) (q : Q ⟶ pathFibreProduct π π),
      (MorphismProperty.monomorphisms SSet.{u}).rlp p.left ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp q.left := by
  let h : T ⟶ Over.mk (𝟙 B) := Over.homMk T.hom (Category.comp_id _)
  -- the parameters contract onto the section
  have hw : 𝟙 T.left ≫ T.hom = (T.hom ≫ τ.left) ≫ T.hom := by
    rw [Category.id_comp, Category.assoc, Over.w τ]
    exact (Category.comp_id _).symm
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono (VerticalPath.rlp_monomorphisms_ends hT)
    (⊥ : T.left.Subcomplex).ι (SSet.Subcomplex.isInitialBot.to _)
    (pullback.lift (𝟙 T.left) (T.hom ≫ τ.left) hw) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have hl₀ : ι₀ ≫ (l ▷ Δ[1]) ≫ VerticalPath.ev T.hom = 𝟙 _ := by
    rw [← VerticalPath.comp_source, ← VerticalPath.ends_fst, reassoc_of% hl, pullback.lift_fst]
  have hl₁ : ι₁ ≫ (l ▷ Δ[1]) ≫ VerticalPath.ev T.hom = T.hom ≫ τ.left := by
    rw [← VerticalPath.comp_target, ← VerticalPath.ends_snd, reassoc_of% hl, pullback.lift_snd]
  have hspan := exists_trivialSpan_of_homotopy (𝟙 T) (𝟙 T) hV
    ((l ▷ Δ[1]) ≫ VerticalPath.ev T.hom ≫ π.left) (z := π) (z' := h ≫ τ ≫ π)
    (by rw [reassoc_of% hl₀])
    (by rw [reassoc_of% hl₁]; rfl)
    (by
      rw [Category.assoc, Category.assoc, Over.w π, VerticalPath.ev_comp, whiskerRight_fst_assoc,
        ← VerticalPath.source_comp, VerticalPath.comp_source_assoc, reassoc_of% hl₀])
  rw [Category.id_comp, Category.id_comp] at hspan
  obtain ⟨Q, p, q, hp, hq⟩ := hspan
  -- loops are fibred trivially over the loops at the section
  let m : pullback T.hom T.hom ⟶ pullback (Over.mk (𝟙 B)).hom (Over.mk (𝟙 B)).hom :=
    pullback.map _ _ _ _ T.hom T.hom (𝟙 B) rfl rfl
  have hm : (MorphismProperty.monomorphisms SSet.{u}).rlp m := by
    let f := pullback.fst (Over.mk (𝟙 B)).hom (Over.mk (𝟙 B)).hom
    have : IsIso f := inferInstanceAs (IsIso (pullback.fst (𝟙 B) (𝟙 B)))
    have e : m = (pullback.fst T.hom T.hom ≫ T.hom) ≫ inv f := by
      rw [IsIso.eq_comp_inv]
      exact pullback.lift_fst _ _ _
    rw [e]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom T.hom).flip hT) hT)
      (MorphismProperty.of_isIso _ _)
  have him : imagesOfPair (h ≫ τ ≫ π) (h ≫ τ ≫ π) = m ≫ imagesOfPair (τ ≫ π) (τ ≫ π) :=
    pullback.hom_ext
      (by rw [imagesOfPair_comp_fst, Category.assoc, imagesOfPair_comp_fst, pullback.lift_fst_assoc]
          exact (Category.assoc _ _ _).symm)
      (by rw [imagesOfPair_comp_snd, Category.assoc, imagesOfPair_comp_snd, pullback.lift_snd_assoc]
          exact (Category.assoc _ _ _).symm)
  let E := VerticalPath.ends V.hom
  let r : pullback (imagesOfPair (h ≫ τ ≫ π) (h ≫ τ ≫ π)) E ⟶
      pullback (imagesOfPair (τ ≫ π) (τ ≫ π)) E :=
    pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _)
      (by rw [Category.assoc, ← him, pullback.condition])
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    refine MorphismProperty.of_isPullback (IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (imagesOfPair (τ ≫ π) (τ ≫ π)) E).flip).flip hm
    rw [pullback.lift_snd, ← him]
    exact (IsPullback.of_hasPullback _ _).flip
  let ρ : pathFibreProduct (h ≫ τ ≫ π) (h ≫ τ ≫ π) ⟶ pathFibreProduct (τ ≫ π) (τ ≫ π) :=
    Over.homMk r (by
      change r ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫ _
      rw [pullback.lift_fst_assoc, Category.assoc]
      refine congrArg (pullback.fst _ _ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans ?_)
      exact (Category.assoc _ _ _).trans
        (congrArg (pullback.fst T.hom T.hom ≫ ·) (Category.comp_id _)))
  exact ⟨Q, q ≫ ρ, p, MorphismProperty.comp_mem _ _ _ hq hr, hp⟩

variable {U X : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- **Along a left fibration the constant paths are an equivalence.** -/
theorem isEquivalence_ofStrict [Quasicategory B] (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (hf : leftFibrations f.left)
    (hg : leftFibrations g.left) : InfinityCat.IsEquivalence (ofStrict f g).left := by
  obtain ⟨r, -, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩⟩ := exists_strictification f g hf
  have hS : leftFibrations (strict f g).hom := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback f.left g.left).flip hg) hX
  have hP := pathFibreProduct.leftFibrations_hom f g hX hU hV
  have := hS.innerFibration
  have := hP.innerFibration
  have := quasicategory_of_innerFibration (pathFibreProduct f g).hom
  exact ⟨quasicategory_of_innerFibration (strict f g).hom, this, r.left,
    hS.areNaturallyEquivalent_of_homotopy Φ hΦ hΦ₀ hΦ₁,
    (hP.areNaturallyEquivalent_of_homotopy Ψ hΨ hΨ₀ hΨ₁).symm⟩

/-- **Loops at a point with contractible parameters are corepresented by the pairs.** -/
theorem exists_isStronglyInitial_loops_of_section [Quasicategory B] (hV : leftFibrations V.hom)
    (hπ : leftFibrations π.left) (hT : (MorphismProperty.monomorphisms SSet.{u}).rlp T.hom)
    {w : (pullback π.left π.left) _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ x : (pathFibreProduct (τ ≫ π) (τ ≫ π)).left _⦋0⦌, IsStronglyInitial x ∧
      (pathFibreProduct (τ ≫ π) (τ ≫ π)).hom.app _ x =
        T.hom.app _ ((pullback.fst π.left π.left).app _ w) := by
  have hTf := SSet.leftFibrations.of_rlp_monomorphisms hT
  obtain ⟨Q, p, q, hp, hq⟩ := exists_trivialSpan_loops_of_section π τ hV hT
  let w' := (ofStrict π π).left.app _ w
  have hw' : IsStronglyInitial w' :=
    (isEquivalence_ofStrict π π hTf hTf hV hπ hπ).isStronglyInitial_app hw
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono hq (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (SSet.const w') (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  let z := l.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hz : q.left.app _ z = w' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) _).trans
      (SSet.const_app_vertex _ _)
  refine ⟨p.left.app _ z, (leftFibrations.isStronglyInitial_app_iff_of_rlp hp z).2
    ((leftFibrations.isStronglyInitial_app_iff_of_rlp hq z).1 (hz.symm ▸ hw')), ?_⟩
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w p) (op ⦋0⦌)) z).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w q) (op ⦋0⦌)) z).symm).trans ?_
  exact (congrArg ((pathFibreProduct π π).hom.app (op ⦋0⦌)) hz).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (ofStrict π π)) (op ⦋0⦌)) w)

end InfinityCat.pathFibreProduct

end
