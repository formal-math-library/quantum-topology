import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.LanglandsSpectral.RK1.SectionEvaluation
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.TorsorFamilies

/-!
# Evaluation of a classified family of torsors at a section

A map classifying a family `Φ` of torsors over the tensor products of two diagrams `r` and `q`,
evaluated at a section which takes the value of the generating diagram at `i₀`, is the family of
torsors over `r` that becomes `Φ (-, i₀)` along the maps into the tensor products, when these maps
are isomorphisms.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_ι₀_comp`
* `LanglandsSpectral.areNaturallyEquivalentOver_evalSection_classifying`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry

noncomputable section

namespace LanglandsSpectral

/-- Two homotopies into a left fibration over one invertible cylinder with equivalent final ends
have equivalent initial ends. -/
theorem areNaturallyEquivalentOver_ι₀_comp {Y S D : SSet.{u}} [SSet.Quasicategory S] {q : D ⟶ S}
    (hq : SSet.leftFibrations q) {g : Y ⊗ Δ[1] ⟶ S} (hg : IsInvertibleTransformation g)
    {H M : Y ⊗ Δ[1] ⟶ D} (hH : H ≫ q = g) (hM : M ≫ q = g)
    (e : AreNaturallyEquivalentOver q (SSet.ι₁ ≫ H) (SSet.ι₁ ≫ M)) :
    AreNaturallyEquivalentOver q (SSet.ι₀ ≫ H) (SSet.ι₀ ≫ M) :=
  CatTransfer.areNaturallyEquivalentOver_comp_left SSet.ι₀
    (SSet.IsLocalAlong.areNaturallyEquivalentOver (T := Over.mk (SSet.ι₁ ≫ g)) (T' := Over.mk g)
      (W := Over.mk q) (g := Over.homMk SSet.ι₁ rfl) hq
      ((SSet.isLocalAlong_iff_isEquivalence_precomp _ _).2
        (isEquivalence_precomp_cylinder_one hq g hg rfl))
      (f := Over.homMk H hH) (f' := Over.homMk M hM) e)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J]
  {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k}
  {Φ : C × J ⥤ LocallyTrivialTorsor k H}
  {BG : Prestack k} (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  {N : Over (animatedAlgebras k : SSet.{u + 1})}
  {ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left}
  {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
  (hρc : constTriple N.hom (𝟙 _) ≫ ρ = pullback.fst N.hom (𝟙 _))
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ mappingFibration N BG.obj}

include hρc in
/-- **Evaluation of a classified family at a section.**  At a section with the value of the
generating diagram at `i₀` it is the family of torsors over `r` whose images along the maps into
the tensor products with `q i₀` are `Φ (-, i₀)`, these maps being isomorphisms. -/
theorem areNaturallyEquivalentOver_evalSection_classifying
    (hf : IsClassifyingFamily r q ψ ρ hρ u' Φ f)
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ N) (i₀ : J)
    (hu₀ : u'.left.app (op ⦋0⦌) (nerveEquiv.symm i₀) =
      σ.left.app (op ⦋0⦌)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm (q.obj i₀))))
    {G : C ⥤ LocallyTrivialTorsor k H} (hG : G ⋙ LocallyTrivialTorsor.forget k H = r)
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    (θ : G ⟶ Prod.sectL C i₀ ⋙ Φ)
    (hθ : ∀ c, HEq ((LocallyTrivialTorsor.forget k H).map (θ.app c))
      ((DerivedGeometry.tensorLeft k).app (r.obj c, q.obj i₀)))
    (hiso : ∀ c, IsIso ((DerivedGeometry.tensorLeft k).app (r.obj c, q.obj i₀))) :
    AreNaturallyEquivalentOver BG.obj.hom (f ≫ evalSection σ BG.obj).left
      (nerveMap G ≫ ψ.left) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨K, hK₀, hK₁, hK⟩ := hf
  let w := animatedAlgebras.ofAlgebraFunctor k
  let c : nerve C ⟶ nerve C ⊗ nerve J := lift (𝟙 _) (SSet.const (nerveEquiv.symm i₀))
  let P : C ⥤ CommAlgCat.{u} k × CommAlgCat.{u} k :=
    Functor.prod' r ((Functor.const C).obj (q.obj i₀))
  have hpairs : c ≫ valuePairs (nerveMap r) q = nerveMap P := by
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp]; rfl
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc]
      exact ((SSet.const_comp _ _).trans
        (congrArg (SSet.const (Y := nerve (CommAlgCat.{u} k))) (ComposableArrows.ext₀ rfl :
          (nerveMap q).app (op ⦋0⦌) (nerveEquiv.symm i₀) = nerveEquiv.symm (q.obj i₀)))).trans
        (InfinityCat.nerveMap_const (q.obj i₀)).symm
  let g := toHomotopy (c ≫ tensorArrows (nerveMap r) q (DerivedGeometry.tensorLeft k))
  have hg : g = nerveHomotopy (Functor.whiskerLeft P (DerivedGeometry.tensorLeft k)) ≫ w := by
    change toHomotopy (c ≫ valuePairs (nerveMap r) q ≫ _) = _
    rw [← Category.assoc, hpairs, toHomotopy_comp, transformationArrows, toHomotopy_toArrows,
      ← Category.assoc, nerveMap_whiskerRight_nerveHomotopy]
  have hinv : IsInvertibleTransformation g := by
    have h := (isInvertibleTransformation_nerveHomotopy_iff
      (Functor.whiskerLeft P (DerivedGeometry.tensorLeft k))).2 fun c => hiso c
    rw [hg]
    intro x
    refine isInvertibleEdge_of_edge_eq ?_ ((h x).map w)
    exact (SSet.yonedaEquiv_comp _ w).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  obtain ⟨v, H₁, H₂, ⟨hH₁₀, hH₁₁, hH₁⟩, ⟨hH₂₀, hH₂₁, hH₂⟩⟩ :=
    exists_homotopies_evalSection (T := Over.mk (nerveMap r ≫ w))
      (K := Over.mk (nerveMap q ≫ w)) ρ hρ u'
      (tensorArrows (nerveMap r) q (DerivedGeometry.tensorLeft k))
      (tensorArrows (nerveMap r) q (DerivedGeometry.tensorRight k))
      (tensorArrows_left_source _ q) (tensorArrows_right_source _ q)
      (tensorArrows_common_target _ q) hρc σ c (CartesianMonoidalCategory.lift_fst _ _) (by
        change c ≫ snd _ _ ≫ u'.left = _
        rw [lift_snd_assoc, Category.assoc,
          ← Category.assoc (tensorArrows _ _ _) (source _), tensorArrows_right_source]
        simp only [Category.assoc]
        refine ((SSet.const_comp _ _).trans (congrArg SSet.const hu₀)).trans (Eq.symm ?_)
        have e : (c ≫ snd _ _) ≫ nerveMap q =
            SSet.const (Y := nerve (CommAlgCat.{u} k)) (nerveEquiv.symm (q.obj i₀)) :=
          (congrArg (· ≫ nerveMap q) (CartesianMonoidalCategory.lift_snd _ _)).trans
            ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl :
              (nerveMap q).app (op ⦋0⦌) (nerveEquiv.symm i₀) = nerveEquiv.symm (q.obj i₀))))
        simp only [← Category.assoc]
        refine (congrArg (fun z => (z ≫ w) ≫ σ.left) e).trans ?_
        exact (congrArg (· ≫ σ.left) (SSet.const_comp _ w)).trans (SSet.const_comp _ _)) f
  let M : nerve C ⊗ Δ[1] ⟶ BG.obj.left := nerveHomotopy θ ≫ ψ.left
  have hM : M ≫ BG.obj.hom = g := by
    have hw : ψ.left ≫ BG.obj.hom =
        nerveMap (LocallyTrivialTorsor.forget k H) ≫ animatedAlgebras.ofAlgebraFunctor k :=
      Over.w ψ
    refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy θ ≫ ·) hw).trans ?_)
    rw [hg, ← Category.assoc, nerveHomotopy_whiskerRight]
    refine congrArg (· ≫ w) (nerveHomotopy_congr hG ?_ fun c => hθ c)
    exact (Functor.assoc _ _ _).trans ((congrArg (Prod.sectL C i₀ ⋙ ·) hΦ).trans
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        simp [P, MonoidalCategory.tensor]
        exact congrArg (r.map _ ⊗ₘ ·) (q.map_id i₀) |>.trans (tensorHom_id _ _)))
  have hcc : IsCoCartesianFibration BG.obj.hom :=
    SSet.leftFibrations.isCoCartesianFibration BG.property
  have htarget : c ≫ tensorArrows (nerveMap r) q (DerivedGeometry.tensorLeft k) ≫ arrowTarget _ =
      c ≫ tensorValuesMap (nerveMap r) q := congrArg (c ≫ ·) (tensorArrows_target _ q _)
  have e₁ : AreNaturallyEquivalentOver BG.obj.hom v (SSet.ι₁ ≫ M) := by
    let T₁ := Over.mk (c ≫ tensorValuesMap (nerveMap r) q)
    refine CatTransfer.areNaturallyEquivalentOver_trans hcc
      (CatTransfer.areNaturallyEquivalentOver_symm hcc
        (SSet.areNaturallyEquivalentOver_of_overHomotopy (T := T₁) BG.property H₂ hH₂₀ hH₂₁ ?_))
      (SSet.areNaturallyEquivalentOver_of_overHomotopy (T := T₁) BG.property (c ▷ Δ[1] ≫ K)
        (by rw [SSet.ι₀_comp_assoc, hK₀]) ?_ ?_)
    · exact hH₂.trans (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans htarget))
    · rw [SSet.ι₁_comp_assoc, hK₁]
      change c ≫ torsorPoints ψ Φ = SSet.ι₁ ≫ nerveHomotopy θ ≫ ψ.left
      refine Eq.trans ?_ (ι₁_nerveHomotopy_assoc θ _).symm
      refine ((Category.assoc c _ _).symm.trans (Category.assoc _ _ _).symm).trans ?_
      refine congrArg (· ≫ ψ.left) ?_
      rw [show nerveMap (Prod.sectL C i₀ ⋙ Φ) = nerveMap (Prod.sectL C i₀) ≫ nerveMap Φ from rfl]
      refine congrArg (· ≫ nerveMap Φ) ((Iso.comp_inv_eq _).2 ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans rfl) ?_
      exact (lift_snd _ _).trans ((InfinityCat.nerveMap_const i₀).symm.trans
        (congrArg nerveMap (CategoryTheory.Functor.ext (fun _ ↦ rfl)
          (fun _ _ _ ↦ (Category.id_comp _).symm.trans (congrArg (𝟙 i₀ ≫ ·)
            (Category.comp_id _).symm)) :
          (Functor.const C).obj i₀ = Prod.sectL C i₀ ⋙ CategoryTheory.Prod.snd C J)))
    · rw [Category.assoc, hK, whiskerRight_fst_assoc]
      rfl
  have key := areNaturallyEquivalentOver_ι₀_comp BG.property hinv hH₁ hM (by rw [hH₁₁]; exact e₁)
  rw [hH₁₀] at key
  have : SSet.ι₀ ≫ M = nerveMap G ≫ ψ.left := ι₀_nerveHomotopy_assoc θ _
  rwa [this] at key

end LanglandsSpectral
