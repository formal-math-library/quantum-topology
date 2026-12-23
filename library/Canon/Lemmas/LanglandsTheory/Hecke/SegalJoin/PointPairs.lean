import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.NerveSquares

/-!
# De Rham prestacks of 2-fibre products are fibre products by paths

Let `F` and `G` be morphisms of prestacks in groupoids with common target.  A chain of points of
their 2-fibre product is a pair of chains with a vertical path between the images, as a map from
a product with `Δ[1]` to a nerve is a natural family of morphisms and vertical morphisms of a
category cofibred in groupoids are invertible.  So the de Rham prestack of the 2-fibre product is
the fibre product by paths of the de Rham prestacks.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I.2, 1.3.

## Main definitions and results

* `LanglandsTheory.Hecke.pairTransformation`: the isomorphism in a point, as a transformation.
* `LanglandsTheory.Hecke.pairMap`: the comparison of prestacks.
* `LanglandsTheory.Hecke.isPointwiseEquivalence_pairMap`: it is a pointwise equivalence.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap deRhamPoints fiberProduct fiberProductFst
  fiberProductSnd pointsMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {X U V : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ V.toBasedCategory) (G : U.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- The isomorphism in a point of a 2-fibre product, as a transformation between the two ways to
the common target. -/
def pairTransformation : (fiberProductFst F G).comp F ⟶ (fiberProductSnd F G).comp G where
  app P := P.iso.hom
  naturality _ _ m := m.w
  isHomLift' P := P.isHomLift

/-- The comparison of the de Rham prestack of a 2-fibre product with the fibre product by paths:
a point goes to its two points and the path of its isomorphism. -/
def pairMap : (fiberProduct F G).deRham ⟶ Prestack.fibreProduct (deRhamMap F) (deRhamMap G) :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.ofPath
    (deRhamMap (fiberProductFst F G)).hom (deRhamMap (fiberProductSnd F G)).hom
    (ClassicalPrestack.deRhamHomotopy (pairTransformation F G))
    (ClassicalPrestack.deRhamHomotopy_proj _)
    (ClassicalPrestack.ι₀_deRhamHomotopy _) (ClassicalPrestack.ι₁_deRhamHomotopy _))

/-- Its first component. -/
theorem pairMap_fst :
    pairMap F G ≫ Prestack.fibreProduct.fst _ _ = deRhamMap (fiberProductFst F G) :=
  ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst
    (deRhamMap (fiberProductFst F G)).hom (deRhamMap (fiberProductSnd F G)).hom _
    (ClassicalPrestack.deRhamHomotopy_proj _)
    (ClassicalPrestack.ι₀_deRhamHomotopy (pairTransformation F G))
    (ClassicalPrestack.ι₁_deRhamHomotopy (pairTransformation F G)))

/-- Its second component. -/
theorem pairMap_snd :
    pairMap F G ≫ Prestack.fibreProduct.snd _ _ = deRhamMap (fiberProductSnd F G) :=
  ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd
    (deRhamMap (fiberProductFst F G)).hom (deRhamMap (fiberProductSnd F G)).hom _
    (ClassicalPrestack.deRhamHomotopy_proj _)
    (ClassicalPrestack.ι₀_deRhamHomotopy (pairTransformation F G))
    (ClassicalPrestack.ι₁_deRhamHomotopy (pairTransformation F G)))

/-- Its path is the transformation. -/
theorem pairMap_homotopy :
    Prestack.Hom.points (pairMap F G) ▷ Δ[1] ≫
        InfinityCat.pathFibreProduct.homotopy (deRhamMap F).hom (deRhamMap G).hom =
      ClassicalPrestack.deRhamHomotopy (pairTransformation F G) :=
  InfinityCat.pathFibreProduct.ofPath_homotopy
    (deRhamMap (fiberProductFst F G)).hom (deRhamMap (fiberProductSnd F G)).hom _
    (ClassicalPrestack.deRhamHomotopy_proj _)
    (ClassicalPrestack.ι₀_deRhamHomotopy (pairTransformation F G))
    (ClassicalPrestack.ι₁_deRhamHomotopy (pairTransformation F G))

/-- Maps to the points of a de Rham prestack agree when their chains and algebras do. -/
theorem deRham_hom_ext {Y : ClassicalPrestack k} {Z : SSet.{u + 1}} {f g : Z ⟶ Y.deRham.points}
    (h₁ : f ≫ deRhamPoints Y = g ≫ deRhamPoints Y) (h₂ : f ≫ Y.deRham.proj = g ≫ Y.deRham.proj) :
    f = g :=
  (isPullback_fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k)).hom_ext h₁ h₂

/-- The algebras under the chains of a map to a de Rham prestack. -/
theorem deRhamPoints_pointsProjection {Y : ClassicalPrestack k} :
    deRhamPoints Y ≫ Y.pointsProjection =
      Y.deRham.proj ≫ animatedAlgebras.reducedPiZero k :=
  (isPullback_fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k)).w

/-- The chains of the image of a map to a de Rham prestack. -/
theorem deRhamMap_chains {Y Y' : ClassicalPrestack k}
    (H : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory) {Z : SSet.{u + 1}}
    (b : Z ⟶ Y.deRham.points) :
    (b ≫ Prestack.Hom.points (deRhamMap H)) ≫ deRhamPoints Y' =
      (b ≫ deRhamPoints Y) ≫ pointsMap H :=
  (Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
    (ClassicalPrestack.isPullback_deRhamPoints H).w.symm).trans (Category.assoc _ _ _).symm)

/-- The chains of the path of a transformation. -/
theorem deRhamHomotopy_deRhamPoints {Y Y' : ClassicalPrestack k}
    {H H' : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory} (α : H ⟶ H') :
    ClassicalPrestack.deRhamHomotopy α ≫ deRhamPoints Y' =
      deRhamPoints Y ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α.toNatTrans :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)

/-- Over a vertex a transformation gives its component. -/
theorem nerveHomotopy_vertical {J D : Type (u + 1)} [Category.{u} J] [Category.{u} D]
    {H H' : J ⥤ D} (α : H ⟶ H') (a : J) :
    (InfinityCat.nerveHomotopy α).app _ ((nerve J).σ 0 (nerveEquiv.symm a), verticalEdge) =
      ComposableArrows.mk₁ (α.app a) :=
  ComposableArrows.ext₁ rfl rfl (by
    change α.app a ≫ H'.map (𝟙 a) = 𝟙 _ ≫ α.app a ≫ 𝟙 _
    simp)

/-- A morphism that is an identity up to the names of its ends is their identification. -/
theorem eq_eqToHom_of_heq_id {D : Type (u + 1)} [Category.{u} D] {A B R : D} {m : A ⟶ B}
    (hA : A = R) (hB : B = R) (h : m ≍ 𝟙 R) : m = eqToHom (hA.trans hB.symm) := by
  subst hA hB
  exact eq_of_heq h

/-- Points of a 2-fibre product are determined by their components and the edge of their
isomorphism. -/
theorem fiberProductPoint_ext {P Q : ClassicalPrestack.FiberProductPoint F G}
    (h₁ : P.fst = Q.fst) (h₂ : P.snd = Q.snd)
    (h : ComposableArrows.mk₁ P.iso.hom = ComposableArrows.mk₁ Q.iso.hom) : P = Q := by
  obtain ⟨a, b, i, hi⟩ := P
  obtain ⟨a', b', j, hj⟩ := Q
  cases h₁
  cases h₂
  obtain rfl : i = j := Iso.ext
    (eq_of_heq (Functor.hcongr_hom h (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) :))
  rfl

/-- The chains of the path of the comparison. -/
theorem pairMap_homotopy_chains {Z : SSet.{u + 1}} (b : Z ⟶ (fiberProduct F G).deRham.points) :
    (b ≫ Prestack.Hom.points (pairMap F G)) ▷ Δ[1] ≫
        InfinityCat.pathFibreProduct.homotopy (deRhamMap F).hom (deRhamMap G).hom ≫
          deRhamPoints V =
      (b ≫ deRhamPoints (fiberProduct F G)) ▷ Δ[1] ≫
        InfinityCat.nerveHomotopy (pairTransformation F G).toNatTrans := by
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    ← deRhamHomotopy_deRhamPoints, ← pairMap_homotopy, Category.assoc]

/-- The vertical edge of a path of chains over a vertex. -/
theorem whiskerRight_nerveHomotopy_vertical {J D : Type (u + 1)} [Category.{u} J]
    [Category.{u} D] {H H' : J ⥤ D} (α : H ⟶ H') {n : ℕ} (c : ComposableArrows J n)
    (i : Fin (n + 1)) :
    (SSet.yonedaEquiv.symm (show (nerve J) _⦋n⦌ from c) ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α).app _
        ((Δ[n] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm i), verticalEdge) =
      ComposableArrows.mk₁ (α.app (c.obj i)) := by
  refine Eq.trans ?_ (nerveHomotopy_vertical α (c.obj i))
  refine congrArg (fun z => (InfinityCat.nerveHomotopy α).app _ (z, verticalEdge)) ?_
  refine (σ_naturality_apply (SSet.yonedaEquiv.symm (show (nerve J) _⦋n⦌ from c)) 0 _).trans ?_
  exact congrArg ((nerve J).σ 0) (ComposableArrows.ext₀ rfl)

/-- **The comparison is injective** on maps into its source. -/
theorem pairMap_injective {n : ℕ} {b b' : (Δ[n] : SSet.{u + 1}) ⟶ (fiberProduct F G).deRham.points}
    (h : b ≫ Prestack.Hom.points (pairMap F G) = b' ≫ Prestack.Hom.points (pairMap F G)) :
    b = b' := by
  have h₁ := congrArg (· ≫ Prestack.Hom.points (Prestack.fibreProduct.fst (deRhamMap F)
    (deRhamMap G))) h
  have h₂ := congrArg (· ≫ Prestack.Hom.points (Prestack.fibreProduct.snd (deRhamMap F)
    (deRhamMap G))) h
  have e₁ : Prestack.Hom.points (pairMap F G) ≫ Prestack.Hom.points
      (Prestack.fibreProduct.fst _ _) = Prestack.Hom.points (deRhamMap (fiberProductFst F G)) :=
    congrArg (fun m => Prestack.Hom.points m) (pairMap_fst F G)
  have e₂ : Prestack.Hom.points (pairMap F G) ≫ Prestack.Hom.points
      (Prestack.fibreProduct.snd _ _) = Prestack.Hom.points (deRhamMap (fiberProductSnd F G)) :=
    congrArg (fun m => Prestack.Hom.points m) (pairMap_snd F G)
  simp only [Category.assoc, e₁] at h₁
  simp only [Category.assoc, e₂] at h₂
  refine deRham_hom_ext ?_ ?_
  · obtain ⟨H, hH⟩ := SSet.yonedaEquiv.symm.surjective (b ≫ deRhamPoints (fiberProduct F G))
    obtain ⟨H', hH'⟩ := SSet.yonedaEquiv.symm.surjective (b' ≫ deRhamPoints (fiberProduct F G))
    rw [← hH, ← hH']
    refine congrArg SSet.yonedaEquiv.symm ?_
    let K : Fin (n + 1) ⥤ ClassicalPrestack.FiberProductPoint F G := H
    let K' : Fin (n + 1) ⥤ ClassicalPrestack.FiberProductPoint F G := H'
    change K = K'
    have p₁ : K ⋙ (fiberProductFst F G).toFunctor = K' ⋙ (fiberProductFst F G).toFunctor :=
      SSet.yonedaEquiv.symm.injective (((SSet.yonedaEquiv_symm_comp _ _).symm.trans
        ((congrArg (· ≫ _) hH).trans (deRhamMap_chains _ b).symm)).trans
        ((congrArg (· ≫ deRhamPoints X) h₁).trans ((deRhamMap_chains _ b').trans
          ((congrArg (· ≫ _) hH'.symm).trans (SSet.yonedaEquiv_symm_comp _ _)))))
    have p₂ : K ⋙ (fiberProductSnd F G).toFunctor = K' ⋙ (fiberProductSnd F G).toFunctor :=
      SSet.yonedaEquiv.symm.injective (((SSet.yonedaEquiv_symm_comp _ _).symm.trans
        ((congrArg (· ≫ _) hH).trans (deRhamMap_chains _ b).symm)).trans
        ((congrArg (· ≫ deRhamPoints U) h₂).trans ((deRhamMap_chains _ b').trans
          ((congrArg (· ≫ _) hH'.symm).trans (SSet.yonedaEquiv_symm_comp _ _)))))
    have hpath := (pairMap_homotopy_chains F G b).symm.trans
      ((congrArg (fun m => m ▷ Δ[1] ≫ _) h).trans (pairMap_homotopy_chains F G b'))
    rw [← hH, ← hH'] at hpath
    have hobj : ∀ i, K.obj i = K'.obj i := fun i =>
      fiberProductPoint_ext F G (Functor.congr_obj p₁ i) (Functor.congr_obj p₂ i)
        ((whiskerRight_nerveHomotopy_vertical (pairTransformation F G).toNatTrans H i).symm.trans
          ((congrArg (fun m => m.app _ ((Δ[n] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm i),
            verticalEdge)) hpath).trans
            (whiskerRight_nerveHomotopy_vertical (pairTransformation F G).toNatTrans H' i)))
    refine Functor.hext hobj fun i j u => ?_
    have a : (K.map u).fst ≍ (K'.map u).fst := Functor.hcongr_hom p₁ u
    have c : (K.map u).snd ≍ (K'.map u).snd := Functor.hcongr_hom p₂ u
    revert a c
    generalize K.map u = f
    generalize K'.map u = f'
    revert f f'
    rw [hobj i, hobj j]
    exact fun f' f a c => heq_of_eq
      (ClassicalPrestack.FiberProductPoint.Hom.ext (eq_of_heq a) (eq_of_heq c))
  · have := congrArg (· ≫ X.deRham.proj) h₁
    simpa only [Category.assoc, Prestack.Hom.points_proj] using this

/-- A vertical path between the images of two chains gives a natural family of isomorphisms over
the identities of the algebras. -/
theorem exists_pointIsos {n : ℕ} (Xc : ComposableArrows X.obj n) (Uc : ComposableArrows U.obj n)
    (hU : Uc ⋙ U.p = Xc ⋙ X.p) (h : (Δ[n] : SSet.{u + 1}) ⊗ Δ[1] ⟶ V.points)
    (h₀ : ι₀ ≫ h = SSet.yonedaEquiv.symm (Xc ⋙ F.toFunctor : (nerve V.obj) _⦋n⦌))
    (h₁ : ι₁ ≫ h = SSet.yonedaEquiv.symm (Uc ⋙ G.toFunctor : (nerve V.obj) _⦋n⦌))
    (hp : h ≫ V.pointsProjection =
      fst _ _ ≫ SSet.yonedaEquiv.symm (Xc ⋙ X.p : (nerve (CommAlgCat.{u} k)) _⦋n⦌)) :
    ∃ θ : ∀ i, F.obj (Xc.obj i) ≅ G.obj (Uc.obj i),
      (∀ i, V.p.IsHomLift (𝟙 (X.p.obj (Xc.obj i))) (θ i).hom) ∧
      (∀ i, h.app _ ((Δ[n] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm i), verticalEdge) =
        ComposableArrows.mk₁ (θ i).hom) ∧
      ∀ {i j} (u : i ⟶ j), F.map (Xc.map u) ≫ (θ j).hom = (θ i).hom ≫ G.map (Uc.map u) := by
  have v₁ : (Δ[1] : SSet.{u + 1}).δ 1 verticalEdge = stdSimplex.const 1 0 (op ⦋0⦌) := by decide
  have v₀ : (Δ[1] : SSet.{u + 1}).δ 0 verticalEdge = stdSimplex.const 1 1 (op ⦋0⦌) := by decide
  let E : Fin (n + 1) → ComposableArrows V.obj 1 := fun i =>
    h.app _ ((Δ[n] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm i), verticalEdge)
  have hl : ∀ i, (E i).obj 0 = F.obj (Xc.obj i) := fun i => by
    let v : (Δ[n] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
    have d : ((Δ[n] : SSet.{u + 1}) ⊗ Δ[1]).δ 1 ((Δ[n] : SSet.{u + 1}).σ 0 v, verticalEdge) =
        (v, stdSimplex.const 1 0 (op ⦋0⦌)) :=
      Prod.ext (δ_comp_σ_succ_apply (S := (Δ[n] : SSet.{u + 1})) (i := 0) v) v₁
    exact Functor.congr_obj ((δ_naturality_apply h 1 _).symm.trans ((congrArg (h.app _) d).trans
      (congrArg (fun m => m.app _ v) h₀))) 0
  have hr : ∀ i, (E i).obj 1 = G.obj (Uc.obj i) := fun i => by
    let v : (Δ[n] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
    have d : ((Δ[n] : SSet.{u + 1}) ⊗ Δ[1]).δ 0 ((Δ[n] : SSet.{u + 1}).σ 0 v, verticalEdge) =
        (v, stdSimplex.const 1 1 (op ⦋0⦌)) :=
      Prod.ext (δ_comp_σ_self_apply (S := (Δ[n] : SSet.{u + 1})) (i := 0) v) v₀
    exact Functor.congr_obj ((δ_naturality_apply h 0 _).symm.trans ((congrArg (h.app _) d).trans
      (congrArg (fun m => m.app _ v) h₁))) 0
  let t : ∀ i, F.obj (Xc.obj i) ⟶ G.obj (Uc.obj i) := fun i =>
    eqToHom (hl i).symm ≫ (E i).map' 0 1 ≫ eqToHom (hr i)
  have hE : ∀ i, E i = ComposableArrows.mk₁ (t i) := fun i =>
    ComposableArrows.ext₁ (hl i) (hr i) (by simp [t, ComposableArrows.hom])
  have hv : ∀ i, V.p.IsHomLift (𝟙 (X.p.obj (Xc.obj i))) (t i) := fun i => by
    have e₁ : (nerveMap V.p).app (op ⦋1⦌) (show (nerve V.obj) _⦋1⦌ from E i) =
        (nerve (CommAlgCat.{u} k)).σ 0 (nerveEquiv.symm (X.p.obj (Xc.obj i))) := by
      refine (congrArg (fun m => m.app _ ((Δ[n] : SSet.{u + 1}).σ 0
        (stdSimplex.obj₀Equiv.symm i), verticalEdge)) hp).trans ?_
      refine (σ_naturality_apply (SSet.yonedaEquiv.symm
        (show (nerve (CommAlgCat.{u} k)) _⦋n⦌ from Xc ⋙ X.p)) 0 _).trans ?_
      exact congrArg _ (ComposableArrows.ext₀ rfl)
    rw [hE i] at e₁
    have e₂ : V.p.map (t i) ≍ 𝟙 (X.p.obj (Xc.obj i)) :=
      (Functor.hcongr_hom e₁ (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)).trans
        (heq_of_eq ((X.p.map_id _).symm.trans (X.p.map_id _)))
    have ha : V.p.obj (F.obj (Xc.obj i)) = X.p.obj (Xc.obj i) := F.w_obj _
    have hb : V.p.obj (G.obj (Uc.obj i)) = X.p.obj (Xc.obj i) :=
      (G.w_obj _).trans (Functor.congr_obj hU i)
    exact IsHomLift.of_fac' _ _ _ ha hb
      ((eq_eqToHom_of_heq_id ha hb e₂).trans (by simp))
  have hiso : ∀ i, IsIso (t i) := fun i => by
    have := hv i
    have := V.isStronglyCocartesian_of_isHomLift (𝟙 (X.p.obj (Xc.obj i))) (t i)
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso V.p
      (𝟙 (X.p.obj (Xc.obj i))) (t i)
  refine ⟨fun i => @asIso _ _ _ _ (t i) (hiso i), hv, hE, fun {i j} u => ?_⟩
  let e : (Δ[n] : SSet.{u + 1}) _⦋1⦌ := stdSimplex.edge n i j (leOfHom u)
  refine nerve_cylinder_naturality h e ?_ ?_ ?_ ?_
  · refine (congrArg (fun m => m.app _ e) h₀ : _).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    change F.map (Xc.map (homOfLE (leOfHom u))) = 𝟙 _ ≫ F.map (Xc.map u) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact congrArg (fun w => F.map (Xc.map w)) (Subsingleton.elim _ _)
  · refine Eq.trans (congrArg (fun z => h.app _ ((Δ[n] : SSet.{u + 1}).σ 0 z, verticalEdge))
      (SSet.stdSimplex.ext _ _ fun l => ?_)) (hE j)
    fin_cases l
    rfl
  · refine Eq.trans (congrArg (fun z => h.app _ ((Δ[n] : SSet.{u + 1}).σ 0 z, verticalEdge))
      (SSet.stdSimplex.ext _ _ fun l => ?_)) (hE i)
    fin_cases l
    rfl
  · refine (congrArg (fun m => m.app _ e) h₁ : _).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    change G.map (Uc.map (homOfLE (leOfHom u))) = 𝟙 _ ≫ G.map (Uc.map u) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact congrArg (fun w => G.map (Uc.map w)) (Subsingleton.elim _ _)

/-- **The comparison is surjective** on maps into its target. -/
theorem pairMap_surjective {n : ℕ}
    (a : (Δ[n] : SSet.{u + 1}) ⟶ (Prestack.fibreProduct (deRhamMap F) (deRhamMap G)).points) :
    ∃ b : (Δ[n] : SSet.{u + 1}) ⟶ (fiberProduct F G).deRham.points,
      b ≫ Prestack.Hom.points (pairMap F G) = a := by
  let p := Prestack.fibreProduct.fst (deRhamMap F) (deRhamMap G)
  let q := Prestack.fibreProduct.snd (deRhamMap F) (deRhamMap G)
  let x := a ≫ Prestack.Hom.points p
  let y := a ≫ Prestack.Hom.points q
  let Φ := a ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy (deRhamMap F).hom (deRhamMap G).hom
  let alg := a ≫ (Prestack.fibreProduct (deRhamMap F) (deRhamMap G)).proj
  have hx : x ≫ X.deRham.proj = alg :=
    (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Prestack.Hom.points_proj p))
  have hy : y ≫ U.deRham.proj = alg :=
    (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Prestack.Hom.points_proj q))
  have hΦ : Φ ≫ V.deRham.proj = fst _ _ ≫ alg := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Prestack.fibreProduct.homotopy_proj _ _)).trans ?_)
    exact whiskerRight_fst_assoc _ _ _
  have hΦ₀ : ι₀ ≫ Φ = x ≫ Prestack.Hom.points (deRhamMap F) := by
    refine (ι₀_comp_assoc _ _).trans ?_
    rw [InfinityCat.pathFibreProduct.ι₀_homotopy]
    exact (Category.assoc _ _ _).symm
  have hΦ₁ : ι₁ ≫ Φ = y ≫ Prestack.Hom.points (deRhamMap G) := by
    refine (ι₁_comp_assoc _ _).trans ?_
    rw [InfinityCat.pathFibreProduct.ι₁_homotopy]
    exact (Category.assoc _ _ _).symm
  obtain ⟨Xc, hXc⟩ := SSet.yonedaEquiv.symm.surjective (x ≫ deRhamPoints X)
  obtain ⟨Uc, hUc⟩ := SSet.yonedaEquiv.symm.surjective (y ≫ deRhamPoints U)
  let Xf : ComposableArrows X.obj n := Xc
  let Uf : ComposableArrows U.obj n := Uc
  have hXp : SSet.yonedaEquiv.symm (Xf ⋙ X.p : (nerve (CommAlgCat.{u} k)) _⦋n⦌) =
      alg ≫ animatedAlgebras.reducedPiZero k := by
    rw [← hx, Category.assoc, ← deRhamPoints_pointsProjection, ← Category.assoc, ← hXc,
      SSet.yonedaEquiv_symm_comp]
    rfl
  have hUp : SSet.yonedaEquiv.symm (Uf ⋙ U.p : (nerve (CommAlgCat.{u} k)) _⦋n⦌) =
      alg ≫ animatedAlgebras.reducedPiZero k := by
    rw [← hy, Category.assoc, ← deRhamPoints_pointsProjection, ← Category.assoc, ← hUc,
      SSet.yonedaEquiv_symm_comp]
    rfl
  obtain ⟨θ, hθ, hE, hnat⟩ := exists_pointIsos F G Xf Uf
    (SSet.yonedaEquiv.symm.injective (hUp.trans hXp.symm)) (Φ ≫ deRhamPoints V)
    (by
      rw [reassoc_of% hΦ₀, ← (ClassicalPrestack.isPullback_deRhamPoints F).w, ← Category.assoc,
        ← hXc, SSet.yonedaEquiv_symm_comp]
      rfl)
    (by
      rw [reassoc_of% hΦ₁, ← (ClassicalPrestack.isPullback_deRhamPoints G).w, ← Category.assoc,
        ← hUc, SSet.yonedaEquiv_symm_comp]
      rfl)
    (by rw [Category.assoc, deRhamPoints_pointsProjection, reassoc_of% hΦ, hXp])
  let H : ComposableArrows (fiberProduct F G).obj n :=
    { obj := fun i => ⟨Xf.obj i, Uf.obj i, θ i, hθ i⟩
      map := fun u => ⟨Xf.map u, Uf.map u, hnat u⟩
      map_id := fun i => ClassicalPrestack.FiberProductPoint.Hom.ext (Xf.map_id i) (Uf.map_id i)
      map_comp := fun u v => ClassicalPrestack.FiberProductPoint.Hom.ext (Xf.map_comp u v)
        (Uf.map_comp u v) }
  let b : (Δ[n] : SSet.{u + 1}) ⟶ (fiberProduct F G).deRham.points :=
    (isPullback_fibreProduct (fiberProduct F G).pointsProjection
      (animatedAlgebras.reducedPiZero k)).lift
        (SSet.yonedaEquiv.symm (H : (nerve (fiberProduct F G).obj) _⦋n⦌)) alg
        (by
          refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_ hXp)
          rfl)
  have hb₁ : b ≫ deRhamPoints (fiberProduct F G) = SSet.yonedaEquiv.symm _ :=
    IsPullback.lift_fst _ _ _ _
  have hb₂ : b ≫ (fiberProduct F G).deRham.proj = alg := IsPullback.lift_snd _ _ _ _
  have c₁ : b ≫ Prestack.Hom.points (deRhamMap (fiberProductFst F G)) = x := by
    refine deRham_hom_ext ?_ ?_
    · refine (deRhamMap_chains _ b).trans ((congrArg (· ≫ _) hb₁).trans ?_)
      refine ((SSet.yonedaEquiv_symm_comp _ _).trans ?_).trans hXc
      rfl
    · rw [Category.assoc, Prestack.Hom.points_proj, hb₂, hx]
  have c₂ : b ≫ Prestack.Hom.points (deRhamMap (fiberProductSnd F G)) = y := by
    refine deRham_hom_ext ?_ ?_
    · refine (deRhamMap_chains _ b).trans ((congrArg (· ≫ _) hb₁).trans ?_)
      refine ((SSet.yonedaEquiv_symm_comp _ _).trans ?_).trans hUc
      rfl
    · rw [Category.assoc, Prestack.Hom.points_proj, hb₂, hy]
  have d₁ : (b ≫ Prestack.Hom.points (pairMap F G)) ≫ Prestack.Hom.points p = x :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => b ≫ Prestack.Hom.points m) (pairMap_fst F G)).trans c₁)
  have d₂ : (b ≫ Prestack.Hom.points (pairMap F G)) ≫ Prestack.Hom.points q = y :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => b ≫ Prestack.Hom.points m) (pairMap_snd F G)).trans c₂)
  refine ⟨b, Prestack.fibreProduct.hom_ext_left d₁ d₂ ?_⟩
  refine SSet.VerticalPath.hom_ext _ ?_
  have key : (b ≫ Prestack.Hom.points (pairMap F G)) ▷ Δ[1] ≫
      InfinityCat.pathFibreProduct.homotopy (deRhamMap F).hom (deRhamMap G).hom = Φ := by
    refine deRham_hom_ext ?_ ?_
    · rw [Category.assoc, pairMap_homotopy_chains, hb₁]
      refine nerve_cylinder_ext ?_ ?_ fun v => ?_
      · rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy, reassoc_of% hΦ₀,
          ← (ClassicalPrestack.isPullback_deRhamPoints F).w, ← Category.assoc, ← hXc,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        rfl
      · rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy, reassoc_of% hΦ₁,
          ← (ClassicalPrestack.isPullback_deRhamPoints G).w, ← Category.assoc, ← hUc,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        rfl
      · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        exact (whiskerRight_nerveHomotopy_vertical (pairTransformation F G).toNatTrans H i).trans
          (hE i).symm
    · rw [Category.assoc, Prestack.fibreProduct.homotopy_proj, whiskerRight_fst_assoc,
        Category.assoc, Prestack.Hom.points_proj, hb₂, hΦ]
  simp only [comp_whiskerRight, Category.assoc] at key ⊢
  exact key

/-- The comparison is an isomorphism of simplicial sets of points. -/
theorem isIso_points_pairMap : IsIso (Prestack.Hom.points (pairMap F G)) := by
  have : ∀ m, IsIso ((Prestack.Hom.points (pairMap F G)).app m) := fun m => by
    rw [isIso_iff_bijective]
    refine ⟨fun b b' h => SSet.yonedaEquiv.symm.injective (pairMap_injective F G ?_),
      fun a => ?_⟩
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm h
    · obtain ⟨b, hb⟩ := pairMap_surjective F G (SSet.yonedaEquiv.symm a)
      exact ⟨SSet.yonedaEquiv b, ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv hb)).trans (SSet.yonedaEquiv.apply_symm_apply a)⟩
  exact NatIso.isIso_of_isIso_app _

/-- **The de Rham prestack of a 2-fibre product is the fibre product by paths.** -/
theorem isPointwiseEquivalence_pairMap : Prestack.IsPointwiseEquivalence (pairMap F G) := by
  have := isIso_points_pairMap F G
  exact Prestack.isPointwiseEquivalence_of_rlp fun _ _ i _ =>
    inferInstance

end LanglandsTheory.Hecke

end
