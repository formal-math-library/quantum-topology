import Canon.DerivedGeometry.ClosedSupport
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZero
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZeroInitial
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineOverlap
import Canon.Lemmas.LanglandsSpectral.SL.ElementsFibre
import Canon.Lemmas.LanglandsSpectral.SL.EtaleNilLift
import Mathlib.RingTheory.RingHom.Etale

/-!
# Base changes along de Rham maps of étale coordinates are affine and étale

Let `α : G ⟶ A¹` be a map from a functor corepresented by an algebra `O` whose coordinate makes
`O` étale over `k[t]`, and `t : Spec A ⟶ A¹_dR` a map.  A point of the fibre product with `G_dR`
is a point of `Spec A` with a lift to `O` of the reduction of the coordinate; as `O` lifts
uniquely through nil ideals these are the algebras under the étale lift of `π₀ A ⊗[k[t]] O`.
So the fibre product is the spectrum of that lift.

## Main results

* `LanglandsSpectral.exists_isInitial_elementsFibre`: the algebra of the fibre product;
* `LanglandsSpectral.exists_isPointwiseEquivalence_etale_deRham`: the square.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory CommDGAlgCat
open scoped Polynomial TensorProduct
open DerivedGeometry DerivedGeometry.Prestack ReducedPoints

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The reduced quotient of an algebra as a reduced algebra. -/
abbrev reduction : CommAlgCat.{u} k ⥤ RedAlg k :=
  (reducedAlgebras k).lift (CommAlgCat.nilradicalReduction k) fun _ => isReduced_quotient_nilradical

/-- An element gives, under its algebra, the elements of the reduced quotients. -/
def reductionElements {a : CommAlgCat.{u} k} (τ : a) :
    Under a ⥤ ((reducedAlgebras k).ι ⋙ forget (CommAlgCat.{u} k)).Elements where
  obj X := ⟨reduction.obj X.right, Ideal.Quotient.mk _ (X.hom.hom τ)⟩
  map m := CategoryOfElements.homMk _ _ (reduction.map m.right)
    (congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun
      (congrArg CommAlgCat.Hom.hom (Under.w m)) τ))
  map_id _ := CategoryOfElements.ext _ _ _ (reduction.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (reduction.map_comp _ _)

variable {G : CommAlgCat.{u} k ⥤ Type u} {O : CommAlgCat.{u} k} {η₀ : G.obj O}
  (hη : ∀ B, Function.Bijective fun f : O ⟶ B => G.map f η₀) (α : G ⟶ forget (CommAlgCat.{u} k))
  (hα : (Polynomial.aeval (α.app O η₀ : O) : k[X] →ₐ[k] O).toRingHom.Etale)

include hη hα in
/-- **The fibres of an étale coordinate over reduced quotients are corepresented by an étale
algebra.** -/
theorem exists_isInitial_elementsFibre {a : CommAlgCat.{u} k} (τ : a) :
    ∃ p : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α)
        (reductionElements τ)).Elements,
      Nonempty (IsInitial p) ∧ p.1.hom.hom.toRingHom.Etale := by
  let t₀ : O := α.app O η₀
  let := (Polynomial.aeval τ : k[X] →ₐ[k] a).toRingHom.toAlgebra
  let := (Polynomial.aeval t₀ : k[X] →ₐ[k] O).toRingHom.toAlgebra
  have : IsScalarTower k k[X] a := IsScalarTower.of_algebraMap_eq fun c =>
    ((Polynomial.aeval τ : k[X] →ₐ[k] a).commutes c).symm
  have : IsScalarTower k k[X] O := IsScalarTower.of_algebraMap_eq fun c =>
    ((Polynomial.aeval t₀ : k[X] →ₐ[k] O).commutes c).symm
  have : Algebra.Etale k[X] O := hα
  let B₀ : CommAlgCat.{u} k := CommAlgCat.of k ((a : Type u) ⊗[k[X]] (O : Type u))
  let ψ₀ : a ⟶ B₀ := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j : O ⟶ (CommAlgCat.nilradicalReduction k).obj B₀ := CommAlgCat.ofHom
    ((Ideal.Quotient.mkₐ k (nilradical B₀)).comp
      ((Algebra.TensorProduct.includeRight (R := k[X]) (A := a) (B := O)).restrictScalars k))
  have hpt : ∀ {B : CommAlgCat.{u} k} (f : O ⟶ B), α.app B (G.map f η₀) = f.hom t₀ := fun f =>
    NatTrans.naturality_apply α f η₀
  have hX : (algebraMap k[X] a) Polynomial.X = τ := Polynomial.aeval_X τ
  have hX' : (algebraMap k[X] O) Polynomial.X = t₀ := Polynomial.aeval_X t₀
  let y : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α) (reductionElements τ)).obj
      (Under.mk ψ₀) :=
    ⟨G.map j η₀, (hpt j).trans (congrArg (Ideal.Quotient.mk _) (by
      change (1 : a) ⊗ₜ[k[X]] t₀ = τ ⊗ₜ[k[X]] (1 : O)
      rw [← hX, ← hX', Algebra.TensorProduct.tmul_one_eq_one_tmul]))⟩
  let p₀ := Functor.elementsMk (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α)
    (reductionElements τ)) (Under.mk ψ₀) y
  refine ⟨p₀, ?_, (RingHom.etale_algebraMap (R := a) (S := B₀)).2 inferInstance⟩
  have key : ∀ q : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α)
      (reductionElements τ)).Elements, Nonempty (Unique (p₀ ⟶ q)) := by
    rintro ⟨Y, w, hw⟩
    obtain ⟨f, hf⟩ := (hη ((CommAlgCat.nilradicalReduction k).obj Y.right)).2 w
    have hft : f.hom t₀ = Ideal.Quotient.mk _ (Y.hom.hom τ) :=
      (hpt f).symm.trans ((congrArg (α.app _) hf).trans hw)
    have hfr : ∀ r : k[X], f.hom (algebraMap k[X] O r) =
        Ideal.Quotient.mk _ (Y.hom.hom (algebraMap k[X] a r)) := fun r =>
      DFunLike.congr_fun (Polynomial.algHom_ext
        (f := f.hom.comp (IsScalarTower.toAlgHom k k[X] O))
        (g := (Ideal.Quotient.mkₐ k (nilradical Y.right)).comp
          (Y.hom.hom.comp (IsScalarTower.toAlgHom k k[X] a))) 
        ((congrArg f.hom hX').trans (hft.trans
          (congrArg (fun x => Ideal.Quotient.mk _ (Y.hom.hom x)) hX.symm)))) r
    obtain ⟨g, ⟨hg₁, hg₂⟩, hguniq⟩ :=
      existsUnique_etale_tensorProduct_lift Y.hom.hom f.hom hfr
    let m : Under.mk ψ₀ ⟶ Y := Under.homMk (CommAlgCat.ofHom g) (CommAlgCat.hom_ext hg₁)
    have hm : ∀ m' : Under.mk ψ₀ ⟶ Y, G.map (reduction.map m'.right).hom (G.map j η₀) = w ↔
        ∀ x, Ideal.Quotient.mk _ (m'.right.hom ((1 : a) ⊗ₜ[k[X]] x)) = f.hom x := fun m' => by
      rw [← Functor.map_comp_apply, ← hf]
      exact ⟨fun e => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((hη _).1 e)),
        fun e => congrArg (fun φ => G.map φ η₀) (CommAlgCat.hom_ext (AlgHom.ext e))⟩
    exact ⟨{
      default := CategoryOfElements.homMk _ _ m (Subtype.ext ((hm m).2 hg₂))
      uniq := fun n => CategoryOfElements.ext _ _ _ (Under.UnderMorphism.ext (CommAlgCat.hom_ext
        (hguniq _ ⟨congrArg CommAlgCat.Hom.hom (Under.w n.1),
          (hm n.1).1 (congrArg Subtype.val n.2)⟩))) }⟩
  exact ⟨@IsInitial.ofUnique _ _ _ fun q => (key q).some⟩

/-- Morphisms with one chain give one object under their source. -/
theorem underMk_eq_of_mk₁_eq {C : Type (u + 1)} [Category.{u} C] {a b b' : C} (f : a ⟶ b)
    (g : a ⟶ b') (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    Under.mk f = Under.mk g := by
  obtain rfl : b = b' := congrArg (fun c : ComposableArrows C 1 => c.obj 1) h
  have h' := Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2)))
  have h'' : f = g := h'.trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [h'']

variable {A B : (animatedAlgebras k) _⦋0⦌}

/-- The edge of the point of an edge is that edge. -/
theorem structureEdge_edgePoint (e : SSet.Edge A B) :
    animatedAlgebras.structureEdge A (Spec.edgePoint e) = e.edge :=
  SSet.yonedaEquiv_symm_app_id e.edge

/-- `π₀` of the edge of a vertex of the slice is its structure map. -/
theorem mk₁_underStructure (s : (animatedAlgebras.algebrasUnder A) _⦋0⦌) :
    ComposableArrows.mk₁ (animatedAlgebras.underStructure A s) =
      (animatedAlgebras.piZero k).app _ (animatedAlgebras.structureEdge A s) :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

/-- The point of an edge of animated algebras lies over the object of that edge under `π₀`. -/
theorem underPiZero_edgePoint (e : SSet.Edge A B) :
    (animatedAlgebras.underPiZero A).app _ (Spec.edgePoint e) =
      nerveEquiv.symm (Under.mk (nerve.homEquiv (e.map (animatedAlgebras.piZero k)))) := by
  refine (InfinityCat.nerveLift_app_zero _ _ _ _ (Spec.edgePoint e)).trans
    (congrArg nerveEquiv.symm ?_)
  refine underMk_eq_of_mk₁_eq _ _ ((mk₁_underStructure _).trans ?_)
  rw [structureEdge_edgePoint]
  exact ((nerve.mk₁_homEquiv_apply (e.map (animatedAlgebras.piZero k))).trans
    (ComposableArrows.mk₁_hom _)).symm

/-- The identity point is the point of the degenerate edge. -/
theorem edgePoint_id_eq : Spec.edgePoint (SSet.Edge.id A) = Spec.identityPoint A := by
  have h₁ : SSet.yonedaEquiv.symm (SSet.Edge.id A).edge = SSet.const A := by
    rw [Equiv.symm_apply_eq]
    exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (animatedAlgebras k).map θ.op A)
      (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0))
  have h : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫
      SSet.yonedaEquiv.symm (SSet.Edge.id A).edge = SSet.const A := by
    rw [h₁, SSet.comp_const]
  have key : ∀ {K X : SSet.{u + 1}} {p : K ⟶ X} {h h' : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}, h = h' →
      ∀ hp hx hp' hx', InfinityCat.altSlice.coconeVertexOf (p := p) h x hp hx =
        InfinityCat.altSlice.coconeVertexOf (p := p) h' x hp' hx' := by
    rintro K X p h h' x rfl hp hx hp' hx'
    rfl
  exact key h _ _ _ _

/-- The identity point lies over the identity of `π₀ A`. -/
theorem underPiZero_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    (animatedAlgebras.underPiZero A).app (op ⦋0⦌) (Spec.identityPoint A) =
      nerveEquiv.symm (Under.mk (𝟙 ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)))) := by
  rw [← edgePoint_id_eq]
  refine (underPiZero_edgePoint (SSet.Edge.id A)).trans
    (congrArg (fun f => nerveEquiv.symm (Under.mk f)) ?_)
  exact (congrArg nerve.homEquiv (SSet.Edge.map_id A (animatedAlgebras.piZero k))).trans
    (nerve.homEquiv_id _)

/-- The reduction of an animated algebra is that of its `π₀`. -/
theorem toReduced_app_zero (x : (animatedAlgebras k) _⦋0⦌) :
    ((toReduced k).app _ x : ComposableArrows (RedAlg k) 0).obj 0 =
      reduction.obj ((animatedAlgebras.piZeroChain x).obj (0 : Fin 1)) :=
  rfl

/-- The elements of the reductions lie over the reductions. -/
theorem nerveMap_reductionElements {a : CommAlgCat.{u} k} (τ : a) :
    nerveMap (reductionElements τ) ≫
        nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ forget (CommAlgCat.{u} k))) =
      nerveMap (Under.forget a) ≫ nerveMap reduction :=
  rfl

/-- The element at the algebra itself is the class. -/
theorem reductionElements_obj_mk_id {a : CommAlgCat.{u} k} (τ : a) :
    (reductionElements τ).obj (Under.mk (𝟙 a)) = ⟨reduction.obj a, Ideal.Quotient.mk _ τ⟩ :=
  rfl

/-- The nerve of a functor takes the vertex of an object to that of its image. -/
theorem nerveMap_app_symm {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    (x : C) : (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm x) = nerveEquiv.symm (F.obj x) :=
  ComposableArrows.ext₀ rfl

/-- A map out of the algebras over `A` to the elements of reduced algebras over the reduction of
`π₀` is given by an element of `π₀ A`. -/
theorem exists_reductionElements_eq
    (ψ : (Spec A).points ⟶ nerve ((reducedAlgebras k).ι ⋙ forget (CommAlgCat.{u} k)).Elements)
    (hψ : ψ ≫ nerveMap (CategoryOfElements.π _) = (Spec A).proj ≫ toReduced k) :
    ∃ τ : (animatedAlgebras.piZeroChain A).obj (0 : Fin 1),
      ψ = animatedAlgebras.underPiZero A ≫ nerveMap (reductionElements τ) := by
  have := animatedAlgebras.quasicategory k
  let a := (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)
  obtain ⟨c, hc⟩ : ∃ c, nerveEquiv (ψ.app _ (Spec.identityPoint A)) = c := ⟨_, rfl⟩
  have hc₁ : c.1 = reduction.obj a := by
    rw [← hc]
    exact (congrArg (fun x : ComposableArrows (RedAlg k) 0 => x.obj 0)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op ⦋0⦌)) (Spec.identityPoint A)).trans
        (congrArg ((toReduced k).app _) (Spec.proj_identityPoint A)))).trans (toReduced_app_zero A)
  obtain ⟨τ, hτ⟩ : ∃ τ : a, c = ⟨reduction.obj a, Ideal.Quotient.mk _ τ⟩ := by
    obtain ⟨c₁, c₂⟩ := c
    subst hc₁
    exact (Ideal.Quotient.mk_surjective c₂).imp fun τ h => congrArg (Sigma.mk _) h.symm
  refine ⟨τ, (isDiscreteLeftFibration_elements_small _).hom_ext_of_isStronglyInitial
    (b := Spec.identityPoint A) (HomInitial.isStronglyInitial_identity A) (hψ.trans ?_) ?_⟩
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (animatedAlgebras.underPiZero A ≫ ·)
      (nerveMap_reductionElements τ)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (congrArg ((Spec A).proj ≫ ·) (rfl : toReduced k = animatedAlgebras.piZero k ≫
      nerveMap reduction)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ nerveMap reduction) (animatedAlgebras.nerveLift_comp_forget A).symm))
  · have h₁ : nerveEquiv.symm c = (nerveMap (reductionElements τ)).app (op ⦋0⦌)
        ((animatedAlgebras.underPiZero A).app (op ⦋0⦌) (Spec.identityPoint A)) := by
      rw [hτ, ← reductionElements_obj_mk_id, ← nerveMap_app_symm]
      exact congrArg ((nerveMap (reductionElements τ)).app (op ⦋0⦌))
        (underPiZero_identityPoint A).symm
    exact ((nerveEquiv.symm_apply_eq.2 hc.symm).symm.trans h₁).trans
      (NatTrans.comp_app_apply _ _ _ _).symm

variable [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (T : {R : CommDGAlgCat.{u} k // IsSemifree R})

include hη hα hT in
/-- **The fibre product over the de Rham prestack of the line with an étale coordinate is the
spectrum of an étale algebra.** -/
theorem exists_isPointwiseEquivalence_etale_deRham
    (t : Spec ((toAnimated k).app _ (algebraVertex T)) ⟶
      (functorDeRham k).obj (forget (CommAlgCat.{u} k))) :
    ∃ (E : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (e : SSet.Edge ((toAnimated k).app _ (algebraVertex T))
        ((toAnimated k).app _ (algebraVertex E)))
      (κ : Spec ((toAnimated k).app _ (algebraVertex E)) ⟶
        fibreProduct t ((functorDeRham k).map α)),
      animatedAlgebras.IsEtale e.edge ∧ IsPointwiseEquivalence κ ∧
        IsMapOfAlgebraEdge e (κ ≫ fibreProduct.fst t ((functorDeRham k).map α)) := by
  have := animatedAlgebras.quasicategory k
  let A := (toAnimated k).app _ (algebraVertex T)
  let K := forget (CommAlgCat.{u} k)
  obtain ⟨τ, hτ⟩ := exists_reductionElements_eq (A := A)
    (Hom.points t ≫ functorDeRhamToReduced K)
    (by rw [Category.assoc, (isPullback_functorDeRhamToReduced K).w, ← Category.assoc]
        exact congrArg (· ≫ toReduced k) (Hom.points_proj t))
  obtain ⟨p, hp, hpe⟩ := exists_isInitial_elementsFibre hη α hα τ
  obtain ⟨E, e, i, he, hec, hi⟩ := animatedAlgebras.exists_etale_algebraEdge hT T p.1.hom hpe
  let s := Spec.edgePoint e
  have hs : IsInitialOver (animatedAlgebras.underPiZero A) s :=
    animatedAlgebras.isInitialOver_underPiZero A
      ((congrArg (IsCoCartesianEdge _) (SSet.yonedaEquiv_symm_app_id e.edge)).mpr hec)
  let iso : Under.mk (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) ≅ p.1 :=
    Under.isoMk i hi
  let H := elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α) (reductionElements τ)
  let p' := Functor.elementsMk H _ (H.map iso.inv p.2)
  have hp' : Nonempty (IsInitial p') := ⟨hp.some.ofIso
    (CategoryOfElements.isoMk p p' iso.symm rfl)⟩
  -- the fibre product on points
  let γ := (functorDeRham k).map α
  have hd := fibreProduct.isPullback_of_discrete (isDiscreteLeftFibration_functorDeRham K) t γ
  have hel : IsPullback (functorDeRhamToReduced G) (Hom.points γ)
      (nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι α)))
      (functorDeRhamToReduced K) := by
    refine IsPullback.of_bot ?_ (points_functorDeRham α).symm (isPullback_functorDeRhamToReduced K)
    rw [Hom.points_proj]
    exact isPullback_functorDeRhamToReduced G
  have sq := hτ ▸ hd.flip.paste_horiz hel
  obtain ⟨v, hv, hvs⟩ := isStronglyInitial_of_isPullback_elements sq hs hp'
    (underPiZero_edgePoint e)
  let F := fibreProduct t γ
  have hvB : F.proj.app _ v = (toAnimated k).app _ (algebraVertex E) := by
    rw [← Hom.points_proj (fibreProduct.fst t γ), NatTrans.comp_app_apply, hvs]
    exact SSet.yonedaEquiv_const _
  obtain ⟨m, hm, hmv⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial F.2
    (Spec ((toAnimated k).app _ (algebraVertex E))).proj
    (HomInitial.isStronglyInitial_identity _) v (hvB.trans (Spec.proj_identityPoint _).symm)
  let κ : Spec ((toAnimated k).app _ (algebraVertex E)) ⟶ F :=
    ObjectProperty.homMk (Over.homMk m hm)
  refine ⟨E, e, κ, he, isPointwiseEquivalence_of_isStronglyInitial κ
    (HomInitial.isStronglyInitial_identity _) ?_, ?_⟩
  · exact (congrArg IsStronglyInitial hmv).mpr hv
  · exact ((congrArg ((Hom.points (fibreProduct.fst t γ)).app _) hmv).trans hvs :)

end LanglandsSpectral

end
