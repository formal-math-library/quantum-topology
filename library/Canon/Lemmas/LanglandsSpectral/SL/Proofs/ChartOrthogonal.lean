import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.LanglandsSpectral.SL.EtaleDeRhamSquare
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LineOrthogonal

/-!
# Pullback along a chart of the de Rham prestack of a curve keeps orthogonality

Let `U` have a strongly initial dg point and `W` an affine scheme with an étale coordinate.  The
base change to the line of the projection from `U × W_dR` to `U` is the spectrum of an étale
algebra over `R ⊗ k[t]`, hence flat over `U`; as orthogonality to connective sheaves is tested
there, pullback along the projection keeps it.

## Main results

* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_of_flat`: flat maps of affines;
* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_prod_fst_of_etale`: the chart;
* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_schemeDeRham_fst`: for schemes.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory CommDGAlgCat
open scoped Polynomial
open DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsSpectral

section Edges

variable {k : Type u} [CommRing k] {A B : (animatedAlgebras k) _⦋0⦌}

/-- An edge of points from the identity to the point of an étale edge lies over an étale edge. -/
theorem isEtale_proj_edge {e : SSet.Edge A B} (he : animatedAlgebras.IsEtale e.edge)
    (g : SSet.Edge (Spec.identityPoint A) (Spec.edgePoint e)) :
    animatedAlgebras.IsEtale ((Spec A).proj.app _ g.edge) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨D, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_compStruct_slicePointEdge (X := animatedAlgebras k) (a := A) g
  have hid : (slicePointEdge (Y := animatedAlgebras k) (y := A) (Spec.identityPoint A)).edge =
      (SSet.Edge.id A).edge :=
    (congrArg (fun s => (slicePointEdge (Y := animatedAlgebras k) (y := A) s).edge)
      edgePoint_id_eq.symm).trans (SSet.yonedaEquiv_symm_app_id (SSet.Edge.id A).edge)
  -- after a degenerate edge an edge is étale with the composite
  have key : ∀ {a b c : (animatedAlgebras k) _⦋0⦌} (i : SSet.Edge a b) (g : SSet.Edge b c)
      (D : SSet.Edge a c), b = a → i.edge = (SSet.Edge.id a).edge →
      SSet.Edge.CompStruct i g D →
        (animatedAlgebras.IsEtale D.edge ↔ animatedAlgebras.IsEtale g.edge) := by
    intro a b c i g D hb hi s
    subst hb
    have h := (TwoCells.nonempty_compStruct_iff i g D).1 ⟨s⟩
    rw [show i = SSet.Edge.id _ from SSet.Edge.ext hi, homMk_id_toTruncated] at h
    have h' := (Category.id_comp _).symm.trans h
    constructor <;> refine animatedAlgebras.IsEtale.of_homMk_eq (i := SSet.Edge.id _)
      (j := SSet.Edge.id _) (isInvertibleEdge_id _) (isInvertibleEdge_id _) ?_ <;>
      rw [homMk_id_toTruncated, homMk_id_toTruncated] <;>
      refine Eq.trans ?_ (((Category.id_comp _).trans (Category.comp_id _))).symm
    exacts [h', h'.symm]
  exact (key _ _ D (Spec.proj_identityPoint A) hid c₁).1 ((key _ _ D rfl rfl c₂).2
    ((congrArg animatedAlgebras.IsEtale (SSet.yonedaEquiv_symm_app_id e.edge)).mpr he))

end Edges

variable {k : Type u} [Field k] [CharZero k] {X Y U : Prestack k}

/-- **Pullback along a flat map of affines keeps orthogonality to connective sheaves.** -/
theorem isOrthogonalToConnective_sheafPullback_of_flat (p : X ⟶ Y)
    {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (g : SSet.Edge y ((dgPointsMap p).app _ x))
    (hg : animatedAlgebras.IsFlat (Y.proj.app _ (g.map (dgPoints.point Y)).edge))
    {M : qcohHo.obj (op Y)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback p).obj M) := by
  refine (isOrthogonalToConnective_iff_value hx).2 fun a n hn => ?_
  revert a
  refine (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
    (valueTuple_pullback p M.as.as x)).mpr ?_
  exact homologyVanishes_valueTuple_of_flat_edge (F := M.as.as) g hg fun a =>
    (isOrthogonalToConnective_iff_value hy).1 hM a n hn

variable {G : CommAlgCat.{u} k ⥤ Type u} {O : CommAlgCat.{u} k} {η₀ : G.obj O}
  (hη : ∀ B, Function.Bijective fun f : O ⟶ B => G.map f η₀) (α : G ⟶ forget (CommAlgCat.{u} k))
  (hα : (Polynomial.aeval (α.app O η₀ : O) : k[X] →ₐ[k] O).toRingHom.Etale)

include hη hα in
/-- **Pullback along the projection from an affine times an étale chart of a de Rham prestack
keeps orthogonality to connective sheaves.** -/
theorem isOrthogonalToConnective_sheafPullback_prod_fst_of_etale
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) {M : qcohHo.obj (op U)}
    (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective
      ((sheafPullback (prod.fst U ((functorDeRham k).obj G))).obj M) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨q, τ, -, hq, hτ⟩ := exists_lineToDeRham (k := k)
  let Wd := (functorDeRham k).obj G
  let γ := (functorDeRham k).map α
  let π : prod U Wd ⟶ (functorDeRham k).obj (forget (CommAlgCat.{u} k)) := prod.snd U Wd ≫ γ
  refine isOrthogonalToConnective_sheafPullback_of_line q τ hq hτ π (prod.fst U Wd) ?_
  have hV : IsDiscreteLeftFibration (ClassicalPrestack.affineLine k).deRham.proj :=
    isDiscreteLeftFibration_functorDeRham (forget (CommAlgCat.{u} k))
  -- the product with the line
  let P := polynomialDGAlgebra k 1
  let V := Spec ((toAnimated k).app _ (algebraVertex P))
  let W := fibreProduct (toPoint U) (toPoint V)
  let p₁ : W ⟶ U := fibreProduct.fst (toPoint U) (toPoint V)
  let p₂ : W ⟶ V := fibreProduct.snd (toPoint U) (toPoint V)
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra U).app _ y)
  obtain ⟨z, hz, -, η₁, hη₁⟩ := exists_isStronglyInitial_dgPoints_product U V hy
    (y := Spec.dgIdentityPoint (algebraVertex P))
    (isStronglyInitial_dgPoint_of_point hT V (HomInitial.isStronglyInitial_identity _))
    (P := R) (R := P) hR.symm rfl
  let T := tensorSemifree P R
  let A := (toAnimated k).app _ (algebraVertex T)
  have hzT : (dgPoints.algebra W).app _ z = algebraVertex T := by
    rw [← app_app_eq_of_section (dgPointsMap_algebra p₁) z]
    exact (η₁.map (dgPoints.algebra U)).tgt_eq.symm.trans ((congrArg _ hη₁).trans
      (algebraEdge (R := R) (S := T) (CommDGAlgCat.tensorRight P.1 R.1)).tgt_eq)
  have hz₁ : IsStronglyInitial z.1.1 := (isEquivalence_dgPoints_fst hT W).isStronglyInitial_app hz
  have hzA : W.proj.app _ z.1.1 = A := z.2.trans (congrArg ((toAnimated k).app _) hzT)
  obtain ⟨m₀, hm₀, hm₁⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial W.2 (Spec A).proj
    (HomInitial.isStronglyInitial_identity A) z.1.1 (hzA.trans (Spec.proj_identityPoint A).symm)
  let m : Spec A ⟶ W := ObjectProperty.homMk (Over.homMk m₀ hm₀)
  have hme : IsPointwiseEquivalence m := isPointwiseEquivalence_of_isStronglyInitial m
    (HomInitial.isStronglyInitial_identity A) ((congrArg IsStronglyInitial hm₁).mpr hz₁)
  let o := Spec.dgIdentityPoint (algebraVertex T)
  have hmo : (dgPointsMap m).app _ o = z := Subtype.ext (Prod.ext hm₁ hzT.symm)
  obtain ⟨E, e, κ, he, hκ, hκe⟩ :=
    exists_isPointwiseEquivalence_etale_deRham hη α hα hT T (m ≫ p₂ ≫ q)
  let o' := Spec.dgIdentityPoint (algebraVertex E)
  have ho : IsStronglyInitial o :=
    isStronglyInitial_dgPoint_of_point hT _ (HomInitial.isStronglyInitial_identity _)
  have ho' : IsStronglyInitial o' :=
    isStronglyInitial_dgPoint_of_point hT _ (HomInitial.isStronglyInitial_identity _)
  -- the fibre products
  let f₀ := fibreProduct.fst (p₂ ≫ q) γ
  let F := fibreProduct (m ≫ p₂ ≫ q) γ
  have hd := fibreProduct.isPullback_of_discrete hV (m ≫ p₂ ≫ q) γ
  have hd₀ := fibreProduct.isPullback_of_discrete hV (p₂ ≫ q) γ
  have hdZ := fibreProduct.isPullback_of_discrete hV q π
  let μ : F ⟶ fibreProduct (p₂ ≫ q) γ := fibreProduct.lift
    (fibreProduct.fst (m ≫ p₂ ≫ q) γ ≫ m) (fibreProduct.snd (m ≫ p₂ ≫ q) γ)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hd.w))
  have hμ₁ : μ ≫ f₀ = fibreProduct.fst (m ≫ p₂ ≫ q) γ ≫ m := fibreProduct.lift_fst _ _ _
  have hμ : IsPullback (Hom.points μ) (Hom.points (fibreProduct.fst (m ≫ p₂ ≫ q) γ))
      (Hom.points f₀) (Hom.points m) := by
    refine IsPullback.of_right ?_ (congrArg Hom.points hμ₁) hd₀.flip
    rw [show Hom.points μ ≫ Hom.points (fibreProduct.snd (p₂ ≫ q) γ) =
      Hom.points (fibreProduct.snd (m ≫ p₂ ≫ q) γ) from
        congrArg Hom.points (fibreProduct.lift_snd _ _ _)]
    exact hd.flip
  have : (sheafPullback μ).IsEquivalence :=
    hme.isEquivalence_qcohHo_map_of_isPullback (fibreProduct.leftFibrations_fst _ _) hμ
  have : (sheafPullback κ).IsEquivalence := hκ.isEquivalence_qcohHo_map
  let Z := fibreProduct q π
  let ν : fibreProduct (p₂ ≫ q) γ ⟶ Z := fibreProduct.lift (f₀ ≫ p₂)
    (prod.lift (f₀ ≫ p₁) (fibreProduct.snd (p₂ ≫ q) γ))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (hd₀.w.trans (pullback.lift_snd_assoc _ _ _ _).symm)))
  let a : Z ⟶ W := fibreProduct.lift (fibreProduct.snd q π ≫ prod.fst U Wd) (fibreProduct.fst q π)
    (toPoint_ext _ _)
  let ν' : Z ⟶ fibreProduct (p₂ ≫ q) γ := fibreProduct.lift a
    (fibreProduct.snd q π ≫ prod.snd U Wd)
    ((Category.assoc a p₂ q).symm.trans ((congrArg (· ≫ q) (fibreProduct.lift_snd _ _ _)).trans
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hdZ.w))))
  have hν₁ : ν ≫ fibreProduct.fst q π = f₀ ≫ p₂ := fibreProduct.lift_fst _ _ _
  have hν₂ : ν ≫ fibreProduct.snd q π = prod.lift (f₀ ≫ p₁) (fibreProduct.snd (p₂ ≫ q) γ) :=
    fibreProduct.lift_snd _ _ _
  have hr : ν ≫ fibreProduct.snd q π ≫ prod.fst U Wd = f₀ ≫ p₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.fst U Wd) hν₂).trans
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))))
  have hr' : ν ≫ fibreProduct.snd q π ≫ prod.snd U Wd = fibreProduct.snd (p₂ ≫ q) γ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.snd U Wd) hν₂).trans
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))))
  have hν' : ν' ≫ f₀ = a := fibreProduct.lift_fst _ _ _
  have hνν : ν' ≫ ν = 𝟙 Z := by
    have h₁ : (ν' ≫ ν) ≫ fibreProduct.fst q π = fibreProduct.fst q π :=
      (Category.assoc _ _ _).trans ((congrArg (ν' ≫ ·) hν₁).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₂) hν').trans
          (fibreProduct.lift_snd _ _ _))))
    have h₂ : (ν' ≫ ν) ≫ fibreProduct.snd q π ≫ prod.fst U Wd =
        fibreProduct.snd q π ≫ prod.fst U Wd :=
      (Category.assoc _ _ _).trans ((congrArg (ν' ≫ ·) hr).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₁) hν').trans
          (fibreProduct.lift_fst _ _ _))))
    have h₃ : (ν' ≫ ν) ≫ fibreProduct.snd q π ≫ prod.snd U Wd =
        fibreProduct.snd q π ≫ prod.snd U Wd :=
      (Category.assoc _ _ _).trans ((congrArg (ν' ≫ ·) hr').trans (fibreProduct.lift_snd _ _ _))
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hdZ.hom_ext ?_ ?_))
    · exact (congrArg Hom.points h₁).trans (Category.id_comp _).symm
    · refine Eq.trans (pullback.hom_ext ?_ ?_) (Category.id_comp _).symm
      · exact (Category.assoc _ _ _).trans (congrArg Hom.points h₂)
      · exact (Category.assoc _ _ _).trans (congrArg Hom.points h₃)
  have : (sheafPullback ν).Faithful := Functor.Faithful.of_comp_eq (G := sheafPullback ν')
    (H := 𝟭 _) (by rw [← sheafPullback_comp, hνν, sheafPullback_id])
  refine IsOrthogonalToConnective.of_faithful ν (IsOrthogonalToConnective.of_faithful μ
    (IsOrthogonalToConnective.of_faithful κ ?_))
  have hc : ∀ {X₁ X₂ X₃ : Prestack k} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (N : qcohHo.obj (op X₃)),
      (sheafPullback f).obj ((sheafPullback g).obj N) = (sheafPullback (f ≫ g)).obj N :=
    fun f g N => (Functor.congr_obj (sheafPullback_comp f g) N).symm
  rw [hc ν, hr, hc μ]
  refine (congrArg IsOrthogonalToConnective ((hc κ _ M).trans
    ((congrArg (fun f => (sheafPullback f).obj M) ?_).trans
      (hc (κ ≫ fibreProduct.fst (m ≫ p₂ ≫ q) γ) (m ≫ p₁) M).symm))).mpr ?_
  · rw [← Category.assoc μ, hμ₁]
    simp only [Category.assoc]
    exact (Category.assoc _ _ _).symm
  obtain ⟨η, -, -, hflat, -⟩ := exists_polynomialDGAlgebra_coordinate (k := k)
  refine isOrthogonalToConnective_sheafPullback_of_flat _ ho' ho
    (ho.nonempty_edge _).some ?_ (isOrthogonalToConnective_sheafPullback_of_flat (m ≫ p₁) ho hy
      (η₁.ofEq rfl ?_) ?_ hM)
  · exact (isEtale_proj_edge he
      (((ho.nonempty_edge ((dgPointsMap (κ ≫ fibreProduct.fst _ γ)).app _ o')).some.map
        (dgPoints.point (Spec A))).ofEq rfl hκe)).1
  · rw [dgPointsMap_comp, NatTrans.comp_app_apply, hmo]
  · refine (congrArg animatedAlgebras.IsFlat (show U.proj.app _ η₁.edge.1.1 = _ from
      η₁.edge.2)).mpr ?_
    refine (congrArg (fun σ => animatedAlgebras.IsFlat ((toAnimated k).app _ σ)) hη₁).mpr ?_
    rw [isFlat_toAnimated_iff, simplexMap_algebraEdge]
    exact isFlatMap_tensorRight η hflat R.2

/-- **The chart of a curve**: pullback to the product with the de Rham prestack of an affine
scheme with an étale coordinate keeps orthogonality to connective sheaves. -/
theorem isOrthogonalToConnective_sheafPullback_schemeDeRham_fst
    {w : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {M : qcohHo.obj (op U)}
    (hM : IsOrthogonalToConnective M)
    (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [AlgebraicGeometry.IsAffine W.left]
    (g : MvPolynomial (Fin 1) k →+* W.left.presheaf.obj (op ⊤))
    (hg : g.comp MvPolynomial.C = ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      W.hom.appTop).hom) (hge : g.Etale) :
    IsOrthogonalToConnective
      ((sheafPullback (prod.fst U ((schemeDeRham k).obj W))).obj M) := by
  let c := (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.hom.appTop
  let := c.hom.toAlgebra
  let O : CommAlgCat.{u} k := CommAlgCat.of k (W.left.presheaf.obj (op ⊤))
  let spec := AlgebraicGeometry.algSpec (CommRingCat.of k)
  have hi : W.left.isoSpec.inv ≫ W.hom = AlgebraicGeometry.Spec.map c := by
    refine (Iso.inv_comp_eq _).2
      ((cancel_mono (AlgebraicGeometry.Spec (CommRingCat.of k)).isoSpec.hom).1 ?_)
    rw [← AlgebraicGeometry.Scheme.isoSpec_hom_naturality,
      AlgebraicGeometry.Scheme.isoSpec_Spec_hom, Category.assoc,
      ← AlgebraicGeometry.Spec.map_comp, Iso.hom_inv_id_assoc]
  let i : spec.obj (op O) ≅ W := Over.isoMk W.left.isoSpec.symm hi
  let t₀ : O := g (MvPolynomial.X 0)
  let hf := AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of k)
  let α : (AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj W ⟶
      forget (CommAlgCat.{u} k) :=
    { app := fun B => ↾fun x => (hf.preimage (x ≫ i.inv)).unop.hom t₀
      naturality := fun B B' f => by
        ext x
        change (hf.preimage ((spec.map f.op ≫ x) ≫ i.inv)).unop.hom t₀ =
          f.hom ((hf.preimage (x ≫ i.inv)).unop.hom t₀)
        rw [show hf.preimage ((spec.map f.op ≫ x) ≫ i.inv) = f.op ≫ hf.preimage (x ≫ i.inv) from
          hf.map_injective (by
            rw [hf.map_preimage, Functor.map_comp, hf.map_preimage]
            exact Category.assoc _ _ _)]
        rfl }
  refine isOrthogonalToConnective_sheafPullback_prod_fst_of_etale
    (G := (AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj W) (O := O) (η₀ := i.hom)
    (fun B => ⟨fun f f' h => ?_, fun x => ⟨(hf.preimage (x ≫ i.inv)).unop, ?_⟩⟩) α ?_ hw hM
  · exact Quiver.Hom.op_inj (hf.map_injective ((cancel_mono i.hom).1 h))
  · change spec.map (hf.preimage (x ≫ i.inv)) ≫ i.hom = x
    rw [hf.map_preimage]
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) i.inv_hom_id).trans (Category.comp_id x))
  · have h : α.app O i.hom = t₀ := by
      change (hf.preimage (i.hom ≫ i.inv)).unop.hom t₀ = t₀
      rw [show hf.preimage (i.hom ≫ i.inv) = 𝟙 _ from hf.map_injective (by simp)]
      rfl
    have he : (Polynomial.aeval (α.app O i.hom : O) : k[X] →ₐ[k] O).toRingHom =
        g.comp (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv.toRingHom :=
      Polynomial.ringHom_ext (fun a => by simp; exact (RingHom.congr_fun hg a).symm)
        (by simp [h, t₀])
    rw [he]
    exact RingHom.Etale.respectsIso.2 _ _ hge

end LanglandsSpectral

end
