import Canon.DerivedGeometry.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.Proofs.InitialPointFibres
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.InfinityCat.CorepresentedTransports
import Canon.Lemmas.InfinityCat.RigidifiedFibreContractible
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.GenericAtlas
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SmoothAffineComparison
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates

/-!
# Charts pulled back from classical families

Let the points over ordinary algebras of a left fibration `π : Z ⟶ X` be those of a morphism `Φ` of
prestacks in groupoids, and let a point `a` of the target have a universal map `a ⟶ Φ b`.  If the
base change of `π` to the affine of `a` is Postnikov local, has connected deformations and the
algebra of `b` is smooth, then it is the affine of that algebra.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.3.

## Main results

* `LanglandsSpectral.isWeakEquivalence_fibre_of_isPullback`: fibres of pulled back comparisons.
* `LanglandsSpectral.exists_isStronglyInitial_pullback_chartMap`: the affine.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

section Fibres

variable {T S : SSet.{u}} {φ : T ⟶ S}

/-- The map of fibres of a map over a map of bases. -/
abbrev fibreComparison {P : Over T} {P' : Over S} (ω : P.left ⟶ P'.left)
    (w : ω ≫ P'.hom = P.hom ≫ φ) (t : T _⦋0⦌) :
    pullback P.hom (SSet.const (X := Δ[0]) t) ⟶
      pullback P'.hom (SSet.const (X := Δ[0]) (φ.app _ t)) :=
  pullback.map P.hom (SSet.const t) P'.hom (SSet.const (φ.app _ t)) ω (𝟙 _) φ w.symm
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)

/-- A left fibration over a base is a Kan fibration on the fibres. -/
theorem fibration_overFibreMap [Quasicategory T] {M N : Over T} (f : M ⟶ N)
    (hf : leftFibrations f.left) (hN : leftFibrations N.hom) (t : T _⦋0⦌) :
    Fibration (overFibreMap f t) := by
  have := kanComplex_fibre_of_leftFibration hN t
  have h : IsPullback (overFibreMap f t) (pullback.fst M.hom (SSet.const (X := Δ[0]) t))
      (pullback.fst N.hom (SSet.const (X := Δ[0]) t)) f.left := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback N.hom _).flip
    rw [show overFibreMap f t ≫ pullback.snd _ _ = pullback.snd _ _ from
      (pullback.lift_snd _ _ _).trans (Category.comp_id _), Over.w f]
    exact (IsPullback.of_hasPullback M.hom _).flip
  exact SSet.leftFibrations.fibration_of_kanComplex
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h.flip hf)

/-- **Fibres of pullbacks.**  A map between pullbacks of left fibrations is a weak equivalence on a
fibre when the maps between the three factors are. -/
theorem isWeakEquivalence_fibre_of_isPullback [Quasicategory T] [Quasicategory S]
    {P A B C : Over T} {P' A' B' C' : Over S} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    {a' : P' ⟶ A'} {b' : P' ⟶ B'} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    (h : IsPullback a.left b.left f.left g.left) (h' : IsPullback a'.left b'.left f'.left g'.left)
    (hA : leftFibrations A.hom) (hB : leftFibrations B.hom) (hC : leftFibrations C.hom)
    (hA' : leftFibrations A'.hom) (hB' : leftFibrations B'.hom) (hC' : leftFibrations C'.hom)
    (hf : leftFibrations f.left) (hf' : leftFibrations f'.left)
    {ω : P.left ⟶ P'.left} {α : A.left ⟶ A'.left} {β : B.left ⟶ B'.left} {γ : C.left ⟶ C'.left}
    (wω : ω ≫ P'.hom = P.hom ≫ φ) (wα : α ≫ A'.hom = A.hom ≫ φ) (wβ : β ≫ B'.hom = B.hom ≫ φ)
    (wγ : γ ≫ C'.hom = C.hom ≫ φ) (ha : ω ≫ a'.left = a.left ≫ α)
    (hb : ω ≫ b'.left = b.left ≫ β) (hcf : f.left ≫ γ = α ≫ f'.left)
    (hcg : g.left ≫ γ = β ≫ g'.left) (t : T _⦋0⦌)
    (hα : HigherCat.IsWeakEquivalence (fibreComparison α wα t))
    (hβ : HigherCat.IsWeakEquivalence (fibreComparison β wβ t))
    (hγ : HigherCat.IsWeakEquivalence (fibreComparison γ wγ t)) :
    HigherCat.IsWeakEquivalence (fibreComparison ω wω t) := by
  have := kanComplex_fibre_of_leftFibration hA t
  have := kanComplex_fibre_of_leftFibration hB t
  have := kanComplex_fibre_of_leftFibration hC t
  have := kanComplex_fibre_of_leftFibration hA' (φ.app _ t)
  have := kanComplex_fibre_of_leftFibration hB' (φ.app _ t)
  have := kanComplex_fibre_of_leftFibration hC' (φ.app _ t)
  have := fibration_overFibreMap f hf hC t
  have := fibration_overFibreMap f' hf' hC' (φ.app _ t)
  have key : ∀ {M N : Over T} {M' N' : Over S} (e : M ⟶ N) (e' : M' ⟶ N') (μ : M.left ⟶ M'.left)
      (ν : N.left ⟶ N'.left) (hμ : μ ≫ M'.hom = M.hom ≫ φ) (hν : ν ≫ N'.hom = N.hom ≫ φ),
      μ ≫ e'.left = e.left ≫ ν →
      fibreComparison μ hμ t ≫ overFibreMap e' (φ.app _ t) =
        overFibreMap e t ≫ fibreComparison ν hν t := by
    intro M N M' N' e e' μ ν hμ hν he
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, he]
  exact Export.isWeakEquivalence_of_isPullback_cospan hα hβ hγ
    (key f f' α γ wα wγ hcf.symm).symm (key g g' β γ wβ wγ hcg.symm).symm
    (pathFibreProduct.isPullback_pullbackFibreMap h (SSet.const (X := Δ[0]) t))
    (pathFibreProduct.isPullback_pullbackFibreMap h' (SSet.const (X := Δ[0]) (φ.app _ t)))
    (key a a' ω α wω wα ha) (key b b' ω β wω wβ hb)

/-- Maps homotopic over the base are weak equivalences on a fibre together. -/
theorem isWeakEquivalence_fibreComparison_iff {P : Over T} {P' : Over S} {ω ω' : P.left ⟶ P'.left}
    (w : ω ≫ P'.hom = P.hom ≫ φ) (w' : ω' ≫ P'.hom = P.hom ≫ φ) (H : P.left ⊗ Δ[1] ⟶ P'.left)
    (h₀ : ι₀ ≫ H = ω) (h₁ : ι₁ ≫ H = ω') (hH : H ≫ P'.hom = fst _ _ ≫ ω ≫ P'.hom) (t : T _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreComparison ω w t) ↔
      HigherCat.IsWeakEquivalence (fibreComparison ω' w' t) := by
  let H' : pullback P.hom (SSet.const (X := Δ[0]) t) ⊗ Δ[1] ⟶
      pullback P'.hom (SSet.const (X := Δ[0]) (φ.app _ t)) :=
    pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ H) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, hH, w, whiskerRight_fst_assoc, pullback.condition_assoc, SSet.const_comp,
        SSet.comp_const, SSet.comp_const, SSet.comp_const])
  refine HigherCat.isWeakEquivalence_iff_of_homotopy H' ?_ ?_
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, h₀]
    exact (pullback.lift_fst _ _ _).symm
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, h₁]
    exact (pullback.lift_fst _ _ _).symm

end Fibres

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

omit [CharZero k] in
/-- A map of algebras is determined by the class of its edge. -/
theorem discreteClass_injective {R R' : CommAlgCat.{u} k} :
    Function.Injective (discreteClass : (R ⟶ R') → _) := fun φ φ' h => by
  have := animatedAlgebras.quasicategory k
  have h' := (edgeMap_discreteEdge φ).symm.trans
    ((congrArg (· ≫ (discreteRingIso R').hom)
      (edgeMap_eq_of_homMk_eq (animatedAlgebras.piZero k) h)).trans (edgeMap_discreteEdge φ'))
  exact (cancel_epi (discreteRingIso R).hom).1 h'

variable {X : DerivedGeometry.Prestack k} {Z : Over (animatedAlgebras k : SSet.{u + 1})}
  {𝒳 𝒱 : ClassicalPrestack k} (Φ : 𝒱.toBasedCategory ⥤ᵇ 𝒳.toBasedCategory)
  (fX : 𝒳.animatedPoints ⟶ X.obj) (fZ : 𝒱.animatedPoints ⟶ Z) (π : Z ⟶ X.obj)

/-- The point over a discrete algebra given by a classical point. -/
abbrev classicalPoint (a : 𝒳.obj) : DiscretePoint X.proj :=
  ⟨fX.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a), 𝒳.p.obj a,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w fX) (op ⦋0⦌))
      (ComposableArrows.mk₀ a) :).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))⟩

/-- **The affine of a chart pulled back.**  For dictionaries of a left fibration `π : Z ⟶ X` over
ordinary algebras, a universal map `α : a ⟶ Φ b` with smooth algebra map makes the base change of
`π` to the affine of `a` the affine of the algebra of `b`, as soon as it is Postnikov local and has
connected deformations. -/
theorem exists_isStronglyInitial_pullback_chartMap (hZ : leftFibrations Z.hom)
    (hπ : leftFibrations π.left)
    (hfX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒳.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) X.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hfZ : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒱.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) Z.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fZ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fZ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (sq : fZ.left ≫ π.left = ClassicalPrestack.pointsMap Φ ≫ fX.left)
    (a : 𝒳.obj) [Algebra.Smooth k (𝒳.p.obj a)] (b : 𝒱.obj) (α : a ⟶ Φ.obj b)
    (huniv : ∀ (b' : 𝒱.obj) (α' : a ⟶ Φ.obj b'), ∃! β : b ⟶ b', α ≫ Φ.map β = α')
    (hsm : (𝒳.p.map α).hom.toRingHom.Smooth)
    (hloc : IsPostnikovLocal (Over.mk (pullback.fst (chartMap X (classicalPoint fX a).pt) π.left ≫
      chartMap X (classicalPoint fX a).pt ≫ X.proj)))
    (hinj : ∀ n : ℕ, InjectiveOnShift
      (Over.mk (pullback.fst (chartMap X (classicalPoint fX a).pt) π.left ≫
        chartMap X (classicalPoint fX a).pt ≫ X.proj)) (n + 1 : ℕ)) :
    ∃ q : DiscretePoint (pullback.fst (chartMap X (classicalPoint fX a).pt) π.left ≫
        chartMap X (classicalPoint fX a).pt ≫ X.proj),
      IsStronglyInitial q.pt ∧
      ∃ e : SSet.Edge (DiscretePoint.identity (classicalPoint fX a)).pt
          ((pullback.fst (chartMap X (classicalPoint fX a).pt) π.left).app _ q.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity (classicalPoint fX a))
          (y := q.map (pullback.fst (chartMap X (classicalPoint fX a).pt) π.left) rfl)
          e).hom.toRingHom.Smooth := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  let x := classicalPoint fX a
  let σ := chartMap X x.pt
  have : Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσX : leftFibrations (σ ≫ X.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ X.property
  let Sl : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (σ ≫ X.proj)
  let F : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (pullback.fst σ π.left ≫ σ ≫ X.proj)
  have hF : leftFibrations F.hom := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) σ π.left hπ) hσX
  -- points under `a` and points of `Φ` under `a`
  let F₀ : 𝒳.obj ⥤ Type u := coyoneda.obj (op a)
  let U := ClassicalPrestack.elementsPrestack 𝒳 F₀
  let W := ClassicalPrestack.elementsPrestack 𝒱 (Φ.toFunctor ⋙ F₀)
  let a₀ : U.obj := ⟨a, 𝟙 a⟩
  have ha₀ : IsInitial a₀ := IsInitial.ofUniqueHom
    (fun t => CategoryOfElements.homMk _ t t.2 (Category.id_comp _))
    fun _ m => CategoryOfElements.ext _ _ _ ((Category.id_comp _).symm.trans m.2)
  let b₀ : W.obj := ⟨b, α⟩
  have hb₀ : IsInitial b₀ := IsInitial.ofUniqueHom
    (fun t => CategoryOfElements.homMk _ t (huniv t.1 t.2).choose (huniv t.1 t.2).choose_spec.1)
    fun t m => CategoryOfElements.ext _ _ _ ((huniv t.1 t.2).choose_spec.2 m.1 m.2)
  have hnerve : ∀ {C : Type (u + 1)} [Category.{u} C] {c : C}, IsInitial c →
      IsStronglyInitial (X := (nerve C : SSet.{u + 1})) (ComposableArrows.mk₀ c) :=
    fun hc => isStronglyInitial_of_isHomInitial ((isHomInitial_nerve_iff_isInitial _).2 ⟨hc⟩)
  -- the points under `a` are the affine of `a`
  obtain ⟨s, hs, hs₀⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial (b :=
      (ComposableArrows.mk₀ a₀ : (U.points : SSet.{u + 1}) _⦋0⦌)) hσ
    (ClassicalPrestack.pointsMap (ClassicalPrestack.elementsProj 𝒳 F₀) ≫ fX.left) (hnerve ha₀)
    (identityPoint x.pt) ((SSet.yonedaEquiv_const x.pt).trans
      (congrArg (fX.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  let sO : U.animatedPoints ⟶ Sl := Over.homMk s (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.proj) hs).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w fX)))
  -- the map from the points of `Φ` under `a`
  have hsq := (InfinityCat.isPullback_nerve_elementsBaseMap Φ.toFunctor F₀).flip
  have hG : (nerveMap (elementsBaseMap Φ.toFunctor F₀) ≫ s) ≫ σ =
      (nerveMap (CategoryOfElements.π (Φ.toFunctor ⋙ F₀)) ≫ fZ.left) ≫ π.left := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) sq.symm).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fX.left) hsq.w).trans (Category.assoc _ _ _))
  let G : W.animatedPoints ⟶ F := Over.homMk (pullback.lift _ _ hG) (by
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w sO)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) ?_)
    exact congrArg nerveMap
      (congrArg (CategoryOfElements.π (Φ.toFunctor ⋙ F₀) ⋙ ·) Φ.w))
  have hGw : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (fibreComparison (P := Over.mk W.pointsProjection) (P' := F) G.left (Over.w G)
        (nerveEquiv.symm R)) := fun R => by
    let pW : Over.mk W.pointsProjection ⟶ Over.mk 𝒱.pointsProjection :=
      Over.homMk (nerveMap (CategoryOfElements.π (Φ.toFunctor ⋙ F₀))) rfl
    let pU : Over.mk U.pointsProjection ⟶ Over.mk 𝒳.pointsProjection :=
      Over.homMk (nerveMap (CategoryOfElements.π F₀)) rfl
    let bW : Over.mk W.pointsProjection ⟶ Over.mk U.pointsProjection :=
      Over.homMk (nerveMap (elementsBaseMap Φ.toFunctor F₀)) (congrArg nerveMap
        (congrArg (CategoryOfElements.π (Φ.toFunctor ⋙ F₀) ⋙ ·) Φ.w))
    let bV : Over.mk 𝒱.pointsProjection ⟶ Over.mk 𝒳.pointsProjection :=
      Over.homMk (ClassicalPrestack.pointsMap Φ) (congrArg nerveMap Φ.w)
    let pF : F ⟶ Sl := Over.homMk (pullback.fst σ π.left) rfl
    let qF : F ⟶ Z := Over.homMk (pullback.snd σ π.left) (by
      refine (congrArg (_ ≫ ·) (Over.w π).symm).trans ?_
      exact pullback.condition_assoc _ |>.symm)
    exact isWeakEquivalence_fibre_of_isPullback (a := bW) (b := pW) (f := pU) (g := bV)
      (a' := pF) (b' := qF) (f' := (Over.homMk σ : Sl ⟶ X.obj)) (g' := π)
      hsq (IsPullback.of_hasPullback σ π.left) U.leftFibrations_pointsProjection
      𝒱.leftFibrations_pointsProjection 𝒳.leftFibrations_pointsProjection hσX hZ X.property
      (ClassicalPrestack.leftFibrations_pointsMap_elementsProj 𝒳 F₀) hσ (Over.w G) (Over.w sO)
      (Over.w fZ) (Over.w fX) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hs.symm sq.symm
      (nerveEquiv.symm R)
      (U.isWeakEquivalence_fibre_of_isInitial hσX sO ha₀
        (hs₀ ▸ HomInitial.isStronglyInitial_identity x.pt) R)
      (hfZ R) (hfX R)
  -- the affine of the algebra of `b` and its map
  let C : CommAlgCat.{u} k := 𝒱.p.obj b
  obtain ⟨η, hη, -⟩ := W.exists_isUniversalMapTo_spec hb₀ (fun _ => True) trivial
  let E := (Prestack.Spec (discretePoint C)).obj
  have hE : leftFibrations E.hom := (Prestack.Spec (discretePoint C)).property
  have hid : IsStronglyInitial (Prestack.Spec.identityPoint (discretePoint C)) :=
    HomInitial.isStronglyInitial_identity _
  obtain ⟨i₀, hi₀⟩ := exists_fibre_point (W := E) (Prestack.Spec.identityPoint (discretePoint C))
    (Prestack.Spec.proj_identityPoint _)
  have hi : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ E.left).app _ i₀) := hi₀ ▸ hid
  let z₀ := G.left.app (op ⦋0⦌) (ComposableArrows.mk₀ b₀)
  have hz₀ : F.hom.app _ z₀ = discretePoint C :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w G) (op ⦋0⦌))
      (ComposableArrows.mk₀ b₀) :).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  obtain ⟨x₀, hx₀⟩ := exists_fibre_point (W := F) z₀ hz₀
  obtain ⟨g, hg, hgi⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hF E.hom hi z₀
    (hz₀.trans (hom_app_fst i₀).symm)
  let ψ : E ⟶ F := Over.homMk g hg
  have hψi : (overFibreMap ψ (discretePoint C)).app _ i₀ = x₀ :=
    fibre_point_ext ((fst_app_overFibreMap ψ i₀).trans (hgi.trans hx₀.symm))
  have hψ : ∀ R : CommAlgCat.{u} k,
      HigherCat.IsWeakEquivalence (overFibreMap ψ (discretePoint R)) := fun R => by
    have hη₁ : η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ b₀) =
        (pullback.fst _ _ : _ ⟶ E.left).app _ i₀ := hη.trans hi₀.symm
    obtain ⟨H, h₀, h₁, hH⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hF
      (hnerve hb₀) G.left (η.left ≫ g)
      ((Over.w G).trans ((Over.w η).symm.trans ((congrArg (η.left ≫ ·) hg).symm.trans
        (Category.assoc _ _ _).symm)))
      ((hgi.symm.trans (congrArg (g.app _) hη₁).symm))
    have h := (isWeakEquivalence_fibreComparison_iff (P := Over.mk W.pointsProjection) (P' := F)
      (Over.w G) (Over.w (η ≫ ψ)) H h₀ h₁ hH (nerveEquiv.symm R)).1 (hGw R)
    refine (W.isWeakEquivalence_fibre_of_isInitial hE η hb₀ (hη₁ ▸ hi) R).of_comp_left ?_
    refine (congrArg HigherCat.IsWeakEquivalence ?_).mp h
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rfl
  -- its points and loops over ordinary algebras
  have hd : ∀ (R : CommAlgCat.{u} k)
      (y : (pullback F.hom (SSet.const (X := Δ[0]) (discretePoint R))) _⦋0⦌),
      ∃! φ : CommAlgCat.of k C ⟶ R, Transports (discreteClass φ) x₀ y := fun R y => by
    have hb := (hψ R).bijective_mapπ₀
    obtain ⟨c, hc⟩ := hb.2 (SSet.π₀.mk y)
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    obtain ⟨φ, hφ⟩ := (exists_transports_of_spec C hE hi R).1 p
    refine ⟨φ, (hψi ▸ hφ.map ψ).congr hF rfl hc, fun φ' hφ' => ?_⟩
    obtain ⟨p', hp'⟩ := Transports.exists_right hE (discreteClass φ') i₀
    have hpp : SSet.π₀.mk p' = SSet.π₀.mk p := hb.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hc]
      exact (hψi ▸ hp'.map ψ : Transports _ x₀ _).π₀_mk_eq hF hφ')
    exact discreteClass_injective
      (eq_of_transports_of_isStronglyInitial hi hE (hp'.congr hE rfl hpp) hφ)
  have hl : ∀ (R : CommAlgCat.{u} k)
      (z : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) (discretePoint R))),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := fun R z => by
    have := kanComplex_fibre_of_leftFibration hE (discretePoint R)
    have := kanComplex_fibre_of_leftFibration hF (discretePoint R)
    exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' (hψ R)
      (exists_transports_of_spec C hE hi R).2 z
  -- the edge from the chart
  have hC : Algebra.Smooth k C := by
    have h := ((RingHom.smooth_algebraMap (R := k) (S := 𝒳.p.obj a)).2 ‹_›).comp hsm
    rw [show (𝒳.p.map α).hom.toRingHom.comp (algebraMap k (𝒳.p.obj a)) =
      algebraMap k (𝒳.p.obj (Φ.obj b)) from (𝒳.p.map α).hom.comp_algebraMap] at h
    rw [show C = 𝒳.p.obj (Φ.obj b) from (Φ.w_obj b).symm]
    exact RingHom.smooth_algebraMap.1 h
  have hinit := isStronglyInitial_of_discretePoints C hT hF hloc hd hl
    fun T _ _ N _ _ _ _ _ _ n => hinj n T N
  let q : DiscretePoint F.hom := ⟨z₀, C, hz₀⟩
  refine ⟨q, (congrArg IsStronglyInitial hx₀).mp hinit, ?_⟩
  let f₀ : a₀ ⟶ (elementsBaseMap Φ.toFunctor F₀).obj b₀ :=
    CategoryOfElements.homMk _ _ α (Category.id_comp _)
  have hfst : (pullback.fst σ π.left).app (op ⦋0⦌) z₀ =
      s.app (op ⦋0⦌) (ComposableArrows.mk₀ ((elementsBaseMap Φ.toFunctor F₀).obj b₀)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ hG) (op ⦋0⦌))
      (ComposableArrows.mk₀ b₀) :).trans
        (congrArg (s.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  let e : SSet.Edge (identityPoint x.pt) ((pullback.fst σ π.left).app (op ⦋0⦌) z₀) :=
    ((nerve.edgeMk f₀).map s).ofEq hs₀ hfst.symm
  refine ⟨e, ?_⟩
  have he : (σ ≫ X.proj).app (op ⦋1⦌) e.edge =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (nerve.edgeMk (𝒳.p.map α)).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w sO) (op ⦋1⦌))
      (nerve.edgeMk f₀).edge :).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
          (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  have key : ∀ (D : CommAlgCat.{u} k) (hD : C = D) (φ : x.R ⟶ D),
      (σ ≫ X.proj).app (op ⦋1⦌) e.edge = (discreteEdge φ).edge → φ.hom.toRingHom.Smooth →
      (DiscretePoint.hom (x := DiscretePoint.identity x)
        (y := q.map (pullback.fst σ π.left) rfl) e).hom.toRingHom.Smooth := by
    rintro D rfl φ h hφ
    rw [DiscretePoint.hom_eq_of_edge (x := DiscretePoint.identity x)
      (y := q.map (pullback.fst σ π.left) rfl) (φ := φ) h]
    exact hφ
  exact key _ (Φ.w_obj b).symm (𝒳.p.map α) he hsm

end LanglandsSpectral

end
