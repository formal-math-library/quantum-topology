import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.DerivedGeometry.SheafValues
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ReachedVanishing

/-!
# Surjections of prestacks in groupoids detect zero crystals

Let `g : Z ⟶ W` be a morphism of prestacks in groupoids and let `W` map to a functor of points
`G` that descends to algebras of finite type.  Suppose that each field point of `G` has an
extension over which `g` reaches, smooth locally, every point of `W`.  Then on every fibre product
with the de Rham prestack of `W`, pullback along `g` detects zero sheaves.

## Main results

* `LanglandsSpectral.forall_homologyVanishes_of_classical_pullback`: acyclicity.
* `LanglandsSpectral.isZero_of_classical_pullback`: zero objects of homotopy categories.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry ReducedPoints

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {Z W : ClassicalPrestack k}
  {g : Z.toBasedCategory ⥤ᵇ W.toBasedCategory} {V S : Prestack k} {h : W.deRham ⟶ V} {t : S ⟶ V}

/-- In a fibre product an edge of the first factor over an identity between points with the same
second component comes with an edge over it that is degenerate in the second factor. -/
theorem exists_edge_degenerate_snd {P A B T : SSet.{u + 1}} {p₁ : P ⟶ A} {p₂ : P ⟶ B}
    {r₁ : A ⟶ T} {r₂ : B ⟶ T} (sq : IsPullback p₁ p₂ r₁ r₂) {x y : P _⦋0⦌}
    (a : Edge (p₁.app _ x) (p₁.app _ y)) (h₂ : p₂.app _ x = p₂.app _ y)
    (ha : r₁.app _ a.edge = T.σ 0 (r₁.app _ (p₁.app _ x))) :
    ∃ e : Edge x y, p₂.app _ e.edge = B.σ 0 (p₂.app _ x) := by
  obtain ⟨e, he₁, he₂⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj (op ⦋1⦌)))
    a.edge (B.σ 0 (p₂.app _ x)) (by
      refine ha.trans (Eq.trans ?_ (SSet.σ_naturality_apply r₂ 0 _).symm)
      exact congrArg (T.σ 0) (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x))
  have sq₀ := sq.map ((evaluation _ _).obj (op ⦋0⦌))
  have he₁' : p₁.app _ e = a.edge := he₁
  have he₂' : p₂.app _ e = B.σ 0 (p₂.app _ x) := he₂
  refine ⟨Edge.mk e (Types.ext_of_isPullback sq₀ ?_ ?_) (Types.ext_of_isPullback sq₀ ?_ ?_), he₂'⟩
  · show p₁.app _ (P.δ 1 e) = p₁.app _ x
    rw [SSet.δ_naturality_apply, he₁', a.src_eq]
  · show p₂.app _ (P.δ 1 e) = p₂.app _ x
    rw [SSet.δ_naturality_apply, he₂']
    exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) (p₂.app _ x)
  · show p₁.app _ (P.δ 0 e) = p₁.app _ y
    rw [SSet.δ_naturality_apply, he₁', a.tgt_eq]
  · show p₂.app _ (P.δ 0 e) = p₂.app _ y
    rw [SSet.δ_naturality_apply, he₂', ← h₂]
    exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) (p₂.app _ x)

/-- A dg point with a classical point isomorphic to that of another over the same algebra has an
invertible edge to it. -/
theorem exists_invertible_edge_of_vertical {x y : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    {b : W.obj} (hxc : (ClassicalPrestack.classicalPoints W).app _ x = nerveEquiv.symm b)
    (hxa : (Prestack.dgPoints.algebra W.deRham).app _ x =
      (Prestack.dgPoints.algebra W.deRham).app _ y)
    (θ : b ⟶ ClassicalPrestack.classicalPointAt y)
    (hθ : W.p.obj b = W.p.obj (ClassicalPrestack.classicalPointAt y))
    (hmap : W.p.map θ = eqToHom hθ) :
    ∃ e : Edge x y, (Prestack.dgPoints W.deRham : SSet.{u + 1}).IsInvertibleEdge e.edge := by
  let a : Edge ((ClassicalPrestack.classicalPoints W).app _ x)
      ((ClassicalPrestack.classicalPoints W).app _ y) :=
    (nerve.edgeMk θ).ofEq hxc.symm (nerveEquiv.symm_apply_apply _)
  obtain ⟨e, he⟩ := exists_edge_degenerate_snd
    (ClassicalPrestack.isPullback_classicalPoints W) a hxa
    ((ClassicalPrestack.nerveMap_app_edgeMk_of_eqToHom W.p θ hθ hmap).trans
      (congrArg (fun w => (nerve _).σ 0 ((nerveMap W.p).app _ w)) hxc.symm))
  have := quasicategory_dgAlgebra k
  refine ⟨e, SSet.leftFibrations.isInvertibleEdge_of_map
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints W.deRham) W.deRham.2) ?_⟩
  change (DGAlgebra k).IsInvertibleEdge ((Prestack.dgPoints.algebra W.deRham).app _ e.edge)
  rw [he]
  exact nonempty_invStruct_of_eq rfl

/-- A dg point under a point reached by a morphism receives an invertible edge from the image of
a dg point. -/
theorem exists_invertible_edge_dgPointsMap
    (y : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌) {z : Z.obj}
    (f : g.obj z ⟶ ClassicalPrestack.classicalPointAt y) :
    ∃ (z₀ : (Prestack.dgPoints Z.deRham : SSet.{u + 1}) _⦋0⦌)
      (e : Edge ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap g)).app _ z₀) y),
      (Prestack.dgPoints W.deRham : SSet.{u + 1}).IsInvertibleEdge e.edge := by
  obtain ⟨z', θ, hθ, hz', hmap⟩ := ClassicalPrestack.exists_vertical_hom g f
  have hv : W.p.obj (ClassicalPrestack.classicalPointAt y) =
      nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _
        ((Prestack.dgPoints.algebra W.deRham).app _ y)) :=
          ClassicalPrestack.obj_classicalPointAt rfl
  obtain ⟨z₀, hz₀, hz₀v⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints Z).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show Z.points _⦋0⦌ from nerveEquiv.symm z')
    ((Prestack.dgPoints.algebra W.deRham).app _ y)
    (show Z.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm z' : (nerve Z.obj) _⦋0⦌) =
        (ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌) _ from
      ComposableArrows.ext₀ (hz'.trans hv))
  let x₀ := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap g)).app _ z₀
  have hxc : (ClassicalPrestack.classicalPoints W).app _ x₀ = nerveEquiv.symm (g.obj z') := by
    have hz : (ClassicalPrestack.classicalPoints Z).app (op ⦋0⦌) z₀ =
        (nerveEquiv.symm z' : (nerve Z.obj) _⦋0⦌) := hz₀
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ClassicalPrestack.dgPointsMap_classicalPoints g) _) z₀).trans ?_
    change (ClassicalPrestack.pointsMap g).app (op ⦋0⦌)
      ((ClassicalPrestack.classicalPoints Z).app (op ⦋0⦌) z₀) = _
    rw [hz]
    exact ComposableArrows.ext₀ rfl
  have hxa : (Prestack.dgPoints.algebra W.deRham).app _ x₀ =
      (Prestack.dgPoints.algebra W.deRham).app _ y := by
    rw [← NatTrans.comp_app_apply, Prestack.dgPointsMap_algebra]
    exact hz₀v
  exact ⟨z₀, exists_invertible_edge_of_vertical hxc hxa θ hθ hmap⟩

/-- A sheaf on a fibre product whose pullback along `g` is acyclic is acyclic at the dg points
that `g` reaches. -/
theorem forall_homologyVanishes_of_reached
    (F : (Prestack.QCoh (Prestack.fibreProduct h t) : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ x n a, ((Prestack.valueTuple _ ((Prestack.underlyingPullback
      (Prestack.fibreProduct.mapLeft (g := t) (ClassicalPrestack.deRhamMap g) rfl :
        Prestack.fibreProduct (ClassicalPrestack.deRhamMap g ≫ h) t ⟶
          Prestack.fibreProduct h t)).app _ F) x).obj a).toDGModule.HomologyVanishes n)
    (y : (Prestack.dgPoints (Prestack.fibreProduct h t) : SSet.{u + 1}) _⦋0⦌) {z : Z.obj}
    (f : g.obj z ⟶ ClassicalPrestack.classicalPointAt
      ((Prestack.dgPointsMap (Prestack.fibreProduct.fst h t)).app _ y))
    (n : ℤ) (a) : ((Prestack.valueTuple _ F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨z₀, e, he⟩ := exists_invertible_edge_dgPointsMap _ f
  have hl : SSet.leftFibrations (Prestack.dgPointsMap (Prestack.fibreProduct.fst h t)) :=
    Prestack.leftFibrations_dgPointsMap _
      (InfinityCat.pathFibreProduct.leftFibrations_fst h.hom t.hom S.property V.property)
  obtain ⟨ε, hε₀, hεe⟩ := hl.exists_edge_to_of_invertible y e.edge e.tgt_eq he
  obtain ⟨x, -, hx⟩ := Types.exists_of_isPullback
    ((Prestack.isPullback_dgPointsMap_of_points
      (Prestack.fibreProduct.isPullback_fst_mapLeft (ClassicalPrestack.deRhamMap g) h t)
      (Prestack.fibreProduct.mapLeft_fst _ _).symm).map
        ((evaluation _ _).obj (op ⦋0⦌)))
    z₀ ((Prestack.dgPoints _ : SSet.{u + 1}).δ 1 ε) (by
      show (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap g)).app _ z₀ =
        (Prestack.dgPointsMap (Prestack.fibreProduct.fst h t)).app _ _
      rw [SSet.δ_naturality_apply, hεe, e.src_eq])
  obtain ⟨R, T, φ, hφ⟩ := exists_eq_algebraEdge ((Prestack.dgPoints.algebra _).app _ ε)
  have hR : (Prestack.dgPoints.algebra (Prestack.fibreProduct h t)).app _
      ((Prestack.dgPoints _ : SSet.{u + 1}).δ 1 ε) = algebraVertex R := by
    rw [SSet.δ_naturality_apply, hφ]
    exact (algebraEdge φ).src_eq
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hR
  have hv : ∀ m, M.toDGModule.HomologyVanishes m := fun m => by
    have h' := hF x m
    rw [Prestack.valueTuple_pullback, show (Prestack.dgPointsMap _).app _ x = _ from hx, hM] at h'
    exact h' (⟨0, Nat.one_pos⟩ : Fin 1)
  subst hε₀
  exact Prestack.forall_homologyVanishes_valueTuple_of_edge F φ hφ hM hv n a

/-- **Surjections of prestacks in groupoids detect acyclic crystals.** -/
theorem forall_homologyVanishes_of_classical_pullback {G : CommAlgCat.{u} k ⥤ Type u}
    (hG : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
      (c : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) c = b)
    (q : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor G).toBasedCategory)
    (hα : ∀ (L : Type u) [Field L] [Algebra k L] (w : G.obj (CommAlgCat.of k L)),
      ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (γ : L →ₐ[k] L'),
        ∀ (x : W.obj) (B : CommAlgCat.{u} k) (ι : CommAlgCat.of k L' ⟶ B),
          q.obj x = G.elementsMk B (G.map ι (G.map (CommAlgCat.ofHom γ) w)) →
          IsReduced (W.p.obj x) → ∀ p : PrimeSpectrum (W.p.obj x), ∃ (z : Z.obj) (b : W.obj)
            (m : x ⟶ b), Nonempty (g.obj z ⟶ b) ∧ (W.p.map m).hom.toRingHom.Smooth ∧
              p ∈ Set.range (PrimeSpectrum.comap (W.p.map m).hom.toRingHom))
    (F : (Prestack.QCoh (Prestack.fibreProduct h t) : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ x n a, ((Prestack.valueTuple _ ((Prestack.underlyingPullback
      (Prestack.fibreProduct.mapLeft (g := t) (ClassicalPrestack.deRhamMap g) rfl :
        Prestack.fibreProduct (ClassicalPrestack.deRhamMap g ≫ h) t ⟶
          Prestack.fibreProduct h t)).app _ F) x).obj a).toDGModule.HomologyVanishes n)
    (y : (Prestack.dgPoints (Prestack.fibreProduct h t) : SSet.{u + 1}) _⦋0⦌) (n : ℤ) (a) :
    ((Prestack.valueTuple _ F y).obj a).toDGModule.HomologyVanishes n := by
  let π : Prestack.fibreProduct h t ⟶ (functorDeRham k).obj G :=
    Prestack.fibreProduct.fst h t ≫ ClassicalPrestack.deRhamMap q
  refine Prestack.forall_homologyVanishes_of_fieldPoints hG π F (fun L _ _ w => ?_) y n a
  obtain ⟨L', _, _, γ, hγ⟩ := hα L w
  refine ⟨L', inferInstance, inferInstance, γ, fun R ι p hp hb n a => ?_⟩
  refine forall_homologyVanishes_of_smooth_locally (Prestack.fibreProduct.fst h t) F p
    (fun x hx hred P => ?_) n a
  obtain ⟨z, b, m, ⟨f⟩, hm, hP⟩ := hγ x _ ι (by
    rw [hx]
    exact congrArg nerveEquiv hb) hred P
  exact ⟨b, m, hm, hP, fun y' ⟨f'⟩ => forall_homologyVanishes_of_reached F hF y' (f ≫ f')⟩

/-- **Surjections of prestacks in groupoids detect zero crystals.** -/
theorem isZero_of_classical_pullback {G : CommAlgCat.{u} k ⥤ Type u}
    (hG : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
      (c : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) c = b)
    (q : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor G).toBasedCategory)
    (hα : ∀ (L : Type u) [Field L] [Algebra k L] (w : G.obj (CommAlgCat.of k L)),
      ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (γ : L →ₐ[k] L'),
        ∀ (x : W.obj) (B : CommAlgCat.{u} k) (ι : CommAlgCat.of k L' ⟶ B),
          q.obj x = G.elementsMk B (G.map ι (G.map (CommAlgCat.ofHom γ) w)) →
          IsReduced (W.p.obj x) → ∀ p : PrimeSpectrum (W.p.obj x), ∃ (z : Z.obj) (b : W.obj)
            (m : x ⟶ b), Nonempty (g.obj z ⟶ b) ∧ (W.p.map m).hom.toRingHom.Smooth ∧
              p ∈ Set.range (PrimeSpectrum.comap (W.p.map m).hom.toRingHom))
    (hS : ∀ T : Prestack k, IsStableCategory (Prestack.QCoh T : SSet.{u + 1}))
    (hdet : ∀ (T : Prestack k) (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (d : K ⊗ Δ[1] ⟶ (Prestack.QCoh T : SSet.{u + 1}))
      (x : (Prestack.QCoh T : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ d = SSet.const x → (InfinityCat.IsColimitCocone d x ↔
        ∀ y : (Prestack.dgPoints T : SSet.{u + 1}) _⦋0⦌,
          InfinityCat.IsColimitCocone (d ≫ Prestack.underlyingEvaluation T y)
            ((Prestack.underlyingEvaluation T y).app _ x)))
    (M : Prestack.qcohHo.obj (op (Prestack.fibreProduct h t)))
    (hM : IsZero ((Prestack.sheafPullback (Prestack.fibreProduct.mapLeft (g := t)
      (ClassicalPrestack.deRhamMap g) rfl :
        Prestack.fibreProduct (ClassicalPrestack.deRhamMap g ≫ h) t ⟶
          Prestack.fibreProduct h t)).obj M)) : IsZero M := by
  obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  exact (Prestack.isZero_hoObj_iff_forall_homologyVanishes (hS _) (hdet _) F).2
    (forall_homologyVanishes_of_classical_pullback hG q hα F
      ((Prestack.isZero_hoObj_iff_forall_homologyVanishes (hS _) (hdet _) _).1 hM))

end LanglandsSpectral
