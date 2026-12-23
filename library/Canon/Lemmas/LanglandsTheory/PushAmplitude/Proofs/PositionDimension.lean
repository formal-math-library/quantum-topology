import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Chains
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Grassmannian
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Sections
import Canon.Lemmas.LanglandsTheory.PushAmplitude.CurveFibre
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue

/-!
# Models of a position have bounded dimension

A point of the Grassmannian of one point over a domain of finite type with finite rational fibres,
at a label that comes from no rational point at the generic point, with position `l` at the
rational points of an open, has dimension at most `⟨2ρ, l⟩ + 1`: over one rational point of the
curve it is, after an extension with finite fibres, a family of loops in one orbit.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `LanglandsTheory.exists_cover_with_disc_section`: sections after an extension with finite fibres;
* `LanglandsTheory.exists_le_twoRho_add_one`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory InfinityCat DerivedGeometry
  HopfAlgebra
open LanglandsStatement LanglandsStatement.PuncturedDiscData
open LanglandsTheory.LoopFamilies SatakeTheory.PointFibre
open scoped PowerSeries

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

omit [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [IsSmoothProjectiveCurve X.hom] in
/-- A map of power series inverse to a change of coefficients and then coordinates. -/
theorem eq_of_coordinates {R R' B B' C : Type*} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing C]
    [Algebra k C] (E : R ≃ₐ[k] B⟦X⟧) (E' : R' ≃ₐ[k] C⟦X⟧) (F : R →ₐ[k] R') (f : B →ₐ[k] C)
    (ι : B →ₐ[k] B') (ε : B' →ₐ[k] C) (hf : f = ε.comp ι)
    (h : E'.toAlgHom.comp F = (PowerSeries.mapAlgHom f).comp E.toAlgHom) :
    (E'.symm.toAlgHom.comp (PowerSeries.mapAlgHom ε)).comp
      ((PowerSeries.mapAlgHom ι).comp E.toAlgHom) = F := by
  subst hf
  refine AlgHom.ext fun r => E'.injective ?_
  refine (E'.apply_symm_apply _).trans (Eq.trans ?_ (DFunLike.congr_fun h r).symm)
  refine PowerSeries.ext fun i => ?_
  show PowerSeries.coeff i (PowerSeries.map ε.toRingHom (PowerSeries.map ι.toRingHom (E r))) =
    PowerSeries.coeff i (PowerSeries.map (ε.comp ι).toRingHom (E r))
  simp

/-- **A family at a constant point gets a section of its second bundle** after an extension of
the same dimension with finite rational fibres. -/
theorem exists_cover_with_disc_section (a : (grassmannianGerbe k H X 0).obj)
    [IsDomain ((grassmannianGerbe k H X 0).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)]
    (hA : ∀ i, a.obj.point.chain.points i =
      constantPoint x (a.obj.point.chain.algebra : Type u)) :
    ∃ (a' : (grassmannianGerbe k H X 0).obj) (m : a ⟶ a'),
      IsDomain ((grassmannianGerbe k H X 0).p.obj a') ∧
      Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a') ∧
      ringKrullDim ((grassmannianGerbe k H X 0).p.obj a') =
        ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) ∧
      (∀ z : (grassmannianGerbe k H X 0).p.obj a ⟶ CommAlgCat.of k k,
        {z' : (grassmannianGerbe k H X 0).p.obj a' ⟶ CommAlgCat.of k k |
          (grassmannianGerbe k H X 0).p.map m ≫ z' = z}.Finite) ∧
      (∀ i, a'.obj.point.chain.points i =
        constantPoint x (a'.obj.point.chain.algebra : Type u)) ∧
      ∃ s : testScheme (functionsFunctor.obj (((ChainPoint.endNode a'.obj.isHecke).around
            Set.univ).disc a'.obj.point.chain.points)) ⟶
          (a'.obj.point.chain.torsor ((ChainPoint.endNode a'.obj.isHecke).around Set.univ)).tot,
        s ≫ (a'.obj.point.chain.torsor _).proj = 𝟙 _ := by
  let Y := grassmannianGerbe k H X 0
  have : IsDomain a.obj.point.chain.algebra := ‹IsDomain (Y.p.obj a)›
  have : Algebra.FiniteType k a.obj.point.chain.algebra := ‹Algebra.FiniteType k (Y.p.obj a)›
  obtain ⟨t, ht⟩ := exists_uniformizer x
  obtain ⟨_⟩ := nonempty_unique_points a.obj
  let E := functionsEquiv ht (pointTuple_eq_constantPoint a.obj hA)
    (UnitLocus.punctured_disc_eq_empty rfl)
  obtain ⟨B', ι, hdom, hft, -, hdim, hfin, q, hq⟩ := exists_torsor_point E
    (a.obj.point.chain.torsor ((ChainPoint.endNode a.obj.isHecke).around Set.univ))
  obtain ⟨a', m, e, hm⟩ := exists_pushforward (X := Y) a ι
  have hA' : ∀ i, a'.obj.point.chain.points i =
      constantPoint x (a'.obj.point.chain.algebra : Type u) := fun i => by
    rw [m.hom.hom.chain.points_eq i, hA, testHom_constantPoint]
  obtain ⟨_⟩ := nonempty_unique_points a'.obj
  obtain ⟨-, e₁, -⟩ := lift_nodes_of_eqToHom (f := m.hom.hom.chain.operation)
    (a.obj.operation_eq.trans a'.obj.operation_eq.symm) m.hom.operation_eq a.obj.isHecke
    a'.obj.isHecke
  let d := UnitLocus.nodeDiscHom m.hom.hom.chain e₁.ge
  let E' := functionsEquiv ht (pointTuple_eq_constantPoint a'.obj hA')
    (UnitLocus.punctured_disc_eq_empty rfl)
  have hF := eq_of_coordinates E E' (functionsFunctor.map d).hom d.map.hom ι.hom e.inv.hom
    (congrArg CommAlgCat.Hom.hom ((Iso.comp_inv_eq e).2 hm.symm).symm)
    (functionsEquiv_comp ht (pointTuple_eq_constantPoint a.obj hA)
      (UnitLocus.punctured_disc_eq_empty rfl) (pointTuple_eq_constantPoint a'.obj hA')
      (UnitLocus.punctured_disc_eq_empty rfl) d)
  let s₀ := testHom (CommAlgCat.ofHom (E'.symm.toAlgHom.comp
    (PowerSeries.mapAlgHom e.inv.hom))) ≫ q
  have hs₀ : s₀ ≫ (a.obj.point.chain.torsor _).proj = functionsTestHom X d :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq).trans
      ((testHom_comp _ _).symm.trans (congrArg testHom (CommAlgCat.hom_ext hF))))
  let ε := CommAlgCat.algEquivOfIso e
  refine ⟨a', m, ε.toMulEquiv.isDomain _, Algebra.FiniteType.equiv hft ε.symm,
    (ringKrullDim_eq_of_ringEquiv ε.toRingEquiv).trans hdim, fun z => ?_, hA',
    (UnitLocus.nodePush m.hom.hom.chain e₁.ge).isPullback.lift s₀ (𝟙 _)
      (hs₀.trans (Category.id_comp _).symm), IsPullback.lift_snd _ _ _ _⟩
  refine ((hfin z).image (e.hom ≫ ·)).subset fun z' hz' => ⟨e.inv ≫ z', ?_, e.hom_inv_id_assoc _⟩
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ z') ((Iso.comp_inv_eq e).2 hm.symm))).trans hz'

variable [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **The dimension of a model of a position.**  A point over a domain of finite type with finite
rational fibres, not at a rational label at the generic point, whose rational points off the zeros
of `g` have position `l`, has dimension at most `⟨2ρ, l⟩ + 1`. -/
theorem exists_le_twoRho_add_one (hH : IsReductive k H) (hl : P.IsDominant l)
    {a b : (grassmannianGerbe k H X 0).obj} [IsDomain ((grassmannianGerbe k H X 0).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)]
    (hfin : HasFiniteRationalFibres _ a) {e : ℕ}
    (he : ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e) (φ : a ⟶ b)
    (hφ : Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom)
    (hb : IsField ((grassmannianGerbe k H X 0).p.obj b))
    (hlb : ∀ x, ¬ RootedGrassmannianPoint.IsAt x b) {g : (grassmannianGerbe k H X 0).p.obj a}
    (hg : g ≠ 0)
    (hpos : ∀ (a' : (grassmannianGerbe k H X 0).obj) (f : a ⟶ a'),
      Nonempty ((grassmannianGerbe k H X 0).p.obj a' ≅ CommAlgCat.of k k) →
      IsUnit (((grassmannianGerbe k H X 0).p.map f).hom g) → a'.obj.HasPosition P l) :
    ∃ d : ℕ, (d : ℤ) = l P.twoRho ∧ e ≤ d + 1 := by
  let Y := grassmannianGerbe k H X 0
  have : IsDomain a.obj.point.chain.algebra := ‹IsDomain (Y.p.obj a)›
  have : Algebra.FiniteType k a.obj.point.chain.algebra := ‹Algebra.FiniteType k (Y.p.obj a)›
  have : Subsingleton (FactorisationOperation.Label a.obj.point.chain.operation) := by
    rw [a.obj.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  let p := a.obj.point.chain.points 0
  -- the label is not constant at the generic point
  have hnc : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
      testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k a.obj.point.chain.algebra
          (FractionRing a.obj.point.chain.algebra))) ≫ p ≠
        testHom (CommAlgCat.ofHom (Algebra.ofId k (FractionRing a.obj.point.chain.algebra))) ≫
          x := by
    intro x hx
    let _ : Field b.obj.point.chain.algebra := IsField.toField hb
    let κ : FractionRing a.obj.point.chain.algebra →ₐ[k] b.obj.point.chain.algebra :=
      IsFractionRing.liftAlgHom (g := φ.hom.hom.chain.map.hom) hφ
    refine hlb x fun i => ?_
    rw [φ.hom.hom.chain.points_eq, Subsingleton.elim (FactorisationOperation.labelMap _ i) 0,
      show φ.hom.hom.chain.map = CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k a.obj.point.chain.algebra
          (FractionRing a.obj.point.chain.algebra)) ≫ CommAlgCat.ofHom κ from
        CommAlgCat.hom_ext (AlgHom.ext fun r => (IsFractionRing.lift_algebraMap hφ r).symm)]
    refine (congrArg (· ≫ p) (testHom_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hx).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) ?_))))
    exact (testHom_comp _ _).symm.trans
      (congrArg testHom (CommAlgCat.hom_ext (Subsingleton.elim _ _)))
  -- one rational fibre
  obtain ⟨B, ι, x₀, n, hBdom, hBft, hgB, hen, hBdim, hlabel, hsep⟩ :=
    exists_rational_fibre p hnc hg he
  obtain ⟨a₁, m₁, e₁, hm₁⟩ := exists_pushforward (X := Y) a ι
  let ε₁ := CommAlgCat.algEquivOfIso e₁
  have : IsDomain (Y.p.obj a₁) := ε₁.toMulEquiv.isDomain _
  have : Algebra.FiniteType k (Y.p.obj a₁) := Algebra.FiniteType.equiv hBft ε₁.symm
  let x := ratPoint x₀
  have hA₁ : ∀ i, a₁.obj.point.chain.points i =
      constantPoint x (a₁.obj.point.chain.algebra : Type u) := fun i => by
    rw [m₁.hom.hom.chain.points_eq i, Subsingleton.elim (FactorisationOperation.labelMap _ i) 0,
      show m₁.hom.hom.chain.map = ι ≫ e₁.inv from (Iso.comp_inv_eq e₁).2 hm₁.symm |>.symm]
    refine (congrArg (· ≫ p) (testHom_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hlabel).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ x₀) ((testHom_comp _ _).symm.trans (congrArg testHom
          (show CommAlgCat.ofHom (Algebra.ofId k B) ≫ e₁.inv =
            CommAlgCat.ofHom (Algebra.ofId k a₁.obj.point.chain.algebra) from
            CommAlgCat.hom_ext (Subsingleton.elim _ _))))).trans (testHom_ofId_comp _ x₀)))))
  obtain ⟨a₂, m₂, hdom₂, hft₂, hdim₂, hfin₂, hA₂, s, hs⟩ :=
    exists_cover_with_disc_section a₁ hA₁
  let m := m₁ ≫ m₂
  have hgu : IsUnit ((Y.p.map m).hom g) := by
    rw [Y.p.map_comp, ← (Iso.comp_inv_eq e₁).2 hm₁.symm]
    exact (hgB.map e₁.inv.hom).map (Y.p.map m₂).hom
  obtain ⟨L, hL, hLiso⟩ := exists_loop P a₂.obj hA₂ s hs
  -- the classes of the rational points of the family
  have hpush : ∀ z : Y.p.obj a₂ ⟶ CommAlgCat.of k k, ∃ (a' : Y.obj) (f : a₂ ⟶ a')
      (e' : Y.p.obj a' ≅ CommAlgCat.of k k), Y.p.map f ≫ e'.hom = z :=
    fun z => exists_pushforward (X := Y) a₂ z
  have hmem : ∀ z : Y.p.obj a₂ ⟶ CommAlgCat.of k k,
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z L) ∈
        P.arcOrbit l := fun z => by
    obtain ⟨a', f, e', rfl⟩ := hpush z
    refine (hL a'.obj f.hom e' l).1 (hpos a' (m ≫ f) ⟨e'⟩ ?_)
    rw [Y.p.map_comp]
    exact hgu.map (Y.p.map f).hom
  have hclass : ∀ s ∈ P.arcOrbit l, {z : Y.p.obj a₂ ⟶ CommAlgCat.of k k |
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z L) = s}.Finite := by
    intro s _
    rcases Set.eq_empty_or_nonempty {z : Y.p.obj a₂ ⟶ CommAlgCat.of k k |
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z L) = s} with
      h | ⟨z₀, hz₀⟩
    · rw [h]; exact Set.finite_empty
    obtain ⟨c, f₀, e₀, rfl⟩ := hpush z₀
    let S := {f : Y.p.obj a ⟶ Y.p.obj c | ∃ ψ : a ⟶ c, Y.p.map ψ = f}
    have hS : S.Finite := hfin c ⟨e₀⟩
    have hcover : ∀ w : Y.p.obj a ⟶ CommAlgCat.of k k,
        {z : Y.p.obj a₂ ⟶ CommAlgCat.of k k | Y.p.map m ≫ z = w}.Finite := fun w => by
      rcases Set.eq_empty_or_nonempty {z : Y.p.obj a₂ ⟶ CommAlgCat.of k k |
        Y.p.map m ≫ z = w} with h | ⟨z₁, hz₁⟩
      · rw [h]; exact Set.finite_empty
      refine (hfin₂ (Y.p.map m₂ ≫ z₁)).subset fun z hz => ?_
      have hw : Y.p.map m₁ ≫ Y.p.map m₂ ≫ z = Y.p.map m₁ ≫ Y.p.map m₂ ≫ z₁ := by
        rw [← Category.assoc, ← Category.assoc, ← Y.p.map_comp]
        exact hz.trans hz₁.symm
      rw [← (Iso.comp_inv_eq e₁).2 hm₁.symm] at hw
      exact (cancel_epi e₁.inv).1
        (hsep _ _ ((Category.assoc _ _ _).symm.trans (hw.trans (Category.assoc _ _ _))))
    refine ((hS.image (· ≫ e₀.hom)).biUnion fun w _ => hcover w).subset fun z hz => ?_
    obtain ⟨a', f, e', rfl⟩ := hpush z
    obtain ⟨F, ho, hF, hframe⟩ := hLiso a'.obj c.obj f.hom f₀.hom e' e₀ (hz.trans hz₀.symm)
    let er := CommAlgCat.algEquivOfIso e'
    let er₀ := CommAlgCat.algEquivOfIso e₀
    have : IsLocalRing a'.obj.point.chain.algebra := er.symm.toRingEquiv.isLocalRing
    have : IsLocalRing c.obj.point.chain.algebra := er₀.symm.toRingEquiv.isLocalRing
    obtain ⟨G, rfl⟩ := exists_rootedHom_of_chainHom F (fun r _ => by
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (er₀ r)
      exact ⟨er₀.symm w, er₀.injective ((hw.trans (congrArg₂ (· * ·) (er₀.apply_symm_apply w).symm
        (er₀.apply_symm_apply w).symm)).trans (map_mul er₀ _ _).symm)⟩)
      fun h => exists_runPushMap hH F h
    let ψ : a' ⟶ c := ObjectProperty.homMk
      ({ hom := G, operation_eq := ho, frame_eq := hframe } :
        RootedGrassmannianPoint.Hom a'.obj c.obj)
    refine Set.mem_biUnion ⟨Y.p.map (m ≫ f ≫ ψ), ⟨m ≫ f ≫ ψ, rfl⟩, rfl⟩ ?_
    show Y.p.map m ≫ Y.p.map f ≫ e'.hom = Y.p.map (m ≫ f ≫ ψ) ≫ e₀.hom
    have hψ : Y.p.map ψ ≫ e₀.hom = e'.hom :=
      (congrArg (· ≫ e₀.hom) (show Y.p.map ψ = e'.hom ≫ e₀.inv from hF)).trans
        ((Category.assoc _ _ _).trans (by rw [e₀.inv_hom_id, Category.comp_id]))
    rw [Y.p.map_comp m (f ≫ ψ), Y.p.map_comp f ψ]
    exact Eq.symm ((Category.assoc _ _ _).trans
      (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ hψ))))
  have : IsDomain a₂.obj.point.chain.algebra := hdom₂
  have : Algebra.FiniteType k a₂.obj.point.chain.algebra := hft₂
  obtain ⟨d, hd, hle⟩ := ringKrullDim_le_twoRho P hH hl L hmem hclass
  have hn : ringKrullDim (Y.p.obj a₂) = n :=
    hdim₂.trans ((ringKrullDim_eq_of_ringEquiv ε₁.toRingEquiv).trans hBdim)
  have : n ≤ d := by exact_mod_cast hn.symm.le.trans hle
  exact ⟨d, hd, by omega⟩

end LanglandsTheory

end
