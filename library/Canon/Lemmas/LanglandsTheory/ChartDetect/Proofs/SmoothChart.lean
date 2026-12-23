import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalSurjectionDetect
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SmoothIndecomposables
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Crystals vanishing at a smooth quasi-finite chart

Let a crystal on a prestack in groupoids be supported in a set `Z` of rational points and let `b`
be a point over a smooth domain of finite type with finite rational fibres that avoids `Z`.  Then
the crystal is acyclic at every dg point whose classical point receives a map from `b`: a semifree
resolution of the algebra of `b` carries a chart under `b`, and it maps to every algebra whose
reduced components receive the algebra of `b`.

## Main results

* `LanglandsTheory.exists_resolution_map`: maps out of resolutions of smooth algebras with given
  effect on reduced components.
* `LanglandsTheory.forall_homologyVanishes_of_chart`: the vanishing.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CommDGAlgCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- An edge of a nerve with given arrow has that arrow. -/
theorem exists_homEquiv_eq_of_edge_eq_mk₁ {C : Type*} [Category C] {x y : (nerve C) _⦋0⦌}
    (e : Edge x y) {a b : C} (r : a ⟶ b) (h : e.edge = ComposableArrows.mk₁ r) :
    ∃ (p : nerveEquiv x = a) (q : b = nerveEquiv y),
      nerve.homEquiv e = eqToHom p ≫ r ≫ eqToHom q := by
  obtain ⟨f, hx, hy⟩ := e
  change f = _ at h
  subst h hx hy
  exact ⟨rfl, rfl, congrArg (fun φ => eqToHom _ ≫ φ ≫ eqToHom _) rfl⟩

/-- The value of a crystal in the sense of supports is the value of its tuple. -/
theorem tupleOf_sectionValue {X : ClassicalPrestack k}
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    tupleOf (Prestack.sectionValue X.deRham F y) = Prestack.valueTuple X.deRham F y := by
  refine congrArg tupleOf ?_
  simp only [Prestack.sectionValue, Prestack.qcohEvaluation]
  rw [MonoidalClosed.uncurry_natural_left]
  exact congrArg (fun z => (MonoidalClosed.uncurry ((Prestack.QCohTensor X.deRham).ι ≫
    fst _ _)).app (op ⦋0⦌) (z, F.1)) (const_app_zero y F.1).symm

/-- The reduced components as a quotient of homology of degree zero, by its nilradical. -/
theorem exists_zeroHomology_reducedComponents (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ e : (R.1.zeroHomology ⧸ nilradical R.1.zeroHomology) ≃ₐ[k] reducedComponents R,
      ∀ z, e (Ideal.Quotient.mk _ (R.1.toZeroHomology z)) = toReducedComponents R z := by
  have hle : ∀ z ∈ R.1.zeroBoundaries, toReducedComponents R z = 0 := fun z ⟨y, hy, e⟩ =>
    (toReducedComponents_eq_zero_iff R z).2 ⟨1, y, hy, by rw [pow_one]; exact e⟩
  let κ : R.1.zeroHomology →ₐ[k] reducedComponents R :=
    Ideal.Quotient.liftₐ R.1.zeroBoundaries (toReducedComponents R) hle
  have hsurj : Function.Surjective κ := fun t =>
    let ⟨z, hz⟩ := surjective_toReducedComponents R t
    ⟨R.1.toZeroHomology z, hz⟩
  have hker : RingHom.ker κ = nilradical R.1.zeroHomology := by
    refine le_antisymm (fun t ht => ?_) fun t ht => (mem_nilradical.1 ht |>.map κ).eq_zero
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨N, b, hb, e⟩ := (toReducedComponents_eq_zero_iff R z).1 ht
    exact mem_nilradical.2 ⟨N, (map_pow _ _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 ⟨b, hb, e⟩)⟩
  exact ⟨(Ideal.quotientEquivAlgOfEq k hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj), fun z => rfl⟩

/-- The algebra of a smooth reduced algebra is that of the reduced components of its resolution. -/
theorem exists_resolution_reducedComponents (A : CommAlgCat.{u} k) [IsReduced A] :
    ∃ ε : A ≅ reducedComponents (resolvedAlgebra (ofAlgebra k A)), ∀ z,
      ε.hom.hom (zeroHomologyProj A ((resolvedAlgebra (ofAlgebra k A)).1.toZeroHomology z)) =
        toReducedComponents (resolvedAlgebra (ofAlgebra k A)) z := by
  obtain ⟨e, he⟩ := exists_zeroHomology_reducedComponents (resolvedAlgebra (ofAlgebra k A))
  let p := AlgEquiv.ofBijective (zeroHomologyProj (k := k) A) (bijective_zeroHomologyProj A)
  have hnil : nilradical (resolvedAlgebra (ofAlgebra k A)).1.zeroHomology = ⊥ :=
    eq_bot_iff.2 fun x hx => p.injective
      (((mem_nilradical.1 hx).map p).eq_zero.trans (map_zero p).symm)
  let e' : A ≃ₐ[k] reducedComponents (resolvedAlgebra (ofAlgebra k A)) :=
    p.symm.trans (((AlgEquiv.quotientBot k _).symm.trans
      (Ideal.quotientEquivAlgOfEq k hnil.symm)).trans e)
  refine ⟨CommAlgCat.isoMk e', fun z => ?_⟩
  refine Eq.trans ?_ (he z)
  have hp : p.symm (zeroHomologyProj (k := k) A
      ((resolvedAlgebra (ofAlgebra k A)).1.toZeroHomology z)) =
      (resolvedAlgebra (ofAlgebra k A)).1.toZeroHomology z :=
    (AlgEquiv.symm_apply_eq p).2 rfl
  have hj : ∀ t, ((AlgEquiv.quotientBot k _).symm.trans
      (Ideal.quotientEquivAlgOfEq k hnil.symm)) t = Ideal.Quotient.mk _ t := fun t => rfl
  exact (congrArg (fun t => e (((AlgEquiv.quotientBot k _).symm.trans
    (Ideal.quotientEquivAlgOfEq k hnil.symm)) t)) hp).trans (congrArg e (hj _))

/-- **Maps out of the resolution of a smooth algebra** have any given effect on reduced
components. -/
theorem exists_resolution_map (A : CommAlgCat.{u} k) [Algebra.Smooth k A]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (ε : A ≅ reducedComponents (resolvedAlgebra (ofAlgebra k A)))
    (hε : ∀ z, ε.hom.hom (zeroHomologyProj A
        ((resolvedAlgebra (ofAlgebra k A)).1.toZeroHomology z)) =
      toReducedComponents (resolvedAlgebra (ofAlgebra k A)) z)
    (f : A ⟶ reducedComponents R) :
    ∃ (φ : (resolvedAlgebra (ofAlgebra k A)).1 ⟶ R.1)
      (r : reducedComponents (resolvedAlgebra (ofAlgebra k A)) ⟶ reducedComponents R),
      (animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _
          (algebraEdge (R := resolvedAlgebra (ofAlgebra k A)) (S := R) φ).edge) =
        ComposableArrows.mk₁ r ∧ ε.hom ≫ r = f := by
  obtain ⟨e, he⟩ := exists_zeroHomology_reducedComponents R
  obtain ⟨g, hg⟩ := exists_lift_nilradicalQuotient (e.symm.toAlgHom.comp f.hom)
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree
    (isSemifree_semifreeResolution (ofAlgebra k A))
  obtain ⟨GS⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  let E := CellExtension.Factorization.extension (fromGround (ofAlgebra k A))
  obtain ⟨φ, -, hφ⟩ := CellExtension.exists_lift_zeroHomology (E := E) GA GS
    (eq_zero_of_isSemifree_of_neg (isSemifree_groundAlgebra k)) (fromGround R.1)
    (g.comp (zeroHomologyProj A))
    (AlgHom.ext fun t => by
      obtain ⟨c, rfl⟩ := bijective_algebraMap_zeroHomology_groundAlgebra.2 t
      rw [AlgHom.commutes, AlgHom.commutes])
    fun j hj => CellExtension.nullTests_of_isFlatMap_of_smooth GA (isSemifree_groundAlgebra k)
      (isFlatMap_resolution_incl A) (smooth_mapZeroHomology_resolution_incl A)
      (le_trans one_le_two hj)
  obtain ⟨r, hr, hrx⟩ :=
    exists_reducedPiZero_algebraEdge (R := resolvedAlgebra (ofAlgebra k A)) (S := R) φ
  refine ⟨φ, r, hr, CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)⟩
  obtain ⟨t, rfl⟩ := (bijective_zeroHomologyProj (k := k) A).2 a
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ((congrArg r.hom (hε z)).trans (hrx z)).trans ((he _).symm.trans ?_)
  refine (congrArg (fun t => e (Ideal.Quotient.mk _ t))
    (show R.1.toZeroHomology (zeroCyclesMap φ z) =
      g (zeroHomologyProj A ((resolvedAlgebra (ofAlgebra k A)).1.toZeroHomology z)) from
        AlgHom.congr_fun hφ ((resolvedAlgebra (ofAlgebra k A)).1.toZeroHomology z))).trans ?_
  exact (congrArg e (AlgHom.congr_fun hg _)).trans (e.apply_symm_apply _)

/-- The resolution of a smooth domain of finite type is discrete, smooth and integral. -/
theorem exists_isSmoothIntegralOfDimension_resolution (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [IsDomain A] :
    ∃ d, IsSmoothIntegralOfDimension (resolvedAlgebra (ofAlgebra k A)).1 d := by
  let p := AlgEquiv.ofBijective (zeroHomologyProj (k := k) A) (bijective_zeroHomologyProj A)
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType k A)
  have htop : ringKrullDim A ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    exact fun h => ENat.natCast_ne_top _ (WithBot.coe_eq_coe.1 h))
    (ringKrullDim_le_of_surjective π.toRingHom hπ)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim A = d := by
    have hbot : ringKrullDim A ≠ ⊥ := fun h =>
      absurd (ringKrullDim_nonneg_of_nontrivial (R := A)) (by simp [h])
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hbot
    have : a ≠ ⊤ := fun h => htop (ha.symm.trans (h ▸ rfl))
    obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.1 this
    exact ⟨d, ha.symm⟩
  refine ⟨d, fun n hn => ?_, Algebra.Smooth.of_equiv p.symm, p.toMulEquiv.isDomain _, ?_⟩
  · have h := subsingleton_homologyModule_ofAlgebra k A hn
    refine (isHomologyBijective_of_surjective _ (surjective_resolutionProj _ fun i hi x hx =>
      eq_zero_of_mem_degreeZeroDeg hi.ne hx) (resolutionProj_exists_primitive _)
      |>.bijective_homologyModuleMap n).1.subsingleton
  · rw [ringKrullDim_eq_of_ringEquiv p.toRingEquiv, hd]

variable {X : ClassicalPrestack k}

omit [CharZero k] in
/-- Over a semifree algebra with the reduced components of the algebra of a point there is a dg
point whose classical point receives the point. -/
theorem exists_dgPoint_of_classicalPoint {b : X.obj}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ε : X.p.obj b ≅ reducedComponents R) :
    ∃ (z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
      (m : b ⟶ ClassicalPrestack.classicalPointAt z)
      (h : reducedComponents R = X.p.obj (ClassicalPrestack.classicalPointAt z)),
      (Prestack.dgPoints.algebra X.deRham).app _ z = algebraVertex R ∧
        X.p.map m = ε.hom ≫ eqToHom h := by
  obtain ⟨b', m, hm⟩ := X.exists_lift b ε.hom
  have hb' : X.p.obj b' = reducedComponents R := IsHomLift.codomain_eq X.p ε.hom m
  obtain ⟨z, hz, hza⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints X).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show X.points _⦋0⦌ from nerveEquiv.symm b') (algebraVertex R)
    (show X.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm b' : (nerve X.obj) _⦋0⦌) =
      (ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌) (algebraVertex R) from
      ComposableArrows.ext₀ hb')
  obtain rfl : ClassicalPrestack.classicalPointAt z = b' := congrArg nerveEquiv hz
  exact ⟨z, m, hb'.symm, hza, by simpa using IsHomLift.fac' X.p ε.hom m⟩

/-- A point over a smooth domain with finite rational fibres that avoids `Z` lies under a chart that
avoids `Z`, over the resolution of its algebra. -/
theorem exists_chart [IsAlgClosed k] {Z : Set X.obj} {b : X.obj} [Algebra.Smooth k (X.p.obj b)]
    [IsDomain (X.p.obj b)] (hfin : HasFiniteRationalFibres X b) (havoid : AvoidsPoints X b Z)
    (ε : X.p.obj b ≅ reducedComponents (resolvedAlgebra (ofAlgebra k (X.p.obj b)))) :
    ∃ (d : ℕ) (z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
      (m : b ⟶ ClassicalPrestack.classicalPointAt z)
      (h : reducedComponents (resolvedAlgebra (ofAlgebra k (X.p.obj b))) =
        X.p.obj (ClassicalPrestack.classicalPointAt z)),
      (Prestack.dgPoints.algebra X.deRham).app _ z =
          algebraVertex (resolvedAlgebra (ofAlgebra k (X.p.obj b))) ∧
        X.p.map m = ε.hom ≫ eqToHom h ∧
        IsSmoothQuasiFiniteChart X d z ∧ AvoidsPoints X (deRhamPointObject X z) Z := by
  obtain ⟨z, m, hb', hza', hm'⟩ := exists_dgPoint_of_classicalPoint ε
  have : Epi (X.p.map m) := by
    rw [hm']
    infer_instance
  obtain ⟨d, hd⟩ := exists_isSmoothIntegralOfDimension_resolution (k := k) (X.p.obj b)
  refine ⟨d, z, m, hb', hza', hm', ⟨by rw [hza']; exact hd, fun c hc => ?_⟩,
    fun c hc hc' => ⟨fun ψ => (havoid c hc hc').false (m ≫ ψ)⟩⟩
  have := hfin c hc
  refine Finite.of_injective (β := {f : X.p.obj b ⟶ X.p.obj c // ∃ ψ : b ⟶ c, X.p.map ψ = f})
    (fun f => ⟨X.p.map m ≫ f.1, let ⟨ψ, hψ⟩ := f.2; ⟨m ≫ ψ, (X.p.map_comp _ _).trans (congrArg _ hψ)⟩⟩)
    fun f f' e => Subtype.ext ((cancel_epi (X.p.map m)).1 (congrArg Subtype.val e))

omit [CharZero k] in
/-- A map of semifree algebras moves a dg point to one whose classical point receives the map of
reduced components. -/
theorem exists_edge_over_algebraEdge (z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    {P R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hza : (Prestack.dgPoints.algebra X.deRham).app _ z = algebraVertex P) (φ : P.1 ⟶ R.1)
    (r : reducedComponents P ⟶ reducedComponents R)
    (hr : (animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ (algebraEdge φ).edge) =
      ComposableArrows.mk₁ r) :
    ∃ (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (e : Edge z y)
      (h₁ : X.p.obj (ClassicalPrestack.classicalPointAt z) = reducedComponents P)
      (h₂ : reducedComponents R = X.p.obj (ClassicalPrestack.classicalPointAt y)),
      (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R ∧
      (Prestack.dgPoints.algebra X.deRham).app _ e.edge = (algebraEdge φ).edge ∧
        X.p.map (ClassicalPrestack.classicalHom e) = eqToHom h₁ ≫ r ≫ eqToHom h₂ := by
  have hQ : SSet.leftFibrations (Prestack.dgPoints.algebra X.deRham) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints X.deRham) X.deRham.2
  let α := algebraEdge (R := P) (S := R) φ
  obtain ⟨η, hη₁, hη⟩ := hQ.exists_lift_edge z α.edge (α.src_eq.trans hza.symm)
  let ee : Edge z ((Prestack.dgPoints X.deRham : SSet.{u + 1}).δ 0 η) := Edge.mk η hη₁ rfl
  obtain ⟨h₁, h₂, hh⟩ := ClassicalPrestack.exists_homEquiv_map_eq_of_app_edge
    (ClassicalPrestack.isPullback_classicalPoints X).w ee α hη
  have hr' : (α.map (ClosedSupport.dgReducedPiZero k)).edge = ComposableArrows.mk₁ r := by
    rw [Edge.map_edge, ClosedSupport.dgReducedPiZero, NatTrans.comp_app_apply]
    exact hr
  obtain ⟨p, q, hαr⟩ :=
    exists_homEquiv_eq_of_edge_eq_mk₁ (α.map (ClosedSupport.dgReducedPiZero k)) r hr'
  refine ⟨_, ee, h₁.trans p, q.trans h₂.symm, ?_, hη, ?_⟩
  · rw [SSet.δ_naturality_apply, hη]
    exact α.tgt_eq
  refine ((InfinityCat.homEquiv_map_nerveMap X.p
    (ee.map (ClassicalPrestack.classicalPoints X))).symm.trans hh).trans ?_
  rw [hαr]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

/-- Acyclicity passes along edges of dg points. -/
theorem forall_homologyVanishes_of_edge {Y : Prestack k}
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {x y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (h : ∀ n a, ((Prestack.valueTuple Y F x).obj a).toDGModule.HomologyVanishes n)
    (n : ℤ) (a) : ((Prestack.valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, T, φ, hφ⟩ := exists_eq_algebraEdge ((Prestack.dgPoints.algebra Y).app _ e.edge)
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F
    (show (Prestack.dgPoints.algebra Y).app _
        ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 e.edge) = algebraVertex R by
      rw [SSet.δ_naturality_apply, hφ]
      exact (algebraEdge φ).src_eq)
  have hM₀ : ∀ j, M.toDGModule.HomologyVanishes j := fun j => by
    have h := h j
    rw [← e.src_eq, hM] at h
    exact h (⟨0, Nat.one_pos⟩ : Fin 1)
  revert a
  rw [← e.tgt_eq]
  exact Prestack.forall_homologyVanishes_valueTuple_of_edge F φ hφ hM hM₀ n

/-- **Vanishing under a smooth quasi-finite point.**  A crystal supported in `Z` is acyclic at
every dg point whose classical point receives a morphism from a point over a smooth domain that
has finite rational fibres and avoids `Z`. -/
theorem forall_homologyVanishes_of_chart [IsAlgClosed k]
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) {Z : Set X.obj} (hF : IsSupportedIn X F Z)
    {b : X.obj} [Algebra.Smooth k (X.p.obj b)] [IsDomain (X.p.obj b)]
    (hfin : HasFiniteRationalFibres X b) (havoid : AvoidsPoints X b Z)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (φ : b ⟶ ClassicalPrestack.classicalPointAt y) (n : ℤ) (i) :
    ((Prestack.valueTuple X.deRham F y).obj i).toDGModule.HomologyVanishes n := by
  obtain ⟨ε, hε⟩ := exists_resolution_reducedComponents (X.p.obj b)
  obtain ⟨d, z, m, hb, hza, hm, hchart, hzZ⟩ := exists_chart hfin havoid ε
  obtain ⟨R, hy⟩ : ∃ R, (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨φP, r, hr, hεr⟩ := exists_resolution_map (X.p.obj b) R ε hε
    (X.p.map φ ≫ eqToHom ((ClassicalPrestack.obj_classicalPointAt hy).trans rfl :
      X.p.obj (ClassicalPrestack.classicalPointAt y) = reducedComponents R))
  obtain ⟨y₁, e₁, h₁, h₂, hy₁, he₁, hmap⟩ := exists_edge_over_algebraEdge z hza φP r hr
  have hobj : X.p.obj (ClassicalPrestack.classicalPointAt y₁) =
      X.p.obj (ClassicalPrestack.classicalPointAt y) :=
    (ClassicalPrestack.obj_classicalPointAt hy₁).trans
      (ClassicalPrestack.obj_classicalPointAt hy).symm
  obtain ⟨θ, ⟨hθ, -⟩, -⟩ := X.existsUnique_factor
    (m ≫ ClassicalPrestack.classicalHom e₁) φ (eqToHom hobj) (by
      rw [X.p.map_comp, hm, hmap]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hεr]
      simp)
  obtain ⟨e₂, -⟩ := LanglandsSpectral.exists_invertible_edge_of_vertical (W := X) (x := y₁)
    (y := y) (b := ClassicalPrestack.classicalPointAt y₁)
    (nerveEquiv.symm_apply_apply _).symm (hy₁.trans hy.symm) θ hobj hθ
  refine forall_homologyVanishes_of_edge F e₂ (forall_homologyVanishes_of_edge F e₁ ?_) n i
  intro j a
  have h := hF d z hchart hzZ j
  unfold ValueVanishes at h
  rw [tupleOf_sectionValue] at h
  exact h a

end LanglandsTheory

end
