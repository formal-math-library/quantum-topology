import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusCodifferential
import Canon.Lemmas.DerivedGeometry.SmoothPoints.QuasiSmooth
import Canon.Lemmas.LanglandsTheory.LocalSystem.PointValue
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# An obstructed point

Let `Z` be the spectrum of `k[ε]`, `|ε| = 1`, over a field `k` of characteristic zero.  On `Spec k`
the local systems with values in `Z` are quasi-smooth, and the map from those with values in the
point misses the class of degree two of `Z`.

## Main results

* `LanglandsTheory.exists_obstructed_point`.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SSet InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory

/-- A semifree algebra onto which the base surjects has no differentials. -/
theorem differentials_eq_zero_of_surjective {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}
    (hA : IsSemifree A) (h : Function.Surjective (algebraMap k A.obj.carrier))
    (w : (DG.differentials A).carrier) : w = 0 := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hA
  rw [← G.combineD_coordinates w]
  induction G.coordinates w using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single i a =>
    obtain ⟨c, hc⟩ := h (G.gen i)
    have h0 : DG.universalDerivation A (algebraMap k _ c) = 0 :=
      Subtype.ext (sub_eq_zero.2 (((DG.derivationSection A).hom.toAlgHom.commutes c).trans
        ((DG.zeroSection A).hom.toAlgHom.commutes c).symm))
    rw [Finsupp.linearCombination_single, ← hc, h0, smul_zero]

variable (k : Type u) [Field k] [CharZero k]

/-- The ground algebra has no classes of degree two. -/
theorem subsingleton_degreeTwoClass_ground :
    Subsingleton (DG.DegreeTwoClass (groundAlgebra.{u} k)) := by
  have h := differentials_eq_zero_of_surjective (k := k) (isSemifree_groundAlgebra.{u} k)
    fun c => ⟨c, rfl⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact congrArg _ (Subtype.ext (AddMonoidHom.ext fun w => by
    rw [h w]; exact (map_zero a.1).trans (map_zero b.1).symm))

/-- Along a map from `k[ε]`, `|ε| = 1`, to the ground algebra some class of maps from the
differentials does not come from a class of the ground algebra. -/
theorem not_surjective_tangentClassMap
    (φ : Koszul.algebra (0 : Fin 1 → MvPolynomial (Fin 0) k) ⟶ groundAlgebra.{u} k) :
    ¬ Function.Surjective (DG.tangentClassMap φ) := fun h => by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_groundAlgebra.{u} k)
  have := subsingleton_degreeTwoClass_ground k
  have : Nontrivial (CommDGAlgCat.zeroHomology (groundAlgebra.{u} k)) :=
    Ideal.Quotient.nontrivial_iff.2 fun ht => by
      obtain ⟨y, -, hy⟩ := (ht ▸ Submodule.mem_top : (1 : CommDGAlgCat.zeroCycles (groundAlgebra k)) ∈
        CommDGAlgCat.zeroBoundaries (groundAlgebra k))
      exact one_ne_zero (α := k) (hy.symm.trans rfl)
  obtain ⟨ξ, hξ⟩ := h (DG.equationBasis G φ 0)
  rw [Subsingleton.elim ξ 0, map_zero] at hξ
  exact (DG.equationBasis G φ).ne_zero 0 hξ.symm

/-- When a prestack is the spectrum of a quasi-smooth algebra of finite type, so are all affines
smooth over it. -/
theorem finiteType_isQuasiSmooth_of_isStronglyInitial {k : Type u} [CommRing k] [Algebra ℚ k]
    [IsNoetherianRing k] {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial ((dgPoints.point Y).app _ y))
    (hft : Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ y)).1.zeroHomology)
    (hqs : DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ y)))
    (v : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Algebra.FiniteType k (algebraOf ((smoothPoints.algebra Y).app _ v)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ v)) := by
  have := Y.quasicategory_points
  have hv : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => (dgPoints.point Y).app _ y := by
    refine ⟨fun _ => Prestack.isSmoothPoint_of_isHomInitial Y hy.isHomInitial, fun v p => ?_⟩
    obtain ⟨e⟩ := hy.nonempty_edge v
    refine ⟨PUnit.unit, v, SSet.Edge.id v, e, p, ?_⟩
    rw [show pointMap (animatedAlgebras.piZero k) Y.proj (SSet.Edge.id v) = 𝟙 _ by
      rw [pointMap, SSet.Edge.map_id]
      exact nerve.homEquiv_id _]
    rfl
  exact finiteType_isQuasiSmooth_of_isSmoothPoint
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hv
    (fun _ => ⟨y, SSet.Edge.id _, isInvertibleEdge_id _, hft, hqs⟩)
    (Prestack.isSmoothPoint_of_mem_smoothPoints v)

/-- **An obstructed point.** -/
theorem exists_obstructed_point :
    ∃ (Z : Prestack k) (f : Prestack.point k ⟶ Z),
      (∀ y : (smoothPoints (localSystems (pointScheme k) Z) : SSet.{u + 1}) _⦋0⦌,
        Algebra.FiniteType k (algebraOf
          ((smoothPoints.algebra (localSystems (pointScheme k) Z)).app _ y)).1.zeroHomology ∧
        DG.IsQuasiSmoothAlgebra
          (algebraOf ((smoothPoints.algebra (localSystems (pointScheme k) Z)).app _ y))) ∧
      ∃ (y : (smoothPoints (localSystems (pointScheme k) Z) : SSet.{u + 1}) _⦋0⦌)
        (y' : (smoothPoints (localSystems (pointScheme k) (Prestack.point k)) :
          SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge y.1 ((dgPointsMap (ObjectProperty.homMk (mappingFibration.postcomp
          (schemeDeRham (pointScheme k)).obj f.hom) :
            localSystems (pointScheme k) (Prestack.point k) ⟶ localSystems (pointScheme k) Z)).app
              _ y'.1))
        (φ : (algebraOf ((smoothPoints.algebra (localSystems (pointScheme k) Z)).app _ y)).1 ⟶
          (algebraOf ((smoothPoints.algebra
            (localSystems (pointScheme k) (Prestack.point k))).app _ y')).1),
        (algebraEdge φ).edge =
            (dgPoints.algebra (localSystems (pointScheme k) Z)).app _ e.edge ∧
          ¬ Function.Surjective (DG.tangentClassMap φ) := by
  have := animatedAlgebras.quasicategory k
  let X := pointScheme k
  let R : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨Koszul.algebra (0 : Fin 1 → MvPolynomial (Fin 0) k), DG.isSemifree_koszul 0⟩
  obtain ⟨φ, -⟩ : ∃ φ : R.1 ⟶ (groundSemifree k).1, _ :=
    Koszul.exists_hom 0 (fun i => i.elim0) 0 (fun _ => zero_mem _) fun _ => by simp
  let A := (toAnimated k).app _ (algebraVertex R)
  let a : SSet.Edge A (groundAnimated k) := (algebraEdge φ).map (toAnimated k)
  let Z := Prestack.Spec A
  obtain ⟨e₀, hsrc, hprj, -⟩ := (SSet.leftFibrations.isCoCartesianFibration Z.property).2
    (Prestack.Spec.identityPoint A) a.edge (a.src_eq.trans (Prestack.Spec.proj_identityPoint A).symm)
  let u₀ := Z.points.δ 0 e₀
  have hu₀ : Z.proj.app _ u₀ = groundAnimated k := by
    refine (SSet.δ_naturality_apply Z.proj 0 e₀).trans ?_
    rw [hprj, a.tgt_eq]
  obtain ⟨f, hf⟩ := exists_hom_point u₀ hu₀
  have : SSet.InnerFibration Z.proj := Z.property.innerFibration
  have : SSet.Quasicategory Z.points := SSet.quasicategory_of_innerFibration Z.proj
  let Y := localSystems X Z
  have : SSet.InnerFibration Y.proj := Y.property.innerFibration
  have : SSet.Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  -- the smooth point of the identity of `R`
  obtain ⟨τ, -, hτ', hτe⟩ := exists_section_pointValue k Z
  let z : Y.points _⦋0⦌ := τ.left.app _ (Prestack.Spec.identityPoint A)
  have hz : Y.proj.app _ z = A :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w τ) (op ⦋0⦌)) _).trans
      (Prestack.Spec.proj_identityPoint A)
  have hi : IsStronglyInitial z :=
    hτe.isStronglyInitial_app (InfinityCat.HomInitial.isStronglyInitial_identity A)
  let y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨⟨(z, algebraVertex R), hz⟩, Prestack.mem_smoothPoints_of_isSmoothPoint
      (Prestack.isSmoothPoint_of_isHomInitial Y hi.isHomInitial)⟩
  -- the smooth point of the trivial group
  let Y' := localSystems X (Prestack.point k)
  have : SSet.InnerFibration Y'.proj := Y'.property.innerFibration
  have : SSet.Quasicategory Y'.points := SSet.quasicategory_of_innerFibration Y'.proj
  obtain ⟨σ, -, -, hσe⟩ := exists_section_pointValue k (Prestack.point k)
  let z' : Y'.points _⦋0⦌ := σ.left.app _ (groundAnimated k)
  have hz' : Y'.proj.app _ z' = groundAnimated k :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w σ) (op ⦋0⦌)) _
  let y' : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌ :=
    ⟨⟨(z', algebraVertex (groundSemifree k)), hz'⟩, Prestack.mem_smoothPoints_of_isSmoothPoint
      (Prestack.isSmoothPoint_of_isHomInitial Y'
        (hσe.isStronglyInitial_app (isStronglyInitial_toAnimated_ground k)).isHomInitial)⟩
  let w : Y.points _⦋0⦌ :=
    (mappingFibration.postcomp (schemeDeRham X).obj f.hom).left.app _ z'
  -- the value of the image of the smooth point is the augmentation
  have hw : (pointValue k Z).left.app _ w = u₀ :=
    (app_app_eq_of_square_comp (postcomp_pointValue f) z').trans ((congrArg (f.hom.left.app _)
      ((hom_app_left (pointValue k (Prestack.point k)) z').trans hz')).trans hf)
  -- the edge of the identity point to it, over the augmentation
  obtain ⟨E, hE⟩ := exists_edge_of_value hτ' (w := w) (SSet.Edge.mk e₀ hsrc hw.symm)
  have hmem : Y.proj.app _ E.edge = (toAnimated k).app _ (algebraEdge φ).edge := hE.trans hprj
  exact ⟨Z, f, finiteType_isQuasiSmooth_of_isStronglyInitial (y := y.1) hi
    (inferInstanceAs (Algebra.FiniteType k R.1.zeroHomology)) (DG.isPerfectOfTorAmplitude_koszul 0),
    y, y', SSet.Edge.mk ⟨(E.edge, (algebraEdge φ).edge), hmem⟩
      (Subtype.ext (Prod.ext E.src_eq (algebraEdge φ).src_eq))
      (Subtype.ext (Prod.ext E.tgt_eq (algebraEdge φ).tgt_eq)), φ, rfl,
    not_surjective_tangentClassMap k φ⟩

end LanglandsTheory

end
