/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SU2Torus
import Canon.Lemmas.KTheory.Transgression.CircleClassifying
import Canon.Lemmas.Khovanov.Equivariant.ProjectiveLine

/-!
# The level one of `SU(2)`

Minus the second Chern class of the standard representation of `SU(2)` is the level one: on the
circle of the diagonal matrices `diag (z, z⁻¹)` it restricts to `c²`, for a generator `c` of
`H²(BU(1); ℤ)`.  The circle fixes a line of the plane, so the class can be computed on the Borel
construction of the projective line, where it is a product of two Euler classes.

## Main results

* `Supplements.SpecialUnitaryLevel.exists_map_milnorJoin`: the map to the classifying space of the
  unitary group.
* `Supplements.SpecialUnitaryLevel.toMatrix_diagonal`: the circle of the coroot.
* `Supplements.SpecialUnitaryLevel.map_neg_chernTwo`: the restriction to this circle.
-/

noncomputable section

open AlgebraicTopology Bundle KhovanovB KTheory KTheory.SU2Torus MulAction OpenCochains Set
  StableMappingClass.Recon TopGSpace Topology
open scoped LinearAlgebra.Projectivization

namespace Supplements.SpecialUnitaryLevel

attribute [local instance] GVectorBundle.lineQuotientTopology GVectorBundle.lineQuotientAction

/-- The unitary group of the plane. -/
abbrev U₂ : Type :=
  Matrix.unitaryGroup (Fin 2) ℂ

/-- The Euler class of a line bundle pulls back to zero along the projection of a map that avoids
the zero section. -/
theorem map_euler_eq_zero {B W Y : Type} [TopologicalSpace B] [TopologicalSpace W]
    [TopologicalSpace Y] {q : C(W, B)} {D : Set W} (A : LineAtlas q D) (t : C(Y, W))
    (ht : ∀ y, t y ∈ D) : singularCohomologyB.map ℤ ℤ 2 (q.comp t) (A.euler ℤ) = 0 := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (A.thomClass ℤ)
  have e : t = ((ContinuousMap.id W).restrict D).comp ⟨fun y => ⟨t y, ht y⟩, by fun_prop⟩ := rfl
  rw [← A.eulerClass_zeroSection η hη, eulerClass, ← singularCohomologyB.map_map,
    map_map_section A.zeroSection_comp_homotopic, e, ← singularCohomologyB.map_map,
    map_restrict_absoluteClass, map_zero]

/-- The line of the second coordinate. -/
def pole : ℙ ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ ![0, 1] fun h => one_ne_zero (congrFun h 1)

/-- The action of a diagonal matrix. -/
theorem diagHom_smul (z : Circle) (v : Fin 2 → ℂ) :
    diagHom z • v = ![(z : ℂ) * v 0, ((z⁻¹ : Circle) : ℂ) * v 1] := by
  show (Matrix.diagonal ![(z : ℂ), ((z⁻¹ : Circle) : ℂ)]).mulVec v = _
  funext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- The diagonal matrices fix the line. -/
theorem diagHom_smul_pole (z : Circle) : diagHom z • pole = pole := by
  rw [pole, Projectivization.smul_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨((z⁻¹ : Circle) : ℂ), ?_⟩
  rw [diagHom_smul]
  funext i
  fin_cases i <;> simp

/-- The determinant of the diagonal matrices is one. -/
theorem det_diagHom (z : Circle) : (diagHom z : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  show (Matrix.diagonal ![(z : ℂ), ((z⁻¹ : Circle) : ℂ)]).det = 1
  simp

/-- The vector one in the fibre of the determinant over the line. -/
def detPole : TotalSpace ℂ (detBundle (ℙ ℂ (Fin 2 → ℂ))).Fiber :=
  ⟨pole, fun _ => 1⟩

/-- The diagonal matrices fix the vector. -/
theorem diagHom_smul_detPole (z : Circle) : diagHom z • detPole = detPole := by
  refine (congrArg₂ (fun x (v : Fin 1 → ℂ) =>
    (⟨x, v⟩ : TotalSpace ℂ (detBundle (ℙ ℂ (Fin 2 → ℂ))).Fiber)) (diagHom_smul_pole z) ?_ :)
  show algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ)) (diagHom z : Matrix (Fin 2) (Fin 2) ℂ).det _ = _
  rw [det_diagHom, map_one]
  rfl

/-- The multiples of the first coordinate vector, modulo the line. -/
def quotientPole (a : ℂ) : TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber :=
  GVectorBundle.quotientPoint (pole, ![a, 0])

/-- The class of the first coordinate vector, modulo the line, is not zero. -/
theorem quotientMk_ne_zero : (Submodule.Quotient.mk ![1, 0] :
    (GVectorBundle.tautologicalQuotient 1).Fiber pole) ≠ 0 := fun h => by
  have h' : ![(1 : ℂ), 0] ∈ pole.submodule := (Submodule.Quotient.mk_eq_zero _).1 h
  rw [pole, Projectivization.submodule_mk, Submodule.mem_span_singleton] at h'
  obtain ⟨c, hc⟩ := h'
  simpa using congrFun hc 0

/-- The multiples of the vector are the multiples of its class. -/
theorem quotientPole_eq (a : ℂ) : quotientPole a = ⟨pole, a • (Submodule.Quotient.mk ![1, 0] :
    (GVectorBundle.tautologicalQuotient 1).Fiber pole)⟩ := by
  refine congrArg (TotalSpace.mk pole) ((Submodule.Quotient.eq _).2 ?_)
  simp

/-- The circle acts on the quotient by the standard character. -/
theorem diagHom_smul_quotientPole (z : Circle) (a : ℂ) :
    diagHom z • quotientPole a = quotientPole (z * a) := by
  show GVectorBundle.quotientPoint (diagHom z • pole, diagHom z • ![a, 0]) = _
  rw [diagHom_smul_pole, diagHom_smul]
  simp [quotientPole]

section Sphere

open CircleUniversalSphere BorelChart

variable (f : C(CircleUniversalSphere.Point, MilnorJoin.Point U₂))
  (hf : ∀ (z : Circle) x, f (z • x) = diagHom z • f x)

/-- An equivariant map of the infinite sphere to `EU(2)` and a point fixed by the circle give a map
of the classifying space of the circle to the Borel construction. -/
def overPoint {X : Type} [TopologicalSpace X] [MulAction U₂ X] (p : X)
    (hp : ∀ z, diagHom z • p = p) : C(CircleClassifying.SphereOrbits, borelSpace U₂ X) where
  toFun := Quotient.lift (fun x => BorelConstruction.mk (f x) p) fun x y ⟨z, hz⟩ => by
    rw [← hz]
    refine Eq.trans ?_ (mk_smul_smul (diagHom z.1) (f y) p)
    rw [hp, ← hf]
    rfl
  continuous_toFun :=
    (continuous_mk.comp (f.continuous.prodMk continuous_const)).quotient_lift _

/-- The map of the line bundle of the standard character to the quotient bundle. -/
def lineMap : C(CharacterLine (⊤ : Subgroup Circle) character CircleUniversalSphere.Point,
    borelSpace U₂ (TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber)) where
  toFun := Quotient.lift (fun x => BorelConstruction.mk (f x.1) (quotientPole x.2))
    fun x y ⟨z, hz, hz'⟩ => by
      rw [← hz, ← hz']
      refine Eq.trans ?_ (mk_smul_smul (diagHom z.1) (f y.1) _)
      rw [diagHom_smul_quotientPole, ← hf]
      rfl
  continuous_toFun := by
    refine (continuous_mk.comp ((f.continuous.comp continuous_fst).prodMk ?_)).quotient_lift _
    exact GVectorBundle.isOpenQuotientMap_quotientPoint.continuous.comp
      (continuous_const.prodMk (by fun_prop))

/-- The determinant is trivial on the circle. -/
theorem map_overPoint_detEuler :
    singularCohomologyB.map ℤ ℤ 2 (overPoint f hf pole diagHom_smul_pole)
      (detEuler (ℙ ℂ (Fin 2 → ℂ))) = 0 := by
  have h := map_euler_eq_zero (detCover (ℙ ℂ (Fin 2 → ℂ))).borelAtlas
    (overPoint f hf detPole diagHom_smul_detPole) (Quotient.ind fun x =>
      ⟨(f x, detPole), ⟨trivial, fun h => one_ne_zero (congrFun h 0)⟩, rfl⟩)
  refine Eq.trans (congrArg (singularCohomologyB.map ℤ ℤ 2 · _) ?_) h
  exact ContinuousMap.ext (Quotient.ind fun x => rfl)

/-- The quotient bundle restricts to the line bundle of the standard character. -/
theorem map_overPoint_quotientEuler :
    singularCohomologyB.map ℤ ℤ 2 (overPoint f hf pole diagHom_smul_pole) quotientEuler =
      frame.euler ℤ := by
  refine LineAtlas.map_euler (A := quotientCover.borelAtlas) (A' := frame.lineAtlas)
    (F := lineMap f hf) ?_ ?_ ?_
  · rintro i ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    obtain ⟨n, y, a, ha, h⟩ := quotientCover.exists_borelFibre_smul (f x) quotientMk_ne_zero
    refine ⟨n, y, a * frame.toFun i x,
      mul_ne_zero ha (frame.ne_zero i x (frame.mem_base_iff.1 hu)), ContinuousMap.ext fun z => ?_⟩
    refine (congrArg (lineMap f hf) (frame.chartFun_toOrbitSpace hu z)).trans ?_
    refine (congrArg (BorelConstruction.mk (f x)) (quotientPole_eq _)).trans ((h _).trans ?_)
    refine congrArg (quotientCover.borelAtlas.fibre n y) ?_
    show a * (z * frame.toFun i x) = a * frame.toFun i x * z
    ring
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨(f a.1, quotientPole a.2), ⟨trivial, ?_⟩, rfl⟩
    rw [quotientPole_eq]
    exact smul_ne_zero ha quotientMk_ne_zero
  · ext w
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective w
    rfl

/-- The second Chern class restricts to minus the square of the Euler class. -/
theorem map_overPoint_chernTwo :
    singularCohomologyB.map ℤ ℤ 4
      ((KhovanovB.borelProjection (ℙ ℂ (Fin 2 → ℂ))).comp (overPoint f hf pole diagHom_smul_pole))
      chernTwo = -cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) (frame.euler ℤ)
        (frame.euler ℤ) := by
  rw [← singularCohomologyB.map_map, map_borelProjection_chernTwo_eq_cup,
    map_borelProjection_chernOne, ← map_overPoint_quotientEuler f hf]
  refine (singularCohomologyB.map_cupProductB _ _ _).trans ?_
  rw [map_sub, map_overPoint_detEuler, zero_sub, ← neg_one_zsmul, CircleClassifying.zsmul_cup,
    neg_one_zsmul]

end Sphere

/-- On the classifying space of the circle of the diagonal matrices, the second Chern class of the
standard representation restricts to minus the square of a generator. -/
theorem map_chernTwo {E : TopGSpace Circle} (hE : IsUniversalFree Circle E)
    {f : C(E.obj.V, MilnorJoin.Point U₂)} (hf : ∀ z x, f ((E.obj.ρ z).hom x) = diagHom z • f x)
    {g : C(Action.orbitSpace.obj E.obj, MilnorJoin.Base U₂)}
    (hg : ∀ x, g (Action.orbitProjection E.obj x) = MilnorJoin.proj U₂ (f x))
    {c₁ : singularCohomologyB ℤ (MilnorJoin.Base U₂) ℤ 2}
    {c₂ : singularCohomologyB ℤ (MilnorJoin.Base U₂) ℤ 4} (h : IsUnitaryChernClasses c₁ c₂)
    {c : singularCohomologyB ℤ (Action.orbitSpace.obj E.obj) ℤ 2} (hc : ∀ a, ∃ i : ℤ, a = i • c) :
    singularCohomologyB.map ℤ ℤ 4 g c₂ =
      -cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) c c := by
  obtain ⟨-, rfl⟩ := (isUnitaryChernClasses_iff _ _).1 h
  have := hE.2
  obtain ⟨j⟩ := CircleUniversalSphere.isUniversalFree.1.nonempty_hom E
  have hj (n : ℕ) : Function.Bijective
      (singularCohomologyB.map ℤ ℤ n (Action.orbitSpace.map j.hom).hom) :=
    CircleClassifying.bijective_map CircleUniversalSphere.isUniversalFree hE (f := j.hom.hom.hom)
      (fun z x => Action.hom_apply_smul j z x) (fun x => rfl) n
  have h₀ := map_overPoint_chernTwo (f.comp j.hom.hom.hom) fun z x =>
    (congrArg f (Action.hom_apply_smul j z x)).trans (hf z _)
  have hB : ∀ a, ∃ m : ℤ, a = m • CircleUniversalSphere.chern := fun a => by
    obtain ⟨b, rfl⟩ := (CircleClassifying.bijective_map_orbitMap 2).2 a
    obtain ⟨m, rfl⟩ := CircleClassifying.exists_eq_zsmul_euler b
    exact ⟨m, map_zsmul _ _ _⟩
  have hC : ∀ a, ∃ m : ℤ, a =
      m • singularCohomologyB.map ℤ ℤ 2 (Action.orbitSpace.map j.hom).hom c := fun a => by
    obtain ⟨b, rfl⟩ := (hj 2).2 a
    obtain ⟨m, rfl⟩ := hc b
    exact ⟨m, map_zsmul _ _ _⟩
  refine (hj 4).1 ?_
  rw [map_neg]
  refine Eq.trans ?_ (congrArg Neg.neg (((singularCohomologyB.map_cupProductB _ _ _).trans
    (CircleClassifying.cup_self_eq CircleUniversalSphere.isUniversalFree hC hB)).symm))
  rw [CircleUniversalSphere.chern, ← singularCohomologyB.map_cupProductB, ← map_neg]
  refine Eq.trans ?_ (congrArg _ h₀)
  rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
  exact congrArg (singularCohomologyB.map ℤ ℤ 4 · _)
    (ContinuousMap.ext (Quot.ind fun x => hg (j.hom.hom x)))

/-- A continuous homomorphism from `G` to `U` gives an equivariant map of a free `G`-space to
Milnor's join of `U`, and a map between the spaces of orbits. -/
theorem exists_map_milnorJoin {G U : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] (φ : G →* U) (hφ : Continuous φ)
    {E : TopGSpace G} (hE : IsFreeCellComplex G E) :
    ∃ (j : C(E.obj.V, MilnorJoin.Point U))
      (j' : C(Action.orbitSpace.obj E.obj, MilnorJoin.Base U)),
      (∀ g x, j ((E.obj.ρ g).hom x) = φ g • j x) ∧
        ∀ x, j' (Action.orbitProjection E.obj x) = MilnorJoin.proj U (j x) := by
  let J : TopGSpace G :=
    ⟨{  V := TopCat.of (MilnorJoin.Point U)
        ρ :=
          { toFun g := TopCat.ofHom ⟨fun x => φ g • x, continuous_const_smul (φ g)⟩
            map_one' := TopCat.ext fun x : MilnorJoin.Point U => by
              show φ 1 • x = x
              rw [map_one, one_smul]
            map_mul' g h := TopCat.ext fun x : MilnorJoin.Point U => by
              show φ (g * h) • x = φ g • φ h • x
              rw [map_mul, mul_smul] } },
      show Continuous fun p : G × MilnorJoin.Point U => φ p.1 • p.2 from
        (hφ.comp continuous_fst).smul continuous_snd⟩
  have : ContractibleSpace J.obj.V := inferInstanceAs (ContractibleSpace (MilnorJoin.Point U))
  obtain ⟨f⟩ := hE.nonempty_hom J
  have hf : ∀ g x, f.hom.hom.hom ((E.obj.ρ g).hom x) = φ g • f.hom.hom.hom x := fun g x =>
    Action.hom_apply_smul f g x
  refine ⟨f.hom.hom.hom, ⟨Quot.lift (fun x => MilnorJoin.proj U (f.hom.hom.hom x)) ?_, ?_⟩, hf,
    fun x => rfl⟩
  · rintro x _ ⟨g, rfl⟩
    exact (MilnorJoin.proj_eq_proj_iff.2 ⟨φ g, (hf g x).symm⟩).symm
  · exact continuous_quot_lift _ (MilnorJoin.continuous_proj.comp f.hom.hom.hom.continuous)

/-- The circle of the diagonal matrices of `SU(2)`. -/
def diagonal : Circle →* su :=
  diagHom.codRestrict su det_diagHom

open LieAlgebra LieAlgebra.IsKilling SpecialLinear Sl2Chevalley in
open scoped Matrix.Norms.L2Operator in
/-- The circle of the diagonal matrices is that of the coroot. -/
theorem toMatrix_diagonal (t : ℝ) (x : Σ _ : Fin 1, Fin 1) :
    toMatrix su (diagonal (Circle.exp t)) = NormedSpace.exp ((t * Complex.I : ℂ) •
      incl ((rootSystem (cartan ℂ)).coroot (numbering x : (cartan ℂ).root) : cartan ℂ)) := by
  have h : (t * Complex.I : ℂ) • incl (hCartan ℂ : cartan ℂ) =
      Matrix.diagonal ![t * Complex.I, -(t * Complex.I)] := by
    show (t * Complex.I : ℂ) • (h ℂ).val = _
    ext i l
    fin_cases i <;> fin_cases l <;> simp [h, val_singleSubSingle]
  rw [coroot_numbering, h, Matrix.exp_diagonal]
  show Matrix.diagonal ![(Circle.exp t : ℂ), ((Circle.exp t)⁻¹ : Circle)] = _
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  fin_cases i <;> simp [Circle.coe_exp, Complex.exp_neg]

/-- **Minus the second Chern class of the standard representation is the level one of `SU(2)`**: on
the circle of the coroot it is the square of a generator. -/
theorem map_neg_chernTwo {EG : TopGSpace su} {j : C(EG.obj.V, MilnorJoin.Point U₂)}
    {j' : C(Action.orbitSpace.obj EG.obj, MilnorJoin.Base U₂)}
    (hj : ∀ g x, j ((EG.obj.ρ g).hom x) = (g : U₂) • j x)
    (hj' : ∀ x, j' (Action.orbitProjection EG.obj x) = MilnorJoin.proj U₂ (j x))
    {c₁ : singularCohomologyB ℤ (MilnorJoin.Base U₂) ℤ 2}
    {c₂ : singularCohomologyB ℤ (MilnorJoin.Base U₂) ℤ 4} (h : IsUnitaryChernClasses c₁ c₂)
    {EU : TopGSpace Circle} (hEU : IsUniversalFree Circle EU) {f : C(EU.obj.V, EG.obj.V)}
    {g : C(Action.orbitSpace.obj EU.obj, Action.orbitSpace.obj EG.obj)}
    (hf : ∀ z x, f ((EU.obj.ρ z).hom x) = (EG.obj.ρ (diagonal z)).hom (f x))
    (hg : ∀ x, g (Action.orbitProjection EU.obj x) = Action.orbitProjection EG.obj (f x))
    {c : singularCohomologyB ℤ (Action.orbitSpace.obj EU.obj) ℤ 2}
    (hc : ∀ a, ∃ i : ℤ, a = i • c) :
    singularCohomologyB.map ℤ ℤ 4 g (singularCohomologyB.map ℤ ℤ 4 j' (-c₂)) =
      cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) c c := by
  rw [singularCohomologyB.map_map, map_neg, neg_eq_iff_eq_neg]
  exact map_chernTwo hEU (f := j.comp f) (fun z x => (congrArg j (hf z x)).trans (hj _ _))
    (fun x => (congrArg j' (hg x)).trans (hj' _)) h hc

end Supplements.SpecialUnitaryLevel
