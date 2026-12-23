/-
Locally trivial maps with a sphere as fibre, and the local form of a global angular cochain.
-/
import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.OpenCochains.CupHom
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Lemmas.SingularCohomology.SphereTorusStep

/-!
# Sphere fibrations by charts

A countable atlas of charts `U × S ≃ p⁻¹(U)` of a map `p : E → B`.  A cochain `ψ` of degree `d`
of `E` whose coboundary is pulled back from a cocycle `ε` of `B` and whose restriction to each
fibre represents the class `w` is a global angular cochain, and `ε` its Euler cocycle.  Here
`d = 2`.  Over a part `V` of a chart domain such a cochain is, up to a pulled back cochain and a
coboundary, the class `w` of the second factor.

## Main definitions

* `FurtherTheory.SphereAtlas p S`: the atlas.
* `FurtherTheory.SphereAtlas.IsAngular`: the global angular cochains of degree two.

## Main results

* `FurtherTheory.SphereAtlas.IsAngular.exists_local_form`: the local form.
-/

open AlgebraicTopology Set OpenCochains

noncomputable section

namespace FurtherTheory

/-- An atlas of charts `U × S ≃ p⁻¹(U)` over `B`. -/
structure SphereAtlas {B E : Type} [TopologicalSpace B] [TopologicalSpace E] (p : C(E, B))
    (S : Type) [TopologicalSpace S] where
  /-- The domains of the charts. -/
  U : ℕ → Set B
  isOpen : ∀ i, IsOpen (U i)
  cover : ⋃ i, U i = univ
  /-- The charts. -/
  chart : ∀ i, ↥(U i) × S ≃ₜ ↥(p ⁻¹' U i)
  proj_chart : ∀ i z, p (chart i z).1 = z.1.1

variable {B E S : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace S]

/-- A degree zero class with value `1` at every point is the unit class. -/
theorem eq_one_of_forall_const {β : singularCohomologyB ℤ B ℤ 0}
    (h : ∀ b, singularCohomologyB.map ℤ ℤ 0 (ContinuousMap.const PUnit.{1} b) β =
      GradedMonoid.GOne.one) : β = GradedMonoid.GOne.one := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq β
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  obtain ⟨b, rfl⟩ := SingularSimplex.exists_vertexAt σ
  have hb := mem_singularCoboundaries_zero_iff.1
    (singularCohomologyB.mk_eq_mk_iff.1 ((singularCohomologyB.map_mk ℤ ℤ 0 _ φ).symm.trans (h b)))
  exact sub_eq_zero.1 (congrFun hb (SingularSimplex.vertexAt PUnit.unit))

/-- Pulled back cochains pull back along a composite. -/
theorem cochainMap_map {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (φ : singularCochain Z ℤ n) :
    singularCochainMap ℤ ℤ n f (singularCochainMap ℤ ℤ n g φ) =
      singularCochainMap ℤ ℤ n (g.comp f) φ := by
  rw [singularCochainMap_comp]
  rfl

/-- The unit class is a left unit for classes of degree two. -/
theorem one_cup_two {X : Type} [TopologicalSpace X] (a : singularCohomologyB ℤ X ℤ 2) :
    (cupProductB (LinearMap.mul ℤ ℤ) (GradedMonoid.GOne.one : singularCohomologyB ℤ X ℤ 0) a :
      singularCohomologyB ℤ X ℤ 2) = a := by
  have h1 := (DirectSum.of_mul_of (A := fun j => singularCohomologyB ℤ X ℤ j)
    (GradedMonoid.GOne.one : singularCohomologyB ℤ X ℤ 0) a).symm
  have h2 : (1 : DirectSum ℕ fun j => singularCohomologyB ℤ X ℤ j) *
      DirectSum.of (fun j => singularCohomologyB ℤ X ℤ j) 2 a =
      DirectSum.of (fun j => singularCohomologyB ℤ X ℤ j) 2 a := one_mul _
  exact DirectSum.of_injective (β := fun j => singularCohomologyB ℤ X ℤ j) 2 (h1.trans h2)

/-- Cup products commute with integral multiples in the first factor. -/
theorem cup_zsmul_left {X : Type} [TopologicalSpace X] {m n : ℕ} (k : ℤ)
    (a : singularCohomologyB ℤ X ℤ m) (b : singularCohomologyB ℤ X ℤ n) :
    cupProductB (LinearMap.mul ℤ ℤ) (k • a) b = k • cupProductB (LinearMap.mul ℤ ℤ) a b :=
  map_zsmul (AddMonoidHom.mk' (fun x => cupProductB (LinearMap.mul ℤ ℤ) x b)
    fun x y => by rw [map_add, LinearMap.add_apply]) k a

/-- A map preserves the unit class. -/
theorem map_one_class {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    singularCohomologyB.map ℤ ℤ 0 f (GradedMonoid.GOne.one : singularCohomologyB ℤ Y ℤ 0) =
      (GradedMonoid.GOne.one : singularCohomologyB ℤ X ℤ 0) :=
  rfl

/-- The class of a cocycle does not depend on the proof. -/
theorem classOf_congr {X : Type} [TopologicalSpace X] {n : ℕ} {φ φ' : singularCochain X ℤ n}
    (e : φ = φ') {h : φ ∈ singularCocyclesB ℤ X ℤ n} {h' : φ' ∈ singularCocyclesB ℤ X ℤ n} :
    (Submodule.Quotient.mk ⟨φ, h⟩ : singularCohomologyB ℤ X ℤ n) =
      Submodule.Quotient.mk ⟨φ', h'⟩ := by
  subst e
  rfl

/-- The pull-back of the class of a cocycle is the class of its pull-back. -/
theorem map_classOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} (f : C(X, Y))
    {φ : singularCochain Y ℤ n} (h : φ ∈ singularCocyclesB ℤ Y ℤ n) {φ' : singularCochain X ℤ n}
    (e : singularCochainMap ℤ ℤ n f φ = φ') (h' : φ' ∈ singularCocyclesB ℤ X ℤ n) :
    singularCohomologyB.map ℤ ℤ n f (Submodule.Quotient.mk ⟨φ, h⟩) =
      Submodule.Quotient.mk ⟨φ', h'⟩ := by
  subst e
  rfl

/-- The class of a cocycle that differs from another by a cocycle is the sum of the classes. -/
theorem classOf_sub {X : Type} [TopologicalSpace X] {n : ℕ} {φ φ' : singularCochain X ℤ n}
    (h : φ - φ' ∈ singularCocyclesB ℤ X ℤ n) (h₁ : φ ∈ singularCocyclesB ℤ X ℤ n)
    (h₂ : φ' ∈ singularCocyclesB ℤ X ℤ n) :
    (Submodule.Quotient.mk ⟨φ - φ', h⟩ : singularCohomologyB ℤ X ℤ n) =
      Submodule.Quotient.mk ⟨φ, h₁⟩ - Submodule.Quotient.mk ⟨φ', h₂⟩ :=
  rfl

namespace SphereAtlas

variable {p : C(E, B)} (A : SphereAtlas p S)

/-- The fibre at a point, in a chart. -/
def fibre (i : ℕ) (x : ↥(A.U i)) : C(S, E) :=
  ⟨fun s => (A.chart i (x, s)).1, by fun_prop⟩

/-- A global angular cochain of degree two with Euler cocycle `ε`, for the class `w` of the
fibre. -/
structure IsAngular (w : singularCohomologyB ℤ S ℤ 2) (ψ : singularCochain E ℤ 2)
    (ε : singularCochain B ℤ 3) : Prop where
  closed : singularCoboundary ℤ B ℤ 3 ε = 0
  coboundary : singularCoboundary ℤ E ℤ 2 ψ = singularCochainMap ℤ ℤ 3 p ε
  restrict : ∀ i x, ∃ h : singularCochainMap ℤ ℤ 2 (A.fibre i x) ψ ∈ singularCocyclesB ℤ S ℤ 2,
    (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℤ S ℤ 2) = w

section Part

variable {V : Set B} {i : ℕ} (hV : V ⊆ A.U i)

/-- A chart on a part of its domain. -/
def chartMap : C(↥V × S, E) :=
  ⟨fun z => (A.chart i (⟨z.1.1, hV z.1.2⟩, z.2)).1, by fun_prop⟩

/-- A chart lies over its part. -/
theorem comp_chartMap : p.comp (A.chartMap hV) = (subsetInclusion V).comp ContinuousMap.fst :=
  ContinuousMap.ext fun _ => A.proj_chart i _

/-- A chart lands over its part. -/
theorem chartMap_mem (z : ↥V × S) : A.chartMap hV z ∈ p ⁻¹' V := by
  change p (A.chart i (⟨z.1.1, hV z.1.2⟩, z.2)).1 ∈ V
  rw [A.proj_chart]
  exact z.1.2

/-- Pull-back of a pulled back cochain to a chart. -/
theorem chartMap_pullback {n : ℕ} (φ : singularCochain B ℤ n) :
    singularCochainMap ℤ ℤ n (A.chartMap hV) (singularCochainMap ℤ ℤ n p φ) =
      singularCochainMap ℤ ℤ n (prodProjFst ↥V S)
        (singularCochainMap ℤ ℤ n (subsetInclusion V) φ) := by
  rw [cochainMap_map, cochainMap_map, comp_chartMap]

/-- The inverse of a chart over a part. -/
def chartInv : C(↥(p ⁻¹' V), ↥V × S) where
  toFun y := (⟨p y.1, y.2⟩, ((A.chart i).symm ⟨y.1, hV y.2⟩).2)
  continuous_toFun := by fun_prop

/-- A chart composed with its inverse. -/
theorem chartMap_comp_chartInv :
    (A.chartMap hV).comp (A.chartInv hV) = subsetInclusion (p ⁻¹' V) := by
  ext y
  change (A.chart i (⟨p y.1, hV y.2⟩, ((A.chart i).symm ⟨y.1, hV y.2⟩).2)).1 = y.1
  have e := A.proj_chart i ((A.chart i).symm ⟨y.1, hV y.2⟩)
  rw [Homeomorph.apply_symm_apply] at e
  rw [show ((⟨p y.1, hV y.2⟩, ((A.chart i).symm ⟨y.1, hV y.2⟩).2) : ↥(A.U i) × S) =
    (A.chart i).symm ⟨y.1, hV y.2⟩ from Prod.ext (Subtype.ext e) rfl, Homeomorph.apply_symm_apply]

/-- A cochain vanishes over a part exactly when it is zero in the chart. -/
theorem isVanishingOn_preimage_iff {n : ℕ} (φ : singularCochain E ℤ n) :
    IsVanishingOn φ (p ⁻¹' V) ↔ singularCochainMap ℤ ℤ n (A.chartMap hV) φ = 0 := by
  rw [isVanishingOn_iff_comp_singularSimplexMap]
  constructor
  · intro h
    let c : C(↥V × S, ↥(p ⁻¹' V)) :=
      ⟨fun z => ⟨A.chartMap hV z, A.chartMap_mem hV z⟩,
        by fun_prop⟩
    rw [show A.chartMap hV = (subsetInclusion (p ⁻¹' V)).comp c from rfl, singularCochainMap_comp,
      LinearMap.comp_apply,
      show singularCochainMap ℤ ℤ n (subsetInclusion (p ⁻¹' V)) φ = 0 from funext h, map_zero]
  · intro h τ
    have e := congrArg (singularCochainMap ℤ ℤ n (A.chartInv hV)) h
    rw [cochainMap_map, chartMap_comp_chartInv, map_zero] at e
    exact congrFun e τ

/-- Every cochain of a chart extends to the whole space. -/
theorem exists_extension {n : ℕ} (χ : singularCochain (↥V × S) ℤ n) :
    ∃ φ, singularCochainMap ℤ ℤ n (A.chartMap hV) φ = χ := by
  let c : C(↥V × S, ↥(p ⁻¹' V)) :=
    ⟨fun z => ⟨A.chartMap hV z, A.chartMap_mem hV z⟩,
      by fun_prop⟩
  have hc : (A.chartInv hV).comp c = ContinuousMap.id _ := by
    ext z
    · exact A.proj_chart i _
    · change ((A.chart i).symm (A.chart i (⟨z.1.1, hV z.1.2⟩, z.2))).2 = z.2
      rw [Homeomorph.symm_apply_apply]
  refine ⟨extendByZero (p ⁻¹' V) (singularCochainMap ℤ ℤ n (A.chartInv hV) χ), ?_⟩
  rw [show A.chartMap hV = (subsetInclusion (p ⁻¹' V)).comp c from rfl, singularCochainMap_comp,
    LinearMap.comp_apply,
    show singularCochainMap ℤ ℤ n (subsetInclusion (p ⁻¹' V))
        (extendByZero (p ⁻¹' V) (singularCochainMap ℤ ℤ n (A.chartInv hV) χ)) =
      singularCochainMap ℤ ℤ n (A.chartInv hV) χ from
      funext fun τ => extendByZero_singularSimplexMap _ τ,
    cochainMap_map, hc, singularCochainMap_id, LinearMap.id_apply]

/-- The fibre of a chart over a point of a part. -/
theorem chartMap_comp_prodMk (v : ↥V) :
    (A.chartMap hV).comp ((ContinuousMap.const S v).prodMk (ContinuousMap.id S)) =
      A.fibre i ⟨v.1, hV v.2⟩ :=
  rfl

variable {w : singularCohomologyB ℤ S ℤ 2} {e₀ : S} {ψ : singularCochain E ℤ 2}
  {ε : singularCochain B ℤ 3}

/-- The normalised part of an angular cochain restricts to `w` on a fibre. -/
theorem map_fibre_local (hw : IsSphereClass ℤ 2 w e₀) (hψ : A.IsAngular w ψ ε) (v : ↥V)
    {y : singularCochain ↥V ℤ 2}
    (hω : singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψ -
      singularCochainMap ℤ ℤ 2 (prodProjFst ↥V S) y ∈ singularCocyclesB ℤ (↥V × S) ℤ 2)
    (hy : y = singularCochainMap ℤ ℤ 2 (prodSection ↥V e₀)
      (singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψ)) :
    singularCohomologyB.map ℤ ℤ 2 ((ContinuousMap.const S v).prodMk (ContinuousMap.id S))
      (Submodule.Quotient.mk ⟨_, hω⟩) = w := by
  set f : C(S, ↥V × S) := (ContinuousMap.const S v).prodMk (ContinuousMap.id S) with hf
  have hpf : (prodProjFst ↥V S).comp f = ContinuousMap.const S v := rfl
  obtain ⟨hcyc, hcl⟩ := hψ.restrict i ⟨v.1, hV v.2⟩
  have e : singularCochainMap ℤ ℤ 2 f (singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψ -
        singularCochainMap ℤ ℤ 2 (prodProjFst ↥V S) y) =
      singularCochainMap ℤ ℤ 2 (A.fibre i ⟨v.1, hV v.2⟩) ψ -
        singularCochainMap ℤ ℤ 2 (ContinuousMap.const S v) y := by
    rw [map_sub, cochainMap_map, cochainMap_map, A.chartMap_comp_prodMk hV v, hpf]
  have hc0 : singularCochainMap ℤ ℤ 2 (ContinuousMap.const S v) y ∈
      singularCocyclesB ℤ S ℤ 2 := by
    have h1 := (singularCocycleMap ℤ ℤ 2 f ⟨_, hω⟩).2
    rw [coe_singularCocycleMap, e] at h1
    simpa using Submodule.sub_mem _ hcyc h1
  have e0 : singularCochainMap ℤ ℤ 2 (ContinuousMap.const S v) y =
      singularCochainMap ℤ ℤ 2 (ContinuousMap.const S e₀)
        (singularCochainMap ℤ ℤ 2 (A.fibre i ⟨v.1, hV v.2⟩) ψ) := by
    rw [hy, cochainMap_map, cochainMap_map, cochainMap_map]
    rfl
  have hc1 : (Submodule.Quotient.mk ⟨_, hc0⟩ : singularCohomologyB ℤ S ℤ 2) = 0 :=
    (map_classOf (ContinuousMap.const S e₀) hcyc e0.symm hc0).symm.trans
      ((congrArg (singularCohomologyB.map ℤ ℤ 2 (ContinuousMap.const S e₀)) hcl).trans
        (hw.map_point S))
  rw [map_classOf f hω e (Submodule.sub_mem _ hcyc hc0), classOf_sub _ hcyc hc0, hc1, hcl]
  exact sub_zero w

omit A hV in
/-- A sphere class times the unit of a space, pulled back to a product with a point. -/
theorem eq_one_of_smul_eq_self (hw : IsSphereClass ℤ 2 w e₀) {k : ℤ} (hk : k • w = w) :
    k • (GradedMonoid.GOne.one : singularCohomologyB ℤ PUnit.{1} ℤ 0) =
      GradedMonoid.GOne.one := by
  have e1 : cupProductB (LinearMap.mul ℤ ℤ)
      (singularCohomologyB.map ℤ ℤ 0 (prodProjFst PUnit.{1} S) GradedMonoid.GOne.one)
      (singularCohomologyB.map ℤ ℤ 2 (prodProjSnd PUnit.{1} S) w) =
        singularCohomologyB.map ℤ ℤ 2 (prodProjSnd PUnit.{1} S) w := by
    rw [map_one_class]
    exact one_cup_two _
  set β : singularCohomologyB ℤ PUnit.{1} ℤ 0 :=
    k • GradedMonoid.GOne.one - GradedMonoid.GOne.one with hβ
  have e2 : cupProductB (LinearMap.mul ℤ ℤ)
      (singularCohomologyB.map ℤ ℤ 0 (prodProjFst PUnit.{1} S) β)
      (singularCohomologyB.map ℤ ℤ 2 (prodProjSnd PUnit.{1} S) w) = 0 := by
    rw [hβ, map_sub, map_zsmul, map_sub, LinearMap.sub_apply, cup_zsmul_left, e1, ← map_zsmul, hk]
    exact sub_self _
  have h : β = 0 := hw.unique PUnit.{1} 0 0 β (by
    rw [map_zero, e2]
    exact add_zero _)
  exact sub_eq_zero.1 h

/-- **The local form of a global angular cochain.**  In a chart it is a pulled back cochain `y`,
with `δ y` the Euler cocycle, plus a cocycle of the class of the second factor. -/
theorem IsAngular.exists_local_form (hw : IsSphereClass ℤ 2 w e₀) (hψ : A.IsAngular w ψ ε) :
    ∃ (y : singularCochain ↥V ℤ 2)
      (h : singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψ -
          singularCochainMap ℤ ℤ 2 (prodProjFst ↥V S) y ∈ singularCocyclesB ℤ (↥V × S) ℤ 2),
      singularCoboundary ℤ ↥V ℤ 2 y = singularCochainMap ℤ ℤ 3 (subsetInclusion V) ε ∧
      (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℤ (↥V × S) ℤ 2) =
        singularCohomologyB.map ℤ ℤ 2 (prodProjSnd ↥V S) w := by
  have hdψ : singularCoboundary ℤ (↥V × S) ℤ 2 (singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψ) =
      singularCochainMap ℤ ℤ 3 (prodProjFst ↥V S)
        (singularCochainMap ℤ ℤ 3 (subsetInclusion V) ε) := by
    rw [← singularCochainMap_singularCoboundary, hψ.coboundary]
    exact A.chartMap_pullback hV ε
  have hps : (prodProjFst ↥V S).comp (prodSection ↥V e₀) = ContinuousMap.id _ := rfl
  set y := singularCochainMap ℤ ℤ 2 (prodSection ↥V e₀)
    (singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψ) with hy
  have hdy : singularCoboundary ℤ ↥V ℤ 2 y = singularCochainMap ℤ ℤ 3 (subsetInclusion V) ε := by
    rw [hy, ← singularCochainMap_singularCoboundary, hdψ, cochainMap_map, hps,
      singularCochainMap_id]
    rfl
  have hω : singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψ -
      singularCochainMap ℤ ℤ 2 (prodProjFst ↥V S) y ∈ singularCocyclesB ℤ (↥V × S) ℤ 2 := by
    rw [mem_singularCocycles_iff, map_sub, hdψ, ← singularCochainMap_singularCoboundary, hdy,
      sub_self]
  refine ⟨y, hω, hdy, ?_⟩
  set ω : singularCohomologyB ℤ (↥V × S) ℤ 2 := Submodule.Quotient.mk ⟨_, hω⟩ with hωdef
  obtain ⟨α, β, hαβ⟩ := hw.exists_eq ↥V 0 ω
  have hsω : singularCohomologyB.map ℤ ℤ 2 (prodSection ↥V e₀) ω = 0 := by
    rw [hωdef, singularCohomologyB.map_mk]
    refine singularCohomologyB.mk_eq_zero_iff.2 ?_
    rw [coe_singularCocycleMap, map_sub, cochainMap_map 2 (prodProjFst ↥V S), hps,
      singularCochainMap_id, LinearMap.id_apply, ← hy, sub_self]
    exact Submodule.zero_mem _
  have hα : α = 0 := by
    have h' := congrArg (singularCohomologyB.map ℤ ℤ (0 + 2) (prodSection ↥V e₀)) hαβ
    rw [map_add, singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
      singularCohomologyB.map_map (n := 2), hps,
      show (prodProjSnd ↥V S).comp (prodSection ↥V e₀) = ContinuousMap.const _ e₀ from rfl,
      hw.map_point, map_zero, singularCohomologyB.map_id, LinearMap.id_apply] at h'
    exact (add_zero α).symm.trans (h'.trans hsω)
  subst hα
  rw [map_zero] at hαβ
  replace hαβ := (zero_add _).symm.trans hαβ
  have hβ : β = GradedMonoid.GOne.one := eq_one_of_forall_const fun v => by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, singularCohomologyB.map ℤ ℤ 0 (ContinuousMap.const PUnit.{1} v) β =
        k • (GradedMonoid.GOne.one : singularCohomologyB ℤ PUnit.{1} ℤ 0) := by
      obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq
        (singularCohomologyB.map ℤ ℤ 0 (ContinuousMap.const PUnit.{1} v) β)
      refine ⟨φ.1 (SingularSimplex.vertexAt PUnit.unit), hφ.symm.trans
        (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_)))⟩
      obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
      exact (mul_one _).symm
    rw [hk]
    refine eq_one_of_smul_eq_self hw ?_
    have hfω := A.map_fibre_local hV hw hψ v hω hy
    have hfib := congrArg (singularCohomologyB.map ℤ ℤ (0 + 2)
      ((ContinuousMap.const S v).prodMk (ContinuousMap.id S))) hαβ
    rw [singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
      singularCohomologyB.map_map (n := 2),
      show (prodProjSnd ↥V S).comp ((ContinuousMap.const S v).prodMk (ContinuousMap.id S)) =
        ContinuousMap.id _ from rfl,
      show (prodProjFst ↥V S).comp ((ContinuousMap.const S v).prodMk (ContinuousMap.id S)) =
        (ContinuousMap.const PUnit.{1} v).comp (ContinuousMap.const S PUnit.unit) from rfl,
      ← singularCohomologyB.map_map, hk, singularCohomologyB.map_id, LinearMap.id_apply,
      map_zsmul] at hfib
    rw [map_one_class, cup_zsmul_left] at hfib
    exact (congrArg (k • ·) (one_cup_two w)).symm.trans (hfib.trans hfω)
  subst hβ
  rw [map_one_class] at hαβ
  exact hαβ.symm.trans (one_cup_two _)

end Part

end SphereAtlas

end FurtherTheory

end
