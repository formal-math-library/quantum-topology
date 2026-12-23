/-
The fibre product of a map from a knot complement to the circle with the covering of the circle
by the line.
-/
import Canon.Topology.ThreeManifold.FiberedClass
import Canon.Lemmas.Covering.CircleFibreProduct
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Alexander.CyclicCover
import Mathlib.Topology.Covering.AddCircle

/-!
# The fibre product over a knot complement

Let `φ` be a continuous map from a space `X` to the circle `ℝ / ℤ`. Its fibre product with the
quotient map of the line is Mathlib's `Function.Pullback`, studied in
`Canon.Lemmas.Covering.CircleFibreProduct`. This file adds what is special to the complement of a
knot in the 3-sphere, the knot being read as a map from the unit circle (`Knot.Link.toCircle`).

## Main results

* `Circle.surjective_inducedClassOfMap_iff`, `AddCircle.surjective_inducedClassOfMap_comp_iff`:
  the class `π₁ → ℤ` induced by a map to the circle is onto exactly when the map is onto on
  fundamental groups.
* `AddCircle.surjective_map_of_surjective_map`: over a path connected space this does not depend
  on the base point.
* `AddCircle.not_pathConnectedSpace_pullback_of_forall_eq`,
  `AddCircle.not_pathConnectedSpace_pullback_add_self`: the fibre product of a constant map, and
  that of the double `φ + φ` of a map, are not path connected.
* `AddCircle.exists_neg_ne_of_surjective_map`: a map that is onto on fundamental groups takes a
  value different from its negative.
* `Knot.Link.compl_range_toCircle`, `Knot.Link.complRangeToCircleHomeomorph`: the complement of
  the image of the circle is the complement of the knot.
* `Knot.Link.exists_addCircle_map_compl_range_toCircle_surjective`: it has a map to the circle
  that is onto on fundamental groups.
* `Knot.Link.exists_homeomorph_pullback_compl_range_toCircle`: the fibre products of two such
  maps are isomorphic over the complement, the up shift going to the up shift or to its inverse.
* `Knot.Link.exists_isAlexanderPolynomial_associated_charpoly_pullbackShift`: the
  characteristic polynomial of the up shift on the first rational homology of the fibre product
  is an Alexander polynomial of the knot.
-/

open scoped Manifold LaurentPolynomial

universe u

namespace Circle

/-- The class `π₁(N, x) → ℤ` induced by a map `G` to the unit circle is onto exactly when `G` is
onto on fundamental groups. -/
theorem surjective_inducedClassOfMap_iff {N : Type u} [TopologicalSpace N] (G : C(N, Circle))
    (x : N) :
    Function.Surjective (inducedClassOfMap G x) ↔
      Function.Surjective (FundamentalGroup.map G x) := by
  have hb : Function.Bijective (windingNumber (G x)) := by
    have h : ⇑(windingNumber (G x)) = ⇑(fundamentalGroupEquiv (G x)) :=
      funext fun γ => ofAdd_round_monodromy_exp (G x) γ
    rw [h]
    exact (fundamentalGroupEquiv (G x)).bijective
  constructor
  · intro hs a
    obtain ⟨c, hc⟩ := hs (windingNumber (G x) a)
    exact ⟨c.unop, hb.1 hc⟩
  · intro hs k
    obtain ⟨b, hb'⟩ := hb.2 k
    obtain ⟨a, ha⟩ := hs b
    exact ⟨MulOpposite.op a, (congrArg (windingNumber (G x)) ha).trans hb'⟩

end Circle

namespace AddCircle

/-- The class `π₁(X, x) → ℤ` induced by a map `φ` to the circle `ℝ / ℤ`, read on the unit circle,
is onto exactly when `φ` is onto on fundamental groups. -/
theorem surjective_inducedClassOfMap_comp_iff {X : Type u} [TopologicalSpace X]
    (φ : C(X, AddCircle (1 : ℝ))) (x : X) :
    Function.Surjective (Circle.inducedClassOfMap
        ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) :
          C(AddCircle (1 : ℝ), Circle)).comp φ) x) ↔
      Function.Surjective (FundamentalGroup.map φ x) := by
  rw [Circle.surjective_inducedClassOfMap_iff]
  set h : C(AddCircle (1 : ℝ), Circle) :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) : C(AddCircle (1 : ℝ), Circle))
  have hb : Function.Bijective (FundamentalGroup.map h (φ x)) :=
    FundamentalGroup.map_homeomorph_bijective
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) (φ x)
  have hc := FundamentalGroup.map_comp_apply h φ x
  constructor
  · intro hs a
    obtain ⟨p, hp⟩ := hs (FundamentalGroup.map h (φ x) a)
    rw [hc] at hp
    exact ⟨p, hb.1 hp⟩
  · intro hs b
    obtain ⟨a, ha⟩ := hb.2 b
    obtain ⟨p, hp⟩ := hs a
    exact ⟨p, by rw [hc, hp, ha]⟩

variable {X : Type*} [TopologicalSpace X] {a : ℝ}

/-- Over a path connected space, a map to the circle that is onto on fundamental groups at one
base point is onto on fundamental groups at every base point. -/
theorem surjective_map_of_surjective_map [PathConnectedSpace X] (φ : C(X, AddCircle a)) {x₀ : X}
    (h : Function.Surjective (FundamentalGroup.map φ x₀)) (x : X) :
    Function.Surjective (FundamentalGroup.map φ x) :=
  haveI := pathConnectedSpace_pullback φ h
  surjective_map_of_pathConnectedSpace_pullback φ x

/-- The fibre product of a constant map from a nonempty space to the circle with the quotient
map of the line is not path connected: its second coordinate takes the values `r` and `r + a`
and no value between them. -/
theorem not_pathConnectedSpace_pullback_of_forall_eq [Nonempty X] (ha : a ≠ 0)
    (φ : X → AddCircle a) (hφ : ∀ x y, φ x = φ y) :
    ¬ PathConnectedSpace (Function.Pullback φ ((↑) : ℝ → AddCircle a)) := by
  intro h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (φ x₀)
  have hr' : φ x₀ = (r : AddCircle a) := hr.symm
  let e₁ : Function.Pullback φ ((↑) : ℝ → AddCircle a) := ⟨(x₀, r), hr'⟩
  let e₂ : Function.Pullback φ ((↑) : ℝ → AddCircle a) :=
    ⟨(x₀, r + a), by rw [AddCircle.coe_add_period]; exact hr'⟩
  have hc := (AddCircle.isCoveringMap_coe a).const_of_comp
    (g := (Function.Pullback.snd : Function.Pullback φ ((↑) : ℝ → AddCircle a) → ℝ))
    (continuous_snd.comp continuous_subtype_val)
    (fun e e' => (e.2.symm.trans (hφ _ _)).trans e'.2) e₁ e₂
  have h1 : r = r + a := hc
  exact ha (by linarith)

/-- The fibre product of the double `φ + φ` of a map `φ` from a nonempty space to the circle
with the quotient map of the line is not path connected: `φ x - r / 2` takes the two values `0`
and `a / 2` on it. -/
theorem not_pathConnectedSpace_pullback_add_self [Nonempty X] (ha : a ≠ 0)
    (φ : C(X, AddCircle a)) :
    ¬ PathConnectedSpace (Function.Pullback (⇑(φ + φ)) ((↑) : ℝ → AddCircle a)) := by
  intro h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (φ x₀)
  have hs' : φ x₀ = (s : AddCircle a) := hs.symm
  have h2 : (φ + φ) x₀ = ((2 * s : ℝ) : AddCircle a) := by
    rw [ContinuousMap.add_apply, hs', two_mul, AddCircle.coe_add]
  let e₁ : Function.Pullback (⇑(φ + φ)) ((↑) : ℝ → AddCircle a) := ⟨(x₀, 2 * s), h2⟩
  let e₂ : Function.Pullback (⇑(φ + φ)) ((↑) : ℝ → AddCircle a) :=
    ⟨(x₀, 2 * s + a), by rw [AddCircle.coe_add_period]; exact h2⟩
  have hcov : IsCoveringMap (fun z : AddCircle a => (2 : ℕ) • z) :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero a 2).isCoveringMap
  have key := hcov.eq_of_comp_eq
    (g₁ := fun e : Function.Pullback (⇑(φ + φ)) ((↑) : ℝ → AddCircle a) => φ e.1.1)
    (g₂ := fun e : Function.Pullback (⇑(φ + φ)) ((↑) : ℝ → AddCircle a) =>
      ((e.1.2 / 2 : ℝ) : AddCircle a))
    (φ.continuous.comp (continuous_fst.comp continuous_subtype_val))
    ((AddCircle.isCoveringMap_coe a).continuous.comp
      ((continuous_snd.comp continuous_subtype_val).div_const 2))
    (funext fun e => by
      have h3 : (φ + φ) e.1.1 = ((e.1.2 : ℝ) : AddCircle a) := e.2
      show (2 : ℕ) • φ e.1.1 = (2 : ℕ) • ((e.1.2 / 2 : ℝ) : AddCircle a)
      rw [two_nsmul, two_nsmul, ← ContinuousMap.add_apply, h3, ← AddCircle.coe_add]
      congr 1
      ring)
    e₁ (by show φ x₀ = ((2 * s / 2 : ℝ) : AddCircle a); rw [hs']; congr 1; ring)
  have h4 : φ x₀ = (((2 * s + a) / 2 : ℝ) : AddCircle a) := congrFun key e₂
  rw [hs'] at h4
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_coe_iff_exists_zpow_addRight a _ _).1 h4
  rw [Homeomorph.zpow_addRight_apply, zsmul_eq_mul] at hn
  have h5 : (2 * n - 1 : ℝ) * a = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · have h7 : (2 * n : ℤ) = 1 := by exact_mod_cast (sub_eq_zero.1 h6)
    omega
  · exact ha h6

/-- A continuous map from a preconnected space to the circle all of whose values are equal to
their negatives, that is, are `0` or the point of order two, is constant. -/
theorem eq_of_forall_neg_eq [PreconnectedSpace X] (φ : C(X, AddCircle a))
    (h : ∀ x, -φ x = φ x) (x y : X) : φ x = φ y := by
  have hcov : IsCoveringMap (fun z : AddCircle a => (2 : ℕ) • z) :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero a 2).isCoveringMap
  have h2 : ∀ x, (2 : ℕ) • φ x = 0 := fun x => by
    rw [two_nsmul]
    nth_rewrite 1 [← h x]
    exact neg_add_cancel (φ x)
  exact hcov.const_of_comp φ.continuous (fun z z' => by rw [h2, h2]) x y

/-- A map from a path connected space to the circle that is onto on fundamental groups takes a
value that is not equal to its negative. -/
theorem exists_neg_ne_of_surjective_map [PathConnectedSpace X] (ha : a ≠ 0)
    (φ : C(X, AddCircle a)) {x : X} (h : Function.Surjective (FundamentalGroup.map φ x)) :
    ∃ p, -φ p ≠ φ p := by
  by_contra hne
  have h' : ∀ p, -φ p = φ p := fun p => by_contra fun hp => hne ⟨p, hp⟩
  have hpc := pathConnectedSpace_pullback φ h
  have : Nonempty X := ⟨x⟩
  exact not_pathConnectedSpace_pullback_of_forall_eq ha φ (eq_of_forall_neg_eq φ h') hpc

end AddCircle

namespace Knot.Link

open Metric

variable (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- The complement of the image of a knot, read as a map from the circle, is the complement of
the knot. -/
theorem compl_range_toCircle :
    (Set.range (K.toCircle 0))ᶜ =
      (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rw [K.range_toCircle 0, Tube.coe_complement_knot]

/-- The complement of the image of a knot in the 3-sphere, read as a map from the circle,
identified with the complement of the knot. -/
def complRangeToCircleHomeomorph : ↥(Set.range (K.toCircle 0))ᶜ ≃ₜ ↥K.complement :=
  Homeomorph.setCongr K.compl_range_toCircle

/-- The complement of the image of a knot in the 3-sphere is path connected. -/
theorem pathConnectedSpace_compl_range_toCircle :
    PathConnectedSpace ↥(Set.range (K.toCircle 0))ᶜ := by
  have := K.pathConnectedSpace_complement_knot
  exact K.complRangeToCircleHomeomorph.symm.surjective.pathConnectedSpace
    K.complRangeToCircleHomeomorph.symm.continuous

/-- The complement of the image of a knot in the 3-sphere is locally path connected. -/
theorem locallyPathConnectedSpace_compl_range_toCircle :
    LocallyPathConnectedSpace ↥(Set.range (K.toCircle 0))ᶜ := by
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact (isCompact_range (K.contMDiff_toCircle 0).continuous).isClosed.isOpen_compl
    |>.locallyPathConnectedSpace

/-- The abelianised fundamental group of the complement of the image of a knot in the 3-sphere
is cyclic. -/
theorem isCyclic_abelianization_fundamentalGroup_compl_range_toCircle
    (x : ↥(Set.range (K.toCircle 0))ᶜ) :
    IsCyclic (Abelianization (FundamentalGroup ↥(Set.range (K.toCircle 0))ᶜ x)) := by
  have := K.isCyclic_abelianization_fundamentalGroup_complement
    (K.complRangeToCircleHomeomorph x)
  let f : FundamentalGroup ↥(Set.range (K.toCircle 0))ᶜ x ≃*
      FundamentalGroup ↥K.complement (K.complRangeToCircleHomeomorph x) :=
    MulEquiv.ofBijective (FundamentalGroup.map
      (K.complRangeToCircleHomeomorph : C(↥(Set.range (K.toCircle 0))ᶜ, ↥K.complement)) x)
      (FundamentalGroup.map_homeomorph_bijective K.complRangeToCircleHomeomorph x)
  exact isCyclic_of_surjective f.symm.abelianizationCongr f.symm.abelianizationCongr.surjective

/-- The complement of a knot in the 3-sphere, the knot being read as a map from the circle, has
a continuous map to the circle `ℝ / ℤ` that is onto on fundamental groups at every base
point. -/
theorem exists_addCircle_map_compl_range_toCircle_surjective :
    ∃ φ : C(↥(Set.range (K.toCircle 0))ᶜ, AddCircle (1 : ℝ)),
      ∀ x, Function.Surjective (FundamentalGroup.map φ x) := by
  obtain ⟨φ, hφ⟩ := K.exists_addCircle_map_complement_surjective
  refine ⟨φ.comp (K.complRangeToCircleHomeomorph :
    C(↥(Set.range (K.toCircle 0))ᶜ, ↥K.complement)), fun x a => ?_⟩
  obtain ⟨b, hb⟩ := hφ (K.complRangeToCircleHomeomorph x) a
  obtain ⟨c, hc⟩ :=
    (FundamentalGroup.map_homeomorph_bijective K.complRangeToCircleHomeomorph x).2 b
  refine ⟨c, ?_⟩
  rw [← hb, ← hc]
  exact FundamentalGroup.map_comp_apply φ _ x c

/-- The fibre products of two maps from the complement of a knot in the 3-sphere to the circle
`ℝ / ℤ` that are onto on fundamental groups are isomorphic: there is a homeomorphism over the
complement that carries the up shift of the first to the up shift of the second or to its
inverse. -/
theorem exists_homeomorph_pullback_compl_range_toCircle
    (φ φ' : C(↥(Set.range (K.toCircle 0))ᶜ, AddCircle (1 : ℝ)))
    {x x' : ↥(Set.range (K.toCircle 0))ᶜ}
    (hφ : Function.Surjective (FundamentalGroup.map φ x))
    (hφ' : Function.Surjective (FundamentalGroup.map φ' x')) :
    ∃ F : Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)) ≃ₜ
        Function.Pullback φ' ((↑) : ℝ → AddCircle (1 : ℝ)),
      (∀ e, (F e).fst = e.fst) ∧
        ((∀ e, F (AddCircle.pullbackShift φ e) = AddCircle.pullbackShift φ' (F e)) ∨
          ∀ e, F (AddCircle.pullbackShift φ e) = (AddCircle.pullbackShift φ')⁻¹ (F e)) := by
  have := K.pathConnectedSpace_compl_range_toCircle
  have := K.locallyPathConnectedSpace_compl_range_toCircle
  have hinf : ∀ (ψ : C(↥(Set.range (K.toCircle 0))ᶜ, AddCircle (1 : ℝ)))
      (e₀ : Function.Pullback ψ ((↑) : ℝ → AddCircle (1 : ℝ))) (n : ℤ),
      AddCircle.pullbackShift ψ ^ n = 1 → n = 0 := fun ψ e₀ n hn =>
    AddCircle.eq_zero_of_pullbackShift_zpow_apply_eq one_ne_zero ψ (e := e₀) (by rw [hn]; rfl)
  have hr : ∀ (ψ : C(↥(Set.range (K.toCircle 0))ᶜ, AddCircle (1 : ℝ)))
      [PathConnectedSpace (Function.Pullback ψ ((↑) : ℝ → AddCircle (1 : ℝ)))]
      (e₀ : Function.Pullback ψ ((↑) : ℝ → AddCircle (1 : ℝ)))
      {y : ↥(Set.range (K.toCircle 0))ᶜ} (hy : e₀.fst = y),
      (FundamentalGroup.mapOfEq ⟨Function.Pullback.fst,
        (AddCircle.isCoveringMap_pullback_fst ψ).continuous⟩ hy).range =
        commutator (FundamentalGroup ↥(Set.range (K.toCircle 0))ᶜ y) := by
    intro ψ _ e₀ y hy
    subst hy
    rw [Hurewicz.mapOfEq_rfl]
    obtain ⟨χ, hχ, hker, -⟩ := (AddCircle.isCoveringMap_pullback_fst ψ).exists_monodromy_eq_zpow
      (AddCircle.pullback_fst_surjective ψ) (AddCircle.pullback_fst_eq_iff ψ) (hinf ψ e₀) e₀
    have := K.isCyclic_abelianization_fundamentalGroup_compl_range_toCircle e₀.fst
    rw [← hker]
    exact MonoidHom.ker_eq_commutator_of_isCyclic_abelianization χ hχ
  have hpc := AddCircle.pathConnectedSpace_pullback φ hφ
  have hpc' := AddCircle.pathConnectedSpace_pullback φ' hφ'
  obtain ⟨e⟩ := hpc.nonempty
  obtain ⟨e', he'⟩ := AddCircle.pullback_fst_surjective φ' e.fst
  obtain ⟨F, h1, -, h2⟩ :=
    (AddCircle.isCoveringMap_pullback_fst φ).exists_homeomorph_of_zpow_of_range_eq
      (AddCircle.isCoveringMap_pullback_fst φ') (AddCircle.pullback_fst_surjective φ)
      (AddCircle.pullback_fst_surjective φ') (AddCircle.pullback_fst_eq_iff φ)
      (AddCircle.pullback_fst_eq_iff φ') (hinf φ e) (hinf φ' e') rfl he'
      ((hr φ e rfl).trans (hr φ' e' he').symm)
  exact ⟨F, h1, h2⟩

/-- **The Alexander polynomial on the fibre product.** Let `φ` be a map from the complement of a
knot in the 3-sphere to the circle `ℝ / ℤ` that is onto on fundamental groups. The first
rational homology of its fibre product with the line is finite dimensional, and some Alexander
polynomial of the knot agrees, up to a unit of `ℚ[T;T⁻¹]`, with the characteristic polynomial of
the map induced on it by the up shift. -/
theorem exists_isAlexanderPolynomial_associated_charpoly_pullbackShift
    (φ : C(↥(Set.range (K.toCircle 0))ᶜ, AddCircle (1 : ℝ)))
    {x : ↥(Set.range (K.toCircle 0))ᶜ}
    (hφ : Function.Surjective (FundamentalGroup.map φ x)) :
    ∃ _ : Module.Finite ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
          (ModuleCat.of ℚ ℚ)).obj
            (TopCat.of (Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ))))),
      ∃ Δ : ℤ[T;T⁻¹], Alexander.IsAlexanderPolynomial ↥K.complement Δ ∧
        Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
          (Polynomial.toLaurent (LinearMap.charpoly
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
              (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom
                (AddCircle.pullbackShift φ :
                  C(Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)),
                    Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)))))).hom)) := by
  have := K.pathConnectedSpace_compl_range_toCircle
  have hpc := AddCircle.pathConnectedSpace_pullback φ hφ
  obtain ⟨e₀⟩ := hpc.nonempty
  refine Alexander.exists_isAlexanderPolynomial_associated_charpoly_homeomorph K
    (p := K.complRangeToCircleHomeomorph ∘ Function.Pullback.fst)
    ((AddCircle.isCoveringMap_pullback_fst φ).homeomorph_comp K.complRangeToCircleHomeomorph)
    (K.complRangeToCircleHomeomorph.surjective.comp (AddCircle.pullback_fst_surjective φ))
    (fun e e' => ?_) (fun n hn => ?_)
  · rw [Function.comp_apply, Function.comp_apply,
      K.complRangeToCircleHomeomorph.injective.eq_iff]
    exact AddCircle.pullback_fst_eq_iff φ e e'
  · exact AddCircle.eq_zero_of_pullbackShift_zpow_apply_eq one_ne_zero φ (e := e₀)
      (by rw [hn]; rfl)

end Knot.Link
