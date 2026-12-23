/-
A Massey product of three classes on the closure of a homology cylinder that is not zero.
-/
import Canon.Lemmas.HomologyCylinder.BoundaryTwist
import Canon.Lemmas.HomologyCylinder.ClosureSystem
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.Lemmas.HomologyCylinder.MappingCylinder
import Canon.Lemmas.HomologyCylinder.MasseyTwofold
import Mathlib.Algebra.Ring.Int.Parity

/-!
# A triple product in genus one

Let `a`, `b` be free generators of the group of the holed torus with `[a, b]` the boundary, and
`M` the mapping cylinder of the twist along the boundary, which is in level two.  The square of
the dual of `a` is exact by binomial coefficients and its product with the dual of `b` because
systems descend to the closure, so `⟨a*, a*, b*⟩` is defined.  As the twist multiplies `a` by
`[[a, b], a]`, every element of the product has intersection number one with `a`.

## Main results

* `AlgebraicTopology.Massey.apply_of_eq_commutator_commutator`: the corner at a double commutator.
* `AlgebraicTopology.Massey.exists_cup_self_primitive`: the square of a cocycle is exact.
* `HomologyCylinder.exists_masseySet_three_eq_one`: the example.
-/

open CategoryTheory AlgebraicTopology TopManifold Set
open AlgebraicTopology.Massey (IsSystem cupSum)
open scoped commutatorElement

noncomputable section

namespace AlgebraicTopology.Massey

variable {X : Type} [TopologicalSpace X] {x₀ : X} {B : ℕ → ℕ → singularCochain X ℤ 1}

/-- The corner of a complete system of length three at a double commutator `[[x, y], x]`. -/
theorem apply_of_eq_commutator_commutator (hB : IsSystem 3 3 B) (p q δ : Path x₀ x₀)
    (h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) =
      ⁅⁅FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)⁆,
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)⁆) :
    B 0 3 (Hurewicz.pathSimplex δ) =
      2 * B 0 1 (Hurewicz.pathSimplex p) * B 1 2 (Hurewicz.pathSimplex q) *
          B 2 3 (Hurewicz.pathSimplex p) -
        B 0 1 (Hurewicz.pathSimplex q) * B 1 2 (Hurewicz.pathSimplex p) *
          B 2 3 (Hurewicz.pathSimplex p) -
        B 0 1 (Hurewicz.pathSimplex p) * B 1 2 (Hurewicz.pathSimplex p) *
          B 2 3 (Hurewicz.pathSimplex q) := by
  set cls : Path x₀ x₀ → FundamentalGroup X x₀ :=
    fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) with hcls
  have htrans : ∀ γ γ' : Path x₀ x₀, cls (γ.trans γ') = cls γ' * cls γ := fun _ _ => rfl
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective
    (⁅cls p, cls q⁆ : FundamentalGroup X x₀)
  replace hc : cls c = ⁅cls p, cls q⁆ := hc
  have hc1 : cls c ∈ (⊤ : Subgroup (FundamentalGroup X x₀)).lowerCentralSeries 1 :=
    hc ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hδ : cls δ ∈ (⊤ : Subgroup (FundamentalGroup X x₀)).lowerCentralSeries 2 := by
    rw [show cls δ = ⁅cls c, cls p⁆ by rw [hc]; exact h]
    exact Subgroup.commutator_mem_commutator hc1 (Subgroup.mem_top _)
  -- the corners of the two blocks of length two at the inner commutator
  have h02 := apply_of_mk_eq_commutator ((hB.shift (i := 0) (m := 2) (by omega)).mono le_rfl
    (by omega : 2 ≤ 3)) p q c (congrArg _ hc)
  have h13 := apply_of_mk_eq_commutator ((hB.shift (i := 1) (m := 2) (by omega)).mono le_rfl
    (by omega : 2 ≤ 3)) p q c (congrArg _ hc)
  have z : ∀ i j, i < j → j ≤ 3 → j ≤ i + 1 → B i j (Hurewicz.pathSimplex c) = 0 :=
    fun i j hij hj hm => apply_eq_zero_of_mem_lowerCentralSeries hB c hc1 hij hj hm
  have z' : ∀ i j, i < j → j ≤ 3 → j ≤ i + 2 → B i j (Hurewicz.pathSimplex δ) = 0 :=
    fun i j hij hj hm => apply_eq_zero_of_mem_lowerCentralSeries hB δ hδ hij hj hm
  have heq := apply_eq_of_quotient_eq hB ((c.trans p).trans δ) (p.trans c) (congrArg _ (by
    change cls ((c.trans p).trans δ) = cls (p.trans c)
    rw [htrans, htrans, htrans, show cls δ = ⁅cls c, cls p⁆ by rw [hc]; exact h,
      commutatorElement_def]
    group)) (by omega : 0 < 3) le_rfl
  have hsum : ∀ f : ℕ → ℤ, ∑ l ∈ Finset.Ioo 0 3, f l = f 1 + f 2 := fun f => by
    rw [show Finset.Ioo 0 3 = {1, 2} from rfl]
    simp
  simp only [apply_trans hB _ _ (by omega : 0 < 3) le_rfl, hsum,
    z 0 1 (by omega) (by omega) (by omega), z 2 3 (by omega) (by omega) (by omega),
    z' 1 3 (by omega) (by omega) (by omega), z' 2 3 (by omega) (by omega) (by omega)] at heq
  simp only [Nat.zero_add, show (1 : ℕ) + 0 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
    show (1 : ℕ) + 2 = 3 from rfl] at h02 h13
  rw [h02, h13] at heq
  linear_combination heq

/-- The square of an integral one-cocycle is exact, by binomial coefficients. -/
theorem exists_cup_self_primitive (φ : singularCochain X ℤ 1)
    (hφ : singularCoboundary ℤ X ℤ 1 φ = 0) :
    ∃ ψ : singularCochain X ℤ 1,
      singularCoboundary ℤ X ℤ 1 ψ = cochainCup (LinearMap.mul ℤ ℤ) 1 1 φ φ := by
  choose f hf using fun x : ℤ => (Int.even_mul_pred_self x)
  refine ⟨fun σ => -f (φ σ), funext fun τ => ?_⟩
  have hd := congrFun hφ τ
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three] at hd
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three, cochainCup_one_one_apply]
  simp at hd ⊢
  have h1 : φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) +
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) := by
    linarith
  have e0 := hf (φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ))
  have e1 := hf (φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))
  have e2 := hf (φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))
  rw [h1] at e1 ⊢
  nlinarith

end AlgebraicTopology.Massey

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- In level one every functional on `H` has the values of a cocycle of the closure on the loops
of the surface. -/
theorem exists_cocycle_closure_apply_eq {M : HomologyCylinder S} (h1 : M.InJohnsonTerm 2)
    (u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ) :
    ∃ φ : singularCocyclesB ℤ M.Closure ℤ 1, ∀ γ : Path S.basepoint S.basepoint,
      singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) (φ : singularCochain M.Closure ℤ 1)
          (Hurewicz.pathSimplex γ) =
        u (S.homologyClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  have := M.pathConnectedSpace_closure
  let e := LinearEquiv.ofBijective M.closurePlus (M.closurePlus_bijective h1)
  let x := M.toClosure (M.plus S.basepoint)
  let χ : Additive (FundamentalGroup M.Closure x) →+ ℤ :=
    (u.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom).comp
      (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x)
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _
    ((singularCohomologyOneEquivHom ℤ M.Closure ℤ x).symm χ)
  refine ⟨φ, fun γ => ?_⟩
  have h := singularCohomologyOneEquivHom_mk (R := ℤ) x φ
    ((γ.map (M.toClosure.comp M.plus).continuous).cast rfl rfl)
  rw [hφ, LinearEquiv.apply_symm_apply, ← Hurewicz.pathSimplex_eq_ofPath,
    Hurewicz.pathSimplex_map_cast (M.toClosure.comp M.plus) rfl γ] at h
  refine h.symm.trans (congrArg u ((LinearEquiv.symm_apply_eq e).2 ?_))
  exact (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) (M.toClosure.comp M.plus) S.basepoint
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).symm

/-- The product `⟨u, u, v⟩` of a cylinder in level two is defined, for all `u` and `v`. -/
theorem masseySet_self_self_nonempty {M : HomologyCylinder S} (hM : M.InJohnsonTerm 3)
    (u v : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ) :
    (M.masseySet ![u, u, v]).Nonempty := by
  have h1 : M.InJohnsonTerm 2 := Group.map_lowerCentralQuotient_eq_of_le one_le_two hM
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  obtain ⟨φ, hφ⟩ := exists_cocycle_closure_apply_eq h1 u
  obtain ⟨φ', hφ'⟩ := exists_cocycle_closure_apply_eq h1 v
  let b₁ : ℕ → ℕ → singularCochain M.Closure ℤ 1 := fun i _ => if i = 0 then φ else φ'
  have hb₁ : IsSystem 2 1 b₁ := fun i j hij hj hji => by
    obtain rfl : j = i + 1 := by omega
    rw [Massey.cupSum_self_succ]
    dsimp only [b₁]
    split_ifs
    exacts [mem_singularCocycles_iff.1 φ.2, mem_singularCocycles_iff.1 φ'.2]
  obtain ⟨A, hA, -, hAa⟩ := exists_completion b.repr.symm hb₁
  obtain ⟨B, hB, hBA⟩ := exists_isSystem_closure hM le_rfl hA
  have hBu : ∀ γ : Path S.basepoint S.basepoint,
      singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) (B 0 1) (Hurewicz.pathSimplex γ) =
        u (S.homologyClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∧
      singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) (B 1 2) (Hurewicz.pathSimplex γ) =
        v (S.homologyClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
    intro γ
    rw [hBA γ 0 1 (by omega) (by omega), hBA γ 1 2 (by omega) le_rfl, hAa 0 1 (by omega),
      hAa 1 2 (by omega)]
    exact ⟨hφ γ, hφ' γ⟩
  have hz : ∀ i, i < 2 → singularCoboundary ℤ M.Closure ℤ 1 (B i (i + 1)) = 0 := fun i hi => by
    rw [hB i (i + 1) (by omega) (by omega) (by omega), Massey.cupSum_self_succ]
  obtain ⟨ψ, hψ⟩ := Massey.exists_cup_self_primitive (B 0 1) (hz 0 (by omega))
  let a : ℕ → ℕ → singularCochain M.Closure ℤ 1 := fun i j =>
    if i = 2 then B 1 2 else if i = 1 ∧ j = 3 then B 0 2 else if i = 0 ∧ j = 2 then ψ else B 0 1
  have ha : IsSystem 3 2 a := fun i j hij hj hji => by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3 := by omega
    · rw [Massey.cupSum_self_succ]
      simpa [a] using hz 0 (by omega)
    · rw [Massey.cupSum_self_succ]
      simpa [a] using hz 0 (by omega)
    · rw [Massey.cupSum_self_succ]
      simpa [a] using hz 1 (by omega)
    · simpa [a, cupSum, show Finset.Ioo 0 2 = {1} from rfl] using hψ
    · simpa [a, cupSum, show Finset.Ioo 1 3 = {2} from rfl, show Finset.Ioo 0 2 = {1} from rfl]
        using hB 0 2 (by omega) le_rfl (by omega)
  obtain ⟨w, hw, -⟩ := M.existsUnique_isClosureClass
  obtain ⟨c, hc⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (singularChainComplexB ℤ M.Closure) (1 + 2) w
  obtain ⟨x, hx⟩ := M.closurePlus_surjective (cycleClass ℤ (singularChainComplexB ℤ M.Closure) 1
    ((singularChainLinearEquivFinsupp ℤ M.Closure 1).symm (capChain 1 2 (1 + 2) (cupSum a 0 3)
      (singularChainLinearEquivFinsupp ℤ M.Closure (1 + 2)
        (((singularChainComplexB ℤ M.Closure).iCycles (1 + 2)).hom c)))))
  refine ⟨x, mem_masseySet one_le_two ha (fun i γ => ?_) hw ⟨_, c, rfl, hc, hx⟩⟩
  fin_cases i
  exacts [(hBu γ).1, (hBu γ).1, (hBu γ).2]

/-- **A triple product that is not zero.**  In genus one there is a cylinder in level two and
three classes whose product is defined and has only elements of intersection number one with some
class. -/
theorem exists_masseySet_three_eq_one :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S)
      (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
      (u : Fin 3 → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ))
      (c : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
      M.InJohnsonTerm 3 ∧ S.IsIntersectionForm ω ∧ (M.masseySet u).Nonempty ∧
        ∀ a ∈ M.masseySet u, ω a c = 1 := by
  obtain ⟨S, φ, e, hφ⟩ := Surface.OneBoundary.exists_piMap_eq_conj_surfaceRelator
  obtain ⟨M, hMφ⟩ := exists_isMappingCylinder φ
  obtain ⟨ω, -, -, -, -, hω, -⟩ := S.exists_isSymplecticBasis
  set xa := e.symm (FreeGroup.of (Sum.inl 0)) with hxa
  set xb := e.symm (FreeGroup.of (Sum.inr 0)) with hxb
  have hrel : e.symm (Surface.surfaceRelator 1) = ⁅xa, xb⁆ := by
    rw [hxa, hxb, ← map_commutatorElement]
    simp [Surface.surfaceRelator, commutatorElement_def]
  have hpl := piPlus_eq_piMinus_comp_piMap hMφ
  have hdiff : ∀ x, (S.piMap (QuotientGroup.mk φ)).1 x = ⁅⁅xa, xb⁆, x⁆ * x := fun x => by
    rw [hφ, hrel, commutatorElement_def ⁅xa, xb⁆ x]
    group
  have hlcs : ∀ x : FundamentalGroup S.carrier S.basepoint,
      ⁅⁅xa, xb⁆, x⁆ ∈ (⊤ : Subgroup _).lowerCentralSeries 2 := fun x =>
    Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (Subgroup.mem_top _)
  have hM : M.InJohnsonTerm 3 := QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => by
    change (QuotientGroup.mk (M.piPlus x) : _ ⧸ _) = QuotientGroup.mk (M.piMinus x)
    rw [hpl, MonoidHom.comp_apply]
    change (QuotientGroup.mk (M.piMinus ((S.piMap (QuotientGroup.mk φ)).1 x)) : _ ⧸ _) = _
    rw [hdiff, map_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2
      (Subgroup.map_mem_lowerCentralSeries M.piMinus le_top (hlcs x)), one_mul])
  -- the duals of the two generators
  have hdual : ∀ i : Fin 1 ⊕ Fin 1, ∃ u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ,
      ∀ j, u (S.homologyClass (e.symm (FreeGroup.of j))) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨u, hu⟩ := exists_linearMap_apply_homologyClass (MonoidHom.toAdditiveLeft
      ((FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)).comp
        e.toMonoidHom))
    refine ⟨u, fun j => (hu _).trans ?_⟩
    simp
  obtain ⟨u, hu⟩ := hdual (Sum.inl 0)
  obtain ⟨v, hv⟩ := hdual (Sum.inr 0)
  have hua := hu (Sum.inl 0)
  have hub := hu (Sum.inr 0)
  have hva := hv (Sum.inl 0)
  have hvb := hv (Sum.inr 0)
  simp only [if_true, reduceCtorEq, if_false] at hua hub hva hvb
  rw [← hxa] at hua hva
  rw [← hxb] at hub hvb
  refine ⟨S, M, ω, ![u, u, v], S.homologyClass xa, hM, hω, masseySet_self_self_nonempty hM u v,
    fun a ha => ?_⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective xa
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective xb
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective
    (⁅⁅xa, xb⁆, xa⁆ : FundamentalGroup S.carrier S.basepoint)
  replace hp : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = xa := hp
  replace hq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = xb := hq
  replace hδ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = ⁅⁅xa, xb⁆, xa⁆ := hδ
  obtain ⟨B, hB, hval, hωB⟩ := M.exists_system_intersection_eq_neg_apply
    (Group.map_lowerCentralQuotient_eq_of_le one_le_two hM) hω one_le_two ha p δ (hδ ▸ hlcs xa) (by
      rw [hp, hδ, QuotientGroup.map_mk, QuotientGroup.map_mk, hpl,
        ← hdiff xa]
      rfl)
  rw [← hp, hωB, Massey.apply_of_eq_commutator_commutator hB p q δ (by rw [hp, hq]; exact hδ),
    show B 0 1 _ = _ from hval 0 p, show B 1 2 _ = _ from hval 1 q,
    show B 2 3 _ = _ from hval 2 p, show B 0 1 _ = _ from hval 0 q,
    show B 1 2 _ = _ from hval 1 p, show B 2 3 _ = _ from hval 2 q, hp, hq]
  simp [hua, hub, hva, hvb]

end HomologyCylinder

end
