/-
Cochains on the simplices of a triangulation and singular cohomology, with any coefficients.
-/
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.Triangulation.SimplicialSingularIso

/-!
# Simplicial cocycles and singular cohomology classes

The cochains on the simplices of a triangulation with values in an abelian group compute singular
cohomology: every cocycle is the restriction of a singular cocycle, and a singular cocycle whose
restriction is a coboundary is one.  So the cocycles are the pairs of a cohomology class and a
coboundary, and for a finite group of coefficients they can be counted.

## Main definitions

* `FurtherTheory.SimplicialCochain.coboundary T A n`: the coboundary of cochains on the simplices.
* `FurtherTheory.SimplicialCochain.restrict T A n`: the restriction of singular cochains.

## Main results

* `FurtherTheory.SimplicialCochain.exists_restrict_eq`,
  `FurtherTheory.SimplicialCochain.mem_singularCoboundaries_of_restrict`: the comparison.
* `FurtherTheory.SimplicialCochain.bijective_restrict_add`: cocycles as pairs.
* `FurtherTheory.SimplicialCochain.natCard_range_coboundary_one`: the number of 2-coboundaries.
-/

open AlgebraicTopology Module CategoryTheory Simplicial

namespace FurtherTheory.SimplicialCochain

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X) (A : Type*) [AddCommGroup A]

/-- The coboundary of the cochains on the simplices of a triangulation. -/
def coboundary (n : ℕ) : (T.Simplex n → A) →+ (T.Simplex (n + 1) → A) where
  toFun f s := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (s.face i)
  map_zero' := funext fun s => by simp
  map_add' f g := funext fun s => by simp [Finset.sum_add_distrib]

/-- The restriction of singular cochains to the simplices of a triangulation. -/
noncomputable def restrict (n : ℕ) : singularCochain X A n →+ (T.Simplex n → A) where
  toFun φ s := φ s.toSSet
  map_zero' := rfl
  map_add' _ _ := rfl

variable {T A} (R : Type*) [CommRing R] [Module R A]

/-- The coboundary of a cochain on a simplex. -/
theorem coboundary_apply {n : ℕ} (f : T.Simplex n → A) (s : T.Simplex (n + 1)) :
    coboundary T A n f s = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (s.face i) :=
  rfl

/-- The value of a restricted cochain. -/
theorem restrict_apply {n : ℕ} (φ : singularCochain X A n) (s : T.Simplex n) :
    restrict T A n φ s = φ s.toSSet :=
  rfl

/-- The restriction commutes with the coboundary. -/
theorem restrict_singularCoboundary {n : ℕ} (φ : singularCochain X A n) :
    restrict T A (n + 1) (singularCoboundary R X A n φ) = coboundary T A n (restrict T A n φ) := by
  funext s
  simp only [restrict_apply, coboundary_apply, singularCoboundary_apply_eq_sum,
    TriangulationB.Simplex.toSSet_δ]

/-- Every cochain on the simplices is the restriction of a singular cochain. -/
theorem restrict_surjective (n : ℕ) : Function.Surjective (restrict T A n) := fun f =>
  ⟨Function.extend (fun s : T.Simplex n => s.toSSet) f 0, funext fun s =>
    TriangulationB.Simplex.injective_toSSet.extend_apply f 0 s⟩

/-- The boundary of a simplex. -/
theorem simplicialBoundary_single {n : ℕ} (s : T.Simplex (n + 1)) :
    T.simplicialBoundary n (Finsupp.single s 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s.face i) 1 := by
  rw [TriangulationB.simplicialBoundary, Finsupp.linearCombination_single, one_smul]

/-- The boundary of a singular simplex. -/
theorem singularBoundarySucc_single {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    TriangulationB.singularBoundarySucc X n (Finsupp.single s 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i s) 1 := by
  simp only [TriangulationB.singularBoundarySucc, singularChainBoundary, LinearMap.sum_apply,
    LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- A cochain on the simplices as a homomorphism on simplicial chains. -/
theorem linearCombination_comp_simplicialBoundary {n : ℕ} (f : T.Simplex n → A) :
    Finsupp.linearCombination ℤ f ∘ₗ T.simplicialBoundary n =
      Finsupp.linearCombination ℤ (coboundary T A n f) := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  rw [LinearMap.comp_assoc, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    simplicialBoundary_single]
  simp [coboundary_apply]

/-- A singular cochain as a homomorphism on singular chains. -/
theorem linearCombination_comp_singularBoundarySucc {n : ℕ} (φ : singularCochain X A n) :
    Finsupp.linearCombination ℤ φ ∘ₗ TriangulationB.singularBoundarySucc X n =
      Finsupp.linearCombination ℤ (singularCoboundary R X A n φ) := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  rw [LinearMap.comp_assoc, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    singularBoundarySucc_single]
  simp [singularCoboundary_apply_eq_sum]

/-- The coboundary of a coboundary vanishes. -/
theorem coboundary_coboundary {n : ℕ} (f : T.Simplex n → A) :
    coboundary T A (n + 1) (coboundary T A n f) = 0 := by
  obtain ⟨φ, rfl⟩ := restrict_surjective n f
  rw [← restrict_singularCoboundary ℤ, ← restrict_singularCoboundary ℤ, singularCoboundary_sq_apply,
    map_zero]

variable [T2Space X]

/-- **Every cocycle on the simplices is the restriction of a singular cocycle.** -/
theorem exists_restrict_eq {n : ℕ} (f : T.Simplex n → A) (hf : coboundary T A n f = 0) :
    ∃ φ ∈ singularCocyclesB R X A n, restrict T A n φ = f := by
  have hf' : Finsupp.linearCombination ℤ f ∘ₗ T.simplicialBoundary n = 0 := by
    rw [linearCombination_comp_simplicialBoundary, hf]
    exact Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simp)
  have hlin : ∀ {m : ℕ} (ψ : singularChain X m →ₗ[ℤ] A),
      Finsupp.linearCombination ℤ (fun σ => ψ (Finsupp.single σ 1)) = ψ := fun ψ =>
    Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simp)
  have hcoc : ∀ {m : ℕ} (ψ : singularChain X m →ₗ[ℤ] A),
      ψ ∘ₗ TriangulationB.singularBoundarySucc X m = 0 →
        (fun σ => ψ (Finsupp.single σ 1)) ∈ singularCocyclesB R X A m := by
    intro m ψ h
    rw [← hlin ψ, linearCombination_comp_singularBoundarySucc R] at h
    refine mem_singularCocycles_iff.2 (funext fun s => ?_)
    simpa using LinearMap.congr_fun h (Finsupp.single s 1)
  cases n with
  | zero =>
    obtain ⟨ψ, hψ, e⟩ := T.isHomologyIso_toSingularChain.exists_cocycle_zero _ hf'
    refine ⟨_, hcoc ψ hψ, funext fun s => ?_⟩
    have := LinearMap.congr_fun e (Finsupp.single s 1)
    simpa [TriangulationB.toSingularChain, restrict_apply] using this.symm
  | succ n =>
    obtain ⟨ψ, θ, hψ, e⟩ := T.isHomologyIso_toSingularChain.exists_cocycle _ hf'
    obtain ⟨η, hη⟩ := restrict_surjective (T := T) n fun s => θ (Finsupp.single s 1)
    refine ⟨_, Submodule.add_mem _ (hcoc ψ hψ)
      (mem_singularCocycles_of_mem_singularCoboundaries R X A _
        (mem_singularCoboundaries_succ_iff.2 ⟨η, rfl⟩)), ?_⟩
    rw [map_add, restrict_singularCoboundary R, hη]
    funext s
    have h := LinearMap.congr_fun e (Finsupp.single s 1)
    rw [LinearMap.add_apply, LinearMap.comp_apply θ, simplicialBoundary_single, map_sum] at h
    simp only [map_smul] at h
    simpa [TriangulationB.toSingularChain, restrict_apply, coboundary_apply] using h.symm

/-- **A singular cocycle whose restriction to the simplices is a coboundary is a coboundary.** -/
theorem mem_singularCoboundaries_of_restrict {n : ℕ} {φ : singularCochain X A (n + 1)}
    (hφ : φ ∈ singularCocyclesB R X A (n + 1)) {η : T.Simplex n → A}
    (h : restrict T A (n + 1) φ = coboundary T A n η) :
    φ ∈ singularCoboundariesB R X A (n + 1) := by
  obtain ⟨ψ, e⟩ := T.isHomologyIso_toSingularChain.exists_coboundary
    (ψ := Finsupp.linearCombination ℤ φ) (θ := Finsupp.linearCombination ℤ η) (by
      rw [linearCombination_comp_singularBoundarySucc R, mem_singularCocycles_iff.1 hφ]
      exact Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simp)) (by
      rw [linearCombination_comp_simplicialBoundary, ← h]
      refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
      simp [TriangulationB.toSingularChain, restrict_apply])
  refine mem_singularCoboundaries_succ_iff.2 ⟨fun σ => ψ (Finsupp.single σ 1), funext fun s => ?_⟩
  have h' := LinearMap.congr_fun e (Finsupp.single s 1)
  rw [LinearMap.comp_apply, singularBoundarySucc_single, Finsupp.linearCombination_single,
    one_smul, map_sum] at h'
  simp only [map_smul] at h'
  rw [singularCoboundary_apply_eq_sum]
  exact h'.symm

/-- In degree zero a singular cocycle is determined by its values at the vertices. -/
theorem eq_of_restrict_zero {φ ψ : singularCochain X A 0} (hφ : φ ∈ singularCocyclesB R X A 0)
    (hψ : ψ ∈ singularCocyclesB R X A 0) (h : restrict T A 0 φ = restrict T A 0 ψ) : φ = ψ := by
  have h0 := T.isHomologyIso_toSingularChain.eq_zero_of_comp_eq_zero
    (ψ := Finsupp.linearCombination ℤ (φ - ψ)) (by
      rw [linearCombination_comp_singularBoundarySucc R,
        mem_singularCocycles_iff.1 (Submodule.sub_mem _ hφ hψ)]
      exact Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simp)) (by
      refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
      have := congrFun h s
      rw [restrict_apply, restrict_apply] at this
      simp [TriangulationB.toSingularChain, this])
  refine sub_eq_zero.1 (funext fun s => ?_)
  simpa using LinearMap.congr_fun h0 (Finsupp.single s 1)

omit [T2Space X] in
/-- The sum of the restriction of a singular cocycle and a coboundary is a cocycle. -/
theorem restrict_add_mem_ker {n : ℕ} (φ : singularCocyclesB R X A (n + 1))
    (b : (coboundary T A n).range) :
    restrict T A (n + 1) φ + b ∈ (coboundary T A (n + 1)).ker := by
  obtain ⟨-, η, rfl⟩ := b
  rw [AddMonoidHom.mem_ker, map_add, ← restrict_singularCoboundary R,
    mem_singularCocycles_iff.1 φ.2, map_zero, coboundary_coboundary, zero_add]

/-- **The cocycles on the simplices are the pairs of a cohomology class and a coboundary.**  Here
`r` chooses a singular cocycle in each class. -/
theorem bijective_restrict_add {n : ℕ}
    {r : singularCohomologyB R X A (n + 1) → singularCocyclesB R X A (n + 1)}
    (hr : ∀ x, Submodule.Quotient.mk (r x) = x) :
    Function.Bijective fun p : singularCohomologyB R X A (n + 1) × (coboundary T A n).range =>
      (⟨restrict T A (n + 1) (r p.1) + p.2, restrict_add_mem_ker R (r p.1) p.2⟩ :
        (coboundary T A (n + 1)).ker) := by
  constructor
  · rintro ⟨x, -, η, rfl⟩ ⟨y, -, θ, rfl⟩ h
    have h' : restrict T A (n + 1) (r x) + coboundary T A n η =
      restrict T A (n + 1) (r y) + coboundary T A n θ := congrArg Subtype.val h
    obtain rfl : x = y := by
      rw [← hr x, ← hr y]
      refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_of_restrict R (T := T)
        (η := θ - η) (Submodule.sub_mem _ (r x).2 (r y).2) ?_)
      rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add]
      exact h'.trans (add_comm _ _)
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h'))
  · rintro ⟨f, hf⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_restrict_eq R f hf
    let x : singularCohomologyB R X A (n + 1) := Submodule.Quotient.mk ⟨φ, hφ⟩
    obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
      (singularCohomologyB.mk_eq_mk_iff.1 (hr x).symm)
    have h : restrict T A (n + 1) (r x) + coboundary T A n (restrict T A n η) =
        restrict T A (n + 1) φ := by
      rw [← restrict_singularCoboundary R, hη, map_sub]
      exact add_sub_cancel _ _
    exact ⟨⟨x, coboundary T A n (restrict T A n η), _, rfl⟩, Subtype.ext h⟩

/-- The number of cocycles on the simplices in positive degree. -/
theorem natCard_ker_coboundary_succ (n : ℕ) :
    Nat.card (coboundary T A (n + 1)).ker =
      Nat.card (singularCohomologyB R X A (n + 1)) * Nat.card (coboundary T A n).range := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ (bijective_restrict_add R
    (Function.surjInv_eq (Submodule.Quotient.mk_surjective _))))).symm

/-- The number of cocycles on the vertices. -/
theorem natCard_ker_coboundary_zero :
    Nat.card (coboundary T A 0).ker = Nat.card (singularCohomologyB R X A 0) := by
  refine (Nat.card_congr ((Submodule.quotEquivOfEqBot _ ?_).toEquiv.trans
    (Equiv.ofBijective (fun φ : singularCocyclesB R X A 0 =>
      (⟨restrict T A 0 φ, ?_⟩ : (coboundary T A 0).ker)) ⟨fun φ ψ h => ?_, fun f => ?_⟩))).symm
  · exact (Submodule.comap_bot _).trans (Submodule.ker_subtype _)
  · rw [AddMonoidHom.mem_ker, ← restrict_singularCoboundary R, mem_singularCocycles_iff.1 φ.2,
      map_zero]
  · exact Subtype.ext (eq_of_restrict_zero R φ.2 ψ.2 (congrArg Subtype.val h))
  · obtain ⟨φ, hφ, h⟩ := exists_restrict_eq R f.1 f.2
    exact ⟨⟨φ, hφ⟩, Subtype.ext h⟩

omit [T2Space X] in
/-- The cocycles and the coboundaries of the next degree count all cochains. -/
theorem natCard_ker_mul_natCard_range (n : ℕ) :
    Nat.card (coboundary T A n).ker * Nat.card (coboundary T A n).range =
      Nat.card A ^ Nat.card (T.Simplex n) := by
  rw [← Nat.card_fun, mul_comm,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (coboundary T A n)).toEquiv]
  exact ((coboundary T A n).ker.card_eq_card_quotient_mul_card_addSubgroup).symm

/-- **The number of coboundaries of degree two**, for a finite group of coefficients. -/
theorem natCard_range_coboundary_one [Finite A] :
    Nat.card (coboundary T A 1).range * Nat.card A ^ Nat.card (T.Simplex 0) *
        Nat.card (singularCohomologyB R X A 1) =
      Nat.card A ^ Nat.card (T.Simplex 1) * Nat.card (singularCohomologyB R X A 0) := by
  rw [← natCard_ker_mul_natCard_range 0, ← natCard_ker_mul_natCard_range 1,
    natCard_ker_coboundary_zero R, natCard_ker_coboundary_succ R 0]
  ring

end FurtherTheory.SimplicialCochain
