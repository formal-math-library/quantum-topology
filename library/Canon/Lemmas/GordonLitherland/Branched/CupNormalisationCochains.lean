/-
One-cochains that are cocycles on a subset, and cup products of their coboundaries.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.AlgebraicTopology.CupLocal
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.SingularCohomology.KroneckerOne

/-!
# Cochains of degree one that are cocycles on a subset

A `1`-cochain `φ` of a space whose coboundary vanishes on a subset `N` has values on the loops in
`N` which depend only on their free homotopy classes in `N`; when they are all zero, `φ` is on `N`
the coboundary of a `0`-cochain.  The value of `δa ∪ δb` on a `4`-chain with
boundary in `C(A) + C(B)`, where `δa` vanishes on `A` and `δb` on `B`, does not change when a
cochain which is a coboundary on `A`, resp. on `B`, is added to `a`, resp. to `b`.

## Main results

* `AlgebraicTopology.apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn`: homotopy invariance.
* `AlgebraicTopology.exists_isVanishingOn_sub_coboundary_of_loops`: cochains without periods.
* `AlgebraicTopology.apply_ofPath_map_circle_eq_zero`: loops factoring through a circle.
* `AlgebraicTopology.linearCombination_cup_coboundaries_eq_zero_left` and `_right`: the
  invariance of the cup product of two coboundaries.
-/

open CategoryTheory Simplicial Opposite SingularSimplex Set

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

/-- A cochain whose coboundary vanishes on `N` restricts to a cocycle of the space `N`. -/
theorem singularCochainMap_restrict_mem_cocycles {N : Set X} {k : ℕ}
    {φ : singularCochain X A k}
    (hφ : IsVanishingOn (singularCoboundary R X A k φ) N) :
    singularCochainMap R A k ((ContinuousMap.id X).restrict N) φ ∈
      singularCocyclesB R N A k := by
  rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary]
  funext σ
  rw [singularCochainMap_apply]
  refine hφ _ fun t => ?_
  rw [toMap_toSSet_map]
  exact (toMap σ t).2

/-- The value of a restricted cochain on a path of the subspace. -/
theorem singularCochainMap_restrict_ofPath {N : Set X} (φ : singularCochain X A 1) {a b : N}
    (γ : Path a b) :
    singularCochainMap R A 1 ((ContinuousMap.id X).restrict N) φ (ofPath γ) =
      φ (ofPath (γ.map continuous_subtype_val)) := by
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  rfl

/-- Equal parametrised paths, the end points being written differently, give equal simplices. -/
theorem ofPath_eq_ofPath_of_forall {a b a' b' : X} (γ : Path a b) (γ' : Path a' b')
    (h : ∀ s, γ s = γ' s) : ofPath γ = ofPath γ' :=
  ext_toMap fun s => by rw [toMap_ofPath, toMap_ofPath, h]

/-- **Free homotopy invariance.**  A cochain whose coboundary vanishes on `N` has the same value
on two loops joined by a family of closed loops in `N`. -/
theorem apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn {N : Set X} {φ : singularCochain X A 1}
    (hφ : IsVanishingOn (singularCoboundary R X A 1 φ) N)
    (H : C(unitInterval × unitInterval, X)) (hN : ∀ q, H q ∈ N)
    (hH : ∀ r, H (r, 0) = H (r, 1)) {x x' : X} (γ : Path x x) (γ' : Path x' x')
    (h₀ : ∀ s, γ s = H (0, s)) (h₁ : ∀ s, γ' s = H (1, s)) :
    φ (ofPath γ) = φ (ofPath γ') := by
  have hφ' : singularCochainMap R A 1 ((ContinuousMap.id X).restrict N) φ ∈
      SingularCochain.oneCocycles N A := by
    have h := singularCochainMap_restrict_mem_cocycles hφ
    rw [singularCocycles_one_eq] at h
    exact h
  let K : C(unitInterval × unitInterval, N) := ⟨fun q => ⟨H q, hN q⟩, by fun_prop⟩
  let δ : Path (K (0, 0)) (K (1, 0)) :=
    ⟨⟨fun r => K (r, 0), by fun_prop⟩, rfl, rfl⟩
  let α : Path (K (0, 0)) (K (0, 0)) :=
    ⟨⟨fun s => K (0, s), by fun_prop⟩, rfl, Subtype.ext (hH 0).symm⟩
  let β : Path (K (1, 0)) (K (1, 0)) :=
    ⟨⟨fun s => K (1, s), by fun_prop⟩, rfl, Subtype.ext (hH 1).symm⟩
  have h := FundamentalGroup.transport_of_freeHomotopy K (fun r => Subtype.ext (hH r)) α β δ
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk] at h
  have h1 := SingularCochain.map_ofPath_eq_of_homotopic hφ' (Path.Homotopic.Quotient.exact h)
  rw [SingularCochain.map_ofPath_trans hφ', SingularCochain.map_ofPath_trans hφ',
    SingularCochain.map_ofPath_symm hφ'] at h1
  have h2 : singularCochainMap R A 1 ((ContinuousMap.id X).restrict N) φ (ofPath α) =
      singularCochainMap R A 1 ((ContinuousMap.id X).restrict N) φ (ofPath β) := by
    rw [← h1]; abel
  rw [singularCochainMap_restrict_ofPath, singularCochainMap_restrict_ofPath] at h2
  rwa [ofPath_eq_ofPath_of_forall (α.map continuous_subtype_val) γ fun s => (h₀ s).symm,
    ofPath_eq_ofPath_of_forall (β.map continuous_subtype_val) γ' fun s => (h₁ s).symm] at h2

/-- **Cochains without periods.**  A cochain whose coboundary vanishes on `N` and which vanishes
on the loops in `N` is on `N` the coboundary of a `0`-cochain. -/
theorem exists_isVanishingOn_sub_coboundary_of_loops {N : Set X} {φ : singularCochain X A 1}
    (hφ : IsVanishingOn (singularCoboundary R X A 1 φ) N)
    (h : ∀ (x : X) (γ : Path x x), (∀ s, γ s ∈ N) → φ (ofPath γ) = 0) :
    ∃ χ : singularCochain X A 0, IsVanishingOn (φ - singularCoboundary R X A 0 χ) N := by
  set ι : C(N, X) := (ContinuousMap.id X).restrict N with hι
  have hφ' := singularCochainMap_restrict_mem_cocycles hφ
  rw [singularCocycles_one_eq] at hφ'
  have hcob := SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero
    ⟨singularCochainMap R A 1 ι φ, hφ'⟩ fun x γ => by
      change singularCochainMap R A 1 ι φ (ofPath γ) = 0
      rw [hι, singularCochainMap_restrict_ofPath]
      exact h _ _ fun s => (γ s).2
  have hmem : singularCochainMap R A 1 ι φ ∈ singularCoboundariesB R N A 1 :=
    (singularCoboundaries_one_eq R N A).ge
      ((SingularCochain.mem_oneCoboundariesSubmodule R).2 hcob)
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨singularCochainExtend R A 0 ι ψ, fun σ hσ => ?_⟩
  have hσ' : σ = (TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋1⦌)
      (SingularSimplex.ofMap ⟨fun t => ⟨toMap σ t, hσ t⟩, by fun_prop⟩) :=
    ext_toMap fun t => by rw [toMap_toSSet_map, toMap_ofMap]; rfl
  rw [hσ', ← singularCochainMap_apply R A 1 ι
      (φ - singularCoboundary R X A 0 (singularCochainExtend R A 0 ι ψ)),
    map_sub, singularCochainMap_singularCoboundary,
    singularCochainMap_singularCochainExtend 0 ι Subtype.val_injective, hψ, sub_self]
  rfl

/-- A cochain whose coboundary vanishes on `N` and which vanishes on the generating loop of a
circle in `N` vanishes on every loop of that circle. -/
theorem apply_ofPath_map_circle_eq_zero {N : Set X} {φ : singularCochain X ℤ 1}
    (hφ : IsVanishingOn (singularCoboundary ℤ X ℤ 1 φ) N) (γ : C(Circle, X))
    (hγ : ∀ z, γ z ∈ N) (h : φ (ofPath ((Circle.loop 0 1).map γ.continuous)) = 0) {z : Circle}
    (η : Path z z) : φ (ofPath (η.map γ.continuous)) = 0 := by
  have hc : singularCochainMap ℤ ℤ 1 γ φ ∈ singularCocyclesB ℤ Circle ℤ 1 := by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary]
    funext σ
    rw [singularCochainMap_apply]
    exact hφ _ fun t => by rw [toMap_toSSet_map]; exact hγ _
  have h0 : singularCohomologyOneCircle ℤ ℤ (Submodule.Quotient.mk ⟨_, hc⟩) = 0 := by
    rw [singularCohomologyOneCircle_mk]
    change singularCochainMap ℤ ℤ 1 γ φ (ofPath (Circle.loop 0 1)) = 0
    rwa [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  have h0' := (Submodule.Quotient.mk_eq_zero _).1
    ((singularCohomologyOneCircle ℤ ℤ).map_eq_zero_iff.1 h0)
  obtain ⟨ψ, hψ⟩ : singularCochainMap ℤ ℤ 1 γ φ ∈ SingularCochain.oneCoboundaries Circle ℤ :=
    (SingularCochain.mem_oneCoboundariesSubmodule ℤ).1
      ((singularCoboundaries_one_eq ℤ Circle ℤ).le h0')
  have h1 := hψ (ofPath η)
  rwa [δ_zero_ofPath, δ_one_ofPath, sub_self, singularCochainMap_apply,
    SingularSimplex.toSSet_map_ofPath] at h1

/-- If `a` is a coboundary on `A`, the value of `δa ∪ δb` on a chain with boundary in
`C(A) + C(B)` is zero, where `δb` vanishes on `B`. -/
theorem linearCombination_cup_coboundaries_eq_zero_left {A B : Set X}
    {a b : singularCochain X ℤ 1} {χ : singularCochain X ℤ 0}
    (ha : IsVanishingOn (a - singularCoboundary ℤ X ℤ 0 χ) A)
    (hb : IsVanishingOn (singularCoboundary ℤ X ℤ 1 b) B) {c : singularChain X 4}
    (hc : singularChainBoundary X 4 c ∈ singularChainsIn X A 3 ⊔ singularChainsIn X B 3) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2
      (singularCoboundary ℤ X ℤ 1 a) (singularCoboundary ℤ X ℤ 1 b)) c = 0 := by
  have hL := linearCombination_cochainCupAux_boundary (LinearMap.mul ℤ ℤ) (p := 1) (q := 2)
    (N := 4) rfl (a - singularCoboundary ℤ X ℤ 0 χ) (singularCoboundary ℤ X ℤ 1 b) c
  have hδ : singularCoboundary ℤ X ℤ 1 (a - singularCoboundary ℤ X ℤ 0 χ) =
      singularCoboundary ℤ X ℤ 1 a := by
    rw [map_sub, singularCoboundary_singularCoboundary, sub_zero]
  rw [singularCoboundary_singularCoboundary, map_zero, linearCombination_zero_cochain, smul_zero,
    add_zero, hδ] at hL
  obtain ⟨cA, hA, cB, hB, hsum⟩ := Submodule.mem_sup.1 hc
  rw [← hsum, map_add, (ha.cochainCupAux_left _ _ _ _).linearCombination_eq_zero hA,
    (hb.cochainCupAux_right _ _ _ _).linearCombination_eq_zero hB, add_zero] at hL
  rw [cochainCup_eq_cochainCupAux]
  exact hL.symm

/-- If `b` is a coboundary on `B`, the value of `δa ∪ δb` on a chain with boundary in
`C(A) + C(B)` is zero, where `δa` vanishes on `A`. -/
theorem linearCombination_cup_coboundaries_eq_zero_right {A B : Set X}
    {a b : singularCochain X ℤ 1} {χ : singularCochain X ℤ 0}
    (ha : IsVanishingOn (singularCoboundary ℤ X ℤ 1 a) A)
    (hb : IsVanishingOn (b - singularCoboundary ℤ X ℤ 0 χ) B) {c : singularChain X 4}
    (hc : singularChainBoundary X 4 c ∈ singularChainsIn X A 3 ⊔ singularChainsIn X B 3) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2
      (singularCoboundary ℤ X ℤ 1 a) (singularCoboundary ℤ X ℤ 1 b)) c = 0 := by
  have hL := linearCombination_cochainCupAux_boundary (LinearMap.mul ℤ ℤ) (p := 2) (q := 1)
    (N := 4) rfl (singularCoboundary ℤ X ℤ 1 a) (b - singularCoboundary ℤ X ℤ 0 χ) c
  have hδ : singularCoboundary ℤ X ℤ 1 (b - singularCoboundary ℤ X ℤ 0 χ) =
      singularCoboundary ℤ X ℤ 1 b := by
    rw [map_sub, singularCoboundary_singularCoboundary, sub_zero]
  rw [singularCoboundary_singularCoboundary, map_zero, LinearMap.zero_apply,
    linearCombination_zero_cochain, zero_add ((-1 : ℤ) ^ 2 • _), hδ] at hL
  obtain ⟨cA, hA, cB, hB, hsum⟩ := Submodule.mem_sup.1 hc
  rw [← hsum, map_add, (ha.cochainCupAux_left _ _ _ _).linearCombination_eq_zero hA,
    (hb.cochainCupAux_right _ _ _ _).linearCombination_eq_zero hB, add_zero] at hL
  rw [cochainCup_eq_cochainCupAux]
  simpa using hL.symm

/-- The value of a cup product of integral cochains, read in the real numbers. -/
theorem intCast_linearCombination_cochainCup {p q : ℕ} (a : singularCochain X ℤ p)
    (b : singularCochain X ℤ q) (c : singularChain X (p + q)) :
    (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q a b) c : ℝ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) p q
        (fun τ => (a τ : ℝ)) (fun τ => (b τ : ℝ))) c := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun σ _ => by simp [cochainCup, zsmul_eq_mul]

end AlgebraicTopology
