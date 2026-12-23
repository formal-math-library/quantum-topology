import Canon.Lemmas.Associator.GroupLike
import Canon.Lemmas.Associator.Infinitesimal
import Canon.Lemmas.Associator.PentagonHexagon.CocycleVanish
import Canon.Lemmas.Associator.RationalForm
import Canon.Lemmas.Links.Associator.GrothendieckTeichmullerCocycle
import Canon.Lemmas.Links.Associator.GrothendieckTeichmullerDynkin

/-!
# Elements of the Grothendieck–Teichmüller Lie algebra as infinitesimal symmetries

Let `ψ` be a Lie polynomial in two variables over a commutative `ℚ`-algebra that satisfies the
two-cycle, hexagon and pentagon relations of the Grothendieck–Teichmüller Lie algebra. Then
`⁅ψ(A, B), A⁆ = ⁅ψ(B, C), C⁆` for `C = -A - B`: the two sides differ by `G(A, C)` for a primitive
polynomial `G(x, y)` of degree at least three with
`G(x + y, z) + G(x, y) = G(x, y + z) + G(y, z)`, and such a polynomial vanishes. So the
noncommutative polynomial of `ψ` is an infinitesimal symmetry of the associator relations.

## Main statements

* `Published.Links.GrothendieckTeichmuller.side_eq_zero`: the relation with brackets.
* `Published.Links.GrothendieckTeichmuller.isInfinitesimalSymmetry_toFreeAlgebra_iff`.
* `Published.Links.GrothendieckTeichmuller.grtPart_eq_bot`: the parts of degree less than two are
  zero.
-/

open TensorProduct Published.Associator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published.Links.GrothendieckTeichmuller

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Change of coefficients -/

/-- Applying a linear form to the coefficients of a polynomial. -/
theorem repr_ratRetract {X : Type*} (ρ : R →ₗ[ℚ] ℚ) (G : FreeAlgebra R X) (w : FreeMonoid X) :
    (FreeAlgebra.basisFreeMonoid ℚ X).repr
        (Associator.ratRetract ρ (Associator.freeCoord R X) G) w =
      ρ ((FreeAlgebra.basisFreeMonoid R X).repr G w) := by
  obtain ⟨f, rfl⟩ := (FreeAlgebra.basisFreeMonoid R X).repr.symm.surjective G
  rw [LinearEquiv.apply_symm_apply]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]
  | single v c =>
    have h : FreeAlgebra.basisFreeMonoid R X v =
        Associator.freeCast R X (FreeAlgebra.basisFreeMonoid ℚ X v) := by
      simp only [FreeAlgebra.basisFreeMonoid_apply]
      refine DFunLike.congr_fun (?_ : FreeMonoid.lift (FreeAlgebra.ι R) =
        (Associator.freeCast R X : FreeAlgebra ℚ X →* FreeAlgebra R X).comp
          (FreeMonoid.lift (FreeAlgebra.ι ℚ))) v
      exact FreeMonoid.hom_eq fun x => by simp
    rw [Module.Basis.repr_symm_single, h, (Associator.isRationalForm_free R X).ratRetract_smul,
      map_smul, Module.Basis.repr_self]
    classical
    simp [Finsupp.single_apply, apply_ite ρ]

/-- A polynomial is zero if all linear forms on its coefficients give zero. -/
theorem eq_zero_of_ratRetract {X : Type*} {G : FreeAlgebra R X}
    (h : ∀ ρ : R →ₗ[ℚ] ℚ, Associator.ratRetract ρ (Associator.freeCoord R X) G = 0) : G = 0 := by
  refine (FreeAlgebra.basisFreeMonoid R X).repr.injective (Finsupp.ext fun w => ?_)
  rw [map_zero, Finsupp.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro ρ
  rw [← repr_ratRetract ρ G w, h ρ, map_zero, Finsupp.zero_apply]

/-- A primitive polynomial `G(x, y)` over a commutative `ℚ`-algebra, homogeneous of degree at least
three, with `G(x + y, z) + G(x, y) = G(x, y + z) + G(y, z)` is zero. -/
theorem eq_zero_of_cocycle {n : ℕ} (hn : 3 ≤ n) {G : FreeAlgebra R (Fin 2)}
    (hG : G ∈ FreeAlgebra.gradedPart R (Fin 2) n)
    (hprim : Associator.freeComul R (Fin 2) G = G ⊗ₜ[R] 1 + 1 ⊗ₜ[R] G)
    (h : FreeAlgebra.lift R
          ![FreeAlgebra.ι R (0 : Fin 3) + FreeAlgebra.ι R 1, FreeAlgebra.ι R 2] G +
        FreeAlgebra.lift R ![FreeAlgebra.ι R (0 : Fin 3), FreeAlgebra.ι R 1] G =
      FreeAlgebra.lift R
          ![FreeAlgebra.ι R (0 : Fin 3), FreeAlgebra.ι R 1 + FreeAlgebra.ι R 2] G +
        FreeAlgebra.lift R ![FreeAlgebra.ι R (1 : Fin 3), FreeAlgebra.ι R 2] G) : G = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (Module.subsingleton R (FreeAlgebra R (Fin 2))).elim _ _
  obtain ⟨ρ₀, hρ₀⟩ := (Algebra.linearMap ℚ R).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ R).injective)
  replace hρ₀ : ρ₀ 1 = 1 := by simpa using LinearMap.congr_fun hρ₀ 1
  have hf := Associator.isRationalForm_free R (Fin 2)
  have hf' := Associator.isRationalForm_free R (Fin 3)
  have hs := Associator.isRationalForm_square R (Fin 2)
  refine eq_zero_of_ratRetract fun ρ => ?_
  refine Associator.eq_zero_of_cocycle hn (Associator.ratRetract_mem_gradedPart _ hG) ?_ ?_
  · refine hs.cast_injective hρ₀ ?_
    have h0 := hf.map_ratPart (ρ := ρ) hs (Associator.freeComul R (Fin 2))
      (fun x => ⟨_, (Associator.freeComul_freeCast R (Fin 2) x).symm⟩) G
    have h1 := hf.map_ratPart (ρ := ρ) hs Algebra.TensorProduct.includeLeft
      (fun x => ⟨x ⊗ₜ 1, by simp⟩) G
    have h2 := hf.map_ratPart (ρ := ρ) hs Algebra.TensorProduct.includeRight
      (fun x => ⟨1 ⊗ₜ x, by simp⟩) G
    rw [← Associator.freeComul_freeCast, map_add, Associator.squareCast_tmul,
      Associator.squareCast_tmul, map_one]
    refine h0.trans ?_
    rw [hprim, map_add]
    exact (congrArg₂ (· + ·) h1 h2).symm
  · have key : ∀ u v : FreeAlgebra ℚ (Fin 3),
        FreeAlgebra.lift ℚ ![u, v] (Associator.ratRetract ρ (Associator.freeCoord R (Fin 2)) G) =
          Associator.ratRetract ρ (Associator.freeCoord R (Fin 3)) (FreeAlgebra.lift R
            ![Associator.freeCast R (Fin 3) u, Associator.freeCast R (Fin 3) v] G) := by
      intro u v
      refine hf'.cast_injective hρ₀ ?_
      rw [← Associator.lift_freeCast (L := R)]
      exact hf.map_ratPart hf' _ (fun x => ⟨_, (Associator.lift_freeCast (L := R) _ u v x).symm⟩) G
    rw [key, key, key, key, ← map_add, ← map_add]
    simp only [map_add (Associator.freeCast R (Fin 3)), Associator.freeCast_ι]
    rw [h]

/-! ### The bracket relation -/

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

omit [Algebra ℚ R] in
/-- A homomorphism from a Lie algebra to an associative algebra carries the value of a Lie
polynomial to the value of its noncommutative polynomial. -/
theorem map_lieValue_eq_lift {L S : Type*} [LieRing L] [LieAlgebra R L] [Ring S] [Algebra R S]
    (φ : L →ₗ⁅R⁆ S) (a b : L) (ψ : FreeLieAlgebra R (Fin 2)) :
    φ (lieValue R a b ψ) =
      FreeAlgebra.lift R ![φ a, φ b] (FreeLieAlgebra.toFreeAlgebra R (Fin 2) ψ) := by
  have h : φ.comp (FreeLieAlgebra.lift R ![a, b]) =
      (FreeAlgebra.lift R ![φ a, φ b]).toLieHom.comp (FreeLieAlgebra.toFreeAlgebra R (Fin 2)) :=
    FreeLieAlgebra.hom_ext fun i => by fin_cases i <;> simp [FreeLieAlgebra.toFreeAlgebra]
  exact DFunLike.congr_fun h ψ

variable {n : ℕ} {ψ : FreeLieAlgebra R (Fin 2)}

/-- The relation `⁅x, ψ(-x - y, x)⁆ + ⁅y, ψ(-x - y, y)⁆ = 0` for an element of the
Grothendieck–Teichmüller Lie algebra of degree at least two. -/
theorem side_eq_zero (hn : 2 ≤ n) (hψ : ψ ∈ grtPart R n) :
    side ψ (FreeLieAlgebra.of R (0 : Fin 2)) (FreeLieAlgebra.of R 1) = 0 := by
  refine toFreeAlgebra_injective ?_
  rw [map_zero]
  refine eq_zero_of_cocycle (n := n + 1) (by omega) ?_ (freeComul_toFreeAlgebra _) ?_
  · have hx : ∀ i : Fin 2, FreeLieAlgebra.toFreeAlgebra R (Fin 2) (FreeLieAlgebra.of R i) ∈
        FreeAlgebra.gradedPart R (Fin 2) 1 := fun i =>
      FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (FreeLieAlgebra.of_mem_gradedPart_one i)
    have hw := sub_mem (neg_mem (hx 0)) (hx 1)
    have hv : ∀ i : Fin 2, FreeLieAlgebra.toFreeAlgebra R (Fin 2)
        ⁅FreeLieAlgebra.of R i, lieValue R (-FreeLieAlgebra.of R (0 : Fin 2) -
          FreeLieAlgebra.of R 1) (FreeLieAlgebra.of R i) ψ⁆ ∈
        FreeAlgebra.gradedPart R (Fin 2) (n + 1) := fun i => by
      have h := Associator.lift_mem_gradedPart (Y := Fin 2)
        (ℓ := ![-FreeLieAlgebra.toFreeAlgebra R (Fin 2) (FreeLieAlgebra.of R 0) -
          FreeLieAlgebra.toFreeAlgebra R (Fin 2) (FreeLieAlgebra.of R 1),
          FreeLieAlgebra.toFreeAlgebra R (Fin 2) (FreeLieAlgebra.of R i)])
        (fun j => by fin_cases j; exacts [hw, hx i]) n _
        (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart hψ.1.1.1)
      rw [LieHom.map_lie, map_lieValue_eq_lift, LieRing.of_associative_ring_bracket, map_sub,
        map_neg]
      refine sub_mem ?_ (SetLike.mul_mem_graded h (hx i))
      rw [add_comm]
      exact SetLike.mul_mem_graded (hx i) h
    rw [side, map_add]
    exact add_mem (hv 0) (hv 1)
  have key : ∀ a b : DrinfeldKohnoLieAlgebra R 4, toChords R 4 (side ψ a b) =
      FreeAlgebra.lift R ![toChords R 4 a, toChords R 4 b] (FreeLieAlgebra.toFreeAlgebra R (Fin 2)
        (side ψ (FreeLieAlgebra.of R (0 : Fin 2)) (FreeLieAlgebra.of R 1))) := by
    intro a b
    rw [← map_lieValue_eq_lift, lieValue, LieHom.coe_toLinearMap,
      map_side (FreeLieAlgebra.lift R ![a, b])]
    simp
  have e := congrArg (toChords R 4) (side_cocycle hn hψ)
  rw [map_add, map_add, key, key, key, key] at e
  refine HorizontalAlgebra.strandFree_injective (k := R) (Fin.last 3) ?_
  have hι : ∀ i : Fin 3, HorizontalAlgebra.strandFree R (Fin.last 3) (FreeAlgebra.ι R i) =
      toChords R 4 (genFamily R i.castSucc 3) := fun i => by
    have h : i.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last i).ne
    rw [genFamily_of_ne R h, toChords_gen]
    exact HorizontalAlgebra.strandFree_ι (k := R) (Fin.last 3) i
  rw [map_add, map_add, Associator.IsInfinitesimalSymmetry.map_lift,
    Associator.IsInfinitesimalSymmetry.map_lift, Associator.IsInfinitesimalSymmetry.map_lift,
    Associator.IsInfinitesimalSymmetry.map_lift, map_add, map_add, hι, hι, hι]
  rw [map_add, map_add] at e
  exact e

/-! ### Infinitesimal symmetries -/

/-- Over a commutative `ℚ`-algebra the polynomial of a Lie element is an infinitesimal symmetry of
degree `n` exactly when `n ≥ 2` and the Lie element is homogeneous of degree `n` and satisfies the
two-cycle, hexagon and pentagon relations. -/
theorem isInfinitesimalSymmetry_toFreeAlgebra_iff :
    Associator.IsInfinitesimalSymmetry n (FreeLieAlgebra.toFreeAlgebra R (Fin 2) ψ) ↔
      2 ≤ n ∧ ψ ∈ grtPart R n := by
  have hof : ∀ i : Fin 2, FreeLieAlgebra.toFreeAlgebra R (Fin 2) (FreeLieAlgebra.of R i) =
      FreeAlgebra.ι R i := FreeLieAlgebra.lift_of_apply _
  have hid : ∀ q, FreeAlgebra.lift R ![FreeAlgebra.ι R (0 : Fin 2), FreeAlgebra.ι R 1] q = q := by
    intro q
    have h : FreeAlgebra.lift R ![FreeAlgebra.ι R (0 : Fin 2), FreeAlgebra.ι R 1] =
        AlgHom.id R _ := FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp)
    exact DFunLike.congr_fun h q
  constructor
  · intro h
    obtain ⟨φ, hφ, e⟩ := exists_toFreeAlgebra_eq (by have := h.two_le; omega) h.mem h.primitive
    obtain rfl := toFreeAlgebra_injective e
    refine ⟨h.two_le, ⟨⟨hφ, ?_⟩, ?_⟩, ?_⟩
    · refine LinearMap.mem_eqLocus.2 (toFreeAlgebra_injective ?_)
      simp only [LinearMap.neg_apply, map_neg, map_lieValue_eq_lift, hof, hid]
      exact (neg_eq_of_add_eq_zero_right h.swap).symm
    · refine LinearMap.mem_ker.2 (toFreeAlgebra_injective ?_)
      simp only [LinearMap.add_apply, map_add, map_sub, map_neg, map_zero, map_lieValue_eq_lift,
        hof, hid]
      rw [← h.cyclic]
      abel
    · refine LinearMap.mem_eqLocus.2 (toChords_injective ?_)
      simp only [LinearMap.add_apply, map_add, map_lieValue_eq_lift, toChords_gen]
      exact h.pentagon
  · rintro ⟨hn, hψ⟩
    have hswap := congrArg (FreeLieAlgebra.toFreeAlgebra R (Fin 2))
      (LinearMap.mem_eqLocus.1 hψ.1.1.2)
    have hhex := congrArg (FreeLieAlgebra.toFreeAlgebra R (Fin 2)) (LinearMap.mem_ker.1 hψ.1.2)
    have hpen := congrArg (toChords R 4) (LinearMap.mem_eqLocus.1 hψ.2)
    simp only [LinearMap.neg_apply, LinearMap.add_apply, map_add, map_sub, map_neg, map_zero,
      map_lieValue_eq_lift, hof, hid, toChords_gen] at hswap hhex hpen
    refine ⟨FreeLieAlgebra.toFreeAlgebra_mem_gradedPart hψ.1.1.1, hn, freeComul_toFreeAlgebra ψ,
      ?_, ?_, ?_, hpen⟩
    · rw [add_comm, ← eq_neg_iff_add_eq_zero]
      exact hswap
    · rw [← hhex]
      abel
    · have h := congrArg (FreeLieAlgebra.lift R ![FreeLieAlgebra.of R (0 : Fin 2),
        -FreeLieAlgebra.of R (0 : Fin 2) - FreeLieAlgebra.of R 1]) (side_eq_zero hn hψ)
      rw [map_side, map_zero, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply] at h
      replace h := congrArg (FreeLieAlgebra.toFreeAlgebra R (Fin 2)) h
      simp only [side, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, LieHom.map_lie, map_sub,
        map_neg, map_zero, map_lieValue_eq_lift, hof] at h
      have e : -FreeAlgebra.ι R (0 : Fin 2) - (-FreeAlgebra.ι R 0 - FreeAlgebra.ι R 1) =
          FreeAlgebra.ι R 1 := by abel
      rw [e, ← neg_eq_iff_eq_neg.2 hswap, lie_neg, lie_skew] at h
      exact (eq_neg_of_add_eq_zero_left h).trans (lie_skew _ _)

omit [Algebra ℚ R] in
/-- The Grothendieck–Teichmüller Lie algebra has no elements of degree less than two. -/
theorem grtPart_eq_bot (hn : n < 2) : grtPart R n = ⊥ := by
  refine eq_bot_iff.2 fun ψ hψ => ?_
  have hmem : ψ ∈ FreeLieAlgebra.gradedPart R (Fin 2) n := hψ.1.1.1
  interval_cases n
  · rwa [FreeLieAlgebra.gradedPart_zero] at hmem
  · rw [FreeLieAlgebra.gradedPart_one, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, rfl⟩ := hmem
    have key : ∀ z : Sym2 (Fin 4), ∃ φ : DrinfeldKohnoLieAlgebra R 4 →ₗ⁅R⁆ R,
        ∀ (i j : Fin 4) (h : i ≠ j), φ (gen R i j h) = if s(i, j) = z then 1 else 0 := fun z =>
      exists_lieHom R (fun i j => if s(i, j) = z then 1 else 0) (fun i j _ => by rw [Sym2.eq_swap])
        (fun _ _ _ _ _ _ _ _ _ _ => by
          rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])
        (fun _ _ _ _ _ _ => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])
    have hpen := LinearMap.mem_eqLocus.1 hψ.2
    obtain ⟨φ₁, h₁⟩ := key s(0, 1)
    obtain ⟨φ₂, h₂⟩ := key s(2, 3)
    have e₁ : c 0 = 0 := by simpa [lieValue, h₁] using congrArg φ₁ hpen
    have e₂ : c 1 = 0 := by simpa [lieValue, h₂] using congrArg φ₂ hpen
    simp [e₁, e₂]

end Published.Links.GrothendieckTeichmuller
