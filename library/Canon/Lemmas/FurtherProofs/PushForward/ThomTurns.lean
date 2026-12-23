/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Spinors.ThomTorus
import Canon.Lemmas.FurtherProofs.PushForward.OpenEmbedding
import Canon.Lemmas.FurtherProofs.PushForward.ThomForm
import Canon.Lemmas.FurtherProofs.PushForward.TorusCharacters

/-!
# The Thom class on fixed vectors

A group fixes a part of a representation and turns planes that span the rest, by angles that depend
on the parameters of a connected family of its elements.  Then the Thom class, pulled back to the
fixed vectors, is their Thom class times a virtual representation, whose character is a product over
the planes.

## Main results

* `KTheory.SpinorModule.exists_symbolClass_turns`: the class of the symbol on the fixed vectors.
* `KTheory.SpinorModule.exists_scalarThomClass_eq_bottClass`: the Thom class of a fixed space.
* `KTheory.SpinorModule.exists_scalarPull_turns`: the Thom class on fixed vectors.
-/

noncomputable section

open Matrix Module Topology
open KTheory.Spinors FurtherProofs.CoherentStates
open scoped Kronecker OnePoint

namespace KTheory

/-- The alternating sum of the eigenvalues of turns is a product over the planes. -/
theorem sum_planeSign_turnPhase {P : ℕ} (θ : Fin P → ℝ) :
    ∑ s, (planeSign s : ℂ) * turnPhase θ s =
      ∏ j, (Complex.exp (θ j * Complex.I) - Complex.exp (-θ j * Complex.I)) := by
  have h (j : Fin P) : Complex.exp (θ j * Complex.I) - Complex.exp (-θ j * Complex.I) =
      ∑ s : Bool, (if s then -1 else 1) *
        Complex.exp ((if s then -(θ j : ℂ) else θ j) * Complex.I) := by
    simp
    ring
  simp only [h, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib,
    ← Complex.exp_sum, ← Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by simp [planeSign, turnPhase]

section

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- Exterior products with classes of representations are the action of the representation ring. -/
theorem exteriorMul_eq_repAct {X : Type*} [TopologicalSpace X] [MulAction K X]
    [ContinuousConstSMul K X] (a : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)))
    (b : equivariantK0 (onePointAction X (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)) :
    exteriorMul X (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) b a = repAct a b := by
  have h := isCommutingPair_numbers (onePointAction X (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
  have h' : IsCommutingPair _ _ _ (AlgHom.id ℂ C(OnePoint X, ℂ)) (Algebra.ofId ℂ _) :=
    ⟨fun x y => (h.commute y x).symm, h.equivariant_right, h.equivariant_left⟩
  exact (k0Product_congr (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl) _ h' b a).trans
    (k0Product_comm h h' a b)

end

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q) {K : Type*} [Group K]

/-- The symbol of spinors along a proper map and a homomorphism. -/
theorem isProperSymbol_along [T2Space V] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction K X] {ψ : K →* G} {v : X → V} (hv : IsProperMap v)
    (hvg : ∀ k x, v (k • x) = ψ k • v x) :
    IsProperSymbol (S.evenRep.comp ψ) (S.oddRep.comp ψ) (fun x => S.halfClifford (v x))
      fun x => q (v x) where
  continuous_symbol := S.isProperSymbol.continuous_symbol.comp hv.continuous
  continuous_norm := S.continuous_form.comp hv.continuous
  nonneg x := S.form_nonneg _
  tendsto := by
    rw [Filter.coclosedCompact_eq_cocompact]
    refine S.tendsto_form.comp fun s hs => ?_
    obtain ⟨C, hC, h⟩ := Filter.mem_cocompact.1 hs
    exact Filter.mem_cocompact.2 ⟨_, hv.isCompact_preimage hC, fun x hx => h hx⟩
  conjTranspose_mul x := S.isProperSymbol.conjTranspose_mul _
  mul_conjTranspose x := S.isProperSymbol.mul_conjTranspose _
  equivariant k x := (S.isProperSymbol.equivariant (ψ k) (v x)).trans (by rw [hvg]; rfl)
  invariant k x := by rw [hvg, S.form_smul]

variable [TopologicalSpace K] {ψ : K →* G} (hψ : Continuous ψ) {W : Type*} [AddCommGroup W]
  [Module ℝ W] [TopologicalSpace W] [T2Space W] {k P : ℕ} (hk : S.m = k + P)
  (e : W ≃L[ℝ] (Fin (2 * k) → ℝ)) (Φ : (W × (Fin P → ℂ)) →ₗ[ℝ] V)
  (hq : ∀ w z, q (Φ (w, z)) = e w ⬝ᵥ e w + ∑ j, Complex.normSq (z j))
  {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {γ : Y → K} (hγ : Continuous γ)
  (hγs : Function.Surjective γ) {θ : Y → Fin P → ℝ} (hθ : Continuous θ) {y₀ : Y}
  (hγ₀ : γ y₀ = 1) (hθ₀ : θ y₀ = 0) (hdet : ∀ y, (S.rep (ψ (γ y))).det = 1)
  (hrot : ∀ y w z, ψ (γ y) • Φ (w, z) =
    Φ (w, fun j => Complex.exp (2 * θ y j * Complex.I) * z j))
  (hs : IsProperSymbol (X := WithTrivialAction K W) (S.evenRep.comp ψ) (S.oddRep.comp ψ)
    (fun x => S.halfClifford (Φ (x.out, 0))) fun x => q (Φ (x.out, 0)))

include hk hq hγ hγs hθ hγ₀ hθ₀ hdet hrot in
/-- **The Thom class on fixed vectors** is the Bott class times a virtual representation. -/
theorem exists_symbolClass_turns : ∃ (ε : ℤˣ) (a : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))),
    (∀ y, equivariantK0.character (γ y) a = (ε : ℤ) *
      ∏ j, (Complex.exp (θ y j * Complex.I) - Complex.exp (-θ y j * Complex.I))) ∧
    hs.symbolClass (S.continuous_evenRep.comp hψ) (S.continuous_oddRep.comp hψ) =
      repAct a (bottClass K e) := by
  obtain ⟨U, σ, hU, hU', hcl, hE, hR⟩ := exists_unitary_spinorModule S hk
    (Φ ∘ₗ (e.symm.toLinearMap.prodMap LinearMap.id)) (fun u z => by simp [hq]) (hψ.comp hγ) hθ
    (y₀ := y₀) (by simp [hγ₀]) hθ₀ hdet fun y u z => by simp [hrot]
  let a₀ : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  have hdiag (y : Y) : Uᴴ * S.rep (ψ (γ y)) * U = diagonal fun i => turnPhase (θ y) i.2 :=
    (Matrix.mul_assoc _ _ _).trans ((congrArg (Uᴴ * ·) (hR y)).trans
      ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) hU).trans (Matrix.one_mul _))))
  let χ (s : Fin P → Bool) : K →* ℂ :=
    { toFun := fun g => (Uᴴ * S.rep (ψ g) * U) (a₀, s) (a₀, s)
      map_one' := by rw [map_one, map_one, Matrix.mul_one, hU, one_apply_eq]
      map_mul' := fun g g' => by
        have h : Uᴴ * S.rep (ψ (g * g')) * U =
            (Uᴴ * S.rep (ψ g) * U) * (Uᴴ * S.rep (ψ g') * U) := by
          simp only [map_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U, hU', Matrix.one_mul]
        obtain ⟨y, rfl⟩ := hγs g
        obtain ⟨y', rfl⟩ := hγs g'
        rw [h, hdiag, hdiag, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq,
          diagonal_apply_eq] }
  have hχ (s : Fin P → Bool) : Continuous (χ s) :=
    ((continuous_const.matrix_mul (S.continuous_rep.comp hψ)).matrix_mul
      continuous_const).matrix_elem _ _
  have hsign (s : Fin P → Bool) : IsUnit (planeSign s) :=
    IsUnit.prod_iff.2 fun j _ => by split_ifs <;> simp
  refine ⟨σ, ∑ s, ((σ * (hsign s).unit : ℤˣ) : ℤ) • charClass (χ s) (hχ s), fun y => ?_, ?_⟩
  · rw [map_sum, ← sum_planeSign_turnPhase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h : χ s (γ y) = turnPhase (θ y) s :=
      (congrFun (congrFun (hdiag y) (a₀, s)) (a₀, s)).trans (diagonal_apply_eq _ _)
    rw [map_zsmul, character_charClass, h, zsmul_eq_mul, Units.val_mul, IsUnit.unit_spec,
      Int.cast_mul, mul_assoc]
  · rw [← exteriorMul_eq_repAct]
    refine symbolClass_eq_alternating_sum S ψ (fun w => Φ (w, 0)) e (fun w => by simp [hq]) hs
      (fun s => σ * (hsign s).unit) χ hχ hU hU' (fun w => ?_) ?_ (fun g => ?_) _ _
    · simpa using hcl (e w)
    · refine hE.trans ((Matrix.mul_smul U _ _).symm.trans (congrArg (U * ·) ?_))
      ext a b
      simp only [Matrix.smul_apply, kroneckerMap_apply, diagonal_apply, smul_eq_mul]
      split_ifs <;> simp [mul_left_comm]
    · obtain ⟨y, rfl⟩ := hγs g
      refine (hR y).trans (congrArg (fun d => U * diagonal d) (funext fun i => ?_))
      exact ((congrFun (congrFun (hdiag y) (a₀, i.2)) (a₀, i.2)).trans (diagonal_apply_eq _ _)).symm

variable [IsTopologicalGroup K] [CompactSpace K] [PreconnectedSpace K] [IsTopologicalAddGroup W]
  [ContinuousSMul ℝ W] {q₀ : WithTrivialAction K W → ℝ}
  (S₀ : SpinorModule K (WithTrivialAction K W) q₀) (hS₀ : ∀ k, S₀.rep k = 1)

include hS₀ in
/-- **The Thom class of a fixed space** with trivial spinors is the Bott class of any coordinates,
up to a sign. -/
theorem exists_scalarThomClass_eq_bottClass :
    ∃ ε : ℤˣ, S₀.scalarThomClass = (ε : ℤ) • bottClass K e := by
  have : IsTopologicalAddGroup (WithTrivialAction K W) := inferInstanceAs (IsTopologicalAddGroup W)
  have : ContinuousSMul ℝ (WithTrivialAction K W) := inferInstanceAs (ContinuousSMul ℝ W)
  let T : WithTrivialAction K W →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * k)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (2 * k) → ℝ)).symm.toLinearMap ∘ₗ e.toLinearMap
  have hT (x : WithTrivialAction K W) : e x.out ⬝ᵥ e x.out = ‖T x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have h := S₀.exists_form (T := T) ((WithLp.linearEquiv 2 ℝ _).symm.injective.comp e.injective)
    (fun _ _ => rfl) hT
  obtain ⟨S', hS', hrep⟩ := h
  have hm : S'.m = k + 0 := by
    have h : 2 * S'.m = finrank ℝ W := S'.finrank_eq.symm
    rw [e.toLinearEquiv.finrank_eq, finrank_pi, Fintype.card_fin] at h
    omega
  let Φ : (W × (Fin 0 → ℂ)) →ₗ[ℝ] WithTrivialAction K W :=
    { toFun := fun p => WithTrivialAction.mk p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := S'.exists_symbolClass_turns (ψ := MonoidHom.id K) continuous_id hm e Φ
    (fun w z => (add_zero (e w ⬝ᵥ e w)).symm) (γ := id) continuous_id Function.surjective_id
    (θ := fun _ => 0) continuous_const (y₀ := 1) rfl rfl (fun k => by simp [hrep k (hS₀ k)])
    (fun _ _ _ => rfl) S'.isProperSymbol
  obtain ⟨ε, a, ha, h⟩ := h
  have ha' : a = (ε : ℤ) • repOne K := equivariantK0.eq_of_character_eq fun g => by
    rw [map_zsmul, character_repOne, zsmul_one]
    simpa using ha g
  refine ⟨ε, hS'.symm.trans (h.trans ?_)⟩
  rw [ha', map_zsmul, AddMonoidHom.smul_apply, repAct_repOne]

variable [T2Space V] [ContinuousSMul G V] {v : WithTrivialAction K W → V} (hv : IsProperMap v)
  (hvg : ∀ k x, v (k • x) = ψ k • v x) (hvΦ : ∀ x, v x = Φ (x.out, 0))

include hk hq hγ hγs hθ hγ₀ hθ₀ hdet hrot hvΦ hS₀ in
/-- **The Thom class pulled back to fixed vectors** is that of the fixed vectors times a virtual
representation. -/
theorem exists_scalarPull_turns : ∃ (ε : ℤˣ) (a : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))),
    (∀ y, equivariantK0.character (γ y) a = (ε : ℤ) *
      ∏ j, (Complex.exp (θ y j * Complex.I) - Complex.exp (-θ y j * Complex.I))) ∧
    scalarPull hψ hv hvg S.thomClass = repAct a S₀.thomClass := by
  obtain rfl : v = fun x => Φ (x.out, 0) := funext hvΦ
  have hs := S.isProperSymbol_along hv hvg
  obtain ⟨ε, a, ha, h⟩ :=
    S.exists_symbolClass_turns hψ hk e Φ hq hγ hγs hθ hγ₀ hθ₀ hdet hrot hs
  obtain ⟨ε₀, h₀⟩ := exists_scalarThomClass_eq_bottClass e S₀ hS₀
  refine ⟨ε₀ * ε, (ε₀ : ℤ) • a, fun y => ?_, injective_map_scalarValues ?_⟩
  · rw [map_zsmul, ha, zsmul_eq_mul]
    push_cast
    ring
  · rw [map_repAct, S₀.map_thomClass]
    refine (S.map_scalarValues_restrictMap_thomClass hψ hv hvg hs).trans (h.trans ?_)
    change _ = repAct _ S₀.scalarThomClass
    rw [h₀, map_zsmul, map_zsmul, AddMonoidHom.smul_apply, smul_smul, Int.units_coe_mul_self,
      one_smul]

end SpinorModule

end KTheory
