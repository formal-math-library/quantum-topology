/-
The state of one configuration of all sites.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Lemmas.Quantum.Lattice.ProductState

/-!
# The state of a configuration

A choice of a basis vector at each of countably many sites gives a state of the quasi-local
algebra whose value at an operator of a finite volume is its diagonal entry at that choice. This
is `Quantum.Lattice.IsVacuum` for local spaces of any dimensions and any configuration.

## Main results

* `Quantum.Lattice.exists_isState_configuration`: the state.
-/

open Filter Topology
open scoped ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The projection of a configuration of a larger volume lies below that of a smaller one. -/
theorem includeOp_matrixUnit_mul (c : ∀ x, Fin (d x)) {X Λ : Finset V} (h : X ⊆ Λ) :
    includeOp h (matrixUnit X (fun x => c x) fun x => c x) *
        matrixUnit Λ (fun x => c x) (fun x => c x) =
      matrixUnit Λ (fun x => c x) fun x => c x := by
  refine opMatrix_injective ?_
  rw [show ∀ a b : VolumeOp d Λ, opMatrix (a * b) = opMatrix a * opMatrix b from map_mul _,
    opMatrix_matrixUnit]
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun x : Λ => c x)
    (fun w _ hw => by rw [Matrix.single_apply, if_neg fun h' => hw h'.1.symm, mul_zero])
    (by simp)]
  by_cases hu : u = fun x : Λ => c x
  · subst hu
    rw [opMatrix_includeOp, if_pos fun _ _ => rfl, opMatrix_matrixUnit,
      Matrix.single_apply_same, one_mul]
  · have hz : opMatrix (includeOp h (matrixUnit X (fun x => c x) fun x => c x)) u
        (fun x : Λ => c x) = 0 := by
      rw [opMatrix_includeOp]
      split_ifs with hout
      · rw [opMatrix_matrixUnit, Matrix.single_apply, if_neg fun h' => hu (funext fun x => ?_)]
        by_cases hx : (x : V) ∈ X
        · exact (congrFun h'.1 ⟨x, hx⟩).symm
        · exact hout x hx
      · rfl
    rw [hz, zero_mul, Matrix.single_apply, if_neg fun h' => hu h'.1.symm]

/-- **The state of a configuration.** -/
theorem exists_isState_configuration [Countable V] {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
    (c : ∀ x, Fin (d x)) :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      ∀ (X : Finset V) (a : VolumeOp d X),
        ω (ι X a) = opMatrix a (fun x => c x) fun x => c x := by
  classical
  let q : ∀ X : Finset V, VolumeOp d X := fun X => matrixUnit X (fun x => c x) fun x => c x
  have hq : ∀ X, IsStarProjection (q X) := fun X =>
    ⟨by rw [IsIdempotentElem, matrixUnit_mul, if_pos rfl], star_matrixUnit _ _⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option V)
  let F : ℕ → Finset V := fun k =>
    ((Finset.range (k + 1)).image f).filterMap id fun a b x hx hx' => by simp_all
  have := hι.separableSpace
  have hne : ∀ k, ι (F k) (q (F k)) ≠ 0 := fun k h0 => by
    have h1 := congrArg (fun a => opMatrix a (fun x : F k => c x) fun x : F k => c x)
      (hι.injective _ (h0.trans (map_zero _).symm))
    simp only [q, opMatrix_matrixUnit, Matrix.single_apply_same] at h1
    simp [opMatrix] at h1
  obtain ⟨ω, m, η, hm, hη, hlim⟩ :=
    exists_limit_of_supported (fun k => (hq (F k)).map (ι (F k))) hne
  have hω : CStarAlgebra.IsState ω :=
    ⟨fun a => ge_of_tendsto' (hlim _) fun k => (hη k).1.apply_star_mul_self_nonneg a,
      tendsto_nhds_unique (hlim 1) (tendsto_const_nhds.congr fun k => (hη k).1.apply_one.symm)⟩
  have hproj : ∀ X, ω (ι X (q X)) = 1 := fun X => by
    refine tendsto_nhds_unique (hlim _) (tendsto_const_nhds.congr' ?_)
    choose g hg using fun x : V => hf (some x)
    filter_upwards [hm.eventually (eventually_ge_atTop (X.sup g))] with k hk
    have hX : X ⊆ F (m k) := fun x hx => (Finset.mem_filterMap _).2 ⟨some x, Finset.mem_image.2
      ⟨g x, Finset.mem_range.2 ((Finset.le_sup hx).trans_lt (Nat.lt_succ_of_le hk)), hg x⟩, rfl⟩
    rw [← ((hη k).1.apply_compress ((hq (F (m k))).map (ι _)) (hη k).2 (ι X (q X))).2,
      ← hι.apply_includeOp hX, ← map_mul, includeOp_matrixUnit_mul c hX, (hη k).2]
  refine ⟨ω, hω, fun X a => ?_⟩
  have hp := (hq X).map (ι X)
  have key : q X * a * q X = opMatrix a (fun x => c x) (fun x => c x) • q X := by
    refine opMatrix_injective ?_
    simp only [opMatrix, map_mul, map_smul]
    change opMatrix (q X) * opMatrix a * opMatrix (q X) = opMatrix a _ _ • opMatrix (q X)
    simp [q, opMatrix_matrixUnit, Matrix.single_mul_mul_single]
  rw [← (hω.apply_compress hp (hproj X) (ι X a)).1,
    ← (hω.apply_compress hp (hproj X) (ι X (q X) * ι X a)).2, ← map_mul, ← map_mul, key, map_smul,
    map_smul, hproj, smul_eq_mul, mul_one]

end Quantum.Lattice
