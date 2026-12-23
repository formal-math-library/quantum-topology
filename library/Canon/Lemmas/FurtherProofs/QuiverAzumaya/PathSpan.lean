/-
The words in the arrows of a simple representation of a quiver span all matrices.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.StrandRing
import Canon.Lemmas.Unicity.DimBound
import Canon.QuantumGroup.QuantumQuiver.Stability
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The words in the arrows of a simple representation

The matrices of the arrows of a simple representation of a quiver, on the basis vectors of all
vertices, have no common invariant subspace. By Burnside's theorem their products span all matrices.

* `FurtherProofs.QuiverAzumaya.single_mem_span_prod`.
-/

noncomputable section

universe u v

open Matrix QuantumGroup SourceTargetQuiver

namespace FurtherProofs.QuiverAzumaya

/-- **Burnside's theorem** for words: the products of matrices without a common invariant subspace
span all matrices. -/
theorem mem_span_range_prod {k ι L : Type*} [Field k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]
    {A : L → Matrix ι ι k} (hA : ∀ W : Submodule k (ι → k), (∀ a, ∀ u ∈ W, u ᵥ* A a ∈ W) →
      W = ⊥ ∨ W = ⊤) (M : Matrix ι ι k) :
    M ∈ Submodule.span k (Set.range fun p : List L => (p.map A).prod) := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact Subsingleton.elim 0 M ▸ zero_mem _
  let S : Set (Module.End k (ι → k)) := Set.range fun a => toLin' (A a)ᵀ
  have : IsSimpleModule (Algebra.adjoin k S) (ι → k) :=
    { eq_bot_or_eq_top := fun U => by
        have h := hA (U.restrictScalars k) fun a u hu => by
          have h := U.smul_mem ⟨toLin' (A a)ᵀ, Algebra.subset_adjoin ⟨a, rfl⟩⟩ hu
          exact (mulVec_transpose (A a) u).subst (motive := (· ∈ U)) h
        simpa using h }
  obtain ⟨f, hf⟩ := Unicity.exists_smul_eq_of_isSimpleModule k (R := Algebra.adjoin k S) (toLin' Mᵀ)
  have hM : toLin' Mᵀ ∈ Subalgebra.toSubmodule (Algebra.adjoin k S) :=
    (LinearMap.ext hf : toLin' Mᵀ = f.1) ▸ f.2
  rw [Algebra.adjoin_eq_span] at hM
  have h := Submodule.mem_map_of_mem (f := (transposeLinearEquiv ι ι k k).toLinearMap ∘ₗ
    LinearMap.toMatrix'.toLinearMap) hM
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ (by simpa using h)
  rintro _ ⟨g, hg, rfl⟩
  induction hg using Submonoid.closure_induction_left with
  | one => exact ⟨[], by simp⟩
  | mul_left y hy z _ h =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨p, hp⟩ := h
    exact ⟨p ++ [a], by simp_all [LinearMap.toMatrix'_mul]⟩

variable {V : Type*} {d : V → ℕ}

/-- The part of a vector at a vertex. -/
def restrictAt (v : V) : ((Σ v, Fin (d v)) → ℂ) →ₗ[ℂ] Fin (d v) → ℂ :=
  LinearMap.funLeft ℂ ℂ fun i => ⟨v, i⟩

/-- A vector at a vertex, extended by zero. -/
def extendAt (v : V) : (Fin (d v) → ℂ) →ₗ[ℂ] (Σ v, Fin (d v)) → ℂ :=
  Function.ExtendByZero.linearMap ℂ fun i => ⟨v, i⟩

theorem restrictAt_extendAt (v : V) (u : Fin (d v) → ℂ) : restrictAt v (extendAt v u) = u :=
  Function.extend_comp (sigma_mk_injective (β := fun v => Fin (d v))) u 0

theorem extendAt_apply_ne {v w : V} (h : w ≠ v) (u : Fin (d v) → ℂ) (i : Fin (d w)) :
    extendAt v u ⟨w, i⟩ = 0 :=
  Function.extend_apply' _ _ _ fun ⟨_, hj⟩ => h (congrArg Sigma.fst hj).symm

variable [Fintype V]

theorem sum_extendAt (u : (Σ v, Fin (d v)) → ℂ) : ∑ v, extendAt v (restrictAt v u) = u := by
  funext ⟨w, i⟩
  rw [Finset.sum_apply, Finset.sum_eq_single w (fun v _ hv => extendAt_apply_ne hv.symm _ i)
    fun h => absurd (Finset.mem_univ w) h]
  exact congrFun (restrictAt_extendAt w (restrictAt w u)) i

variable [DecidableEq V]

/-- Row vectors times a matrix between two vertices. -/
theorem vecMul_block {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) ℂ) (u : (Σ v, Fin (d v)) → ℂ) :
    u ᵥ* block P = extendAt c (restrictAt r u ᵥ* P) := by
  funext ⟨w, j⟩
  rw [vecMul, dotProduct, Fintype.sum_sigma]
  refine (Finset.sum_eq_single r (fun v _ hv => Finset.sum_eq_zero fun i _ => ?_)
    fun h => absurd (Finset.mem_univ r) h).trans ?_
  · simp [block, hv]
  · rcases eq_or_ne w c with rfl | h
    · refine .trans ?_ (congrFun (restrictAt_extendAt w _) j).symm
      simp [block, vecMul, dotProduct, restrictAt, LinearMap.funLeft]
    · rw [extendAt_apply_ne h]
      simp [block, h]

/-- The matrices of a simple representation have no common invariant subspace. -/
theorem eq_bot_or_eq_top_of_simple {L : Type*} {r c : L → V}
    {X : ∀ a, Matrix (Fin (d (r a))) (Fin (d (c a))) ℂ}
    (hX : ∀ U : ∀ v, Submodule ℂ (Fin (d v) → ℂ), (∀ a, ∀ u ∈ U (r a), u ᵥ* X a ∈ U (c a)) →
      (∀ v, U v = ⊥) ∨ ∀ v, U v = ⊤) {W : Submodule ℂ ((Σ v, Fin (d v)) → ℂ)}
    (hW : ∀ a, ∀ u ∈ W, u ᵥ* block (X a) ∈ W) : W = ⊥ ∨ W = ⊤ := by
  obtain h | h := hX (fun v => W.comap (extendAt v)) fun a u hu => by
    have h := hW a _ hu
    rwa [vecMul_block, restrictAt_extendAt] at h
  · refine .inl ((Submodule.eq_bot_iff _).2 fun u hu => ?_)
    have h₀ : ∀ a, ∀ u ∈ W, restrictAt (r a) u ᵥ* X a = 0 := fun a u hu =>
      (Submodule.eq_bot_iff _).1 (h (c a)) _
        (Submodule.mem_comap.2 (vecMul_block (X a) u ▸ hW a u hu))
    obtain h' | h' := hX (fun v => W.map (restrictAt v)) fun a u hu => by
      obtain ⟨u, hu, rfl⟩ := hu
      exact (h₀ a u hu).symm ▸ zero_mem _
    · rw [← sum_extendAt u]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [(Submodule.eq_bot_iff _).1 (h' v) _ ⟨u, hu, rfl⟩, map_zero]
    · funext ⟨w, i⟩
      have h₁ : ∀ v ≠ w, restrictAt v u = 0 := fun v hv => by
        obtain h₂ | h₂ := hX (Function.update ⊥ w ⊤) fun a u _ => by
          obtain ⟨u, hu, rfl⟩ := (h' (r a) ▸ Submodule.mem_top : u ∈ W.map _)
          exact (h₀ a u hu).symm ▸ zero_mem _
        · have : Nonempty (Fin (d w)) := ⟨i⟩
          exact absurd ((Function.update_self w _ _).symm.trans (h₂ w)) top_ne_bot
        · have h₃ := (Function.update_of_ne hv _ _).symm.trans (h₂ v)
          exact (Submodule.mem_bot ℂ).1 (h₃.ge Submodule.mem_top)
      have h₂ := sum_extendAt u
      rw [Finset.sum_eq_single w (fun v _ hv => by rw [h₁ v hv, map_zero])
        fun h => absurd (Finset.mem_univ w) h] at h₂
      exact congrFun ((Submodule.eq_bot_iff _).1 (h w) (restrictAt w u)
        (Submodule.mem_comap.2 (h₂.symm ▸ hu))) i
  · refine .inr (eq_top_iff.2 fun u _ => sum_extendAt u ▸ sum_mem fun v _ => ?_)
    exact (h v ▸ Submodule.mem_top : restrictAt v u ∈ W.comap (extendAt v))

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

/-- **The words in the arrows of a simple representation** span all matrices. -/
theorem single_mem_span_prod {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : FramedCoordinateRing.IsStablePoint 0 x) (i j : Σ v, Fin (d v)) :
    Matrix.single i j (1 : ℂ) ∈ Submodule.span ℂ (Set.range fun p : List (Q.I₁ ⊕ Q.I₁) =>
      (p.map fun a => block ((FramedCoordinateRing.gen ℂ Q d a).map x)).prod) :=
  mem_span_range_prod (fun _ hW => eq_bot_or_eq_top_of_simple (fun U hU => by
    have h := hx.2.2 U hU
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_irrefl] at h
    by_contra! h'
    exact h h'.1 h'.2) hW) _

end FurtherProofs.QuiverAzumaya

end
