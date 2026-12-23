/-
Strings along one open path fuse.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathFusion

/-!
# Strings along one open path fuse

The operators of two strings along one open path act after each other on the states of the vertices
that the path passes. So they fuse as their transfer matrices do.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.layOp_single_apply`: the amplitudes of a string.
* `FurtherNotions.BoundaryStrings.StringPath.layOp_mul_layOp`: two strings along one path are a sum over
  their channels of one string.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang

universe u

namespace FurtherNotions.BoundaryStrings.StringPath

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K}
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}} {s t : M}

/-- An amplitude of a string between two configurations with given states at the vertices of the
path. -/
theorem layOp_single_apply {ψ' ψ : Σ a b c, T.V a b c} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {X' X : C.vertices → Σ a b c, T.V a b c} (h : C.AgreeOff b c' c)
    (hX' : ∀ w : C.vertices, localConfig Γ b.1 c' w = stateConfig Γ b.1 w (X' w))
    (hX : ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w)) :
    C.layOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' =
      C.transferMatrix T B b s (X', ψ') (X, ψ) := by
  classical
  have hinj : ∀ {c : (x : E ⊕ V) → T.SiteBasis Γ x} {X X' : C.vertices → Σ a b c, T.V a b c},
      (∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w)) →
      (∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X' w)) → X = X' :=
    fun h h' => funext fun w => stateConfig_injective b.2 K.trivalent _ ((h w).symm.trans (h' w))
  rw [layOp_apply, Finset.sum_eq_single c, Finset.sum_eq_single X', Finset.sum_eq_single X,
    if_pos ⟨h, hX', hX⟩]
  · simp
  · exact fun X₁ _ h₁ => if_neg fun h₂ => h₁ (hinj h₂.2.2 hX)
  · simp
  · exact fun X₁ _ h₁ => Finset.sum_eq_zero fun X₂ _ => if_neg fun h₂ => h₁ (hinj h₂.2.1 hX')
  · simp
  · exact fun c₂ _ h => by simp [h]
  · simp

/-- Where a string has an amplitude, the configurations have states at the vertices of the path. -/
theorem exists_of_layOp_single_apply_ne_zero {ψ' ψ : Σ a b c, T.V a b c}
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : C.layOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' ≠ 0) :
    C.AgreeOff b c' c ∧ ∃ X' X : C.vertices → Σ a b c, T.V a b c,
      (∀ w : C.vertices, localConfig Γ b.1 c' w = stateConfig Γ b.1 w (X' w)) ∧
      ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w) := by
  classical
  rw [layOp_apply] at h
  obtain ⟨c₁, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨X', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨X, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨h₁, hX', hX⟩, h⟩ := ite_ne_right_iff.1 h
  obtain rfl : c₁ = c := by_contra fun h' => right_ne_zero_of_mul h (by simp [h'])
  exact ⟨h₁, X', X, hX', hX⟩

/-- **Two strings along one open path**, the second `s` and the first `t`, are a sum over their
channels of one string. -/
theorem layOp_mul_layOp (hC : C.stop ≠ C.start)
    (r' r : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    C.layOp T B b s r'.1 r.1 * C.layOp T B b t r'.2 r.2 =
      ∑ i : Σ u, T.V t s u, ∑ l', ∑ l,
        (star (bondGauge B s t (runsAlong Γ b true C.stop.1) C.stop.2.2.1 r' (i, l')) *
          bondGauge B s t (runsAlong Γ b true C.start.1) C.start.2.2.1 r (i, l)) •
            C.layOp T B b i.1 l' l := by
  classical
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun _ ℂ).toBasis.ext fun c =>
    PiLp.ext fun c'' => ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let W := C.layOp T B b s r'.1 r.1
  let v := C.layOp T B b t r'.2 r.2 (EuclideanSpace.single c 1)
  have hmul : W v c'' = ∑ c', v c' * W (EuclideanSpace.single c' 1) c'' := by
    have hv : v = ∑ c', v c' • EuclideanSpace.single c' 1 := by
      simpa using ((EuclideanSpace.basisFun _ ℂ).sum_repr v).symm
    conv_lhs => rw [hv]
    simp
  refine hmul.trans ?_
  by_cases H : C.AgreeOff b c'' c ∧ ∃ X'' X : C.vertices → Σ a b c, T.V a b c,
      (∀ w : C.vertices, localConfig Γ b.1 c'' w = stateConfig Γ b.1 w (X'' w)) ∧
      ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w)
  · obtain ⟨h, X'', X, hX'', hX⟩ := H
    simp only [layOp_single_apply h hX'' hX, ← sum_transferMatrix_mul_eq_fuse]
    have hv : ∀ c', v c' * W (EuclideanSpace.single c' 1) c'' = ∑ X', if C.AgreeOff b c' c ∧
        ∀ w : C.vertices, localConfig Γ b.1 c' w = stateConfig Γ b.1 w (X' w) then
          C.transferMatrix T B b s (X'', r'.1) (X', r.1) *
            C.transferMatrix T B b t (X', r'.2) (X, r.2) else 0 := by
      intro c'
      by_cases h' : C.AgreeOff b c' c ∧ ∃ X' : C.vertices → Σ a b c, T.V a b c,
          ∀ w : C.vertices, localConfig Γ b.1 c' w = stateConfig Γ b.1 w (X' w)
      · obtain ⟨h', X', hX'⟩ := h'
        rw [Finset.sum_eq_single X', if_pos ⟨h', hX'⟩, mul_comm,
          layOp_single_apply (h.trans h'.symm) hX'' hX', layOp_single_apply h' hX' hX]
        · exact fun X₁ _ h₁ => if_neg fun h₂ => h₁ (funext fun w =>
            stateConfig_injective b.2 K.trivalent _ ((h₂.2 w).symm.trans (hX' w)))
        · simp
      · rw [Finset.sum_eq_zero fun X' _ => if_neg fun h₁ => h' ⟨h₁.1, X', h₁.2⟩]
        refine mul_eq_zero_of_left (by_contra fun h₁ => h' ?_) _
        obtain ⟨h₂, X', -, hX', -⟩ := exists_of_layOp_single_apply_ne_zero h₁
        exact ⟨h₂, X', hX'⟩
    simp only [hv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X' _ => ?_
    by_cases h₀ : C.transferMatrix T B b t (X', r'.2) (X, r.2) = 0
    · simp [h₀]
    obtain ⟨c', h₁, h₂, -⟩ := exists_config hC ((isLaid_stop hC hX (fits_start hC h₀)).2 _ h₀)
    exact (Finset.sum_eq_single c' (fun c₁ _ hne => if_neg fun h₃ => hne
      ((h₃.1.trans h₁.symm).eq fun w => (h₃.2 w).trans (h₂ w).symm)) (by simp)).trans
        (if_pos ⟨h₁, h₂⟩)
  · refine (Finset.sum_eq_zero fun c' _ => ?_).trans (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun l _ => ?_).symm
    · by_contra h
      obtain ⟨h₁, -, X, -, hX⟩ := exists_of_layOp_single_apply_ne_zero (left_ne_zero_of_mul h)
      obtain ⟨h₂, X'', -, hX'', -⟩ := exists_of_layOp_single_apply_ne_zero (right_ne_zero_of_mul h)
      exact H ⟨h₂.trans h₁, X'', X, hX'', hX⟩
    · exact mul_eq_zero_of_right _ (not_not.1 (mt exists_of_layOp_single_apply_ne_zero H))

end FurtherNotions.BoundaryStrings.StringPath
