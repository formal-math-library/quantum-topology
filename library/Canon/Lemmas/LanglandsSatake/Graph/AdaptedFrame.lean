/-
Frames adapted to two complementary subspaces.
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Frames adapted to two complementary subspaces

For complementary subspaces `W` and `B` of a coordinate space there are columns `J` and an
invertible matrix whose rows in `J` span `W` and whose other rows span `B`. Any subspace spanned
by `M G`, `M` with the identity in the columns `J`, is then a complement of `B`, and the
projection to it along `B` is linear in the entries of `M`.

## Main results

* `LanglandsSatake.exists_adaptedFrame`: the frame.
* `LanglandsSatake.frameProjection_spec`: the projection.
-/

noncomputable section

open Matrix

universe u

namespace LanglandsSatake

variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A frame adapted to two complementary subspaces. -/
theorem exists_adaptedFrame {W B : Submodule k (ι → k)} (h : IsCompl W B) :
    ∃ J : Fin (Module.finrank k W) → ι, Function.Injective J ∧
      ∃ G : Matrix.GeneralLinearGroup ι k,
        W = Submodule.span k (Set.range ((G : Matrix ι ι k).submatrix J id).row) ∧
        ∀ w, w ∈ B ↔ ∀ i, (w ᵥ* (↑G⁻¹ : Matrix ι ι k)) (J i) = 0 := by
  let β := ((Module.finBasis k W).prod (Module.finBasis k B)).map
    (Submodule.prodEquivOfIsCompl W B h)
  let σ := β.indexEquiv (Pi.basisFun k ι)
  let γ := β.reindex σ
  let G₀ : Matrix ι ι k := Matrix.of fun p => γ p
  have hG₀ : IsUnit G₀ := Matrix.linearIndependent_rows_iff_isUnit.1 γ.linearIndependent
  let G := hG₀.unit
  have hcoord : ∀ w, w ᵥ* (↑G⁻¹ : Matrix ι ι k) = γ.equivFun w := fun w => by
    have e : γ.equivFun w ᵥ* (G : Matrix ι ι k) = w := by
      conv_rhs => rw [← γ.sum_equivFun w]
      funext q
      simp [G, G₀, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
    rw [← congrArg (· ᵥ* (↑G⁻¹ : Matrix ι ι k)) e, Matrix.vecMul_vecMul, Units.mul_inv,
      Matrix.vecMul_one]
  refine ⟨σ ∘ Sum.inl, σ.injective.comp Sum.inl_injective, G, ?_, fun w => ?_⟩
  · have : ((G : Matrix ι ι k).submatrix (σ ∘ Sum.inl) id).row =
        W.subtype ∘ Module.finBasis k W := funext fun i => funext fun q => by
      simp [G, G₀, γ, β, Matrix.row]
    rw [this, Set.range_comp, Submodule.span_image, (Module.finBasis k W).span_eq,
      Submodule.map_top, Submodule.range_subtype]
  · have key : ∀ i, (w ᵥ* (↑G⁻¹ : Matrix ι ι k)) ((σ ∘ Sum.inl) i) =
        (Module.finBasis k W).repr ((Submodule.prodEquivOfIsCompl W B h).symm w).1 i := fun i => by
      rw [hcoord]
      simp [γ, β]
    rw [← Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero _ _ h]
    simp only [key]
    refine ⟨fun h0 i => by rw [h0, map_zero, Finsupp.zero_apply], fun h0 => ?_⟩
    exact (Module.finBasis k W).repr.map_eq_zero_iff.1 (Finsupp.ext h0)

variable {d : ℕ} {R : Type u} [CommRing R]

/-- The projection to the span of `M G` along the rows of `G` off the columns `J`. -/
def frameProjection (J : Fin d → ι) (G' : Matrix ι ι R) (M : Matrix (Fin d) ι R) (w : ι → R) :
    ι → R :=
  (fun i => (w ᵥ* G') (J i)) ᵥ* M

/-- The projection lies in the span and differs from the vector by one of the complement, and it
fixes the span. -/
theorem frameProjection_spec {J : Fin d → ι} {G : Matrix.GeneralLinearGroup ι k}
    {B : Submodule k (ι → k)} (hB : ∀ w, w ∈ B ↔ ∀ i, (w ᵥ* (↑G⁻¹ : Matrix ι ι k)) (J i) = 0)
    {P : Matrix (Fin d) ι k} (hP : P.submatrix id J = 1) (w : ι → k) :
    frameProjection J (↑G⁻¹ : Matrix ι ι k) (P * (G : Matrix ι ι k)) w ∈
        Submodule.span k (Set.range (P * (G : Matrix ι ι k)).row) ∧
      w - frameProjection J (↑G⁻¹ : Matrix ι ι k) (P * (G : Matrix ι ι k)) w ∈ B ∧
      (w ∈ Submodule.span k (Set.range (P * (G : Matrix ι ι k)).row) →
        frameProjection J (↑G⁻¹ : Matrix ι ι k) (P * (G : Matrix ι ι k)) w = w) := by
  have hJ : ∀ (z : Fin d → k) i,
      ((z ᵥ* (P * (G : Matrix ι ι k))) ᵥ* (↑G⁻¹ : Matrix ι ι k)) (J i) = z i := fun z i => by
    rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have := congrFun (congrArg (z ᵥ* ·) hP) i
    simp only [Matrix.vecMul_one] at this
    exact this
  refine ⟨?_, (hB _).2 fun i => ?_, fun hw => ?_⟩
  · rw [← range_vecMulLinear]
    exact ⟨_, rfl⟩
  · rw [Matrix.sub_vecMul, Pi.sub_apply, frameProjection, hJ, sub_self]
  · rw [← range_vecMulLinear] at hw
    obtain ⟨z, rfl⟩ := hw
    simp only [Matrix.vecMulLinear_apply, frameProjection, hJ]

/-- The span of `M G` meets the complement only in zero. -/
theorem disjoint_span_frame {J : Fin d → ι} {G : Matrix.GeneralLinearGroup ι k}
    {B : Submodule k (ι → k)} (hB : ∀ w, w ∈ B ↔ ∀ i, (w ᵥ* (↑G⁻¹ : Matrix ι ι k)) (J i) = 0)
    {P : Matrix (Fin d) ι k} (hP : P.submatrix id J = 1) :
    Disjoint (Submodule.span k (Set.range (P * (G : Matrix ι ι k)).row)) B :=
  Submodule.disjoint_def.2 fun w hw hwB => by
    rw [← (frameProjection_spec hB hP w).2.2 hw, frameProjection]
    refine Eq.trans ?_ (Matrix.zero_vecMul (P * (G : Matrix ι ι k)))
    exact congrArg (· ᵥ* (P * (G : Matrix ι ι k))) (funext fun i => (hB w).1 hwB i)

omit [DecidableEq ι] in
/-- Projections commute with changes of scalars. -/
theorem map_frameProjection {S : Type u} [CommRing S] (f : R →+* S) (J : Fin d → ι)
    (G' : Matrix ι ι R) (M : Matrix (Fin d) ι R) (w : ι → R) (p : ι) :
    f (frameProjection J G' M w p) = frameProjection J (G'.map f) (M.map f) (f ∘ w) p := by
  simp [frameProjection, Matrix.vecMul, dotProduct, map_sum]

end LanglandsSatake
