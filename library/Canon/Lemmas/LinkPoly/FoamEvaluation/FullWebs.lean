/-
Webs all of whose edges carry every pigment.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickSplitting

/-!
# Webs of full thickness

If the heights of a web are multiples of `N`, every edge of a colouring carries all pigments. Such a
web has one colouring, so its state space has rank one: closed values of composites through it
factor, and its closed values have no common divisor.

* `GlFoam.Brick.value_mul_value`: values through a web of full thickness factor.
* `GlFoam.Brick.span_value_eq_top`: the closed values of such a web span all polynomials.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ : PlaneWeb}

/-- Integral symmetric polynomials are determined by the rational functions that they are. -/
theorem algebraMap_symPoly_injective :
    Function.Injective (algebraMap (SymPoly N ℤ) (RatFunInt N)) := fun _ _ h =>
  Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) h)

/-- If a web has at most one colouring, the values of composites through it factor. -/
theorem value_mul_value_of_subsingleton
    (h : ∀ γ γ' : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → Γ.IsColouring γ' → γ = γ')
    (A A' : FoamBetween PlaneWeb.empty Γ) (B B' : FoamBetween Γ PlaneWeb.empty) :
    (A.stack B).toDecoratedFoam.polynomialValue N ℤ *
        (A'.stack B').toDecoratedFoam.polynomialValue N ℤ =
      (A.stack B').toDecoratedFoam.polynomialValue N ℤ *
        (A'.stack B).toDecoratedFoam.polynomialValue N ℤ := by
  classical
  refine algebraMap_symPoly_injective ?_
  simp only [map_mul, algebraMap_polynomialValue_int, ← sum_colourings_colourVector_mul]
  simp only [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
  rw [h γ.1 γ'.1 (Finset.mem_filter.1 γ.2).2 (Finset.mem_filter.1 γ'.2).2]
  ring

/-- A row times a column is in the ideal of the closed values. -/
theorem exists_dotProduct_mem_span_value {d e : ℤ}
    {x y : {γ // γ ∈ Γ.colourings N} → RatFunInt N} (hx : x ∈ rowPart N Γ d)
    (hy : y ∈ columnPart N Γ e) :
    ∃ r ∈ Ideal.span (Set.range
        fun Z : FoamBetween PlaneWeb.empty Γ × FoamBetween Γ PlaneWeb.empty =>
          (Z.1.stack Z.2).toDecoratedFoam.polynomialValue N ℤ),
      algebraMap (SymPoly N ℤ) (RatFunInt N) r = x ⬝ᵥ y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, -, -, -, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, m, G, -, -, -, rfl⟩ := hy
      refine ⟨p * (q * (F.stack G).toDecoratedFoam.polynomialValue N ℤ),
        Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(F, G), rfl⟩)), ?_⟩
      rw [map_mul, map_mul, algebraMap_polynomialValue_int, ← sum_colourings_colourVector_mul]
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨r, hr, er⟩ := ha
      obtain ⟨r', hr', er'⟩ := hb
      exact ⟨r + r', add_mem hr hr', by rw [map_add, er, er', dotProduct_add]⟩
    | smul a b _ hb =>
      obtain ⟨r, hr, er⟩ := hb
      exact ⟨a • r, zsmul_mem hr a, by
        rw [map_zsmul, er]
        simp [dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_left_comm]⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨r, hr, er⟩ := ha
    obtain ⟨r', hr', er'⟩ := hb
    exact ⟨r + r', add_mem hr hr', by rw [map_add, er, er', add_dotProduct]⟩
  | smul a b _ hb =>
    obtain ⟨r, hr, er⟩ := hb
    exact ⟨a • r, zsmul_mem hr a, by
      rw [map_zsmul, er]
      simp [dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_assoc]⟩

/-- The closed values of a web with an integral splitting and one colouring span all polynomials. -/
theorem HasIntegralSplitting.span_value_eq_top (h : HasIntegralSplitting N Γ)
    (h1 : (Γ.colourings N).card = 1) :
    Ideal.span (Set.range fun Z : FoamBetween PlaneWeb.empty Γ × FoamBetween Γ PlaneWeb.empty =>
      (Z.1.stack Z.2).toDecoratedFoam.polynomialValue N ℤ) = ⊤ := by
  classical
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := h
  choose r hr er using fun a => exists_dotProduct_mem_span_value (hX a) (hC a)
  rw [Ideal.eq_top_iff_one]
  have e : ∑ a, r a = 1 := by
    refine algebraMap_symPoly_injective ?_
    have ht : (C * X).trace = 1 := by
      rw [hCX, Matrix.trace_one, Fintype.card_coe, h1, Nat.cast_one]
    rw [map_sum, map_one, ← ht, Matrix.trace_mul_comm]
    exact Finset.sum_congr rfl fun a _ => er a
  exact e ▸ Submodule.sum_mem _ fun a _ => hr a

namespace Brick

variable {H : ℤ × ℤ →₀ ℤ}

/-- A web with an edge whose label is more than `N` has no colouring, so all values through it
vanish. -/
theorem value_eq_zero_of_not_isBounded (hb : ¬ IsBounded N H)
    (A : FoamBetween PlaneWeb.empty (web H)) (B : FoamBetween (web H) PlaneWeb.empty) :
    (A.stack B).toDecoratedFoam.polynomialValue N ℤ = 0 := by
  classical
  obtain ⟨s, hs⟩ := not_forall.1 hb
  obtain ⟨e, he⟩ := exists_segmentOf_eq (H := H) (s := s) fun h => hs (by simp [h])
  refine algebraMap_symPoly_injective ?_
  rw [algebraMap_polynomialValue_int, ← sum_colourings_colourVector_mul, map_zero]
  refine Finset.sum_eq_zero fun γ _ => (hs ?_).elim
  have h : (γ.1 e).card = (jump H (segmentOf H e)).natAbs := (Finset.mem_filter.1 γ.2).2.1 e
  rw [← he, ← h]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-- If the heights are multiples of `N`, every edge of a colouring carries all pigments. -/
theorem eq_univ_of_isColouring (hd : ∀ p, (N : ℤ) ∣ H p) {γ : Fin (web H).numEdges → Finset (Fin N)}
    (hγ : (web H).IsColouring γ) : γ = fun _ => Finset.univ := by
  funext e
  refine Finset.eq_univ_of_card _ ((Finset.card_le_univ _).antisymm ?_)
  rw [Fintype.card_fin, hγ.1 e]
  have hdvd : (N : ℤ) ∣ jump H (segmentOf H e) := dvd_sub (hd _) (hd _)
  exact Nat.le_of_dvd (Int.natAbs_pos.2 (jump_segmentOf_ne H e)) (Int.natCast_dvd.1 hdvd)

/-- **Values through a web of full thickness factor.** -/
theorem value_mul_value (hd : ∀ p, (N : ℤ) ∣ H p) (A A' : FoamBetween PlaneWeb.empty (web H))
    (B B' : FoamBetween (web H) PlaneWeb.empty) :
    (A.stack B).toDecoratedFoam.polynomialValue N ℤ *
        (A'.stack B').toDecoratedFoam.polynomialValue N ℤ =
      (A.stack B').toDecoratedFoam.polynomialValue N ℤ *
        (A'.stack B).toDecoratedFoam.polynomialValue N ℤ :=
  value_mul_value_of_subsingleton (fun _ _ hγ hγ' =>
    (eq_univ_of_isColouring hd hγ).trans (eq_univ_of_isColouring hd hγ').symm) A A' B B'

/-- **The closed values of a web of full thickness span all polynomials.** -/
theorem span_value_eq_top (hb : IsBounded N H) (hd : ∀ p, (N : ℤ) ∣ H p) :
    Ideal.span (Set.range fun Z : FoamBetween PlaneWeb.empty (web H) ×
        FoamBetween (web H) PlaneWeb.empty =>
      (Z.1.stack Z.2).toDecoratedFoam.polynomialValue N ℤ) = ⊤ := by
  classical
  have h0 : Nonempty (HeightFamily (0 : ℤ × ℤ →₀ ℤ) N) :=
    ⟨⟨fun _ => 0, by simp [IsHeightFamily, jump]⟩⟩
  obtain ⟨b⟩ := (iff_of_modEq (fun H => Nonempty (HeightFamily H N))
    (fun _ _ hb hp => (liftEquiv hp hb).nonempty_congr) (fun s => by simp [jump]) hb
    fun q => by simpa using hd q).1 h0
  refine (hasIntegralSplitting_web N H).span_value_eq_top (Finset.card_eq_one.2
    ⟨fun _ => Finset.univ, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun γ hγ =>
      eq_univ_of_isColouring hd (Finset.mem_filter.1 hγ).2⟩⟩)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    eq_univ_of_isColouring hd b.2.isColouring ▸ b.2.isColouring⟩

end Brick

end GlFoam
