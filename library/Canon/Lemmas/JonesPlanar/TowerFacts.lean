/-
Properties of the planar algebra of a Jones tower that follow from its defining values.
-/
import Canon.Subfactor.TowerPlanarAlgebra
import Canon.Lemmas.PlanarAlgebra.LeftClosure
import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.Lemmas.PlanarAlgebra.RightTrace
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerPresentationProperties

/-!
# The planar algebra of a Jones tower: scalars, traces and loops

The two spaces without strings are the scalars, the closures of a box around either side are
`δ ^ k` times the trace, the form `δ ^ k * tr (star y * x)` is a positive definite inner product,
and a closed loop of either shading is removed at the cost of a factor `δ`.

## Main results

* `Subfactor.IsTowerPlanarAlgebra.finrank_relativeCommutant`: the spaces without strings.
* `Subfactor.IsTowerPlanarAlgebra.partitionFunction_closureLeft`: the closure around the left.
* `Subfactor.IsTowerPlanarAlgebra.exists_rightTrace_star_mul_self`: positivity.
* `Subfactor.IsTowerPlanarAlgebra.toFun_ofWord_loop`: removal of a closed loop.
-/

open PlanarAlgebraB

universe v w

namespace Subfactor.IsTowerPlanarAlgebra

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {δ : ℝ} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}

/-- A star-subalgebra with trivial elements only, in a non-trivial ring, is one-dimensional. -/
private theorem finrank_eq_one_of_forall_smul_one {S : StarSubalgebra ℂ B} (h1 : (1 : B) ≠ 0)
    (hS : ∀ x ∈ S, ∃ c : ℂ, x = c • (1 : B)) : Module.finrank ℂ S = 1 :=
  (finrank_eq_one_iff_of_nonzero' (1 : S) fun h => h1 (congrArg Subtype.val h)).2 fun x => by
    obtain ⟨c, hc⟩ := hS x x.2
    exact ⟨c, Subtype.ext hc.symm⟩

/-- The spaces without strings, `N' ∩ N` and `M' ∩ M`, are one-dimensional and consist of the
scalars. -/
theorem finrank_relativeCommutant (hJ : IsJonesTower N M T e tr) :
    (Module.finrank ℂ (relativeCommutant (T 0) (T 0)) = 1 ∧
        ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) ∧
      Module.finrank ℂ (relativeCommutant (T 1) (T 1)) = 1 ∧
        ∀ x ∈ relativeCommutant (T 1) (T 1), ∃ c : ℂ, x = c • (1 : B) :=
  ⟨⟨finrank_eq_one_of_forall_smul_one hJ.isAlgebraic.one_ne_zero
      (Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero hJ),
      Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero hJ⟩,
    finrank_eq_one_of_forall_smul_one hJ.isAlgebraic.one_ne_zero
      (Tower.exists_eq_smul_one_of_mem_relativeCommutant_one hJ),
    Tower.exists_eq_smul_one_of_mem_relativeCommutant_one hJ⟩

/-- Closing all the strings of a box around the left gives the same scalar as closing them
around the right, `δ ^ k` times the trace. -/
theorem partitionFunction_closureLeft (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ) (k : ℕ)
    (x : relativeCommutant (T 0) (T k)) :
    Φ.partitionFunction (shade false k)
        (MonoidAlgebra.of ℂ _ (TangleB.closureLeft k (TangleB.box x))) = (δ : ℂ) ^ k * tr x ∧
      Φ.partitionFunction false (MonoidAlgebra.of ℂ _ (TangleB.closure k (TangleB.box x))) =
        (δ : ℂ) ^ k * tr x := by
  have e1 : Φ.partitionFunction false
      (MonoidAlgebra.of ℂ _ (TangleB.closure k (TangleB.box x))) = (δ : ℂ) ^ k * tr x := by
    rw [← Φ.rightTrace_toFun_of, (hΦ.2.2.1 k x).1, (hΦ.2.2.1 k x).2.2]
  refine ⟨?_, e1⟩
  rw [← e1, Presentation.IsSpherical.partitionFunction_closure_eq_closureLeft hΦ.2.1.isSpherical k
    false]

/-- The right trace of `star y * x` is `δ ^ k * tr (star y * x)`. -/
theorem rightTrace_star_mul (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ) (k : ℕ)
    (x y : relativeCommutant (T 0) (T k)) :
    Φ.rightTrace k (star y * x) = (δ : ℂ) ^ k * tr (star (y : B) * x) :=
  (hΦ.2.2.1 k (star y * x)).2.2

/-- The form `⟨x, y⟩ = Z (closure of star y * x)` is conjugate symmetric. -/
theorem rightTrace_star_mul_conj (hJ : IsJonesTower N M T e tr)
    (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ) (k : ℕ) (x y : relativeCommutant (T 0) (T k)) :
    starRingEnd ℂ (Φ.rightTrace k (star y * x)) = Φ.rightTrace k (star x * y) := by
  have hle : relativeCommutant (T 0) (T k) ≤ T k := inf_le_right
  have e : tr (star (star (y : B) * x)) = starRingEnd ℂ (tr (star (y : B) * x)) :=
    hJ.isAlgebraic.tr_star (hle (star y * x).2)
  rw [hΦ.rightTrace_star_mul, hΦ.rightTrace_star_mul, map_mul, map_pow, Complex.conj_ofReal, ← e,
    star_mul, star_star]

/-- The form `⟨x, y⟩ = Z (closure of star y * x)` is positive definite. -/
theorem exists_rightTrace_star_mul_self (hδ : 0 < δ) (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ)
    (k : ℕ) (x : relativeCommutant (T 0) (T k)) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Φ.rightTrace k (star x * x) = r := by
  obtain ⟨E', E, hE', -, -⟩ := hΦ.2.2.2.2
  obtain ⟨r, hr, he⟩ := (hE' k).tr_star_mul_self_pos x x.2 fun h => hx (Subtype.ext h)
  exact ⟨δ ^ k * r, mul_pos (pow_pos hδ k) hr, by
    rw [hΦ.rightTrace_star_mul, he, Complex.ofReal_mul, Complex.ofReal_pow]⟩

/-- The loop parameter of either shading is `δ`. -/
theorem loopParameter_eq (hJ : IsJonesTower N M T e tr) (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ)
    (s : Bool) : Φ.loopParameter s = (δ : ℂ) := by
  rw [Presentation.IsSpherical.loopParameter_eq_false hΦ.2.1.isSpherical]
  have h3 := Φ.rightTrace_toFun_of 1 1
  rw [Φ.toFun_of_one, (hΦ.2.2.1 1 1).2.2, pow_one, OneMemClass.coe_one, hJ.isAlgebraic.tr_one,
    mul_one] at h3
  exact h3.symm

/-- A closed loop of either shading may be removed from any tangle at the cost of a factor
`δ`. -/
theorem toFun_ofWord_loop (hJ : IsJonesTower N M T e tr) (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ)
    {k i : ℕ} {u v : List (Slice fun j => relativeCommutant (T 0) (T j))}
    (h : Valid false k (u ++ [Slice.cap i, Slice.cup i] ++ v) k) :
    ∃ h' : Valid false k (u ++ v) k,
      Φ.toFun k (MonoidAlgebra.of ℂ _
          (TangleB.ofWord (u ++ [Slice.cap i, Slice.cup i] ++ v) h)) =
        (δ : ℂ) • Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.ofWord (u ++ v) h')) := by
  obtain ⟨h', he⟩ := Presentation.IsPlanar.exists_toFun_ofWord_loop hΦ.2.1.isCStar.1 h
  exact ⟨h', by rw [he, loopParameter_eq hJ hΦ]⟩

end Subfactor.IsTowerPlanarAlgebra
