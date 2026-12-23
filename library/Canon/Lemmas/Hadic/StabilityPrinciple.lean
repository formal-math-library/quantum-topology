/-
The stability principle of Habiro and Lê for submodules scaled by square roots.
-/
import Canon.Lemmas.Hadic.ConvergentSpanCompletion
import Canon.Lemmas.Hadic.TensorBasis

/-!
# The stability principle

Let `V` be a module over `k⟦X⟧`, `X = √h`, with a topological basis `e`, and let `p` be a family of
natural numbers.  Besides `V` there are two submodules: the convergent span of the elements
`X ^ p i • e i`, and the closure of the span of the elements `X ^ (2 p i) • e i`, that is of the
`h ^ p i • e i`.  Habiro and Lê's stability principle says that a linear map `V → V'` that
respects the second submodules of two such modules respects the first ones as well.

## Main results

* `Hadic.hasSum_smul_mem_convergentSpan`: a convergent span is closed under convergent combinations.
* `Hadic.IsTopologicalBasis.exists_hasSum_X_pow_smul`: the principle for one element, in terms of
  its coordinates.
* `Hadic.IsTopologicalBasis.X_pow_smul_mem_span_image`: the principle for finite combinations.
* `Hadic.IsTopologicalBasis.map_mem_convergentSpan_of_map_mem_closure`: **the stability principle**.
-/

open PowerSeries

namespace Hadic

variable {k : Type*} [CommRing k]

/-- If `X ^ (2 p)` divides `X ^ (2 m) a`, then `X ^ p` divides `X ^ m a`, with a quotient that is
small when `a` is. -/
theorem exists_X_pow_mul_eq_of_dvd {a : k⟦X⟧} {m p : ℕ} (h : X ^ (2 * p) ∣ X ^ (2 * m) * a) :
    ∃ b : k⟦X⟧, X ^ m * a = X ^ p * b ∧ (a = 0 → b = 0) ∧ ∀ n, X ^ (2 * n) ∣ a → X ^ n ∣ b := by
  rcases le_total p m with hpm | hmp
  · refine ⟨X ^ (m - p) * a, by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hpm],
      fun h0 => by rw [h0, mul_zero], fun n hn => ?_⟩
    exact ((pow_dvd_pow X (Nat.le_mul_of_pos_left n two_pos)).trans hn).mul_left _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmp
    obtain ⟨c, hc⟩ := h
    have ha : a = X ^ d * (X ^ d * c) := X_pow_mul_cancel (k := 2 * m) (by rw [hc]; ring)
    refine ⟨X ^ d * c, by rw [ha]; ring, fun h0 => ?_, fun n hn => ?_⟩
    · exact X_pow_mul_cancel (k := d) (by rw [← ha, h0, mul_zero])
    · rcases le_total n d with hnd | hdn
      · exact (pow_dvd_pow X hnd).mul_right _
      · obtain ⟨r, hr⟩ := hn
        refine ⟨X ^ (n - d) * r, X_pow_mul_cancel (k := d) ?_⟩
        rw [← ha, hr]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hdn
        rw [Nat.add_sub_cancel_left]
        ring

section Module

variable {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι κ : Type*}

/-- In a complete module the convergent span of a family is closed under convergent combinations
with coefficients tending to zero. -/
theorem hasSum_smul_mem_convergentSpan [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] {b : κ → V}
    {x : ι → V} (hx : ∀ i, x i ∈ convergentSpan k b) {c : ι → k⟦X⟧} (hc : IsZeroConvergent k c)
    {s : V} (hs : HasSum k (fun i => c i • x i) s) : s ∈ convergentSpan k b := by
  rw [convergentSpan_eq_range_moduleCompletionLift k b _ rfl] at hx ⊢
  choose z hz using hx
  obtain ⟨y, hy⟩ := (hc.smul_right k z).exists_hasSum k
  refine ⟨y, (hy.map k _).unique k ?_⟩
  simpa only [map_smul, hz] using hs

end Module

namespace IsTopologicalBasis

variable {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*} {e : ι → V}

/-- **The stability principle for one element.**  Let `e` be a topological basis and `y` an element
such that the coordinates of `X ^ (2 m) • y` are divisible by the `X ^ (2 p i)`.  Then `X ^ m • y`
is a convergent combination of the `X ^ p i • e i`, of those with `i` in the support of `y`. -/
theorem exists_hasSum_X_pow_smul (he : IsTopologicalBasis k e) {p : ι → ℕ} {m : ℕ} {y : V}
    (h : ∀ i, X ^ (2 * p i) ∣ X ^ (2 * m) * he.coord y i) :
    ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧ (∀ i, he.coord y i = 0 → b i = 0) ∧
      HasSum k (fun i => b i • (X ^ p i : k⟦X⟧) • e i) ((X ^ m : k⟦X⟧) • y) := by
  choose b hb hb0 hbn using fun i => exists_X_pow_mul_eq_of_dvd (h i)
  refine ⟨b, fun n => (he.isZeroConvergent_coord y (2 * n)).subset fun i hi hcon => hi ?_, hb0, ?_⟩
  · exact hbn i n hcon
  · have hs := (he.hasSum_coord y).smul k (X ^ m : k⟦X⟧)
    have hfun : (fun i => b i • (X ^ p i : k⟦X⟧) • e i) =
        (X ^ m : k⟦X⟧) • fun i => he.coord y i • e i := by
      funext i
      rw [Pi.smul_apply, smul_smul, smul_smul, hb, mul_comm (b i)]
    rwa [hfun]

/-- **The stability principle for finite combinations.**  If `h ^ m • y` is a finite combination of
the `h ^ p i • e i` with `i` in `s`, then `√h ^ m • y` is a finite combination of the
`√h ^ p i • e i` with `i` in `s`. -/
theorem X_pow_smul_mem_span_image (he : IsTopologicalBasis k e) {s : Set ι} {p : ι → ℕ} {m : ℕ}
    {y : V} (h : (X ^ (2 * m) : k⟦X⟧) • y ∈
      Submodule.span k⟦X⟧ ((fun i => (X ^ (2 * p i) : k⟦X⟧) • e i) '' s)) :
    (X ^ m : k⟦X⟧) • y ∈ Submodule.span k⟦X⟧ ((fun i => (X ^ p i : k⟦X⟧) • e i) '' s) := by
  classical
  have := he.isAdicComplete
  obtain ⟨c, hc, hcy⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 h
  have hcoord : ∀ i, X ^ (2 * m) * he.coord y i = c i * X ^ (2 * p i) := by
    intro i
    have h1 := congrFun (congrArg he.coord hcy) i
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_apply, map_smul] at h1
    rw [← smul_eq_mul, ← Pi.smul_apply, ← h1]
    simp +contextual [map_smul, he.coord_basis, Pi.single_apply]
  obtain ⟨b, -, hb0, hbs⟩ := he.exists_hasSum_X_pow_smul (p := p) (m := m) (y := y)
    fun i => ⟨c i, by rw [hcoord, mul_comm]⟩
  have hb : ∀ i, i ∉ c.support → b i = 0 := fun i hi => hb0 i <| X_pow_mul_cancel (k := 2 * m) <| by
    rw [hcoord, Finsupp.notMem_support_iff.1 hi, zero_mul, mul_zero]
  rw [hbs.unique k (hasSum_of_eq_zero k c.support fun i hi => by rw [hb i hi, zero_smul])]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, hc hi, rfl⟩)

/-- The coordinates of an element of the closure of the span of the `X ^ p i • e i` are divisible by
the `X ^ p i`. -/
theorem X_pow_dvd_coord_of_mem_closure (he : IsTopologicalBasis k e) {p : ι → ℕ} {y : V}
    (hy : y ∈ closure k (Submodule.span k⟦X⟧ (Set.range fun i => (X ^ p i : k⟦X⟧) • e i))) (i : ι) :
    X ^ p i ∣ he.coord y i := by
  classical
  obtain ⟨w, hw, z, hz⟩ := hy (p i)
  have h1 : X ^ p i ∣ he.coord w i := by
    refine Submodule.span_induction (p := fun w _ => X ^ p i ∣ he.coord w i) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      rw [map_smul, he.coord_basis, Pi.smul_apply]
      rcases eq_or_ne i j with rfl | hij
      · exact Dvd.intro _ rfl
      · rw [Pi.single_eq_of_ne hij, smul_zero]
        exact dvd_zero _
    · rw [map_zero]
      exact dvd_zero _
    · intro x y _ _ hx hy
      rw [map_add]
      exact dvd_add hx hy
    · intro c x _ hx
      rw [map_smul]
      exact hx.mul_left c
  rw [← sub_add_cancel y w, hz, map_add, map_smul]
  exact dvd_add (Dvd.intro _ rfl) h1

variable {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] {κ : Type*} {e' : κ → W}

/-- **The stability principle of Habiro and Lê.**  Let `f : V → W` be linear over `k⟦X⟧`, `X = √h`,
let `e` be a family in `V`, for instance a topological basis, and `e'` a topological basis of `W`.
If `f` carries the elements `h ^ p i • e i` into the closure of the span of the `h ^ p' j • e' j`,
then it carries the convergent span of the `√h ^ p i • e i` into that of the `√h ^ p' j • e' j`. -/
theorem map_mem_convergentSpan_of_map_mem_closure {e : ι → V} (he' : IsTopologicalBasis k e')
    {p : ι → ℕ} {p' : κ → ℕ} (f : V →ₗ[k⟦X⟧] W)
    (hf : ∀ i, f ((X ^ (2 * p i) : k⟦X⟧) • e i) ∈
      closure k (Submodule.span k⟦X⟧ (Set.range fun j => (X ^ (2 * p' j) : k⟦X⟧) • e' j)))
    {x : V} (hx : x ∈ convergentSpan k fun i => (X ^ p i : k⟦X⟧) • e i) :
    f x ∈ convergentSpan k fun j => (X ^ p' j : k⟦X⟧) • e' j := by
  have := he'.isAdicComplete
  obtain ⟨c, hc, hs⟩ := hx
  refine hasSum_smul_mem_convergentSpan (x := fun i => f ((X ^ p i : k⟦X⟧) • e i)) (fun i => ?_) hc
    (by simpa only [map_smul] using hs.map k f)
  obtain ⟨b, hb, -, hbs⟩ := he'.exists_hasSum_X_pow_smul (p := p') (m := p i) (y := f (e i))
    fun j => by
      have h := he'.X_pow_dvd_coord_of_mem_closure (hf i) j
      rwa [map_smul, map_smul] at h
  rw [map_smul]
  exact ⟨b, hb, hbs⟩

end IsTopologicalBasis

end Hadic
