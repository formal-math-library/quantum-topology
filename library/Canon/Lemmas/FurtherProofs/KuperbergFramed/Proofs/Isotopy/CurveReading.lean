/-
Readings of framed diagrams as codes of curves on the Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.BlockCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseCode

/-!
# Readings and codes

The crossings of a framed diagram are the common points of two families of curves on the Heegaard
surface. Names, lists and places of the crossings are a code of these families, read from the base
points of the circles on. Two transverse families have a code for all starting points off the common
points.

## Main results

* `exists_isCurveCode`: transverse families have a code.
* `IsReading.exists_isCurveCode`: a reading gives a code.
* `isReading_of_isCurveCode`: a code with labels gives a reading.
-/

open Set Function Module Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {m m' : ℕ} {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}
  {c : Fin m → ℝ} {u : Fin m' → ℝ}

/-- A closed curve at a time moved into a given period. -/
theorem apply_add_fract (γ : SimpleClosedCurve (𝓡 2) F) (v t : ℝ) :
    γ (v + Int.fract (t - v)) = γ t := by
  rw [← apply_add_int γ t (-⌊t - v⌋), Int.fract]
  push_cast
  ring_nf

/-- **Transverse families of disjoint curves have a code**, for all starting points off the common
points. -/
theorem exists_isCurveCode [IsManifold (𝓡 2) ∞ F] [T2Space F] (o : ManifoldOrientation (𝓡 2) F)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hc : ∀ i j t, b i t ≠ a j (c j))
    (hu : ∀ i j s, b i (u i) ≠ a j s) :
    ∃ (n : ℕ) (lower : Fin m → List (Fin n)) (upper : Fin m' → List (Fin n)) (s t : Fin n → ℝ)
      (jX : Fin n → Fin m) (iX : Fin n → Fin m'), IsCurveCode a b c u lower upper s t jX iX := by
  obtain ⟨n, L, hL⟩ := exists_isCurveLayout o ha hb hab
  set s : Fin n → ℝ := fun x => c (L.lowerCircle x) +
    Int.fract (L.lowerTime x - c (L.lowerCircle x)) with hs
  set t : Fin n → ℝ := fun x => u (L.upperCircle x) +
    Int.fract (L.upperTime x - u (L.upperCircle x)) with ht
  have has : ∀ x, a (L.lowerCircle x) (s x) = a (L.lowerCircle x) (L.lowerTime x) := fun x =>
    apply_add_fract _ _ _
  have hbt : ∀ x, b (L.upperCircle x) (t x) = b (L.upperCircle x) (L.upperTime x) := fun x =>
    apply_add_fract _ _ _
  have hinj : ∀ x y, b (L.upperCircle x) (t x) = b (L.upperCircle y) (t y) → x = y :=
    fun x y hxy => by
      rw [hbt, hbt] at hxy
      have hi : L.upperCircle x = L.upperCircle y := by_contra fun hne =>
        disjoint_left.1 (hb hne) ⟨_, rfl⟩ ⟨_, hxy.symm⟩
      have hj : L.lowerCircle x = L.lowerCircle y := by_contra fun hne =>
        disjoint_left.1 (ha hne) ⟨_, (hL.eq_point x).symm⟩ ⟨_, (hL.eq_point y).symm.trans hxy.symm⟩
      exact hL.injective x y hi hj (by rw [hxy, hi])
  choose lower hlow hlowm hlows using fun j => exists_pairwise_le s fun x => L.lowerCircle x = j
  choose upper hupp huppm hupps using fun i => exists_pairwise_le t fun x => L.upperCircle x = i
  refine ⟨n, lower, upper, s, t, L.lowerCircle, L.upperCircle, fun x => ?_, fun x => ?_,
    fun x => ?_, hinj, fun i j s' t' h => ?_, fun j => ?_, hlowm, fun i => ?_, huppm⟩
  · refine ⟨lt_add_of_pos_right _ ((Int.fract_nonneg _).lt_of_ne' fun h => ?_),
      add_lt_add_right (Int.fract_lt_one _) _⟩
    refine hc (L.upperCircle x) (L.lowerCircle x) (L.upperTime x) ?_
    have h1 := has x
    simp only [hs, h, add_zero] at h1
    rw [h1, hL.eq_point]
  · refine ⟨lt_add_of_pos_right _ ((Int.fract_nonneg _).lt_of_ne' fun h => ?_),
      add_lt_add_right (Int.fract_lt_one _) _⟩
    refine hu (L.upperCircle x) (L.lowerCircle x) (L.lowerTime x) ?_
    have h1 := hbt x
    simp only [ht, h, add_zero] at h1
    rw [h1, hL.eq_point]
  · rw [has, hbt, hL.eq_point]
  · obtain ⟨x, hi, -, hx⟩ := hL.exists_crossing i j t' s' h
    exact ⟨x, hi, by rw [← hx, ← hi, hbt]⟩
  · refine ((hlows j).and (hlow j)).imp_of_mem fun {x y} hx hy h => h.1.lt_of_ne fun he => h.2 ?_
    have hj : L.lowerCircle x = L.lowerCircle y := ((hlowm j x).1 hx).trans ((hlowm j y).1 hy).symm
    refine hinj x y ?_
    rw [hbt, hbt, hL.eq_point, hL.eq_point, ← has, ← has, he, hj]
  · refine ((hupps i).and (hupp i)).imp_of_mem fun {x y} hx hy h => h.1.lt_of_ne fun he => h.2 ?_
    have hi : L.upperCircle x = L.upperCircle y := ((huppm i x).1 hx).trans ((huppm i y).1 hy).symm
    exact hinj x y (by rw [he, hi])

variable {g : ℕ} {S X : Type*} {ι : F → S} {α β : Fin g → Circle → S}
  {a b : Fin g → SimpleClosedCurve (𝓡 2) F} {c u : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
  {lower upper : Fin g → List X} {n t : X → ℤ}

/-- The labels of the crossings of a code, read from rotations and twists along the circles, which
start at the angle `0` at the starting points of the curves. -/
def IsCodeLabel (c u : Fin g → ℝ) (ϑl ψl ϑu ψu : Fin g → ℝ → ℝ) (s v : X → ℝ) (jX iX : X → Fin g)
    (n t : X → ℤ) : Prop :=
  ∀ x, (n x : ℝ) <
      2 * (ϑl (jX x) (2 * π * (s x - c (jX x))) - ϑu (iX x) (2 * π * (v x - u (iX x)))) ∧
    2 * (ϑl (jX x) (2 * π * (s x - c (jX x))) - ϑu (iX x) (2 * π * (v x - u (iX x)))) < n x + 1 ∧
    (t x : ℝ) = ψu (iX x) (2 * π * (v x - u (iX x))) - ψl (jX x) (2 * π * (s x - c (jX x)))

/-- **A reading gives a code.** -/
theorem IsReading.exists_isCurveCode (hι : Injective ι)
    (hα : ∀ j τ, α j (Circle.exp τ) = ι (a j (c j + τ / (2 * π))))
    (hβ : ∀ i τ, β i (Circle.exp τ) = ι (b i (u i + τ / (2 * π))))
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (h : IsReading α β ϑl ψl ϑu ψu lower upper n t) :
    ∃ (s v : X → ℝ) (jX iX : X → Fin g), IsCurveCode a b c u lower upper s v jX iX ∧
      IsCodeLabel c u ϑl ψl ϑu ψu s v jX iX n t := by
  obtain ⟨i, j, s, v, hx, hinj, hall, hlow, hupp⟩ := h
  have h2π := Real.two_pi_pos
  have hmem : ∀ {e τ : ℝ}, τ ∈ Ioo 0 (2 * π) → e + τ / (2 * π) ∈ Ioo e (e + 1) := fun {e τ} hτ =>
    ⟨by linarith [div_pos hτ.1 h2π], by linarith [(div_lt_one h2π).2 hτ.2]⟩
  have hback : ∀ e τ : ℝ, 2 * π * (e + τ / (2 * π) - e) = τ := fun e τ => by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ h2π.ne']
  have hlt : ∀ {e τ τ' : ℝ}, τ < τ' → e + τ / (2 * π) < e + τ' / (2 * π) := fun {e τ τ'} h => by
    have := div_lt_div_of_pos_right h h2π
    linarith
  refine ⟨fun x => c (i x) + s x / (2 * π), fun x => u (j x) + v x / (2 * π), i, j,
    ⟨fun x => hmem (hx x).1, fun x => hmem (hx x).2.1, fun x => ?_, fun x y hxy => hinj x y ?_,
      fun i₀ j₀ s' t' h => ?_, fun j₀ => ?_, fun j₀ => (hlow j₀).2, fun i₀ => ?_,
      fun i₀ => (hupp i₀).2⟩, fun x => ?_⟩
  · exact hι (by rw [← hα, ← hβ, (hx x).2.2.1])
  · rw [(hx x).2.2.1, (hx y).2.2.1, hβ, hβ]
    exact congrArg ι hxy
  · have h1 : α j₀ (Circle.exp (2 * π * (s' - c j₀))) =
        β i₀ (Circle.exp (2 * π * (t' - u i₀))) := by
      rw [hα, hβ, mul_div_cancel_left₀ _ h2π.ne', mul_div_cancel_left₀ _ h2π.ne', add_sub_cancel,
        add_sub_cancel, h]
    obtain ⟨x, hx'⟩ := hall _ _ _ _ h1
    have h2 : b (j x) (u (j x) + v x / (2 * π)) = b i₀ t' := hι (by
      rw [← hβ, ← (hx x).2.2.1, hx', h1, hβ, mul_div_cancel_left₀ _ h2π.ne', add_sub_cancel])
    have h3 : j x = i₀ := by_contra fun hne => disjoint_left.1 (hb hne) ⟨_, rfl⟩ ⟨_, h2.symm⟩
    exact ⟨x, h3, by rw [← h2, h3]⟩
  · refine (hlow j₀).1.imp_of_mem fun {x y} hx' hy' hxy => ?_
    rw [((hlow j₀).2 x).1 hx', ((hlow j₀).2 y).1 hy']
    exact hlt hxy
  · refine (hupp i₀).1.imp_of_mem fun {x y} hx' hy' hxy => ?_
    rw [((hupp i₀).2 x).1 hx', ((hupp i₀).2 y).1 hy']
    exact hlt hxy
  · simp only [hback]
    exact (hx x).2.2.2

/-- **A code with labels gives a reading.** -/
theorem isReading_of_isCurveCode {s v : X → ℝ} {jX iX : X → Fin g} (hι : Injective ι)
    (hα : ∀ j τ, α j (Circle.exp τ) = ι (a j (c j + τ / (2 * π))))
    (hβ : ∀ i τ, β i (Circle.exp τ) = ι (b i (u i + τ / (2 * π))))
    (hC : IsCurveCode a b c u lower upper s v jX iX)
    (hL : IsCodeLabel c u ϑl ψl ϑu ψu s v jX iX n t) :
    IsReading α β ϑl ψl ϑu ψu lower upper n t := by
  have h2π := Real.two_pi_pos
  have hmem : ∀ {e τ : ℝ}, τ ∈ Ioo e (e + 1) → 2 * π * (τ - e) ∈ Ioo 0 (2 * π) := fun {e τ} hτ =>
    ⟨mul_pos h2π (sub_pos.2 hτ.1), by nlinarith [hτ.2]⟩
  have hback : ∀ e τ : ℝ, e + 2 * π * (τ - e) / (2 * π) = τ := fun e τ => by
    rw [mul_div_cancel_left₀ _ h2π.ne', add_sub_cancel]
  have hαx : ∀ x, α (jX x) (Circle.exp (2 * π * (s x - c (jX x)))) = ι (a (jX x) (s x)) :=
    fun x => by rw [hα, hback]
  have hβx : ∀ x, β (iX x) (Circle.exp (2 * π * (v x - u (iX x)))) = ι (b (iX x) (v x)) :=
    fun x => by rw [hβ, hback]
  refine ⟨jX, iX, fun x => 2 * π * (s x - c (jX x)), fun x => 2 * π * (v x - u (iX x)),
    fun x => ⟨hmem (hC.lower_mem x), hmem (hC.upper_mem x), ?_, hL x⟩, fun x y hxy => ?_,
    fun j₀ i₀ z w hzw => ?_, fun j₀ => ⟨?_, hC.mem_lower j₀⟩, fun i₀ => ⟨?_, hC.mem_upper i₀⟩⟩
  · rw [hαx, hβx, hC.eq_point]
  · rw [hαx, hαx, ← hC.eq_point, ← hC.eq_point] at hxy
    exact hC.injective x y (hι hxy)
  · obtain ⟨τ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨τ', rfl⟩ := Circle.exp_surjective w
    rw [hα, hβ] at hzw
    obtain ⟨x, hi, hx⟩ := hC.complete i₀ j₀ _ _ (hι hzw).symm
    refine ⟨x, ?_⟩
    rw [hαx, hα, ← hC.eq_point, hzw, ← hx, hi]
  · refine (hC.pairwise_lower j₀).imp_of_mem fun {x y} hx hy hxy => ?_
    beta_reduce
    rw [(hC.mem_lower j₀ x).1 hx, (hC.mem_lower j₀ y).1 hy]
    exact mul_lt_mul_of_pos_left (by linarith) h2π
  · refine (hC.pairwise_upper i₀).imp_of_mem fun {x y} hx hy hxy => ?_
    beta_reduce
    rw [(hC.mem_upper i₀ x).1 hx, (hC.mem_upper i₀ y).1 hy]
    exact mul_lt_mul_of_pos_left (by linarith) h2π

end FurtherProofs.KuperbergFramed
