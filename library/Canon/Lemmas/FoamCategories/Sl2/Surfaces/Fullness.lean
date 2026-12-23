/-
Foams between closed webs evaluate like combinations of elementary sl2 foams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedWebs
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Vanishing

/-!
# Fullness

A closed ladder over labels `0` and `2` has dual cups and caps. They are drawn between the web of
the ladder and one all of whose edges are labelled `2`, through which values factor. So the closed
values of any foam between closed ladders are those of a combination of elementary foams.

* `FoamCat.Sl2.exists_fullWeb`: the web without rungs.
* `FoamCat.Sl2.throughValues`: values of surfaces through a web.
* `FoamCat.Sl2.exists_mem_surfaceValues`: every foam is a combination of elementary ones.
-/

open PresentedBicategory GlFoam GlFoam.Brick Polynomial

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {ℓ : Labels m} {u v : List (Rung m)} {p r q : Rows m} {H₀ H₁ H : ℤ × ℤ →₀ ℤ}
  {c c' : Cell m}

/-- The web without rungs that agrees with a closed ladder outside. -/
theorem exists_fullWeb (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hp : Shows ℓ p H₀)
    (hu : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ)
    (h : ∀ i j : ℤ, ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j < p.length) → 2 ∣ H₀ (i, j)) :
    ∃ H₁ : ℤ × ℤ →₀ ℤ, Shows ℓ (List.replicate p.length none) H₁ ∧ AgreeOutside m p.length H₀ H₁ ∧
      (∀ x, 2 ∣ H₁ x) ∧ (IsBounded 2 H₀ → IsBounded 2 H₁) := by
  obtain ⟨H₁, h₁, outside⟩ := hp.exists_agreeOutside (q := List.replicate p.length none) (by simp)
    (by simpa using hu.symm)
  have inside : ∀ i j : ℕ, i ≤ m → j ≤ p.length →
      H₁ ((i : ℤ), (j : ℤ)) = H₀ (0, 0) + labelSum ℓ i := fun i j hi hj => by
    obtain ⟨ℓ', h', e⟩ := h₁ j (by simpa using hj)
    obtain rfl : ℓ = ℓ' := by simpa using h'
    rw [e i hi, outside 0 0 (by simp)]
    rfl
  have even : ∀ i, 2 ∣ labelSum ℓ i := fun i =>
    Finset.dvd_sum fun s _ => by rcases h02 s with h | h <;> simp [h]
  refine ⟨H₁, h₁, outside, fun ⟨i, j⟩ => ?_, fun hb s => ?_⟩
  · by_cases hij : 0 < i ∧ i < m ∧ 0 < j ∧ j < p.length
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hij.1.le
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hij.2.2.1.le
      rw [inside i j (by omega) (by omega)]
      exact dvd_add (h 0 0 (by simp)) (even _)
    · exact outside i j hij ▸ h i j hij
  · have near : ∀ x y : ℤ × ℤ, (y.1 = x.1 ∨ y.1 = x.1 + 1) → (y.2 = x.2 ∨ y.2 = x.2 - 1) →
        (H₁ x - H₁ y).natAbs ≤ 2 ∨ H₁ x = H₀ x ∧ H₁ y = H₀ y := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ hi hj
      simp only at hi hj
      by_cases hij : (0 < i ∧ i < m ∧ 0 < j ∧ j < p.length) ∨
          0 < i' ∧ i' < m ∧ 0 < j' ∧ j' < p.length
      · left
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
        obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
        obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j' by omega)
        rw [inside i j (by omega) (by omega)]
        rcases hi with rfl | rfl
        · simp [inside i j' (by omega) (by omega)]
        · have := inside (i + 1) j' (by omega) (by omega)
          have e := labelSum_succ ℓ ⟨i, by omega⟩
          simp only at e
          push_cast at this
          rw [this, e]
          omega
      · rw [not_or] at hij
        exact Or.inr ⟨outside i j hij.1, outside i' j' hij.2⟩
    obtain ⟨⟨i, j⟩, k⟩ := s
    have := hb ((i, j), k)
    rcases near (leftBrick ((i, j), k)) (rightBrick ((i, j), k))
      (by fin_cases k <;> simp [leftBrick, rightBrick])
      (by fin_cases k <;> simp [leftBrick, rightBrick]) with h | ⟨h, h'⟩
    · exact h
    · rwa [jump, h, h']

variable (ℓ p r q H₀ H₁ H) in
/-- Sums of values of two surfaces, into a web and out of it. -/
noncomputable def throughValues : Submodule ℤ
    (FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X]) :=
  Submodule.span ℤ {f | ∃ c φ c' ψ Y Z, (c, φ) ∈ surfaceValues ℓ p r H₀ H₁ ∧
    (c', ψ) ∈ surfaceValues ℓ r q H₁ H ∧ f = fun A B => φ A Y * ψ Z B}

variable {f : FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X]}

/-- Sums of values may be multiplied by symmetric polynomials. -/
theorem mul_mem_throughValues (s : SymPoly 2 ℤ) (h : f ∈ throughValues ℓ p r q H₀ H₁ H) :
    (fun A B => oppositeValue s * f A B) ∈ throughValues ℓ p r q H₀ H₁ H := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c, φ, c', ψ, Y, Z, h, h', rfl⟩ := h
    obtain ⟨x, hx⟩ := exists_mem_surfaceValues_mul h s
    exact Submodule.subset_span ⟨x, _, c', ψ, Y, Z, hx, h', by simp only [mul_assoc]⟩
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact zero_mem _
  | add f g _ _ hf hg => simpa only [Pi.add_def, mul_add] using add_mem hf hg
  | smul a f _ hf => simpa only [Pi.smul_def, mul_smul_comm] using Submodule.smul_mem _ a hf

/-- Sums of values through a web all of whose edges are labelled `2` are values of surfaces. -/
theorem exists_mem_surfaceValues_of_mem_throughValues (hd : ∀ x, (2 : ℤ) ∣ H₁ x)
    (h : f ∈ throughValues ℓ p r q H₀ H₁ H) : ∃ c, (c, f) ∈ surfaceValues ℓ p q H₀ H := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c, φ, c', ψ, Y, Z, h, h', rfl⟩ := h
    obtain ⟨g, hg, e⟩ := exists_mul_mem_surfaceValues hd h h'
    obtain ⟨x, hx⟩ := exists_mem_surfaceValues_mul hg
      ((Z.stack Y).toDecoratedFoam.polynomialValue 2 ℤ)
    exact ⟨x, by simpa only [e] using hx⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add f g _ _ hf hg =>
    obtain ⟨x, hx⟩ := hf
    obtain ⟨y, hy⟩ := hg
    exact ⟨x + y, add_mem hx hy⟩
  | smul a f _ hf =>
    obtain ⟨x, hx⟩ := hf
    exact ⟨a • x, Submodule.smul_mem _ a hx⟩

/-- A composite through a web all of whose edges are labelled `2` has sums of values of the
factors. -/
theorem exists_mul_mem_throughValues (hb : IsBounded 2 H₁) (hd : ∀ x, (2 : ℤ) ∣ H₁ x) {φ ψ}
    (h : (c, φ) ∈ surfaceValues ℓ p r H₀ H₁) (h' : (c', ψ) ∈ surfaceValues ℓ r q H₁ H) :
    ∃ f ∈ throughValues ℓ p r q H₀ H₁ H, (c * c', f) ∈ surfaceValues ℓ p q H₀ H := by
  obtain ⟨f, hf, e⟩ := exists_mul_mem_surfaceValues hd h h'
  refine ⟨f, ?_, hf⟩
  have key : ∀ s ∈ Ideal.span (Set.range fun Z : FoamBetween PlaneWeb.empty (web H₁) ×
      FoamBetween (web H₁) PlaneWeb.empty => (Z.1.stack Z.2).toDecoratedFoam.polynomialValue 2 ℤ),
      (fun A B => oppositeValue s * f A B) ∈ throughValues ℓ p r q H₀ H₁ H := fun s hs => by
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨⟨Z, Y⟩, rfl⟩ := hs
      exact Submodule.subset_span ⟨c, φ, c', ψ, Y, Z, h, h', by simp only [e]⟩
    | zero =>
      simp only [map_zero, zero_mul]
      exact zero_mem _
    | add s t _ _ hs ht => simpa only [Pi.add_def, map_add, add_mul] using add_mem hs ht
    | smul a s _ hs =>
      simpa only [smul_eq_mul, map_mul, mul_assoc] using mul_mem_throughValues a hs
  simpa using key 1 (span_value_eq_top hb hd ▸ Submodule.mem_top)

/-- A foam into another web composes with sums of values, if the values of that web are sums too. -/
theorem stack_mem_throughValues (G : FoamBetween (web H₀) (web H))
    (h : (fun A B => oppositeValue ((A.stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
      throughValues ℓ q r q H H₁ H) {f} (hf : f ∈ throughValues ℓ p r p H₀ H₁ H₀) :
    (fun A B => f A (G.stack B)) ∈ throughValues ℓ p r q H₀ H₁ H := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c, φ, c', ψ, Y, Z, hφ, hψ, rfl⟩ := hf
    induction hψ using surfaceValues_induction with
    | drawn d n T hT =>
      have key : ∀ g ∈ throughValues ℓ q r q H H₁ H, ∀ X : FoamBetween PlaneWeb.empty (web H),
          (fun A B => φ A Y * g X B) ∈ throughValues ℓ p r q H₀ H₁ H := fun g hg X => by
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨x, φ', y, ψ', Y', Z', hφ', hψ', rfl⟩ := hg
          obtain ⟨s, hs⟩ := exists_oppositeValue_eq hφ' X Y'
          obtain ⟨z, hz⟩ := exists_mem_surfaceValues_mul hφ s
          refine Submodule.subset_span ⟨z, _, y, ψ', Y, Z', hz, hψ', ?_⟩
          funext A B
          rw [hs]
          ring
        | zero =>
          simp only [Pi.zero_apply, mul_zero]
          exact zero_mem _
        | add g g' _ _ h h' => simpa only [Pi.add_def, mul_add] using add_mem h h'
        | smul a g _ h => simpa only [Pi.smul_def, mul_smul_comm] using Submodule.smul_mem _ a h
      refine (congrArg (· ∈ throughValues ℓ p r q H₀ H₁ H) ?_).mp
        (mul_mem_throughValues n (key _ h ((T _ Z).stack G)))
      funext A B
      simp only [polynomialValue_stack_assoc, map_mul]
      ring
    | zero =>
      simp only [mul_zero]
      exact zero_mem _
    | add c φ c' φ' _ _ h h' => simpa only [Pi.add_def, mul_add] using add_mem h h'
    | smul a c φ _ h => simpa only [Pi.smul_def, mul_smul_comm] using Submodule.smul_mem _ a h
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul a f _ hf => exact Submodule.smul_mem _ a hf

/-- **The values of a closed ladder are sums of values of surfaces** into and out of the web without
rungs. -/
theorem exists_value_mem_throughValues (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hu : wordAct Rung.act u (some ℓ) = some ℓ) :
    ∃ K : ℕ, ∀ (p : Rows m) (H₀ H₁ : ℤ × ℤ →₀ ℤ), p.reduceOption = u → K ≤ p.length →
      Shows ℓ p H₀ → Shows ℓ (List.replicate p.length none) H₁ → AgreeOutside m p.length H₀ H₁ →
      (∀ x, 2 ∣ H₁ x) → IsBounded 2 H₁ →
      (fun A B => oppositeValue ((A.stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        throughValues ℓ p (List.replicate p.length none) p H₀ H₁ H₀ := by
  obtain ⟨n, -, b, t, h⟩ := FurtherTheory.FreeFoam.exists_dualCups h02 hu
  choose K hK using fun T => exists_mem_surfaceValues_of_mem_foamCells (h.cap_mem T).1
  choose K' hK' using fun T => exists_mem_surfaceValues_of_mem_foamCells (h.cup_mem T).1
  refine ⟨Finset.univ.sup K ⊔ Finset.univ.sup K', fun p H₀ H₁ hp hl hs hs₁ ha hd hb => ?_⟩
  subst hp
  choose φ hφ using fun T => hK T p (List.replicate p.length none) H₀ H₁ rfl
    List.reduceOption_replicate_none (by simp)
    ((Finset.le_sup (Finset.mem_univ T)).trans (le_sup_left.trans hl)) hs hs₁ ha
  choose ψ hψ using fun T => hK' T (List.replicate p.length none) p H₁ H₀
    List.reduceOption_replicate_none rfl (by simp)
    ((Finset.le_sup (Finset.mem_univ T)).trans (le_sup_right.trans (hl.trans (by simp)))) hs₁ hs
    fun i j hij => (ha i j (by simpa using hij)).symm
  choose f hf hf' using fun T => exists_mul_mem_throughValues hb hd (hφ T) (hψ T)
  have h1 : (1, fun A B => oppositeValue ((A.stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
      surfaceValues ℓ p p H₀ H₀ := by
    simpa using (Draws.refl hs).mem_surfaceValues
  have hsum := surfaceValues_eq_zero (ψ := ∑ T, f T - _) (c := ∑ T, t T * b T - 1)
    (sub_mem (prod_mk_sum Finset.univ (fun T => t T * b T) f ▸ Submodule.sum_mem _ fun T _ => hf' T)
      h1) h.resolve
  dsimp only at hsum
  rw [← sub_eq_zero.1 hsum]
  exact Submodule.sum_mem _ fun T _ => hf T

/-- **Fullness.** Between closed ladders, drawn in a web whose other edges are labelled `2`, every
foam evaluates like a combination of elementary ones. -/
theorem exists_mem_surfaceValues (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hu : wordAct Rung.act u (some ℓ) = some ℓ) (hv : wordAct Rung.act v (some ℓ) = some ℓ) :
    ∃ K : ℕ, ∀ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ), p.reduceOption = u → q.reduceOption = v →
      p.length = q.length → K ≤ p.length → Shows ℓ p H₀ → Shows ℓ q H →
      AgreeOutside m p.length H₀ H →
      (∀ i j : ℤ, ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j < p.length) → 2 ∣ H₀ (i, j)) →
      ∀ G : FoamBetween (web H₀) (web H), ∃ c,
        (c, fun A B => oppositeValue (((A.stack G).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
          surfaceValues ℓ p q H₀ H := by
  obtain ⟨K, hK⟩ := exists_value_mem_throughValues h02 hu
  obtain ⟨K', hK'⟩ := exists_value_mem_throughValues h02 hv
  refine ⟨max K K', fun p q H₀ H hp hq hpq hl hs hs' ha he G => ?_⟩
  by_cases hb : IsBounded 2 H₀
  · obtain ⟨H₁, h₁, a₁, hd, hb₁⟩ := exists_fullWeb h02 hs (hp ▸ hu) he
    have h := hK p H₀ H₁ hp ((le_max_left _ _).trans hl) hs h₁ a₁ hd (hb₁ hb)
    have h' := hK' q H H₁ hq ((le_max_right _ _).trans (hl.trans_eq hpq)) hs' (hpq ▸ h₁)
      (fun i j hij => by
        rw [← hpq] at hij
        rw [a₁ i j hij, ha i j hij]) hd (hb₁ hb)
    rw [← hpq] at h'
    obtain ⟨c, hc⟩ := exists_mem_surfaceValues_of_mem_throughValues hd
      (stack_mem_throughValues G h' h)
    exact ⟨c, by simpa only [polynomialValue_stack_assoc] using hc⟩
  · refine ⟨0, ?_⟩
    simp only [polynomialValue_stack_assoc, value_eq_zero_of_not_isBounded hb, map_zero]
    exact zero_mem_surfaceValues

end FoamCat.Sl2
