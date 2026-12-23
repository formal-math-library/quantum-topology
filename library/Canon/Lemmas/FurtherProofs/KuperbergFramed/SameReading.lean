/-
The scalar read from the same circles, otherwise parametrised, numbered and directed.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Families
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Duality

/-!
# Scalars read from the same circles

The scalar of a framed diagram is read from the crossings of its circles. It does not change when
the upper circles are parametrised in another way. When they get other numbers, or when some of them
are run backwards, it is multiplied by the scalar of a sign, which is `1` for integrals of even
type.

## Main results

* `IsReadingElement.changeAngle`: other parametrisations.
* `IsReadingElement.comp_perm`: other numbers.
* `IsReadingElement.reverse`: other directions.
-/

open CategoryTheory MonoidalCategory Set Kuperberg AdditionalLemmas.Hennings
open scoped Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {g : ℕ}
  {S : Type*} {α β β' : Fin g → Circle → S} {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
  {z : End (𝟙_ C)}

/-- The scalar after changes of the angles of the upper circles. -/
theorem IsReadingElement.changeAngle (hz : IsReadingElement P α β θl ϑl ψl θu ϑu ψu z)
    {φ : Fin g → ℝ → ℝ} (hφ : ∀ j, IsAngleChange (φ j))
    (he : ∀ j, ∀ τ ∈ Ioo 0 (2 * π), β' j (Circle.exp τ) = β j (Circle.exp (φ j τ)))
    (hr : ∀ j, range (β' j) ⊆ range (β j)) :
    IsReadingElement P α β' θl ϑl ψl θu (fun j => ϑu j ∘ φ j) (fun j => ψu j ∘ φ j) z := by
  obtain ⟨c, lower, upper, n, t, ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩, hval⟩ := hz
  choose v hv hvu using fun x => (hφ (j x)).image_eq.ge (hx x).2.1
  refine ⟨c, lower, upper, n, t, ⟨i, j, s, v, fun x => ?_, hinj, fun i₀ j₀ z w hzw => ?_, hlow,
    fun j₀ => ⟨(hupp j₀).1.imp_of_mem fun {x y} hx hy hxy => ?_, (hupp j₀).2⟩⟩, hval⟩
  · obtain ⟨h1, -, h3, h4⟩ := hx x
    refine ⟨h1, hv x, ?_, ?_⟩
    · rw [he _ _ (hv x), hvu, h3]
    · simpa only [Function.comp_apply, hvu] using h4
  · obtain ⟨w', hw'⟩ := hr j₀ (mem_range_self w)
    exact hall i₀ j₀ z w' (hzw.trans hw'.symm)
  · have h1 := ((hupp j₀).2 x).1 hx
    have h2 := ((hupp j₀).2 y).1 hy
    refine ((hφ j₀).strictMonoOn.lt_iff_lt (hv x) (hv y)).1 ?_
    rwa [← hvu x, ← hvu y, h1, h2] at hxy

/-- The scalar for other numbers of the upper circles. An odd permutation exchanges integrals. -/
theorem IsReadingElement.comp_perm (hz : IsReadingElement P α β θl ϑl ψl θu ϑu ψu z)
    (ρ : Equiv.Perm (Fin g)) :
    IsReadingElement P α (β ∘ ρ) θl ϑl ψl (θu ∘ ρ) (ϑu ∘ ρ) (ψu ∘ ρ)
      (signScalar L ρ.sign * z) := by
  obtain ⟨c, lower, upper, n, t, hread, el, mu, hel, hmu, hval⟩ := hz
  have hL := hread.nodup
  obtain ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := hread
  refine ⟨c, lower, upper ∘ ρ, n, t, ⟨i, fun x => ρ.symm (j x), s, u, fun x => ?_, hinj,
    fun i₀ j₀ z w hzw => hall i₀ _ z w hzw, hlow,
    fun j₀ => ⟨(hupp (ρ j₀)).1, fun x => ((hupp (ρ j₀)).2 x).trans ρ.symm_apply_eq.symm⟩⟩, el,
    mu ∘ ρ, hel, fun j => hmu (ρ j), ?_⟩
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hx x
  · rw [hval]
    refine (contraction_ofFn_comp_perm P ?_ (fun j => (mu j, upper j)) ρ _ _).symm
    rwa [List.flatMap_def, List.map_ofFn]

/-- **The scalar when some upper circles are run backwards.** Every such circle changes the integral
by the scalar with which two integrals change places. -/
theorem IsReadingElement.reverse (hz : IsReadingElement P α β θl ϑl ψl θu ϑu ψu z)
    (r : Fin g → Prop) [DecidablePred r] (N : Fin g → ℤ) :
    IsReadingElement P α (fun j => if r j then fun w => β j w⁻¹ else β j) θl ϑl ψl
      (fun j => if r j then -θu j else θu j)
      (fun j => if r j then fun s => ϑu j (2 * π - s) - θu j else ϑu j)
      (fun j => if r j then fun s => ψu j (2 * π - s) + N j else ψu j)
      (signScalar L (∏ j, if r j then -1 else 1) * z) := by
  obtain ⟨c, lower, upper, n, t, hread, el, mu, hel, hmu, hval⟩ := hz
  have hL := hread.nodup
  obtain ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := hread
  refine ⟨c, lower, fun p => if r p then (upper p).reverse else upper p,
    fun x => if r (j x) then n x + (1 - 2 * mu (j x)) else n x,
    fun x => if r (j x) then t x + N (j x) else t x,
    ⟨i, j, s, fun x => if r (j x) then 2 * π - u x else u x, fun x => ?_, hinj,
      fun i₀ j₀ z w hzw => ?_, hlow, fun j₀ => ?_⟩, el,
    fun p => if r p then 1 - mu p else mu p, hel, fun p => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx x
    by_cases hr : r (j x)
    · have := hmu (j x)
      simp only [hr, if_true]
      refine ⟨h1, ⟨by linarith [h2.2], by linarith [h2.1]⟩, ?_, ?_, ?_, ?_⟩
      · rw [Manifold3.circle_exp_two_pi_sub, inv_inv, h3]
      · rw [sub_sub_cancel]
        push_cast
        linarith
      · rw [sub_sub_cancel]
        push_cast
        linarith
      · rw [sub_sub_cancel]
        push_cast
        linarith
    · simpa only [hr, if_false] using hx x
  · by_cases hr : r j₀
    · simp only [hr, if_true] at hzw
      exact hall i₀ j₀ z w⁻¹ hzw
    · simp only [hr, if_false] at hzw
      exact hall i₀ j₀ z w hzw
  · obtain ⟨h1, h2⟩ := hupp j₀
    by_cases hr : r j₀
    · simp only [hr, if_true, List.mem_reverse]
      refine ⟨List.pairwise_reverse.2 (h1.imp_of_mem fun {x y} hx hy hxy => ?_), h2⟩
      rw [(h2 x).1 hx, (h2 y).1 hy, if_pos hr, if_pos hr]
      exact sub_lt_sub_left hxy _
    · simp only [hr, if_false]
      refine ⟨h1.imp_of_mem fun {x y} hx hy hxy => ?_, h2⟩
      rwa [(h2 x).1 hx, (h2 y).1 hy, if_neg hr, if_neg hr]
  · by_cases hr : r p
    · simp only [hr, if_true]
      push_cast
      linarith [hmu p]
    · simpa only [hr, if_false] using hmu p
  · have h := AdditionalLemmas.Hennings.contraction_ofFn_reverse_upper P
      (lower := List.ofFn fun i => (el i, lower i)) (by rwa [List.flatMap_def, List.map_ofFn])
      (fun p => (mu p, upper p)) (fun x => n x + 1) t j (fun p x => (hupp p).2 x) r N
    rw [hval]
    refine h.symm.trans ?_
    congr 1
    · refine congrArg List.ofFn (funext fun p => ?_)
      by_cases hr : r p <;> simp [hr]
    · funext x
      by_cases hr : r (j x)
      · simp only [hr, if_true]
        ring
      · simp [hr]

end FurtherProofs.KuperbergFramed
