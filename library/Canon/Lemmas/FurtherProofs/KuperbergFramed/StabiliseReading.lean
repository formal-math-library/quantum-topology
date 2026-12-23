/-
The scalar of a framed diagram with two more circles which meet in one point.
-/
import Canon.Lemmas.Kuperberg.ObjectRelabel
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Duality

/-!
# Two more circles which meet in one point

A lower and an upper circle which cross each other once and meet no other circle are added to a
diagram.  If both have the total rotation `-1/2`, and if the crossing has the labels `-1` and `0`,
they do not change the scalar of the diagram.

## Main result

* `IsReadingElement.stabilise`: **the scalar does not change.**
-/

open CategoryTheory MonoidalCategory Set Kuperberg
open scoped Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {g : ℕ} {S : Type*} {α β : Fin g → Circle → S} {a b : Circle → S}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} {ϑa ψa ϑb ψb : ℝ → ℝ} {s u : ℝ}

/-- The lists and labels of the crossings with one more crossing. -/
private theorem IsReading.stabilise {c : ℕ} {lower upper : Fin g → List (Fin c)}
    {n t : Fin c → ℤ} (h : IsReading α β ϑl ψl ϑu ψu lower upper n t)
    (hs : s ∈ Ioo 0 (2 * π)) (hu : u ∈ Ioo 0 (2 * π)) (hab : a (Circle.exp s) = b (Circle.exp u))
    (hone : ∀ z w, a z = b w → a z = a (Circle.exp s)) (haβ : ∀ j z w, a z ≠ β j w)
    (hαb : ∀ i z w, α i z ≠ b w) (h1 : -1 < 2 * (ϑa s - ϑb u)) (h2 : 2 * (ϑa s - ϑb u) < 0)
    (h3 : ψa s = ψb u) :
    IsReading (Fin.cons a α) (Fin.cons b β) (Fin.cons ϑa ϑl) (Fin.cons ψa ψl) (Fin.cons ϑb ϑu)
      (Fin.cons ψb ψu) (Fin.cons [0] fun i => (lower i).map Fin.succ)
      (Fin.cons [0] fun j => (upper j).map Fin.succ) (Fin.cons (-1) n) (Fin.cons 0 t) := by
  obtain ⟨i, j, s', u', hx, hinj, hall, hlow, hupp⟩ := h
  have key {f : Fin g → List (Fin c)} {k : Fin c → Fin g} {r : Fin c → ℝ} {r₀ : ℝ}
      (hf : ∀ i₀, (f i₀).Pairwise (fun x y => r x < r y) ∧ ∀ x, x ∈ f i₀ ↔ k x = i₀)
      (i₀ : Fin (g + 1)) :
      (((Fin.cons [0] fun i => (f i).map Fin.succ : Fin (g + 1) → List (Fin (c + 1))) i₀).Pairwise
        fun x y => (Fin.cons r₀ r : Fin (c + 1) → ℝ) x < (Fin.cons r₀ r : Fin (c + 1) → ℝ) y) ∧
        ∀ x, x ∈ (Fin.cons [0] fun i => (f i).map Fin.succ : Fin (g + 1) → List (Fin (c + 1))) i₀ ↔
          (Fin.cons 0 fun x => (k x).succ : Fin (c + 1) → Fin (g + 1)) x = i₀ := by
    refine i₀.cases ⟨?_, fun x => ?_⟩ fun i₀ => ⟨?_, fun x => ?_⟩
    · simp
    · refine x.cases ?_ fun x => ?_ <;> simp [Fin.succ_ne_zero]
    · simpa [List.pairwise_map] using (hf i₀).1
    · refine x.cases ?_ fun x => ?_
      · simp [Fin.succ_ne_zero, (Fin.succ_ne_zero i₀).symm]
      · simpa using (hf i₀).2 x
  refine ⟨Fin.cons 0 fun x => (i x).succ, Fin.cons 0 fun x => (j x).succ, Fin.cons s s',
    Fin.cons u u', fun x => ?_, fun x y => ?_, fun i₀ j₀ z w => ?_, key hlow, key hupp⟩
  · refine x.cases ?_ fun x => ?_
    · exact ⟨hs, hu, hab, by simpa using h1, by simpa using h2, by simp [h3]⟩
    · simpa using hx x
  · refine x.cases (y.cases (fun _ => rfl) fun y h => ?_) fun x =>
      y.cases (fun h => ?_) fun y h => ?_
    · exact (haβ _ _ _ (h.trans (hx y).2.2.1)).elim
    · exact (haβ _ _ _ (h.symm.trans (hx x).2.2.1)).elim
    · exact congrArg Fin.succ (hinj x y h)
  · refine i₀.cases (j₀.cases (fun h => ⟨0, (hone z w h).symm⟩) fun j₀ h => (haβ _ _ _ h).elim)
      fun i₀ => j₀.cases (fun h => (hαb _ _ _ h).elim) fun j₀ h => ?_
    obtain ⟨x, hx⟩ := hall i₀ j₀ z w h
    exact ⟨x.succ, hx⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {z : End (𝟙_ C)}
  {θl θu : Fin g → ℝ}

/-- **Two circles which meet in one point** and do not meet the others do not change the scalar. The
lists and labels of the old crossings stay. -/
theorem IsReadingElement.stabilise (hz : IsReadingElement P α β θl ϑl ψl θu ϑu ψu z)
    (hs : s ∈ Ioo 0 (2 * π)) (hu : u ∈ Ioo 0 (2 * π)) (hab : a (Circle.exp s) = b (Circle.exp u))
    (hone : ∀ z w, a z = b w → a z = a (Circle.exp s)) (haβ : ∀ j z w, a z ≠ β j w)
    (hαb : ∀ i z w, α i z ≠ b w) (h1 : -1 < 2 * (ϑa s - ϑb u)) (h2 : 2 * (ϑa s - ϑb u) < 0)
    (h3 : ψa s = ψb u) :
    IsReadingElement P (Fin.cons a α) (Fin.cons b β) (Fin.cons (-1 / 2) θl) (Fin.cons ϑa ϑl)
        (Fin.cons ψa ψl) (Fin.cons (-1 / 2) θu) (Fin.cons ϑb ϑu) (Fin.cons ψb ψu) z ∧
      ∃ (c : ℕ) (lower upper : Fin g → List (Fin c)) (n t : Fin c → ℤ),
        IsReading α β ϑl ψl ϑu ψu lower upper n t ∧
          IsReading (Fin.cons a α) (Fin.cons b β) (Fin.cons ϑa ϑl) (Fin.cons ψa ψl) (Fin.cons ϑb ϑu)
            (Fin.cons ψb ψu) (Fin.cons [0] fun i => (lower i).map Fin.succ)
            (Fin.cons [0] fun j => (upper j).map Fin.succ) (Fin.cons (-1) n) (Fin.cons 0 t) := by
  obtain ⟨c, lower, upper, n, t, hr, el, mu, hel, hmu, hz⟩ := hz
  have hr' := hr.stabilise hs hu hab hone haβ hαb h1 h2 h3
  refine ⟨⟨c + 1, _, _, _, _, hr', Fin.cons 0 el, Fin.cons 1 mu, Fin.cases ?_ hel,
    Fin.cases ?_ hmu, ?_⟩, c, lower, upper, n, t, hr, hr'⟩
  · have e (m₀ : ℤ) (m : Fin g → ℤ) (l : Fin g → List (Fin c)) :
        (List.ofFn fun i => ((Fin.cons m₀ m : Fin (g + 1) → ℤ) i,
          (Fin.cons [0] fun i => (l i).map Fin.succ : Fin (g + 1) → List (Fin (c + 1))) i)) =
        (m₀, [0]) :: (List.ofFn fun i => (m i, l i)).map (Prod.map id (List.map Fin.succ)) := by
      rw [List.ofFn_succ, List.map_ofFn]
      rfl
    rw [e, e, AdditionalLemmas.Hennings.contraction_stabilise P _ _ 1 0 _ _ ?_ rfl,
      AdditionalLemmas.Hennings.contraction_map P (Fin.succ_injective c)]
    · exact hz
    · rw [← e, List.flatMap_def, List.map_ofFn]
      exact hr'.nodup
  · norm_num
  · norm_num

end FurtherProofs.KuperbergFramed
