/-
Values read from two presentations of the same circles.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Twist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Lists
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Duality
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseElement
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.BlockCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StrictCode

/-!
# Readings of the same circles

The lists and the labels of a framed diagram are read from its circles with names for the crossings.
Two readings of the same circles differ by the names. When the rotations lie between the same half
integers at the crossings, and the twists along every circle differ by an integer, the two readings
give one endomorphism. When an integer is added to the rotation and to the twist along an upper
circle, the endomorphism is multiplied by a power.

## Main results

* `IsReading.exists_injective`: the names of the crossings in two readings.
* `IsReading.contraction_add`: integers added to the labels along the circles.
* `IsReadingElement.eq_of_same`: the endomorphisms of two readings.
* `IsReadingElement.add_upper`: integers added to the rotations and the twists.
-/

open CategoryTheory MonoidalCategory Set Kuperberg
open AdditionalLemmas.Hennings (contraction contraction_map contraction_ofFn_lower
  contraction_ofFn_upper qUnit qUnit_zpow_comp unit_comm)
open scoped Real

universe v u

namespace FurtherProofs.KuperbergFramed

section Names

variable {S X Y : Type*} {g : ℕ} {α β : Fin g → Circle → S}
  {ϑl ψl ϑu ψu ϑl' ψl' ϑu' ψu' : Fin g → ℝ → ℝ} {lower upper : Fin g → List X} {n t : X → ℤ}
  {lower' upper' : Fin g → List Y} {n' t' : Y → ℤ} {a b : Fin g → ℤ}

/-- **Two readings of the same circles.** The names of the crossings correspond to each other. -/
theorem IsReading.exists_injective (h : IsReading α β ϑl ψl ϑu ψu lower upper n t)
    (h' : IsReading α β ϑl' ψl' ϑu' ψu' lower' upper' n' t')
    (hα : ∀ i z i' z', α i z = α i' z' → i = i' ∧ z = z')
    (hβ : ∀ j z j' z', β j z = β j' z' → j = j' ∧ z = z')
    (hn : ∀ i j, ∀ s ∈ Ioo 0 (2 * π), ∀ u ∈ Ioo 0 (2 * π),
      α i (Circle.exp s) = β j (Circle.exp u) → ∀ n : ℤ,
        (n : ℝ) < 2 * (ϑl i s - ϑu j u) → 2 * (ϑl i s - ϑu j u) < n + 1 →
          (n : ℝ) < 2 * (ϑl' i s - ϑu' j u) ∧ 2 * (ϑl' i s - ϑu' j u) < n + 1)
    (ht : ∀ i j, ∀ s ∈ Ioo 0 (2 * π), ∀ u ∈ Ioo 0 (2 * π),
      α i (Circle.exp s) = β j (Circle.exp u) →
        ψu' j u - ψl' i s = ψu j u - ψl i s + a i + b j) :
    ∃ (e : X → Y) (i j : X → Fin g), Function.Injective e ∧
      (∀ p, lower' p = (lower p).map e ∧ ∀ x, x ∈ lower p ↔ i x = p) ∧
      (∀ q, upper' q = (upper q).map e ∧ ∀ x, x ∈ upper q ↔ j x = q) ∧
      ∀ x, n' (e x) = n x ∧ t' (e x) = t x + a (i x) + b (j x) := by
  obtain ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := h
  obtain ⟨i', j', s', u', hx', hinj', hall', hlow', hupp'⟩ := h'
  have hexp : ∀ {a b : ℝ}, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) →
      Circle.exp a = Circle.exp b → a = b := fun {a b} ha hb hab =>
    Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith) (Ioo_subset_Ico_self ha)
      (Ioo_subset_Ico_self hb) hab
  choose e he using fun x => hall' (i x) (j x) _ _ (hx x).2.2.1
  have hes : ∀ x, i' (e x) = i x ∧ s' (e x) = s x := fun x =>
    (hα _ _ _ _ (he x)).imp_right (hexp (hx' _).1 (hx x).1)
  have heu : ∀ x, j' (e x) = j x ∧ u' (e x) = u x := fun x =>
    (hβ _ _ _ _ ((hx' _).2.2.1.symm.trans ((he x).trans (hx x).2.2.1))).imp_right
      (hexp (hx' _).2.1 (hx x).2.1)
  have hsurj : ∀ y, ∃ x, e x = y := fun y => by
    obtain ⟨x, h1⟩ := hall (i' y) (j' y) _ _ (hx' y).2.2.1
    exact ⟨x, hinj' _ _ ((he x).trans h1)⟩
  refine ⟨e, i, j, fun x y hxy => hinj x y ((he x).symm.trans (hxy ▸ he y)), fun p => ⟨?_,
    (hlow p).2⟩, fun q => ⟨?_, (hupp q).2⟩, fun x => ?_⟩
  · refine eq_of_pairwise_lt (hlow' p).1 (List.pairwise_map.2 ((hlow p).1.imp fun {x y} h => by
      rwa [(hes x).2, (hes y).2])) fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    rw [(hlow' p).2, (hes x).1, List.mem_map]
    refine ⟨fun h => ⟨x, ((hlow p).2 x).2 h, rfl⟩, fun ⟨x', h1, h2⟩ => ?_⟩
    rw [← (hes x).1, ← h2, (hes x').1, ((hlow p).2 x').1 h1]
  · refine eq_of_pairwise_lt (hupp' q).1 (List.pairwise_map.2 ((hupp q).1.imp fun {x y} h => by
      rwa [(heu x).2, (heu y).2])) fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    rw [(hupp' q).2, (heu x).1, List.mem_map]
    refine ⟨fun h => ⟨x, ((hupp q).2 x).2 h, rfl⟩, fun ⟨x', h1, h2⟩ => ?_⟩
    rw [← (heu x).1, ← h2, (heu x').1, ((hupp q).2 x').1 h1]
  · obtain ⟨hs, hu, hsu, hn₁, hn₂, ht₁⟩ := hx x
    obtain ⟨-, -, -, hn₁', hn₂', ht₁'⟩ := hx' (e x)
    rw [(hes x).1, (hes x).2, (heu x).1, (heu x).2] at hn₁' hn₂' ht₁'
    obtain ⟨h1, h2⟩ := hn _ _ _ hs _ hu hsu _ hn₁ hn₂
    constructor
    · have h3 : (n' (e x) : ℝ) < n x + 1 := hn₁'.trans h2
      have h4 : (n x : ℝ) < n' (e x) + 1 := h1.trans hn₂'
      have h5 : n' (e x) < n x + 1 := by exact_mod_cast h3
      have h6 : n x < n' (e x) + 1 := by exact_mod_cast h4
      omega
    · rw [ht _ _ _ hs _ hu hsu, ← ht₁] at ht₁'
      exact_mod_cast ht₁'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {θl θu : Fin g → ℝ}
  {w w' : End (𝟙_ C)}

/-- **Integers added to the labels along the circles.** -/
theorem IsReading.contraction_add {c : ℕ} {lower upper : Fin g → List (Fin c)} {n t : Fin c → ℤ}
    (h : IsReading α β ϑl ψl ϑu ψu lower upper n t) {i j : Fin c → Fin g}
    (hi : ∀ p, ∀ x ∈ lower p, i x = p) (hj : ∀ p, ∀ x ∈ upper p, j x = p)
    (el mu a a' b b' : Fin g → ℤ) :
    contraction P (List.ofFn fun p => (el p, lower p)) (List.ofFn fun p => (mu p, upper p))
        (fun x => n x + 1 + 2 * (a (i x) + b (j x))) (fun x => t x + a' (i x) + b' (j x)) =
      ((qUnit P ^ ∑ p, (a p + b p) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) ≫
        contraction P (List.ofFn fun p => (el p, lower p)) (List.ofFn fun p => (mu p, upper p))
          (fun x => n x + 1) t := by
  have hnd : ∀ {l : Fin g → List (Fin c)} (m : Fin g → ℤ), (List.ofFn l).flatten.Nodup →
      ((List.ofFn fun p => (m p, l p)).flatMap Prod.snd).Nodup := fun m h => by
    rwa [List.flatMap_def, List.map_ofFn]
  have hz : ∀ (n : Fin c → ℤ) (l : List (Fin c)), signedSum n (fun _ => 0) l = 0 := fun n l => by
    simp [signedSum]
  have h₁ := contraction_ofFn_lower P el lower
    (List.ofFn fun p => (mu p, upper p)) (fun x => n x + 1) t (fun _ => 0) i (fun _ => 0) a a'
    (hnd el h.nodup) hi (by simp [hz])
  have h₂ := contraction_ofFn_upper P mu upper
    (List.ofFn fun p => (el p, lower p)) (fun x => n x + 1 + 2 * a (i x)) (fun x => t x + a' (i x))
    (fun _ => 0) j (fun _ => 0) b b' (hnd el h.nodup) (hnd mu h.exchange.nodup) hj (by simp [hz])
  simp only [List.map_ofFn, Function.comp_def, hz, add_zero, zero_mul, sub_zero, zero_add] at h₁ h₂
  rw [h₁, ← Category.assoc, qUnit_zpow_comp, ← Finset.sum_add_distrib] at h₂
  convert h₂ using 2
  · funext x
    ring
  · simp only [add_comm]

/-- **Readings of the same circles with the same rotations** give one endomorphism: the twists may
be changed by integers along the circles. -/
theorem IsReadingElement.eq_of_same (hw : IsReadingElement P α β θl ϑl ψl θu ϑu ψu w)
    (hw' : IsReadingElement P α β θl ϑl' ψl' θu ϑu' ψu' w')
    (hα : ∀ i z i' z', α i z = α i' z' → i = i' ∧ z = z')
    (hβ : ∀ j z j' z', β j z = β j' z' → j = j' ∧ z = z')
    (hn : ∀ i j, ∀ s ∈ Ioo 0 (2 * π), ∀ u ∈ Ioo 0 (2 * π),
      α i (Circle.exp s) = β j (Circle.exp u) → ∀ n : ℤ,
        (n : ℝ) < 2 * (ϑl i s - ϑu j u) → 2 * (ϑl i s - ϑu j u) < n + 1 →
          (n : ℝ) < 2 * (ϑl' i s - ϑu' j u) ∧ 2 * (ϑl' i s - ϑu' j u) < n + 1)
    (ht : ∀ i j, ∀ s ∈ Ioo 0 (2 * π), ∀ u ∈ Ioo 0 (2 * π),
      α i (Circle.exp s) = β j (Circle.exp u) →
        ψu' j u - ψl' i s = ψu j u - ψl i s + a i + b j) : w = w' := by
  obtain ⟨c, lower, upper, n, t, hr, el, mu, hel, hmu, rfl⟩ := hw
  obtain ⟨c', lower', upper', n', t', hr', el', mu', hel', hmu', rfl⟩ := hw'
  obtain ⟨e, i, j, he, hlow, hupp, hnt⟩ := hr.exists_injective hr' hα hβ hn ht
  have h1 : el' = el := funext fun i => by
    have := (hel' i).trans (hel i).symm
    exact_mod_cast sub_left_injective this
  have h2 : mu' = mu := funext fun j => by
    have := (hmu' j).trans (hmu j).symm
    exact_mod_cast sub_left_injective this
  subst h1 h2
  have e₁ : (List.ofFn fun p => (el' p, lower' p)) =
      (List.ofFn fun p => (el' p, lower p)).map (Prod.map id (List.map e)) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun p => Prod.ext rfl (hlow p).1)
  have e₂ : (List.ofFn fun p => (mu' p, upper' p)) =
      (List.ofFn fun p => (mu' p, upper p)).map (Prod.map id (List.map e)) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun p => Prod.ext rfl (hupp p).1)
  rw [e₁, e₂, contraction_map P he]
  simp only [(hnt _).1, (hnt _).2]
  have h₃ := hr.contraction_add (P := P) (fun p x => ((hlow p).2 x).1) (fun p x => ((hupp p).2 x).1)
    el' mu' (fun _ => 0) a (fun _ => 0) b
  simp only [add_zero, mul_zero, Finset.sum_const_zero, zpow_zero, Units.val_one, End.one_def,
    Category.id_comp] at h₃
  exact h₃.symm

/-- **The element of a diagram** when integers are added to the rotations and the twists along the
upper circles. -/
theorem IsReadingElement.add_upper {e : Fin g → ℤ}
    (hw : IsReadingElement P α β θl ϑl ψl θu ϑu ψu w)
    (hu : ∀ i z j s, α i z = β j (Circle.exp s) → ϑu' j s = ϑu j s + e j ∧ ψu' j s = ψu j s + e j) :
    IsReadingElement P α β θl ϑl ψl θu ϑu' ψu'
      (((qUnit P ^ (-∑ j, e j) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) * w) := by
  obtain ⟨c, lower, upper, n, t, hR, el, mu, hel, hmu, rfl⟩ := hw
  obtain ⟨i, j, hi, hj⟩ : ∃ i j : Fin c → Fin g, (∀ p x, x ∈ lower p ↔ i x = p) ∧
      ∀ q x, x ∈ upper q ↔ j x = q := by
    obtain ⟨i, j, _, _, _, _, _, hi, hj⟩ := hR
    exact ⟨i, j, fun p => (hi p).2, fun q => (hj q).2⟩
  refine ⟨c, lower, upper, fun x => n x - 2 * e (j x), fun x => t x + e (j x),
    hR.add_upper hu fun q x hx => by rw [(hj q x).1 hx]; exact ⟨rfl, rfl⟩, el, mu, hel, hmu, ?_⟩
  have h₁ := hR.contraction_add (P := P) (fun p x => (hi p x).1) (fun p x => (hj p x).1) el mu
    (fun _ => 0) (fun _ => 0) (fun p => -e p) e
  simp only [zero_add, add_zero, Finset.sum_neg_distrib] at h₁
  rw [End.mul_def, unit_comm, ← h₁]
  congr 1
  funext x
  ring

end Names

end FurtherProofs.KuperbergFramed
