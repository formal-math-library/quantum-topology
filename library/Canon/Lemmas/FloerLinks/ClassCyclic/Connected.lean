/-
The classes connect the families of a brick web.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Brick
import Canon.Lemmas.FloerLinks.ClassCyclic.Classes

/-!
# Classes connect families

Reflecting the difference of the heights of two pigments into `0` and `1` stays in their class and
makes the heights more even.  A family that cannot be made more even is the only one of its kind.

## Main results

* `FloerLinks.ClassCyclic.exists_reflected`: the step.
* `FloerLinks.ClassCyclic.hasConnectedClasses_web`: the classes connect.
-/

open GlFoam GlFoam.Brick LinkPoly.FoamEvaluation

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {H : ℤ × ℤ →₀ ℤ}

/-- The amount by which a difference of two heights is reflected. -/
def reflection (g : ℤ) : ℤ := if g < 0 then g else if 1 < g then g - 1 else 0

/-- A family stays one when the difference of two pigments is reflected into `0` and `1`. -/
theorem exists_reflected (h : HeightFamily H N) {x y : Fin N} (hxy : x ≠ y) :
    ∃ h' : HeightFamily H N, (∀ z, z ≠ x → z ≠ y → h'.1 z = h.1 z) ∧
      ∀ q, h'.1 x q = h.1 x q + reflection (h.1 y q - h.1 x q) ∧
        h'.1 y q = h.1 y q - reflection (h.1 y q - h.1 x q) := by
  classical
  set r : ℤ × ℤ →₀ ℤ := Finsupp.mapRange reflection (by simp [reflection]) (h.1 y - h.1 x)
  have hr : ∀ q, r q = reflection (h.1 y q - h.1 x q) := fun q => by simp [r]
  set g : Fin N → ℤ × ℤ →₀ ℤ := fun z =>
    h.1 z + if z = x then r else if z = y then -r else 0
  have hg : IsHeightFamily H g := by
    refine ⟨?_, fun z s => ?_⟩
    · have h0 : ∑ z, (if z = x then r else if z = y then -r else 0) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos rfl,
          Finset.sum_congr rfl fun z hz => if_neg (Finset.ne_of_mem_erase hz),
          Finset.sum_ite_eq', if_pos (Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩),
          add_neg_cancel]
      simp only [g, Finset.sum_add_distrib, h0, add_zero]
      exact h.2.1
    · rcases Decidable.em (z = x ∨ z = y) with hz | hz
      · have hx := h.2.2 x s
        have hy := h.2.2 y s
        have hσ : (jump H s).sign = 1 ∨ (jump H s).sign = 0 ∨ (jump H s).sign = -1 :=
          Int.sign_trichotomy _
        have hjr : jump r s = reflection (h.1 y (leftBrick s) - h.1 x (leftBrick s)) -
            reflection (h.1 y (rightBrick s) - h.1 x (rightBrick s)) := by
          simp [jump, hr]
        simp only [g]
        rcases hz with rfl | rfl
        · rw [if_pos rfl, jump_add, hjr]
          simp only [jump, reflection] at *
          split_ifs <;> omega
        · rw [if_neg hxy.symm, if_pos rfl, ← sub_eq_add_neg, jump_sub, hjr]
          simp only [jump, reflection] at *
          split_ifs <;> omega
      · rw [not_or] at hz
        simp only [g, if_neg hz.1, if_neg hz.2, add_zero]
        exact h.2.2 z s
  refine ⟨⟨g, hg⟩, fun z hzx hzy => ?_, fun q => ⟨?_, ?_⟩⟩
  · simp [g, hzx, hzy]
  · simp [g, hr]
  · simp [g, hr, hxy.symm, sub_eq_add_neg]

/-- How uneven a family is on a set of bricks. -/
def unevenness (T : Finset (ℤ × ℤ)) (h : Fin N → ℤ × ℤ →₀ ℤ) : ℤ :=
  ∑ q ∈ T, ∑ z : Fin N, ((N : ℤ) * h z q - (z : ℕ)) ^ 2

/-- The squares of two reflected heights are less, and strictly where the reflection moves. -/
theorem sq_reflection_le {n i j u v : ℤ} (hij : i < j) (hj : j < i + n) :
    (n * (u + reflection (v - u)) - i) ^ 2 + (n * (v - reflection (v - u)) - j) ^ 2 ≤
        (n * u - i) ^ 2 + (n * v - j) ^ 2 ∧
      (v - u < 0 ∨ 1 < v - u →
        (n * (u + reflection (v - u)) - i) ^ 2 + (n * (v - reflection (v - u)) - j) ^ 2 <
          (n * u - i) ^ 2 + (n * v - j) ^ 2) := by
  have hn : 0 < n := by omega
  unfold reflection
  rcases lt_or_ge (v - u) 0 with hlt | hge
  · rw [if_pos hlt]
    have : 0 < n * (u - v) * (j - i) := mul_pos (mul_pos hn (by omega)) (by omega)
    constructor
    · linarith
    · exact fun _ => by linarith
  · rw [if_neg (not_lt.2 hge)]
    rcases lt_or_ge 1 (v - u) with hlt | hle
    · rw [if_pos hlt]
      have : 0 < n * (v - u - 1) * (i + n - j) := mul_pos (mul_pos hn (by omega)) (by omega)
      constructor
      · linarith
      · exact fun _ => by linarith
    · rw [if_neg (not_lt.2 hle)]
      exact ⟨by simp, fun h => by omega⟩

/-- **The classes of a brick web connect its colourings.** -/
theorem hasConnectedClasses_web (H : ℤ × ℤ →₀ ℤ) : HasConnectedClasses N (web H) := by
  classical
  set R := fun δ δ' : Fin (web H).numEdges → Finset (Fin N) =>
    (web H).IsColouring δ' ∧ ∃ a b : Fin N, a ≠ b ∧ SameClass a b δ δ'
  let Even' := fun h : HeightFamily H N =>
    ∀ x y : Fin N, x < y → ∀ q, 0 ≤ h.1 y q - h.1 x q ∧ h.1 y q - h.1 x q ≤ 1
  have huniq : ∀ g h : HeightFamily H N, Even' g → Even' h → g = h := fun g h hg hh => by
    have hle : ∀ g h : HeightFamily H N, Even' g → Even' h → ∀ x q, ¬ g.1 x q < h.1 x q :=
      fun g h hg hh x q hlt => by
      have : ∑ z, g.1 z q < ∑ z, h.1 z q := by
        refine Finset.sum_lt_sum (fun z _ => ?_) ⟨x, Finset.mem_univ x, hlt⟩
        rcases lt_trichotomy z x with hz | rfl | hz
        · have := hg z x hz q; have := hh z x hz q; omega
        · omega
        · have := hg x z hz q; have := hh x z hz q; omega
      rw [g.2.sum_apply, h.2.sum_apply] at this
      exact lt_irrefl _ this
    refine Subtype.ext (funext fun x => Finsupp.ext fun q => ?_)
    have := hle g h hg hh x q
    have := hle h g hh hg x q
    omega
  set T : Finset (ℤ × ℤ) := Finset.univ.biUnion fun h : HeightFamily H N =>
    Finset.univ.biUnion fun z => (h.1 z).support
  have hdown : ∀ h : HeightFamily H N, ¬ Even' h → ∃ h' : HeightFamily H N,
      R (familyColouring H h.1) (familyColouring H h'.1) ∧
        R (familyColouring H h'.1) (familyColouring H h.1) ∧
        unevenness T h'.1 < unevenness T h.1 := fun h hne => by
    simp only [Even', not_forall] at hne
    obtain ⟨x, y, hlt, q₀, hq₀⟩ := hne
    obtain ⟨h', hout, hval⟩ := exists_reflected h hlt.ne
    refine ⟨h', ⟨h'.2.isColouring, x, y, hlt.ne, (sameClass_familyColouring_iff h h').2
      fun z hzx hzy => (hout z hzx hzy).symm⟩, ⟨h.2.isColouring, x, y, hlt.ne,
        (sameClass_familyColouring_iff h' h).2 hout⟩, ?_⟩
    have hij : ((x : ℕ) : ℤ) < (y : ℕ) := by exact_mod_cast hlt
    have hj : ((y : ℕ) : ℤ) < (x : ℕ) + N := by have := y.2; omega
    have hsplit : ∀ (g : Fin N → ℤ × ℤ →₀ ℤ) q, ∑ z : Fin N, ((N : ℤ) * g z q - (z : ℕ)) ^ 2 =
        (((N : ℤ) * g x q - (x : ℕ)) ^ 2 + ((N : ℤ) * g y q - (y : ℕ)) ^ 2) +
          ∑ z ∈ (Finset.univ.erase x).erase y, ((N : ℤ) * g z q - (z : ℕ)) ^ 2 := fun g q => by
      rw [add_assoc, Finset.add_sum_erase _ (fun z => ((N : ℤ) * g z q - (z : ℕ)) ^ 2)
          (Finset.mem_erase.2 ⟨hlt.ne', Finset.mem_univ y⟩),
        Finset.add_sum_erase _ (fun z => ((N : ℤ) * g z q - (z : ℕ)) ^ 2) (Finset.mem_univ x)]
    have hrest : ∀ q, ∑ z ∈ (Finset.univ.erase x).erase y, ((N : ℤ) * h'.1 z q - (z : ℕ)) ^ 2 =
        ∑ z ∈ (Finset.univ.erase x).erase y, ((N : ℤ) * h.1 z q - (z : ℕ)) ^ 2 := fun q =>
      Finset.sum_congr rfl fun z hz => by
        rw [hout z (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
          (Finset.ne_of_mem_erase hz)]
    have hq₁ : q₀ ∈ T := by
      by_contra hn
      have h0 : ∀ z, h.1 z q₀ = 0 := fun z => Finsupp.notMem_support_iff.1 fun hs =>
        hn (Finset.mem_biUnion.2
          ⟨h, Finset.mem_univ h, Finset.mem_biUnion.2 ⟨z, Finset.mem_univ z, hs⟩⟩)
      exact hq₀ ⟨by simp [h0], by simp [h0]⟩
    refine Finset.sum_lt_sum (fun q _ => ?_) ⟨q₀, hq₁, ?_⟩
    · rw [hsplit h'.1, hsplit h.1, hrest, (hval q).1, (hval q).2]
      linarith [(sq_reflection_le (u := h.1 x q) (v := h.1 y q) hij hj).1]
    · rw [hsplit h'.1, hsplit h.1, hrest, (hval q₀).1, (hval q₀).2]
      linarith [(sq_reflection_le (u := h.1 x q₀) (v := h.1 y q₀) hij hj).2
        (by rw [not_and, not_le] at hq₀; omega)]
  have hnn : ∀ h : HeightFamily H N, 0 ≤ unevenness T h.1 := fun h =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hreach : ∀ h : HeightFamily H N, ∃ e, Even' e ∧
      Relation.ReflTransGen R (familyColouring H h.1) (familyColouring H e.1) ∧
      Relation.ReflTransGen R (familyColouring H e.1) (familyColouring H h.1) := by
    intro h
    induction k : (unevenness T h.1).toNat using Nat.strong_induction_on generalizing h with
    | _ k ih =>
      by_cases he : Even' h
      · exact ⟨h, he, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      obtain ⟨h', hh', hh, hlt⟩ := hdown h he
      have := hnn h'
      obtain ⟨e, he, h1, h2⟩ := ih _ (by omega) h' rfl
      exact ⟨e, he, Relation.ReflTransGen.head hh' h1, h2.tail hh⟩
  intro γ γ' hγ hγ'
  obtain ⟨h, rfl⟩ := exists_familyColouring_eq hγ
  obtain ⟨h', rfl⟩ := exists_familyColouring_eq hγ'
  obtain ⟨e, he, h1, -⟩ := hreach h
  obtain ⟨e', he', -, h2⟩ := hreach h'
  exact h1.trans (huniq e e' he he' ▸ h2)

end FloerLinks.ClassCyclic
