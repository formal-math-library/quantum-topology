/-
Cochains of degree three that a central involution passes with a trivial character are cochains on
the quotient, up to a coboundary.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Character

/-!
# Central cochains with a trivial character

Let `c` be a central involution of a group that passes a normalised cochain of degree three. If its
character is trivial, the cochain is changed by a coboundary such that it is trivial where one of
its arguments is the involution. Then it is one of the quotient.

## Main results

* `FurtherProofs.EmergentFermions.IsCentralTriple.exists_isBasicTriple`: the statement.
-/

namespace FurtherProofs.EmergentFermions

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A] {c : CentralInvolution G}
  {f : G → G → G → A} {κ : G → A}

/-- A cochain with a trivial character is one of the quotient, up to a coboundary. -/
theorem IsCentralTriple.exists_isBasicTriple (h : IsCentralTriple c f κ) (hn : IsNormalTriple f)
    (hf : HasBasicCoboundary c f) (h₀ : κ c.elt = 0) (h₁ : ∀ g, tripleCharacter c f κ g = 0)
    {b : G → ZMod 2} (hb : ∀ e g, b (c.shift e g) = b g + e) (hb' : b 1 = 0) :
    ∃ P : G → G → A, IsBasicTriple c (f - pairCoboundary P) := by
  obtain ⟨u, hu⟩ : ∃ u, u = c.elt := ⟨_, rfl⟩
  have huu : u * u = 1 := hu ▸ c.mul_self
  have hgu : ∀ g, g * u = u * g := hu ▸ c.comm
  have huug : ∀ g, u * (u * g) = g := fun g => by rw [← mul_assoc, huu, one_mul]
  have hgug : ∀ g g', g * (u * g') = u * (g * g') := fun g g' => by
    rw [← mul_assoc, hgu, mul_assoc]
  have hbu : ∀ g, b (u * g) = b g + 1 := fun g => hu ▸ c.shift_one g ▸ hb 1 g
  have hz := hf.eq_zero hn
  have hc := h
  simp only [IsCentralTriple, tripleCharacter, ← hu] at h h₀ h₁ hz
  have hκ : κ 1 = 0 := by
    have := h 1 1
    simpa [hn.left, hn.middle, hn.right] using this.symm
  have hfu : ∀ g, f u g u = κ g - κ (u * g) := fun g => by
    have := h g u
    rw [hgu] at this
    linear_combination (norm := module) this + h₀
  obtain ⟨a, ha⟩ : ∃ a : G → A, a = fun g => if b g = 0 then 0 else -f g u u := ⟨_, rfl⟩
  have hl : ∀ g, f (u * g) u u = f g u u := fun g => by
    have h2 := (hz g u u).1
    simp only [tripleCoboundary, huu, hgu, hn.right] at h2
    have h3 := hfu g
    have h4 := hfu (u * g)
    rw [huug] at h4
    linear_combination (norm := module) -h2 + h3 + h4
  have ha0 : ∀ g, a g + a (u * g) = -f g u u := fun g => by
    simp only [ha, hbu, hl]
    generalize b g = x
    obtain rfl | rfl := bit_cases x <;> simp [show (1 + 1 : ZMod 2) = 0 from rfl]
  have ha1 : a 1 = 0 := by simp [ha, hb']
  have ha' : ∀ g, a g - κ g + (a (u * g) - κ (u * g)) = f u u g := fun g => by
    linear_combination (norm := module) ha0 g - h₁ g - hfu g
  obtain ⟨Q, hQ⟩ : ∃ Q : G → G → A, ∀ g k, Q g k = if b g = 0 then 0 else
    a (u * (g * k)) - κ (u * (g * k)) - (a (u * g) - κ (u * g)) - f u (u * g) k :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : G → G → A, ∀ g h, P g h = Q g (c.shift (b h) h) +
    if b h = 0 then 0 else f g (u * h) u - a (u * h) + a (u * (g * h)) := ⟨_, fun _ _ => rfl⟩
  have hb1 : b u = 1 := by simpa [hb'] using hbu 1
  have h2 : (1 + 1 : ZMod 2) = 0 := rfl
  have hPu : ∀ g, P g u = a g := fun g => by
    simp [hP, hQ, hb1, ← hu, huu, hn.right, hn.middle, ha1, huug, hgu]
  have huP : ∀ g, P u g = a g - κ g := fun g => by
    simp only [hP, hQ, hb1, one_ne_zero, if_false, huug, huu, hn.middle, ha1, hκ]
    have h3 := hfu (u * g)
    rw [huug] at h3
    generalize b g = x
    obtain rfl | rfl := bit_cases x
    · simp
    · simp only [c.shift_one, ← hu, one_ne_zero, if_false]
      linear_combination (norm := module) h3
  refine ⟨P, ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = f - pairCoboundary P := ⟨_, rfl⟩
  have hzR := hz
  rw [← tripleCoboundary_sub_pairCoboundary f P, ← hR] at hzR
  have hRc : ∀ g h, R u g h - R g u h + R g h u = 0 := fun g g' => by
    have h3 := hc.sub_pairCoboundary P g g'
    simp only [← hR, ← hu, hPu, huP] at h3
    linear_combination (norm := module) h3
  have hR3 : ∀ g h, R g h u = 0 := fun g g' => by
    simp only [hR, Pi.sub_apply, pairCoboundary, hPu, hgu]
    have h3 := (hz g g' u).2.2.2
    simp only [tripleCoboundary, huu, hgu, hn.right] at h3
    have h4 := ha0 g'
    have h5 := ha0 (g * g')
    have h6 : c.shift (b g' + 1) (u * g') = c.shift (b g') g' := by
      generalize b g' = x
      obtain rfl | rfl := bit_cases x <;> simp [← hu, huug, h2]
    simp only [hP, hbu, hgug, huug, h6]
    generalize b g' = x
    obtain rfl | rfl := bit_cases x
    · simp only [zero_add, one_ne_zero, if_false, if_true]
      module
    · simp only [h2, one_ne_zero, if_false, if_true]
      linear_combination (norm := module) h3 - h4 + h5
  have hR1 : ∀ g h, R u g h = 0 := by
    have h3 : ∀ g h, b h = 0 → R u g h = 0 := fun g g' hg' => by
      simp only [hR, Pi.sub_apply, pairCoboundary, huP, hP, hQ, hg', c.shift_zero, hbu, if_true]
      have h4 := (hz u g g').1
      simp only [tripleCoboundary, huu, hn.left] at h4
      have h5 := ha' g
      have h6 := ha' (g * g')
      generalize b g = x
      obtain rfl | rfl := bit_cases x
      · simp only [zero_add, one_ne_zero, if_false, if_true, huug, mul_assoc]
        module
      · simp only [h2, one_ne_zero, if_false, if_true]
        linear_combination (norm := module) h4 + h5 - h6
    intro g g'
    obtain hg | hg := bit_cases (b g')
    · exact h3 g g' hg
    · have h4 := (hzR u g (u * g')).2.2.2
      have h5 := h3 g (u * g') (by rw [hbu, hg, h2])
      simp only [tripleCoboundary, hR3, hgu, huug] at h4
      linear_combination (norm := module) -h4 + h5
  have hR2 : ∀ g h, R g u h = 0 := fun g g' => by
    linear_combination (norm := module) hR1 g g' + hR3 g g' - hRc g g'
  simp only [tripleCoboundary] at hzR
  have h3 : ∀ g h k, R (u * g) h k = R g h k := fun g g' k => by
    have h4 := (hzR g g' k).1
    simp only [hR1] at h4
    linear_combination (norm := module) -h4
  have h4 : ∀ g h k, R g (u * h) k = R g h k := fun g g' k => by
    have h5 := (hzR g g' k).2.1
    simp only [hR1, hR2, hgu, h3] at h5
    linear_combination (norm := module) h5
  have h5 : ∀ g h k, R g h (u * k) = R g h k := fun g g' k => by
    have h6 := (hzR g g' k).2.2.2
    simp only [hR3, hgu] at h6
    linear_combination (norm := module) -h6
  rw [← hR]
  intro e e' e'' g g' g''
  obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e' <;>
    obtain rfl | rfl := bit_cases e'' <;> simp [← hu, h3, h4, h5]

end FurtherProofs.EmergentFermions
