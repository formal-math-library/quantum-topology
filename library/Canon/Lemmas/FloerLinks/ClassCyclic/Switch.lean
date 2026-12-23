/-
Cyclic lattices on classes pass through switches of brick webs.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.BrickTransfer
import Canon.Lemmas.FloerLinks.ClassCyclic.SwitchSteps

/-!
# Switches

On a class of the raised square either every colouring has one partner in the lowered square, or
each has one in the height itself, or two colourings share one there, told apart by the lower rung.

## Main results

* `FloerLinks.ClassCyclic.hasGeneratorOn_raised`: the classes of a switch.
-/

open GlFoam GlFoam.FoamBetween GlFoam.Brick LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {a b : Fin N} {𝓐 : FunctionRing N} {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- The changes of `a` and `b` across the two lower legs of a window, added. -/
def pairLegs (a b : Fin N) (p : ℤ × ℤ) (g : Fin N → ℤ × ℤ →₀ ℤ) : ℤ × ℤ :=
  ((g a (lowerLeft p) - g a (below p)) + (g b (lowerLeft p) - g b (below p)),
    (g a (below p) - g a (lowerRight p)) + (g b (below p) - g b (lowerRight p)))

/-- The lower rung is one of `a` and `b`, and each strand carries one of them. -/
def IsMixed (a b : Fin N) (p : ℤ × ℤ) (g : Fin N → ℤ × ℤ →₀ ℤ) (c : Fin N) : Prop :=
  (c = a ∨ c = b) ∧ pairLegs a b p g = (1, 1)

variable {h₀ : HeightFamily (H + Finsupp.single p 1) N}

/-- The sums of the legs are those of the class. -/
theorem pairLegs_classFamily (hab : a ≠ b) (γ : brickClass a b h₀) :
    pairLegs a b p (classFamily γ).1 = pairLegs a b p h₀.1 := by
  have e := fun q => congrArg (fun g : ℤ × ℤ →₀ ℤ => g q) (classFamily_add_eq hab γ)
  simp only [Finsupp.add_apply] at e
  have := e (lowerLeft p)
  have := e (lowerRight p)
  have := e (below p)
  simp only [pairLegs, Prod.mk.injEq]
  constructor <;> omega

/-- How the rungs of a colouring of a class compare with those of the class. -/
theorem rungs_classFamily (γ : brickClass a b h₀) {c d c₀ d₀ : Fin N}
    (hg : IsRungs p (classFamily γ).1 c d) (hg₀ : IsRungs p h₀.1 c₀ d₀) :
    (c ≠ a → c ≠ b → c = c₀) ∧ (c₀ ≠ a → c₀ ≠ b → c = c₀) ∧
      (d ≠ a → d ≠ b → d = d₀) ∧ (d₀ ≠ a → d₀ ≠ b → d = d₀) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> by_contra hne
  · have := hg c; have := hg₀ c
    rw [classFamily_eq γ h1 h2] at *
    simp [hne] at *
    omega
  · have := hg c₀; have := hg₀ c₀
    rw [classFamily_eq γ h1 h2] at *
    simp [Ne.symm hne] at *
    omega
  · have := hg d; have := hg₀ d
    rw [classFamily_eq γ h1 h2] at *
    simp [hne] at *
    omega
  · have := hg d₀; have := hg₀ d₀
    rw [classFamily_eq γ h1 h2] at *
    simp [Ne.symm hne] at *
    omega

/-- Two different rungs among `a` and `b` are mixed. -/
theorem isMixed_of_ne (hw : IsSwitchWindow N H p) {g : HeightFamily (H + Finsupp.single p 1) N}
    {c d : Fin N} (hg : IsRungs p g.1 c d) (hcd : c ≠ d) (hc : c = a ∨ c = b) (hd : d = a ∨ d = b) :
    IsMixed a b p g.1 c := by
  obtain ⟨c', d', hg', hc', hd'⟩ := exists_isRungs hw g
  obtain ⟨rfl, rfl⟩ := hg.unique hg'
  have h1 := hg d
  rw [if_neg hcd.symm, if_pos rfl] at h1
  obtain ⟨-, hb, -, hb', -⟩ := hw.around g.2 d
  refine ⟨hc, ?_⟩
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> first
    | exact absurd rfl hcd
    | (simp only [pairLegs, Prod.mk.injEq]; omega)

/-- The colouring below in the lowered square: both rungs, or the rung and a pigment of the right
strand, are lowered. -/
theorem exists_lowered (hw : IsSwitchWindow N H p) {g : HeightFamily (H + Finsupp.single p 1) N}
    {c d q : Fin N} (hg : IsRungs p g.1 c d) (hq : q ≠ c)
    (hcase : c ≠ d ∧ q = d ∨
      c = d ∧ g.1 q (lowerLeft p) = g.1 q (below p) ∧
        g.1 q (lowerRight p) = g.1 q (below p) - 1) :
    H (lowerRight p) < H p ∧ ∃ h : HeightFamily (H + Finsupp.single p (-1)) N,
      IsStep p h.1 g.1 ∧ ∀ x, g.1 x p = h.1 x p + if x = c ∨ x = q then 1 else 0 := by
  obtain ⟨c', d', hg', hc', hd'⟩ := exists_isRungs hw g
  obtain ⟨rfl, rfl⟩ := hg.unique hg'
  suffices H (lowerRight p) < H p ∧ IsHeightFamily (H + Finsupp.single p (-1))
      (Brick.raise g.1 p (-Pi.single c 1 - Pi.single q 1)) by
    have hval : ∀ x, g.1 x p = Brick.raise g.1 p (-Pi.single c 1 - Pi.single q 1) x p +
        if x = c ∨ x = q then 1 else 0 := fun x => by
      by_cases h1 : x = c
      · subst h1; simp [hq.symm]
      · by_cases h2 : x = q <;> simp [h1, h2, hq]
    refine ⟨this.1, ⟨_, this.2⟩, fun x => ⟨fun r hr => ?_, ?_⟩, hval⟩
    · exact (raise_apply_of_ne g.1 _ x hr).symm
    · have := hval x
      dsimp only at this ⊢
      split_ifs at this <;> omega
  rcases hcase with ⟨hcd, rfl⟩ | ⟨rfl, hqL, hqR⟩
  · exact hw.lower_raised_of_ne g.2 hcd hg hd'
  · obtain ⟨hγ, -, -⟩ := hw.lower_raised_of_eq g.2 hg hc'
    have hqm : q ∈ leftMovers p (Brick.raise g.1 p (-Pi.single c 1)) := by
      have hl : lowerLeft p ≠ p := by simp [lowerLeft, Prod.ext_iff]
      have hr : lowerRight p ≠ p := by simp [lowerRight, Prod.ext_iff]
      have := (hg q).1
      rw [if_neg hq] at this
      simp only [leftMovers, Finset.mem_filter, Finset.mem_univ, true_and, raise_apply_self,
        raise_apply_of_ne _ _ q hl, raise_apply_of_ne _ _ q hr, Pi.neg_apply,
        Pi.single_eq_of_ne hq]
      omega
    have hl := hw.lt_of_leftMover hγ hqm
    refine ⟨hl, ?_⟩
    convert hw.lower_leftMover hγ hl hqm using 1
    funext x
    simp only [Brick.raise, add_assoc, ← Finsupp.single_add]
    congr 2
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
    split_ifs <;> omega

/-- A rung is one of `a` and `b` throughout a class, or never. -/
theorem rungs_mem_iff (γ : brickClass a b h₀) {c d c₀ d₀ : Fin N}
    (hg : IsRungs p (classFamily γ).1 c d) (hg₀ : IsRungs p h₀.1 c₀ d₀) :
    ((c = a ∨ c = b) ↔ (c₀ = a ∨ c₀ = b)) ∧ ((d = a ∨ d = b) ↔ (d₀ = a ∨ d₀ = b)) := by
  obtain ⟨r1, r2, r3, r4⟩ := rungs_classFamily γ hg hg₀
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩ <;>
    by_contra hn <;> push Not at hn
  · rcases h with e | e <;> rw [r2 hn.1 hn.2] at e <;> simp_all
  · rcases h with e | e <;> rw [← r1 hn.1 hn.2] at e <;> simp_all
  · rcases h with e | e <;> rw [r4 hn.1 hn.2] at e <;> simp_all
  · rcases h with e | e <;> rw [← r3 hn.1 hn.2] at e <;> simp_all

/-- The partner in the lowered square: it loses `a` and `b` if both rungs are among them, and
otherwise both rungs. -/
theorem exists_loweredPartner (hw : IsSwitchWindow N H p) (hab : a ≠ b) {c₀ d₀ : Fin N}
    (hg₀ : IsRungs p h₀.1 c₀ d₀) (hA : c₀ ≠ d₀ ∨ IsMixed a b p h₀.1 c₀)
    (γ : brickClass a b h₀) :
    H (lowerRight p) < H p ∧ ∃ (h : HeightFamily (H + Finsupp.single p (-1)) N) (c d : Fin N),
      IsRungs p (classFamily γ).1 c d ∧ IsStep p h.1 (classFamily γ).1 ∧
      (((c₀ = a ∨ c₀ = b) ∧ (d₀ = a ∨ d₀ = b)) ∧
          (∀ x, (classFamily γ).1 x p = h.1 x p + if x = a ∨ x = b then 1 else 0) ∨
        ¬ ((c₀ = a ∨ c₀ = b) ∧ (d₀ = a ∨ d₀ = b)) ∧ c ≠ d ∧
          ∀ x, (classFamily γ).1 x p = h.1 x p + if x = c ∨ x = d then 1 else 0) := by
  obtain ⟨c, d, hg, hc, -⟩ := exists_isRungs hw (classFamily γ)
  obtain ⟨hci, hdi⟩ := rungs_mem_iff γ hg hg₀
  have hleg := pairLegs_classFamily (p := p) hab γ
  by_cases hboth : (c₀ = a ∨ c₀ = b) ∧ (d₀ = a ∨ d₀ = b)
  · have hcm := hci.2 hboth.1
    have hdm := hdi.2 hboth.2
    have hq : ∃ q, q ≠ c ∧ (∀ x, (x = c ∨ x = q) ↔ (x = a ∨ x = b)) ∧ (c ≠ d ∧ q = d ∨
        c = d ∧ (classFamily γ).1 q (lowerLeft p) = (classFamily γ).1 q (below p) ∧
          (classFamily γ).1 q (lowerRight p) = (classFamily γ).1 q (below p) - 1) := by
      by_cases hcd : c = d
      · have hm : pairLegs a b p (classFamily γ).1 = (1, 1) := by
          rcases em (IsMixed a b p h₀.1 c₀) with hm | hm
          · exact hleg.trans hm.2
          · exact hleg.trans (isMixed_of_ne hw hg₀ (hA.resolve_right hm) hboth.1 hboth.2).2
        simp only [pairLegs, Prod.mk.injEq] at hm
        rcases hcm with rfl | rfl
        · exact ⟨b, hab.symm, fun _ => Iff.rfl, Or.inr ⟨hcd, by omega, by omega⟩⟩
        · exact ⟨a, hab, fun _ => or_comm, Or.inr ⟨hcd, by omega, by omega⟩⟩
      · refine ⟨d, Ne.symm hcd, ?_, Or.inl ⟨hcd, rfl⟩⟩
        rcases hcm with rfl | rfl <;> rcases hdm with rfl | rfl <;>
          first
            | exact absurd rfl hcd
            | exact fun _ => Iff.rfl
            | exact fun _ => or_comm
    obtain ⟨q, hqc, hq, hcase⟩ := hq
    obtain ⟨hl, h, hs, hval⟩ := exists_lowered hw hg hqc hcase
    exact ⟨hl, h, c, d, hg, hs, Or.inl ⟨hboth, fun x => by simpa only [hq] using hval x⟩⟩
  · have hcd : c ≠ d := fun e => by
      subst e
      by_cases hcm : c = a ∨ c = b
      · exact hboth ⟨hci.1 hcm, hdi.1 hcm⟩
      · obtain ⟨r1, -, r3, -⟩ := rungs_classFamily γ hg hg₀
        push Not at hcm
        have e₁ := r1 hcm.1 hcm.2
        have e₂ := r3 hcm.1 hcm.2
        rcases hA with h | h
        · exact h (e₁.symm.trans e₂)
        · exact h.1.elim (fun e => hcm.1 (e₁.trans e)) fun e => hcm.2 (e₁.trans e)
    obtain ⟨hl, h, hs, hval⟩ := exists_lowered hw hg (Ne.symm hcd) (Or.inl ⟨hcd, rfl⟩)
    exact ⟨hl, h, c, d, hg, hs, Or.inr ⟨hboth, hcd, hval⟩⟩

variable (hS : HasStepFoams N) (hw : IsSwitchWindow N H p) (hab : a ≠ b)

include hS hw hab

/-- The classes that go to the lowered square. -/
theorem hasGeneratorOn_raised_lowered [IsClassRing a b 𝓐] {c₀ d₀ : Fin N}
    (hg₀ : IsRungs p h₀.1 c₀ d₀) (hA : c₀ ≠ d₀ ∨ IsMixed a b p h₀.1 c₀)
    (hlow : H (lowerRight p) < H p → H (lowerLeft p) - H p < N →
      (∀ g : HeightFamily (H + Finsupp.single p (-1)) N,
        IsFillable (Γ := web (H + Finsupp.single p (-1)))
          (familyColouring (H + Finsupp.single p (-1)) g.1)) ∧
        ∀ g : HeightFamily (H + Finsupp.single p (-1)) N,
          HasGeneratorOn 𝓐 a b (brickClass a b g)) :
    HasGeneratorOn 𝓐 a b (brickClass a b h₀) := by
  classical
  choose π C D hCD hs hcases using fun γ => (exists_loweredPartner hw hab hg₀ hA γ).2
  set γ₀ : brickClass a b h₀ :=
    ⟨familyColouring (H + Finsupp.single p 1) h₀.1, mem_brickClass fun _ _ _ => rfl⟩
  have hγ₀ : classFamily γ₀ = h₀ := classFamily_mk _
  have hl := (exists_loweredPartner hw hab hg₀ hA γ₀).1
  have hk : H (lowerLeft p) - H p < N := by
    by_contra hk
    have := natAbs_jump_le (π γ₀) ((p.1, p.2), 1)
    have := hw.pos
    obtain ⟨i, j⟩ := p
    simp only [jump, leftBrick, rightBrick, lowerLeft, Finsupp.add_apply, Finsupp.single_apply,
      Prod.mk.injEq] at *
    simp at *
    omega
  obtain ⟨fm, hG⟩ := hlow hl hk
  have e2 := raised_eq_lowered_add (H := H) p
  obtain ⟨W, hW⟩ := hS _ _ p 2 two_pos (Or.inl e2)
  obtain ⟨W', hW'⟩ := hS _ _ p 2 two_pos (Or.inr e2)
  -- off the pair the same pigments move throughout the class
  have hout : ∀ γ x, x ≠ a → x ≠ b →
      (classFamily γ).1 x p = (π γ).1 x p + if x = c₀ ∨ x = d₀ then 1 else 0 :=
    fun γ x hxa hxb => by
    rcases hcases γ with ⟨⟨hc, hd⟩, h⟩ | ⟨-, -, h⟩
    · rw [h x, if_neg (not_or.2 ⟨hxa, hxb⟩), if_neg]
      rintro (rfl | rfl)
      exacts [hc.elim hxa hxb, hd.elim hxa hxb]
    · obtain ⟨r1, r2, r3, r4⟩ := rungs_classFamily γ (hCD γ) hg₀
      rw [h x]
      congr 1
      refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro (rfl | rfl)
      exacts [Or.inl (r1 hxa hxb), Or.inr (r3 hxa hxb), Or.inl (r2 hxa hxb).symm,
        Or.inr (r4 hxa hxb).symm]
  have hclass : ∀ γ x, x ≠ a → x ≠ b → (π γ₀).1 x = (π γ).1 x := fun γ x hxa hxb =>
    Finsupp.ext fun q => by
      rcases eq_or_ne q p with rfl | hq
      · have h1 := hout γ x hxa hxb
        have h2 := hout γ₀ x hxa hxb
        rw [hγ₀] at h2
        rw [classFamily_eq γ hxa hxb] at h1
        omega
      · rw [← (hs γ x).1 q hq, ← (hs γ₀ x).1 q hq, hγ₀, classFamily_eq γ hxa hxb]
  -- a lowered family below a colouring of the class is the partner
  have hdet : ∀ (γ γ' : brickClass a b h₀) (h : HeightFamily (H + Finsupp.single p (-1)) N),
      IsStep p h.1 (classFamily γ').1 →
      (∀ x, x ≠ a → x ≠ b → h.1 x p = (π γ).1 x p) →
      (C γ ≠ D γ → (classFamily γ').1 (C γ) p = h.1 (C γ) p + 1 ∧
        (classFamily γ').1 (D γ) p = h.1 (D γ) p + 1) →
      ∀ x, (classFamily γ').1 x p - h.1 x p = (classFamily γ).1 x p - (π γ).1 x p := by
    intro γ γ' h hs' hh hmem
    have hc2 := card_step_moved e2 hs'
    set M := Finset.univ.filter fun x => (classFamily γ').1 x p ≠ h.1 x p
    have h01 : ∀ x, (classFamily γ').1 x p - h.1 x p = if x ∈ M then 1 else 0 := fun x => by
      have := (hs' x).2
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h0 <;> omega
    rcases hcases γ with ⟨⟨hc, hd⟩, hv⟩ | ⟨-, hcd, hv⟩
    · have hM : M = {a, b} := Finset.eq_of_subset_of_card_le (fun x hx => by
          by_contra hn
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          have h1 := hv x
          rw [if_neg (not_or.2 hn)] at h1
          have h2 := h01 x
          rw [if_pos hx, classFamily_eq γ' hn.1 hn.2, hh x hn.1 hn.2] at h2
          rw [classFamily_eq γ hn.1 hn.2] at h1
          omega) (by rw [hc2, Finset.card_pair hab])
      intro x
      rw [h01 x, hv x, hM]
      simp
    · obtain ⟨h1, h2⟩ := hmem hcd
      have hM : M = {C γ, D γ} := (Finset.eq_of_subset_of_card_le (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl <;> omega) (by rw [hc2, Finset.card_pair hcd])).symm
      intro x
      rw [h01 x, hv x, hM]
      simp
  refine (hG (π γ₀)).of_step hab hW hW' (Or.inr fm) (π := π) hclass (fun γ => Or.inl (hs γ)) ?_
    (fun γ h' hcl hs' => ?_) (fun γ γ' hs' => ?_) fun γ => ?_
  · by_cases hboth : (c₀ = a ∨ c₀ = b) ∧ (d₀ = a ∨ d₀ = b)
    · refine ((isCoordinate_height p).sub (IsCoordinate.const 1)).congr fun γ => ?_
      rcases hcases γ with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h a, if_pos (Or.inl rfl)]; ring
      · exact absurd hboth h
    · refine ((isCoordinate_height p).sub ((isCoordinate_height p).sub
        (isCoordinate_height (below p)) |>.add ((isCoordinate_height p).sub
          (isCoordinate_height (above p))))).congr fun γ => ?_
      rcases hcases γ with ⟨h, -⟩ | ⟨-, hcd, h⟩
      · exact absurd h hboth
      · obtain ⟨h1, h2⟩ := hCD γ a
        have h3 := h a
        by_cases ha : a = C γ
        · rw [if_pos ha] at h1
          rw [if_neg (fun e => hcd (ha.symm.trans e))] at h2
          rw [if_pos (Or.inl ha)] at h3
          omega
        · rw [if_neg ha] at h1
          by_cases hb : a = D γ
          · rw [if_pos hb] at h2
            rw [if_pos (Or.inr hb)] at h3
            omega
          · rw [if_neg hb] at h2
            rw [if_neg (not_or.2 ⟨ha, hb⟩)] at h3
            omega
  · have hs' := isStep_of_or two_pos e2 h' _ hs'
    have h := hdet γ γ h' hs'
      (fun x hxa hxb => by rw [← hcl x hxa hxb, hclass γ x hxa hxb])
      (fun _ => (hCD γ).mem_moved hw hs')
    refine Subtype.ext (funext fun x => Finsupp.ext fun q => ?_)
    rcases eq_or_ne q p with rfl | hq
    · have := h x; omega
    · rw [← (hs' x).1 q hq, (hs γ x).1 q hq]
  · have hs' := isStep_of_or two_pos e2 _ _ hs'
    have hoff : ∀ q, q ≠ p → ∀ x, (classFamily γ').1 x q = (classFamily γ).1 x q :=
      fun q hq x => ((hs' x).1 q hq).trans ((hs γ x).1 q hq).symm
    have h := hdet γ γ' (π γ) hs' (fun _ _ _ => rfl)
      fun hcd => (hCD γ).mem_moved_of_step hw hcd (hs γ) hs'
    refine Subtype.ext (funext fun x => Finsupp.ext fun q => ?_)
    rcases eq_or_ne q p with rfl | hq
    · have := h x; omega
    · exact hoff q hq x
  · rcases hcases γ with ⟨-, h⟩ | ⟨-, hcd, h⟩
    · have ha := h a
      have hb := h b
      rw [if_pos (Or.inl rfl)] at ha
      rw [if_pos (Or.inr rfl)] at hb
      rw [stepEuler, if_pos]
      constructor <;> intro <;> omega
    · have hmv : ∀ x, (classFamily γ).1 x p ≠ (π γ).1 x p ↔ (x = C γ ∨ x = D γ) := fun x => by
        have := h x
        split_ifs at this with hx <;> simp [hx] <;> omega
      by_cases ha : a = C γ ∨ a = D γ <;> by_cases hb : b = C γ ∨ b = D γ
      · rw [stepEuler, if_pos]
        exact iff_of_false ((hmv a).2 ha) ((hmv b).2 hb)
      · exact (hCD γ).stepEuler_two hw hcd (hs γ) ha (not_or.1 hb) ((hmv a).2 ha)
          (not_not.1 ((hmv b).not.2 hb))
      · rw [stepEuler_symm]
        exact (hCD γ).stepEuler_two hw hcd (hs γ) hb (not_or.1 ha) ((hmv b).2 hb)
          (not_not.1 ((hmv a).not.2 ha))
      · rw [stepEuler, if_pos]
        exact iff_of_true (not_not.1 ((hmv a).not.2 ha)) (not_not.1 ((hmv b).not.2 hb))

/-- The classes that go to the height itself. -/
theorem hasGeneratorOn_raised_level [IsClassRing a b 𝓐] {c₀ : Fin N} (hg₀ : IsRungs p h₀.1 c₀ c₀)
    (hm : ¬ IsMixed a b p h₀.1 c₀)
    (fz : ∀ g : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H g.1))
    (hH : ∀ g : HeightFamily H N, HasGeneratorOn 𝓐 a b (brickClass a b g)) :
    HasGeneratorOn 𝓐 a b (brickClass a b h₀) := by
  classical
  choose C D hCD hC hD using fun g => exists_isRungs hw g
  have hCc : ∀ γ : brickClass a b h₀,
      ((C (classFamily γ) = a ∨ C (classFamily γ) = b) ↔ (c₀ = a ∨ c₀ = b)) ∧
      IsRungs p (classFamily γ).1 (C (classFamily γ)) (C (classFamily γ)) := fun γ => by
    obtain ⟨r1, r2, r3, r4⟩ := rungs_classFamily γ (hCD _) hg₀
    have hiff : (C (classFamily γ) = a ∨ C (classFamily γ) = b) ↔ (c₀ = a ∨ c₀ = b) := by
      constructor <;> intro h <;> by_contra hn <;> push Not at hn
      · rw [r2 hn.1 hn.2] at h; tauto
      · rw [← r1 hn.1 hn.2] at h; tauto
    refine ⟨hiff, ?_⟩
    suffices D (classFamily γ) = C (classFamily γ) by
      have hd := hCD (classFamily γ)
      rwa [this] at hd
    by_contra hne
    by_cases hc : c₀ = a ∨ c₀ = b
    · refine hm ⟨hc, ?_⟩
      rw [← pairLegs_classFamily hab γ]
      refine (isMixed_of_ne hw (hCD _) (Ne.symm hne) (hiff.2 hc) ?_).2
      by_contra hd
      push Not at hd
      rw [← r3 hd.1 hd.2] at hc
      tauto
    · push Not at hc
      exact hne ((r4 hc.1 hc.2).trans (r2 hc.1 hc.2).symm)
  have hlow : ∀ g : HeightFamily (H + Finsupp.single p 1) N, IsRungs p g.1 (C g) (C g) →
      ∃ h : HeightFamily H N, IsStep p h.1 g.1 ∧ C g ∈ rightMovers p h.1 := fun g hg => by
    obtain ⟨hγ, hmem, -⟩ := hw.lower_raised_of_eq g.2 hg (hC g)
    refine ⟨⟨_, hγ⟩, fun x => ⟨fun q hq => (raise_apply_of_ne g.1 _ x hq).symm, ?_⟩, hmem⟩
    simp only [raise_apply_self, Pi.neg_apply, Pi.single_apply]
    split_ifs <;> omega
  choose π hs hπm using fun γ : brickClass a b h₀ => hlow _ (hCc γ).2
  set γ₀ : brickClass a b h₀ :=
    ⟨familyColouring (H + Finsupp.single p 1) h₀.1, mem_brickClass fun _ _ _ => rfl⟩
  have hγ₀ : classFamily γ₀ = h₀ := classFamily_mk _
  have hC₀ : C h₀ = c₀ := ((hCD h₀).unique hg₀).1
  have e1 : H + Finsupp.single p 1 = H + Finsupp.single p ((1 : ℕ) : ℤ) := rfl
  obtain ⟨W, hW⟩ := hS _ _ p 1 one_pos (Or.inl e1)
  obtain ⟨W', hW'⟩ := hS _ _ p 1 one_pos (Or.inr e1)
  have hval : ∀ γ x, (π γ).1 x p = (classFamily γ).1 x (below p) := fun γ x =>
    (eq_of_flat_step hw (hCc γ).2 (hs γ) x).1
  have hclass : ∀ γ x, x ≠ a → x ≠ b → (π γ₀).1 x = (π γ).1 x := fun γ x hxa hxb =>
    Finsupp.ext fun q => by
      rcases eq_or_ne q p with rfl | hq
      · rw [hval, hval, hγ₀, classFamily_eq γ hxa hxb]
      · rw [← (hs γ x).1 q hq, ← (hs γ₀ x).1 q hq, hγ₀, classFamily_eq γ hxa hxb]
  have hp : IsCoordinate 𝓐 a b fun γ => (π γ).1 a p :=
    (isCoordinate_height (below p)).congr fun γ => hval γ a
  have huniq : ∀ γ (h' : HeightFamily H N),
      (IsStep p h'.1 (classFamily γ).1 ∨ IsStep p (classFamily γ).1 h'.1) → h' = π γ :=
    fun γ h' hs' => Subtype.ext (funext fun x => by
      rw [(eq_of_flat_step hw (hCc γ).2 (isStep_of_or one_pos e1 h' _ hs') x).2,
        (eq_of_flat_step hw (hCc γ).2 (hs γ) x).2])
  -- another colouring over the same one differs by the rung, which stays in the pair
  have hback : ∀ γ γ' : brickClass a b h₀,
      (IsStep p (π γ).1 (classFamily γ').1 ∨ IsStep p (classFamily γ').1 (π γ).1) →
        (C (classFamily γ') = C (classFamily γ) → classFamily γ' = classFamily γ) ∧
        (C (classFamily γ') ≠ C (classFamily γ) → (c₀ = a ∨ c₀ = b) ∧
          pairLegs a b p h₀.1 = (2, 0)) := fun γ γ' hs' => by
    have hs' := isStep_of_or one_pos e1 _ _ hs'
    refine ⟨fun he => Subtype.ext (funext fun x => ?_), fun hne => ?_⟩
    · have h1 := (eq_of_flat_step hw (hCc γ').2 hs' x).2
      rw [(eq_of_flat_step hw (hCc γ).2 (hs γ) x).2, he] at h1
      exact (add_right_cancel h1).symm
    · have hc : c₀ = a ∨ c₀ = b := by
        by_contra hn
        push Not at hn
        exact hne (((rungs_classFamily γ' (hCD _) hg₀).2.1 hn.1 hn.2).trans
          ((rungs_classFamily γ (hCD _) hg₀).2.1 hn.1 hn.2).symm)
      refine ⟨hc, ?_⟩
      have h1 := hC (classFamily γ)
      have h2 := hC (classFamily γ')
      have hsame : ∀ x q, q ≠ p → (classFamily γ').1 x q = (classFamily γ).1 x q :=
        fun x q hq => ((hs' x).1 q hq).trans ((hs γ x).1 q hq).symm
      have hnl : lowerLeft p ≠ p := by simp [lowerLeft, Prod.ext_iff]
      have hnr : lowerRight p ≠ p := by simp [lowerRight, Prod.ext_iff]
      have hnb : below p ≠ p := by simp [below, Prod.ext_iff]
      rw [hsame _ _ hnl, hsame _ _ hnr, hsame _ _ hnb] at h2
      rw [← pairLegs_classFamily hab γ]
      rcases (hCc γ).1.2 hc with e | e <;> rcases (hCc γ').1.2 hc with e' | e' <;>
        rw [e] at h1 hne <;> rw [e'] at h2 hne <;> first
          | exact absurd rfl hne
          | (simp only [pairLegs, Prod.mk.injEq]; omega)
  by_cases hB : (c₀ = a ∨ c₀ = b) ∧ pairLegs a b p h₀.1 = (2, 0)
  · -- two colourings share a partner
    set χ : brickClass a b h₀ → RatFunInt N := fun γ =>
      ((((classFamily γ).1 a p - (classFamily γ).1 a (below p) : ℤ)) : RatFunInt N) * diagonal ℤ a b
    have hχval : ∀ γ, χ γ = if C (classFamily γ) = a then diagonal ℤ a b else 0 := fun γ => by
      simp only [χ, ((hCc γ).2 a).1]
      by_cases he : C (classFamily γ) = a
      · rw [if_pos he.symm, if_pos he]; simp
      · rw [if_neg (Ne.symm he), if_neg he]; simp
    have hboth : ∀ γ, C (classFamily γ) = a ∨ C (classFamily γ) = b := fun γ => (hCc γ).1.2 hB.1
    have hlegs : ∀ γ x, (x = a ∨ x = b) →
        (classFamily γ).1 x (lowerLeft p) = (classFamily γ).1 x (below p) + 1 ∧
          (classFamily γ).1 x (lowerRight p) = (classFamily γ).1 x (below p) := fun γ x hx => by
      have hsum := (pairLegs_classFamily hab γ).trans hB.2
      obtain ⟨-, h1, -, h2, -⟩ := hw.around (classFamily γ).2 a
      obtain ⟨-, h3, -, h4, -⟩ := hw.around (classFamily γ).2 b
      simp only [pairLegs, Prod.mk.injEq] at hsum
      rcases hx with rfl | rfl <;> omega
    have hpair : ∀ γ, ∃ γ', classPartner π (fun γ x hxa hxb => hclass γ x hxa hxb) γ' =
        classPartner π (fun γ x hxa hxb => hclass γ x hxa hxb) γ ∧ χ γ' ≠ χ γ := fun γ => by
      set o := if C (classFamily γ) = a then b else a
      have ho : o = a ∨ o = b := by simp only [o]; split_ifs <;> simp
      have hoc : o ≠ C (classFamily γ) := by
        simp only [o]
        rcases hboth γ with e | e <;> simp [e, hab, hab.symm]
      have hmem : o ∈ rightMovers p (π γ).1 := by
        have hnl : lowerLeft p ≠ p := by simp [lowerLeft, Prod.ext_iff]
        have hnr : lowerRight p ≠ p := by simp [lowerRight, Prod.ext_iff]
        obtain ⟨h1, h2⟩ := hlegs γ o ho
        simp only [rightMovers, Finset.mem_filter, Finset.mem_univ, true_and, hval,
          ← (hs γ o).1 _ hnl, ← (hs γ o).1 _ hnr]
        omega
      set g := hw.raised (π γ) ⟨o, hmem⟩
      have hstep : IsStep p (π γ).1 g.1 := hw.isStep_raised (π γ) ⟨o, hmem⟩
      have hg : familyColouring (H + Finsupp.single p 1) g.1 ∈ brickClass a b h₀ :=
        mem_brickClass fun x hxa hxb => by
          rw [← classFamily_eq γ hxa hxb]
          refine Finsupp.ext fun q => ?_
          rcases eq_or_ne q p with rfl | hq
          · have hxo : x ≠ o := by rcases ho with e | e <;> rw [e] <;> assumption
            have hxc : x ≠ C (classFamily γ) := by
              rcases hboth γ with e | e <;> rw [e] <;> assumption
            simp only [g, IsSwitchWindow.raised, raise_apply_self, Pi.single_eq_of_ne hxo,
              add_zero, hval, ((hCc γ).2 x).1, if_neg hxc]
          · rw [(hs γ x).1 q hq, (hstep x).1 q hq]
      refine ⟨⟨_, hg⟩, ?_, ?_⟩
      · refine Subtype.ext (congrArg (fun h : HeightFamily H N => familyColouring H h.1) ?_)
        exact (huniq _ _ (Or.inl (by rwa [classFamily_mk hg]))).symm
      · rw [hχval, hχval, classFamily_mk hg]
        have hCg : C g = o := by
          refine ((hCD g).unique (c' := o) (d' := D g) fun x => ⟨?_, (hCD g x).2⟩).1
          simp only [g, IsSwitchWindow.raised, raise_apply_self, Pi.single_apply, hval,
            raise_apply_of_ne _ _ x (show below p ≠ p by simp [below, Prod.ext_iff]),
            (hs γ x).1 _ (show below p ≠ p by simp [below, Prod.ext_iff])]
        rw [hCg]
        rcases hboth γ with e | e <;>
          simp [o, e, hab.symm, diagonal_ne_zero (R := ℤ) hab,
            Ne.symm (diagonal_ne_zero (R := ℤ) hab)]
    have hsame : ∀ γ γ' : brickClass a b h₀, classFamily γ' = classFamily γ → γ' = γ :=
      fun γ γ' e => Subtype.ext (by
        rw [← familyColouring_classFamily γ', e, familyColouring_classFamily])
    -- the entries back
    have hentry : ∀ (r : Fin N) γ, ∀ γ' ∈ brickClass a b h₀, γ' ≠ γ.1 →
        C (classFamily γ) ≠ r → (r = a ∨ r = b) →
        (colourMatrix N (W' 1) - algebraMap _ (RatFunInt N) (X r) • colourMatrix N (W' 0))
          γ' (familyColouring H (π γ).1) = 0 := fun r γ γ' hγ' hne hr hr' => by
      show colourMatrix N (W' 1) _ _ - _ * colourMatrix N (W' 0) _ _ = 0
      have hcol : familyColouring _ (classFamily (⟨γ', hγ'⟩ : brickClass a b h₀)).1 = γ' :=
        familyColouring_classFamily _
      rw [← hcol]
      by_cases hs' : IsStep p (classFamily ⟨γ', hγ'⟩).1 (π γ).1 ∨
          IsStep p (π γ).1 (classFamily ⟨γ', hγ'⟩).1
      · obtain ⟨h1, -⟩ := hback γ ⟨γ', hγ'⟩ hs'.symm
        have hC' : C (classFamily ⟨γ', hγ'⟩) = r := by
          have hne' : C (classFamily ⟨γ', hγ'⟩) ≠ C (classFamily γ) := fun e =>
            hne (congrArg Subtype.val (hsame γ ⟨γ', hγ'⟩ (h1 e)))
          rcases hboth γ with e | e <;> rcases hboth ⟨γ', hγ'⟩ with e' | e' <;>
            rcases hr' with e'' | e'' <;>
            first
              | exact e'.trans e''.symm
              | exact absurd (e'.trans e.symm) hne'
              | exact absurd (e.trans e''.symm) hr
        obtain ⟨w, w', hw', -, -⟩ := stepRoundTrip 𝓐 hab hW hW' hs'.symm (Or.inl (fz _))
        rw [(hw' 1).2, (hw' 0).2, stepPower_zero]
        have hp1 : stepPower p (π γ).1 (classFamily ⟨γ', hγ'⟩).1 1 =
            algebraMap (MvPolynomial (Fin N) ℤ) _ (X r) := by
          rw [stepPower, show (Finset.univ.filter fun x =>
              (classFamily ⟨γ', hγ'⟩).1 x p ≠ (π γ).1 x p) = {r} from Finset.ext fun x => ?_]
          · simp
          · have h2 := ((hCc ⟨γ', hγ'⟩).2 x).1
            have h3 := (eq_of_flat_step hw (hCc ⟨γ', hγ'⟩).2
              (isStep_of_or one_pos e1 _ _ hs'.symm) x).1
            rw [hC'] at h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hx : x = r
            · rw [if_pos hx] at h2
              exact iff_of_true (by omega) hx
            · rw [if_neg hx] at h2
              exact iff_of_false (by omega) hx
        rw [hp1]
        ring
      · rw [hW'.colourMatrix_eq_zero 1 _ _ hs', hW'.colourMatrix_eq_zero 0 _ _ hs']
        simp
    have hunit : ∀ (r : Fin N) γ, C (classFamily γ) ≠ r → (r = a ∨ r = b) →
        colourMatrix N (W 0) (familyColouring H (π γ).1) γ.1 *
          (colourMatrix N (W' 1) - algebraMap _ (RatFunInt N) (X r) • colourMatrix N (W' 0))
            γ.1 (familyColouring H (π γ).1) ≠ 0 ∧
        (colourMatrix N (W 0) (familyColouring H (π γ).1) γ.1 *
          (colourMatrix N (W' 1) - algebraMap _ (RatFunInt N) (X r) • colourMatrix N (W' 0))
            γ.1 (familyColouring H (π γ).1))⁻¹ ∈ 𝓐 := fun r γ hr hr' => by
      obtain ⟨w, w', hw', hne, hu⟩ := stepRoundTrip 𝓐 hab hW hW' (Or.inl (hs γ)) (Or.inl (fz _))
      have hp1 : stepPower p (π γ).1 (classFamily γ).1 1 =
          algebraMap (MvPolynomial (Fin N) ℤ) _ (X (C (classFamily γ))) := by
        rw [stepPower, show (Finset.univ.filter fun x =>
            (classFamily γ).1 x p ≠ (π γ).1 x p) = {C (classFamily γ)} from Finset.ext fun x => ?_]
        · simp
        · have h2 := ((hCc γ).2 x).1
          have h3 := hval γ x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hx : x = C (classFamily γ)
          · rw [if_pos hx] at h2
            exact iff_of_true (by omega) hx
          · rw [if_neg hx] at h2
            exact iff_of_false (by omega) hx
      have he : stepEuler p (π γ).1 (classFamily γ).1 a b = 1 := by
        rcases hboth γ with e | e
        · have := (hCc γ).2.stepEuler_one hw (hs γ) (y := b) (by rw [e]; exact hab.symm)
          obtain ⟨h1, h2⟩ := hlegs γ b (Or.inr rfl)
          rw [e] at this
          omega
        · have := (hCc γ).2.stepEuler_one hw (hs γ) (y := a) (by rw [e]; exact hab)
          obtain ⟨h1, h2⟩ := hlegs γ a (Or.inl rfl)
          rw [e, stepEuler_symm] at this
          omega
      rw [he, zpow_one] at hu
      have key : colourMatrix N (W 0) (familyColouring H (π γ).1) γ.1 *
          (colourMatrix N (W' 1) - algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) (X r) •
            colourMatrix N (W' 0)) γ.1 (familyColouring H (π γ).1) =
          algebraMap (MvPolynomial (Fin N) ℤ) _ (X (C (classFamily γ)) - X r) * (w * w') := by
        show _ * (colourMatrix N (W' 1) _ _ - _ * colourMatrix N (W' 0) _ _) = _
        rw [← familyColouring_classFamily γ, (hw' 0).1, (hw' 1).2, (hw' 0).2, stepPower_zero, hp1,
          map_sub]
        ring
      rw [key]
      rcases hboth γ with e | e <;> rcases hr' with e' | e'
      · exact absurd (e.trans e'.symm) hr
      · rw [e, e']
        exact ⟨mul_ne_zero (diagonal_ne_zero (R := ℤ) hab) hne, hu⟩
      · rw [e, e']
        refine ⟨mul_ne_zero (diagonal_ne_zero (R := ℤ) hab.symm) hne, ?_⟩
        rw [← neg_sub (X a : MvPolynomial (Fin N) ℤ), map_neg, neg_mul, inv_neg]
        exact neg_mem hu
      · exact absurd (e.trans e'.symm) hr
    refine (hH (π γ₀)).transfer_pair (classPartner π fun γ x hxa hxb => hclass γ x hxa hxb)
      (swapCoordinate_classPartner _ (fun γ q hq => ((hs γ a).1 q hq).symm) hp) hab (χ := χ)
      ((isCoordinate_height p).sub (isCoordinate_height (below p)))
      (fun γ => by rw [hχval]; split_ifs <;> simp) hpair
      (carriesSpan_colourMatrix (W 0)) (carriesSpan_colourMatrix (W' 0))
      ((carriesSpan_colourMatrix (W' 1)).sub_smul (carriesSpan_colourMatrix (W' 0))
        (𝓐.algebraMap_mem (X b)))
      ((carriesSpan_colourMatrix (W' 1)).sub_smul (carriesSpan_colourMatrix (W' 0))
        (𝓐.algebraMap_mem (X a)))
      ?_ (fun γ δ hδ hne => ?_)
      (fun γ hc => fun γ' hγ' hne => hentry b γ γ' hγ' hne ?_ (Or.inr rfl))
      (fun γ hc => fun γ' hγ' hne => hentry a γ γ' hγ' hne ?_ (Or.inl rfl))
      (fun γ hc => hunit b γ ?_ (Or.inr rfl)) fun γ hc => hunit a γ ?_ (Or.inl rfl)
    · rw [sub_sub_sub_cancel_left, ← sub_smul, diagonal, map_sub]
    · obtain ⟨h', rfl⟩ := exists_familyColouring_eq hδ.1
      rw [← familyColouring_classFamily γ]
      refine hW.colourMatrix_eq_zero 0 _ _ fun hs' => hne ?_
      exact congrArg (fun h : HeightFamily H N => familyColouring H h.1) (huniq γ h' hs')
    all_goals rw [hχval] at hc
    · rw [ite_ne_right_iff] at hc; rw [hc.1]; exact hab
    · intro e; rw [if_pos e] at hc; exact diagonal_ne_zero (R := ℤ) hab hc
    · rw [ite_ne_right_iff] at hc; rw [hc.1]; exact hab
    · intro e; rw [if_pos e] at hc; exact diagonal_ne_zero (R := ℤ) hab hc
  · refine (hH (π γ₀)).of_step hab hW hW' (Or.inr fz) (π := π) hclass (fun γ => Or.inl (hs γ)) hp
      (fun γ h' _ hs' => huniq γ h' hs') (fun γ γ' hs' => ?_) fun γ => ?_
    · obtain ⟨h1, h2⟩ := hback γ γ' hs'
      by_contra hne
      exact hB (h2 fun e => hne (h1 e))
    · by_cases hc : c₀ = a ∨ c₀ = b
      · have hleg := pairLegs_classFamily hab γ
        have h20 : pairLegs a b p h₀.1 ≠ (2, 0) := fun e => hB ⟨hc, e⟩
        have h11 : pairLegs a b p h₀.1 ≠ (1, 1) := fun e => hm ⟨hc, e⟩
        rw [← hleg] at h20 h11
        obtain ⟨-, a₁, -, a₂, -⟩ := hw.around (classFamily γ).2 a
        obtain ⟨-, b₁, -, b₂, -⟩ := hw.around (classFamily γ).2 b
        have h1 := hC (classFamily γ)
        simp only [pairLegs, ne_eq, Prod.mk.injEq] at h20 h11
        rcases (hCc γ).1.2 hc with e | e <;> rw [e] at h1
        · have := (hCc γ).2.stepEuler_one hw (hs γ) (y := b) (by rw [e]; exact hab.symm)
          rw [e] at this
          omega
        · have := (hCc γ).2.stepEuler_one hw (hs γ) (y := a) (by rw [e]; exact hab)
          rw [e, stepEuler_symm] at this
          omega
      · push Not at hc
        have hCγ := (rungs_classFamily γ (hCD _) hg₀).2.1 hc.1 hc.2
        rw [stepEuler, if_pos]
        have h1 := ((hCc γ).2 a).1
        have h2 := ((hCc γ).2 b).1
        rw [hCγ, if_neg (Ne.symm hc.1)] at h1
        rw [hCγ, if_neg (Ne.symm hc.2)] at h2
        simp [hval, h1, h2]

/-- **The classes of a switch have generators if those of the height and of the lowered square
have.** -/
theorem hasGeneratorOn_raised [IsClassRing a b 𝓐]
    (fz : ∀ g : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H g.1))
    (hH : ∀ g : HeightFamily H N, HasGeneratorOn 𝓐 a b (brickClass a b g))
    (hlow : H (lowerRight p) < H p → H (lowerLeft p) - H p < N →
      (∀ g : HeightFamily (H + Finsupp.single p (-1)) N,
        IsFillable (Γ := web (H + Finsupp.single p (-1)))
          (familyColouring (H + Finsupp.single p (-1)) g.1)) ∧
        ∀ g : HeightFamily (H + Finsupp.single p (-1)) N,
          HasGeneratorOn 𝓐 a b (brickClass a b g))
    (h₀ : HeightFamily (H + Finsupp.single p 1) N) : HasGeneratorOn 𝓐 a b (brickClass a b h₀) := by
  obtain ⟨c₀, d₀, hg₀, -⟩ := exists_isRungs hw h₀
  by_cases hA : c₀ ≠ d₀ ∨ IsMixed a b p h₀.1 c₀
  · exact hasGeneratorOn_raised_lowered hS hw hab hg₀ hA hlow
  · push Not at hA
    obtain ⟨rfl, hm⟩ := hA
    exact hasGeneratorOn_raised_level hS hw hab hg₀ hm fz hH

end FloerLinks.ClassCyclic
