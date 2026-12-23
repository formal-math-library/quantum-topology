/-
Local moves of a family of towers that commute with dots.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftedBlock

/-!
# Local moves at all shifts

Let two families of towers differ in the same three stages, with the same differences of shifts
and the same words.  If one member of the family has a local move there, all have local moves
that commute exactly with the dots at all points outside the three stages: below the lowest,
above the highest and at the other stages.

## Main results

* `FoamCat.exists_moveFamily`: such local moves.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n b pos : ℕ}

/-- The number of a point below. -/
theorem IsPointAt.exists_below {m c p : ℕ} {x : Fin (m + c)} (h : IsPointAt (Sum.inl p) x) :
    ∃ hp : p < m, x = Fin.castAdd c ⟨p, hp⟩ := by
  obtain ⟨y, rfl⟩ := (boundaryEquiv m c).surjective x
  rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [IsPointAt] at h
  subst h
  exact ⟨hy, rfl⟩

/-- The number of a point above. -/
theorem IsPointAt.exists_above {m c p : ℕ} {x : Fin (m + c)} (h : IsPointAt (Sum.inr p) x) :
    ∃ hp : p < c, x = boundaryEquiv m c (Sum.inr ⟨p, hp⟩) := by
  obtain ⟨y, rfl⟩ := (boundaryEquiv m c).surjective x
  rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [IsPointAt] at h
  subst h
  exact ⟨hy, rfl⟩

namespace IsLift

variable {m c e : ℕ} {B B' : List TowerStage} {hB : towerAfter m B = c}
  {hB' : towerAfter m B' = c} {g : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
  {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- A lift, as one of a window with more stages above. -/
theorem to_extendAbove (h : IsLift pos g f) {U pre post : List TowerStage}
    (hU : towerAfter c U = e) (eS : S = pre ++ ((B ++ U) ++ post)) (hl : pre.length = pos) :
    IsLift pos (extendAbove U hB hB' hU (towerAfter_window hB hU) (towerAfter_window hB' hU) g)
      f := by
  have h₀ := h
  obtain ⟨pre', post', hpre, hpost, eT, eT', hl', -⟩ := h₀
  obtain ⟨rfl, hp⟩ : pre = pre' ∧ U ++ post = post' :=
    cut_unique (B := B) (by rw [← eT, eS, List.append_assoc]) (hl.trans hl'.symm)
  subst hp
  rw [towerAfter_append, hU] at hpost
  obtain ⟨f', hf'⟩ := exists_isLift (S := S) (S' := S') (hS := hS) (hS' := hS')
    (extendAbove U hB hB' hU (towerAfter_window hB hU) (towerAfter_window hB' hU) g) eS
    (by rw [eT', List.append_assoc]) hpre hpost
  rw [hl] at hf'
  have e₁ := hf'.of_extendAbove (g := g) hU rfl rfl
    (by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id])
  rwa [h.eq e₁]

/-- A lift, as one of a window with more stages below. -/
theorem to_extendBelow {d : ℕ} (h : IsLift (pos + d) g f) {n' : ℕ} {P pre post : List TowerStage}
    (hP : towerAfter n' P = m) (eS : S = pre ++ ((P ++ B) ++ post)) (hl : pre.length = pos)
    (hd : P.length = d) (hn : towerAfter n pre = n') :
    IsLift pos (extendBelow P hP hB hB' (towerAfter_window hP hB) (towerAfter_window hP hB') g)
      f := by
  have h₀ := h
  obtain ⟨pre', post', hpre, hpost, eT, eT', hl', -⟩ := h₀
  obtain ⟨rfl, rfl⟩ : pre ++ P = pre' ∧ post = post' :=
    cut_unique (B := B) (by rw [← eT, eS]; simp) (by simp; omega)
  obtain ⟨f', hf'⟩ := exists_isLift (S := S) (S' := S') (hS := hS) (hS' := hS')
    (extendBelow P hP hB hB' (towerAfter_window hP hB) (towerAfter_window hP hB') g) eS
    (by rw [eT']; simp) hn hpost
  rw [hl] at hf'
  have e₁ := hf'.of_extendBelow (g := g) hP rfl rfl
    (by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id])
  rw [hd] at e₁
  rwa [h.eq e₁]

end IsLift

/-- **Local moves at all shifts that commute with dots.** -/
theorem exists_moveFamily {ι : Type*} {T₁ T₂ : ι → List TowerStage}
    (h₁ : ∀ t, towerAfter n (T₁ t) = b) (h₂ : ∀ t, towerAfter n (T₂ t) = b) {m : ℕ}
    {hₓ hz ε ε' : ℤ} {w w' v v' : List PlanarPiece} {y y' : TowerStage}
    (hd : ∀ t, ∃ (pre post : List TowerStage) (s s' : ℤ), pre.length = pos ∧
      towerAfter n pre = m ∧ T₁ t = pre ++ ([(hₓ, s, w), y, (hz, s', v)] ++ post) ∧
      T₂ t = pre ++ ([(hₓ, s + ε, w'), y', (hz, s' + ε', v')] ++ post))
    {t₀ : ι} {f₀ : towerArrow k n (T₁ t₀) (h₁ t₀) ⟶ towerArrow k n (T₂ t₀) (h₂ t₀)}
    (h₀ : IsStageMove pos (T₁ t₀) (T₂ t₀) (h₁ t₀) (h₂ t₀) f₀) :
    ∃ g : ∀ t, towerArrow k n (T₁ t) (h₁ t) ⟶ towerArrow k n (T₂ t) (h₂ t),
      (∀ t, IsStageMove pos (T₁ t) (T₂ t) (h₁ t) (h₂ t) (g t)) ∧
      ∀ (t t' : ι) (pos' : ℕ) (P : ℕ ⊕ ℕ), pos' ≠ pos + 1 → (pos' = pos → P.isLeft) →
        (pos' = pos + 2 → P.isRight) →
        ∀ (D : towerArrow k n (T₁ t) (h₁ t) ⟶ towerArrow k n (T₁ t') (h₁ t'))
          (D' : towerArrow k n (T₂ t) (h₂ t) ⟶ towerArrow k n (T₂ t') (h₂ t')),
          IsPointDot pos' P D → IsPointDot pos' P D' → D ≫ g t' = g t ≫ D' := by
  choose pre post s s' hl hm e₁ e₂ using hd
  obtain ⟨x₀, y₀, z₀, x₀', y₀', z₀', m₀, c, hB₀, hB₀', g₀, hg₀, hlift⟩ := h₀.exists_isLift
  obtain ⟨pre₀, post₀, hpre₀, hpost₀, eS₀, eS₀', hl₀, -⟩ := hlift
  obtain ⟨rfl, i₁⟩ := List.append_inj ((e₁ t₀).symm.trans eS₀) ((hl t₀).trans hl₀.symm)
  have i₂ := List.append_cancel_left ((e₂ t₀).symm.trans eS₀')
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at i₁ i₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := i₁
  obtain ⟨rfl, rfl, rfl, -⟩ := i₂
  obtain rfl : m = m₀ := (hm t₀).symm.trans hpre₀
  have hB : ∀ a a', towerAfter m [(hₓ, a, w), y, (hz, a', v)] = c := fun _ _ => hB₀
  have hB' : ∀ a a', towerAfter m [(hₓ, a, w'), y', (hz, a', v')] = c := fun _ _ => hB₀'
  let m₁ := wordAfter m w
  let m₁' := wordAfter m w'
  let m₂ := towerAfter m₁ [y]
  let m₂' := towerAfter m₁' [y']
  obtain ⟨G, hG₀, hne, hlow, hhigh⟩ := exists_shiftFamily (k := k) (n := m) (m₁ := m₁) (m₂ := m₂)
    (m₁' := m₁') (m₂' := m₂') (c := c) (w := w) (w' := w') (v := v) (v' := v')
    (y := y) (y' := y') hₓ hz ε ε' (s t₀) (s' t₀) rfl rfl hB₀ rfl rfl hB₀'
    (fun _ => rfl) (fun _ => rfl) (fun _ => hB₀) (fun _ => hB₀') hB hB' g₀
  have hpost : ∀ t, towerAfter c (post t) = b := fun t => by
    have h := h₁ t
    rwa [e₁ t, towerAfter_append, hm t, towerAfter_append, hB] at h
  choose g hg using fun t => exists_isLift (S := T₁ t) (S' := T₂ t) (hS := h₁ t) (hS' := h₂ t)
    (G (s t) (s' t) _ _ rfl rfl) (e₁ t) (e₂ t) (hm t) (hpost t)
  -- the window of a member at any names of its shifts
  have spec : ∀ t a a' u u' (ha : a = s t) (ha' : a' = s' t) (e : u = a + ε) (e' : u' = a' + ε'),
      IsLift pos (G a a' u u' e e') (g t) := by
    rintro t _ _ _ _ rfl rfl rfl rfl
    exact hl t ▸ hg t
  refine ⟨g, fun t => (spec t _ _ _ _ rfl rfl rfl rfl).isStageMove (hne hg₀ _ _ _ _ rfl rfl),
    fun t t' pos' P hmid hL hR D D' hD hD' => ?_⟩
  obtain ⟨md, cd, hd, qd, wd, hwd, x, hx, l⟩ := hD
  obtain ⟨md', cd', hd', qd', wd', hwd', x', hx', l'⟩ := hD'
  have a := l
  have a' := l'
  obtain ⟨A, R, hA, hR₁, eA, eA', hlA, -⟩ := a
  obtain ⟨A', R', hA', hR₁', eB, eB', hlB, -⟩ := a'
  by_cases hlow' : pos' = pos
  · subst hlow'
    obtain ⟨p, rfl⟩ := Sum.isLeft_iff.1 (hL rfl)
    obtain ⟨rfl, k₁⟩ := List.append_inj (eA.symm.trans (e₁ t)) (hlA.trans (hl t).symm)
    obtain ⟨q₁, k₂⟩ := List.append_inj (eA'.symm.trans (e₁ t')) (hlA.trans (hl t').symm)
    obtain ⟨rfl, k₃⟩ := List.append_inj (eB.symm.trans (e₂ t)) (hlB.trans (hl t).symm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at k₁ k₃
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := k₁
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and,
      and_true] at k₂
    obtain ⟨hs, hs', -⟩ := k₂
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := k₃
    obtain rfl : m = md := (hm t).symm.trans hA
    obtain rfl : m = md' := (hm t).symm.trans hA'
    obtain rfl : m₁ = cd := hwd
    obtain rfl : m₁' = cd' := hwd'
    obtain ⟨hp, rfl⟩ := hx.exists_below
    obtain ⟨_, rfl⟩ := hx'.exists_below
    have lD := l.to_extendAbove (U := [y, (hz, s' t, v)]) (pre := pre t) (post := post t) hB₀
      (e₁ t) (hl t)
    have lD' := l'.to_extendAbove (U := [y', (hz, s' t + ε', v')]) (pre := pre t) (post := post t)
      hB₀' (e₂ t) (hl t)
    have eG : s t + ε + 2 = s t + 2 + ε := by ring
    have c₁ := lD.comp (spec t' (s t + 2) (s' t) (s t + ε + 2) (s' t + ε') hs hs' eG rfl)
    have c₂ := (spec t (s t) (s' t) (s t + ε) (s' t + ε') rfl rfl rfl rfl).comp lD'
    rw [hlow ⟨p, hp⟩ (s t) (s' t) (s t + ε) (s' t + ε') rfl rfl eG] at c₁
    exact c₁.eq c₂
  by_cases hhigh' : pos' = pos + 2
  · subst hhigh'
    obtain ⟨p, rfl⟩ := Sum.isRight_iff.1 (hR rfl)
    have len : (pre t ++ [(hₓ, s t, w), y]).length = pos + 2 := by simp [hl t]
    have len₂ : (pre t ++ [(hₓ, s t + ε, w'), y']).length = pos + 2 := by simp [hl t]
    have len' : (pre t' ++ [(hₓ, s t', w), y]).length = pos + 2 := by simp [hl t']
    obtain ⟨rfl, k₁⟩ := List.append_inj
      (eA.symm.trans ((e₁ t).trans (by simp : _ = (pre t ++ [(hₓ, s t, w), y]) ++
        ([(hz, s' t, v)] ++ post t)))) (hlA.trans len.symm)
    obtain ⟨q₁, k₂⟩ := List.append_inj
      (eA'.symm.trans ((e₁ t').trans (by simp : _ = (pre t' ++ [(hₓ, s t', w), y]) ++
        ([(hz, s' t', v)] ++ post t')))) (len.trans len'.symm)
    obtain ⟨rfl, k₃⟩ := List.append_inj
      (eB.symm.trans ((e₂ t).trans (by simp : _ = (pre t ++ [(hₓ, s t + ε, w'), y']) ++
        ([(hz, s' t + ε', v')] ++ post t)))) (hlB.trans len₂.symm)
    obtain ⟨-, q₂⟩ := List.append_inj q₁ ((hl t).trans (hl t').symm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and,
      and_true] at k₁ k₂ k₃ q₂
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := k₁
    obtain ⟨⟨-, hs', -⟩, -⟩ := k₂
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := k₃
    obtain rfl : m₂ = md := by
      rw [← hA, towerAfter_append, hm t]
      rfl
    obtain rfl : m₂' = md' := by
      rw [← hA', towerAfter_append, hm t]
      rfl
    obtain rfl : c = cd := hB₀.symm.trans hwd
    obtain rfl : c = cd' := hB₀'.symm.trans hwd'
    obtain ⟨hp, rfl⟩ := hx.exists_above
    obtain ⟨_, rfl⟩ := hx'.exists_above
    have lD := l.to_extendBelow (P := [(hₓ, s t, w), y]) (pre := pre t) (post := post t) (n' := m)
      rfl (e₁ t) (hl t) rfl (hm t)
    have lD' := l'.to_extendBelow (P := [(hₓ, s t + ε, w'), y']) (pre := pre t) (post := post t)
      (n' := m) rfl (e₂ t) (hl t) rfl (hm t)
    have eG : s' t + ε' + 2 = s' t + 2 + ε' := by ring
    have c₁ := lD.comp (spec t' (s t) (s' t + 2) (s t + ε) (s' t + ε' + 2) q₂ hs' rfl eG)
    have c₂ := (spec t (s t) (s' t) (s t + ε) (s' t + ε') rfl rfl rfl rfl).comp lD'
    rw [hhigh ⟨p, hp⟩ (s t) (s' t) (s t + ε) (s' t + ε') rfl rfl eG] at c₁
    exact c₁.eq c₂
  have hout : pos' < pos ∨ pos + 3 ≤ pos' := by omega
  obtain ⟨st, em⟩ := stage_outside (W := [(hₓ, s t, w), y, (hz, s' t, v)])
    (W' := [(hₓ, s t + ε, w'), y', (hz, s' t + ε', v')]) (A := A) (R := R) (A' := A') (R' := R')
    ((e₁ t).symm.trans eA) ((e₂ t).symm.trans eB) rfl (hlA.trans hlB.symm)
    (by simp [hlA, hl t]; omega) (hm t) (hB _ _) (hB' _ _)
  simp only [Prod.mk.injEq] at st
  obtain ⟨rfl, rfl, rfl⟩ := st
  obtain rfl : md = md' := hA.symm.trans (em.trans hA')
  obtain rfl : cd = cd' := hwd.symm.trans hwd'
  obtain rfl := hx.unique hx'
  have hs : s t = s t' := by
    have k := (stage_outside (x := ((hₓ, s t, w) : TowerStage)) (x' := (hₓ, s t', w)) (A := pre t)
      (A' := pre t') (R := [y, (hz, s' t, v)] ++ post t) (R' := [y, (hz, s' t', v)] ++ post t')
      (eA.symm.trans ((e₁ t).trans (by simp))) (eA'.symm.trans ((e₁ t').trans (by simp))) rfl
      ((hl t).trans (hl t').symm) (by simp [hlA, hl t]; omega) hA hwd hwd).1
    simpa using k
  have hs' : s' t = s' t' := by
    have k := (stage_outside (x := ((hz, s' t, v) : TowerStage)) (x' := (hz, s' t', v))
      (A := pre t ++ [(hₓ, s t, w), y]) (A' := pre t' ++ [(hₓ, s t', w), y]) (R := post t)
      (R' := post t')
      (eA.symm.trans ((e₁ t).trans (by simp))) (eA'.symm.trans ((e₁ t').trans (by simp))) rfl
      (by simp [hl t, hl t']) (by simp [hlA, hl t]; omega) hA hwd hwd).1
    simpa using k
  have g₁ := spec t (s t) (s' t) (s t + ε) (s' t + ε') rfl rfl rfl rfl
  have g₂ := spec t' (s t) (s' t) (s t + ε) (s' t + ε') hs hs' rfl rfl
  rcases hout with h | h
  · exact IsLift.comm l g₂ g₁ l' rfl (by simp; omega)
  · exact (IsLift.comm g₁ l' l g₂ rfl (by simp; omega)).symm

end FoamCat

end
