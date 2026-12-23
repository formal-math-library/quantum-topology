/-
The Kontsevich integral with marks of a string picture, without chords.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Config

/-!
# The marked value without chords

Without chords, the Kontsevich integral with marks of a string picture, seen through a linear
functional, is the value of the functional on the class of the diagram of the marks alone.  If
the functional vanishes on the diagrams with a cycle or with a component having two legs on the
extra strand `*`, this value does not depend on the heights of the marks on their edges: a mark
that moves along its edge only passes other marks.

## Main statements

* `StringPicture.markedFn_zero`, `StringPicture.markedValue_zero`: the marked value without
  chords.
* `StringPicture.apply_cfgClass_update_height`: without chords, the value of the functional on
  the class of a configuration does not depend on the height of a mark.
* `StringPicture.markedValue_zero_height`: the marked value without chords does not depend on
  the height of a mark.
-/

open MeasureTheory

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m n : ℕ} (N : StringPicture m)

/-- The marked value without chords is the value of the functional on the class of the diagram of
the marks. -/
theorem markedFn_zero (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (μ : Fin n → Fin N.c × ℝ)
    (w : Fin 0 → Fin N.c × Fin N.c) (τ : Fin 0 → ℝ) :
    N.markedFn ℓ 0 μ = ℓ (N.cfgClass w τ μ) := by
  have hS : {τ : Fin 0 → ℝ | StrictAnti τ} = Set.univ :=
    Set.eq_univ_of_forall fun τ i => i.elim0
  have hw : ∀ w' : Fin 0 → Fin N.c × Fin N.c, w' = w := fun w' => Subsingleton.elim _ _
  rw [markedFn, Fintype.sum_unique, if_pos fun j => j.elim0, hS, Measure.restrict_univ,
    volume_pi, Measure.pi_of_empty _ τ, integral_dirac, hw default]
  simp [wordSign, Picture.wordIntegrand]

/-- The marked value without chords of a list of marks is the value of the functional on the
class of the diagram of the marks. -/
theorem markedValue_zero (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (μ : List (Fin N.c × ℝ))
    (w : Fin 0 → Fin N.c × Fin N.c) (τ : Fin 0 → ℝ) :
    N.markedValue ℓ 0 μ = ℓ (N.cfgClass w τ μ.get) :=
  N.markedFn_zero ℓ μ.get w τ

/-- Without chords, two feet of a configuration that stand on one strand have different
places. -/
private theorem keyInj_cfg_zero (w : Fin 0 → Fin N.c × Fin N.c) (τ : Fin 0 → ℝ)
    (μ : Fin n → Fin N.c × ℝ) : KeyInj (N.cfgSite w μ) (N.cfgKey w τ μ) := by
  rintro ⟨j | a, b⟩ ⟨j' | a', b'⟩ hs hk
  · exact j.elim0
  · exact j.elim0
  · exact j'.elim0
  · cases b <;> cases b'
    · have h : (a : ℕ) + 1 = (a' : ℕ) + 1 := by
        have h' := congrArg (fun x => (ofLex (ofLex x).2).2) hk
        simpa [cfgKey, edgeKey] using h'
      rw [Fin.ext (Nat.succ_injective h)]
    · simp [cfgSite] at hs
    · simp [cfgSite] at hs
    · have h : 2 * (a : ℕ) + 1 = 2 * (a' : ℕ) + 1 := by
        have h' := congrArg (fun x => (ofLex x).1) hk
        simpa [cfgKey] using h'
      rw [Fin.ext (by omega : (a : ℕ) = a')]

/-- Without chords, moving a mark forward along its edge does not change the value of a
functional that vanishes on the diagrams with a cycle or with a component having two legs on
`*`. -/
private theorem apply_cfgClass_update_height_of_lt {ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ}
    (hℓ : starPart ℂ (starKinds m) ≤ LinearMap.ker ℓ) (w : Fin 0 → Fin N.c × Fin N.c)
    (τ : Fin 0 → ℝ) (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (t : ℝ)
    (ht : N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1) < N.edgeKey (μ a).1 t ((a : ℕ) + 1)) :
    ℓ (N.cfgClass w τ (Function.update μ a ((μ a).1, t))) = ℓ (N.cfgClass w τ μ) := by
  classical
  set q : (Fin 0 ⊕ Fin n) × Bool := (Sum.inr a, false) with hq
  have hsite : N.cfgSite w (Function.update μ a ((μ a).1, t)) = N.cfgSite w μ := by
    funext x
    rcases x with ⟨j | a', b⟩
    · exact j.elim0
    · cases b
      · by_cases h : a' = a
        · subst h
          simp [cfgSite]
        · simp [cfgSite, Function.update_of_ne h]
      · rfl
  have hkey : N.cfgKey w τ (Function.update μ a ((μ a).1, t)) =
      Function.update (N.cfgKey w τ μ) q (N.edgeKey (μ a).1 t ((a : ℕ) + 1)) := by
    funext x
    rcases x with ⟨j | a', b⟩
    · exact j.elim0
    · cases b
      · by_cases h : a' = a
        · subst h
          simp [cfgKey, hq]
        · have hne : ((Sum.inr a', false) : (Fin 0 ⊕ Fin n) × Bool) ≠ q := by
            simp [hq, h]
          simp [cfgKey, Function.update_of_ne h, Function.update_of_ne hne]
      · have hne : ((Sum.inr a', true) : (Fin 0 ⊕ Fin n) × Bool) ≠ q := by
          simp [hq]
        simp [cfgKey, Function.update_of_ne hne]
  have hmove := apply_keyedClass_move (starKinds m) ℓ (fun x hx => hℓ hx) (fun s => Or.inl rfl)
    (N.keyInj_cfg_zero w τ μ) (q := q) (by simp [hq, cfgSite]) (by simp [hq, otherFoot, cfgSite])
    (c := N.edgeKey (μ a).1 t ((a : ℕ) + 1)) ht
    (by
      rintro ⟨j | a', b⟩ hx hk
      · exact j.elim0
      · cases b
        · have h : (a' : ℕ) + 1 = (a : ℕ) + 1 := by
            have h' := congrArg (fun x => (ofLex (ofLex x).2).2) hk
            simpa [cfgKey, edgeKey] using h'
          have haa : a' = a := Fin.ext (Nat.succ_injective h)
          subst haa
          exact absurd hk ht.ne
        · simp [hq, cfgSite] at hx)
    (cm := toLex (2 * (a : ℕ), toLex ((0 : ℝ), 0)))
    (cp := toLex (2 * (a : ℕ) + 2, toLex ((0 : ℝ), 0)))
    (by simp [hq, otherFoot, cfgKey, Prod.Lex.toLex_lt_toLex])
    (by simp [hq, otherFoot, cfgKey, Prod.Lex.toLex_lt_toLex])
    (by
      rintro ⟨j | a', b⟩ hx hk
      · exact j.elim0
      · cases b
        · simp [cfgSite] at hx
        · simp only [hq, otherFoot, cfgKey, Bool.not_false, Prod.Lex.toLex_lt_toLex] at hk ⊢
          rcases hk with hk | ⟨_, hk⟩
          · left
            omega
          · simp at hk)
    (by
      rintro ⟨j | a', b⟩ hx hk
      · exact j.elim0
      · cases b
        · simp [cfgSite] at hx
        · simp only [hq, otherFoot, cfgKey, Bool.not_false, Prod.Lex.toLex_lt_toLex] at hk ⊢
          rcases hk with hk | ⟨_, hk⟩
          · left
            omega
          · simp at hk)
  rw [Finset.sum_eq_zero, sub_eq_zero] at hmove
  · rw [cfgClass, cfgClass, hsite, hkey]
    exact hmove
  · rintro ⟨j | a', b⟩ hb
    · exact j.elim0
    · rw [Finset.mem_filter] at hb
      cases b
      · exact absurd rfl hb.2.2.2.2
      · have := hb.2.1
        simp [hq, cfgSite] at this

/-- Without chords, the value on the class of a configuration of a functional that vanishes on
the diagrams with a cycle or with a component having two legs on `*` does not depend on the
height of a mark on its edge. -/
theorem apply_cfgClass_update_height {ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ}
    (hℓ : starPart ℂ (starKinds m) ≤ LinearMap.ker ℓ) (w : Fin 0 → Fin N.c × Fin N.c)
    (τ : Fin 0 → ℝ) (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (t : ℝ) :
    ℓ (N.cfgClass w τ (Function.update μ a ((μ a).1, t))) = ℓ (N.cfgClass w τ μ) := by
  rcases lt_trichotomy (N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1))
    (N.edgeKey (μ a).1 t ((a : ℕ) + 1)) with h | h | h
  · exact N.apply_cfgClass_update_height_of_lt hℓ w τ μ a t h
  · have ht : t = (μ a).2 := by
      have h' := congrArg (fun x => (ofLex (ofLex x).2).1) h
      simp only [edgeKey, ofLex_toLex] at h'
      split_ifs at h'
      · exact h'.symm
      · exact (neg_injective h').symm
    rw [ht, Prod.mk.eta, Function.update_eq_self]
  · have h1 := N.apply_cfgClass_update_height_of_lt hℓ w τ
      (Function.update μ a ((μ a).1, t)) a (μ a).2 (by simpa using h)
    simp only [Function.update_self, Function.update_idem, Prod.mk.eta,
      Function.update_eq_self] at h1
    exact h1.symm

/-- The marked value without chords of a functional that vanishes on the diagrams with a cycle or
with a component having two legs on `*` does not depend on the height of a mark on its edge. -/
theorem markedValue_zero_height {ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ}
    (hℓ : starPart ℂ (starKinds m) ≤ LinearMap.ker ℓ) (μ₁ μ₂ : List (Fin N.c × ℝ))
    (e : Fin N.c) (t t' : ℝ) :
    N.markedValue ℓ 0 (μ₁ ++ (e, t) :: μ₂) = N.markedValue ℓ 0 (μ₁ ++ (e, t') :: μ₂) := by
  classical
  have key : ∀ (n : ℕ) (μ : Fin n → Fin N.c × ℝ) (l : List (Fin N.c × ℝ)) (hl : l.length = n)
      (_ : ∀ i : Fin n, l.get (Fin.cast hl.symm i) = μ i)
      (w : Fin 0 → Fin N.c × Fin N.c) (τ : Fin 0 → ℝ),
      N.cfgClass w τ l.get = N.cfgClass w τ μ := by
    intro n μ l hl h w τ
    subst hl
    have hμ : μ = l.get := funext fun i => (h i).symm
    rw [hμ]
  set l : List (Fin N.c × ℝ) := μ₁ ++ (e, t) :: μ₂ with hl
  have hlen : (μ₁ ++ (e, t') :: μ₂).length = l.length := by simp [hl]
  have ha : μ₁.length < l.length := by simp [hl]
  set a : Fin l.length := ⟨μ₁.length, ha⟩ with ha'
  have hla : l.get a = (e, t) := by simp [hl, ha']
  have w : Fin 0 → Fin N.c × Fin N.c := fun j => j.elim0
  have τ : Fin 0 → ℝ := fun j => j.elim0
  rw [N.markedValue_zero ℓ l w τ, N.markedValue_zero ℓ (μ₁ ++ (e, t') :: μ₂) w τ,
    key l.length (Function.update l.get a ((l.get a).1, t')) (μ₁ ++ (e, t') :: μ₂) hlen ?_ w τ,
    N.apply_cfgClass_update_height hℓ w τ l.get a t']
  intro i
  by_cases hi : i = a
  · subst hi
    rw [Function.update_self, hla]
    simp [ha']
  · rw [Function.update_of_ne hi]
    have hi' : (i : ℕ) ≠ μ₁.length := fun h => hi (Fin.ext h)
    simp only [List.get_eq_getElem, Fin.val_cast, hl, List.getElem_append, List.getElem_cons]
    split_ifs with h1 h2
    · rfl
    · omega
    · rfl

end StringPicture

end Milnor

end Kontsevich

end
