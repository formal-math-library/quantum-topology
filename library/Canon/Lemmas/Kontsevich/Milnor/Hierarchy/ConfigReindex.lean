/-
A chord of a configuration next to a mark becomes a second mark.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigJump

/-!
# A chord becomes a mark

When a mark of a configuration on a string picture passes a foot of a chord of the word, the
four-term relation moves this foot to the extra strand `*`
(`StringPicture.apply_cfgClass_move`).  The resulting diagram, `StringPicture.jumpClass`, is the
diagram of a configuration with one chord less and one mark more: the chord has become a mark at
its other foot (`StringPicture.jumpClass_eq_cfgClass`).  The identification of the feet of the
two configurations is `StringPicture.jumpEquiv`.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} {N : StringPicture m}

/-- The value of `Fin.succAbove`. -/
theorem val_succAbove_eq (p : Fin (n + 1)) (a : Fin n) :
    (p.succAbove a : ℕ) = if (a : ℕ) < p then (a : ℕ) else a + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.1 h1) h2
  · exact absurd (Fin.lt_def.2 h2) h1
  · rfl

/-- The feet of the configuration in which the chord `i` of a word of `d + 1` chords has become
the mark number `p` among `n + 1` marks: the first foot of the chord of the new mark is the foot
`!β` of the chord `i`, its second foot, on `*`, is the foot `β`. -/
def jumpEquiv (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1)) :
    (Fin d ⊕ Fin (n + 1)) × Bool ≃ (Fin (d + 1) ⊕ Fin n) × Bool where
  toFun x := match x with
    | (Sum.inl j, b) => (Sum.inl (i.succAbove j), b)
    | (Sum.inr c, b) =>
      (Fin.insertNth p (Sum.inl i, bif b then β else !β) (fun a' => (Sum.inr a', b)) :
        Fin (n + 1) → (Fin (d + 1) ⊕ Fin n) × Bool) c
  invFun y := match y with
    | (Sum.inl j', b) =>
      (Fin.insertNth i (Sum.inr p, bif b then β else !β) (fun j => (Sum.inl j, b)) :
        Fin (d + 1) → (Fin d ⊕ Fin (n + 1)) × Bool) j'
    | (Sum.inr a', b) => (Sum.inr (p.succAbove a'), b)
  left_inv := by
    rintro ⟨j | c, b⟩
    · simp
    · refine Fin.succAboveCases p ?_ ?_ c
      · cases b <;> cases β <;> simp
      · intro a'
        simp
  right_inv := by
    rintro ⟨j' | a', b⟩
    · refine Fin.succAboveCases i ?_ ?_ j'
      · cases b <;> cases β <;> simp
      · intro j
        simp
    · simp

/-- The feet of the other chords keep their names. -/
@[simp]
theorem jumpEquiv_inl (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1)) (j : Fin d) (b : Bool) :
    jumpEquiv i β p (Sum.inl j, b) = (Sum.inl (i.succAbove j), b) :=
  rfl

/-- The feet of the new mark are the feet of the chord `i`. -/
@[simp]
theorem jumpEquiv_inr_same (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1)) (b : Bool) :
    jumpEquiv i β p (Sum.inr p, b) = (Sum.inl i, bif b then β else !β) := by
  simp [jumpEquiv]

/-- The feet of the old marks keep their names. -/
@[simp]
theorem jumpEquiv_inr_succAbove (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1)) (a' : Fin n)
    (b : Bool) : jumpEquiv i β p (Sum.inr (p.succAbove a'), b) = (Sum.inr a', b) := by
  simp [jumpEquiv]

/-- The identification of the feet respects the chords. -/
theorem jumpEquiv_otherFoot (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1))
    (x : (Fin d ⊕ Fin (n + 1)) × Bool) :
    jumpEquiv i β p (otherFoot x) = otherFoot (jumpEquiv i β p x) := by
  rcases x with ⟨j | c, b⟩
  · rfl
  · refine Fin.succAboveCases p ?_ ?_ c
    · cases b <;> cases β <;> simp [otherFoot]
    · intro a'
      simp [otherFoot]


/-- The places of the feet, before and after the chord `i` has become the mark number `p`: a
foot on a strand stands at the same point in both configurations, and either its last entry is
zero in the configuration with the chord, or it is the foot of an old mark other than `a`; a
foot on `*` is the new one or the foot of an old mark. -/
theorem jump_cases (w : Fin (d + 1) → Fin N.c × Fin N.c) (τ : Fin (d + 1) → ℝ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1))
    (x : (Fin d ⊕ Fin (n + 1)) × Bool) :
    (∃ (s : Fin m) (e : Fin N.c) (h : ℝ) (ρ' ρ : ℕ),
      N.cfgSite (fun j => w (i.succAbove j))
        (Fin.insertNth p (N.footEdge w (i, !β), τ i)
          (Function.update μ a (N.footEdge w (i, β), τ i))) x = Sum.inl s ∧
      N.cfgKey (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
        (Fin.insertNth p (N.footEdge w (i, !β), τ i)
          (Function.update μ a (N.footEdge w (i, β), τ i))) x = N.edgeKey e h ρ' ∧
      Function.update (Function.update (N.cfgKey w τ μ) (Sum.inr a, false)
        (N.cfgKey w τ μ (Sum.inl i, β))) (Sum.inl i, β) (starKey (2 * (p : ℕ)))
          (jumpEquiv i β p x) = N.edgeKey e h ρ ∧
      ((ρ' = 0 ∧ ρ = 0) ∨ (h = τ i ∧ ρ = 0) ∨
        ∃ a', a' ≠ a ∧ h = (μ a').2 ∧ ρ' = (p.succAbove a' : ℕ) + 1 ∧ ρ = (a' : ℕ) + 1)) ∨
    (N.cfgSite (fun j => w (i.succAbove j))
        (Fin.insertNth p (N.footEdge w (i, !β), τ i)
          (Function.update μ a (N.footEdge w (i, β), τ i))) x = Sum.inr () ∧
      ∃ v' v : ℕ,
        N.cfgKey (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
          (Fin.insertNth p (N.footEdge w (i, !β), τ i)
            (Function.update μ a (N.footEdge w (i, β), τ i))) x = starKey v' ∧
        Function.update (Function.update (N.cfgKey w τ μ) (Sum.inr a, false)
          (N.cfgKey w τ μ (Sum.inl i, β))) (Sum.inl i, β) (starKey (2 * (p : ℕ)))
            (jumpEquiv i β p x) = starKey v ∧
        ((v' = 2 * (p : ℕ) + 1 ∧ v = 2 * (p : ℕ)) ∨
          ∃ a' : Fin n, v' = 2 * (p.succAbove a' : ℕ) + 1 ∧ v = 2 * (a' : ℕ) + 1)) := by
  rcases x with ⟨j | c, b⟩
  · -- a foot of a chord of the word
    left
    refine ⟨_, _, _, 0, 0, rfl, rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [jumpEquiv_inl, Function.update_of_ne, Function.update_of_ne]
    · rfl
    · simp
    · simp [Fin.succAbove_ne]
  · cases b
    · -- the foot of a mark on its strand
      left
      refine Fin.succAboveCases p ?_ ?_ c
      · refine ⟨_, N.footEdge w (i, !β), τ i, (p : ℕ) + 1, 0, rfl, ?_, ?_,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · rw [cfgKey_inr_false, Fin.insertNth_apply_same]
        · rw [jumpEquiv_inr_same, Function.update_of_ne, Function.update_of_ne]
          · rfl
          · simp
          · cases β <;> simp
      · intro a'
        by_cases ha : a' = a
        · subst ha
          refine ⟨_, N.footEdge w (i, β), τ i, (p.succAbove a' : ℕ) + 1, 0, rfl, ?_, ?_,
            Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · rw [cfgKey_inr_false, Fin.insertNth_apply_succAbove, Function.update_self]
          · rw [jumpEquiv_inr_succAbove, Function.update_of_ne (by simp), Function.update_self]
            rfl
        · refine ⟨_, (μ a').1, (μ a').2, (p.succAbove a' : ℕ) + 1, (a' : ℕ) + 1, rfl, ?_, ?_,
            Or.inr (Or.inr ⟨a', ha, rfl, rfl, rfl⟩)⟩
          · rw [cfgKey_inr_false, Fin.insertNth_apply_succAbove, Function.update_of_ne ha]
          · rw [jumpEquiv_inr_succAbove, Function.update_of_ne (by simp),
              Function.update_of_ne (by simpa using ha)]
            rfl
    · -- the foot of a mark on `*`
      right
      refine ⟨rfl, ?_⟩
      refine Fin.succAboveCases p ?_ ?_ c
      · refine ⟨2 * (p : ℕ) + 1, 2 * (p : ℕ), rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
        rw [jumpEquiv_inr_same]
        exact Function.update_self _ _ _
      · intro a'
        refine ⟨2 * (p.succAbove a' : ℕ) + 1, 2 * (a' : ℕ) + 1, rfl, ?_, Or.inr ⟨a', rfl, rfl⟩⟩
        rw [jumpEquiv_inr_succAbove, Function.update_of_ne (by simp),
          Function.update_of_ne (by simp)]
        rfl


/-- **A chord becomes a mark.**  In a configuration, let the mark `a` take the place of the foot
`β` of the chord `i` of the word, on the same strand, and let this foot go to the place `2 p` on
`*`.  If no other mark stands at the height of the chord, the diagram is that of the
configuration without the chord `i`, in which the mark `a` stands at the former place of the
foot and the other foot of the chord is a new mark, the mark number `p`. -/
theorem jumpClass_eq_cfgClass {w : Fin (d + 1) → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin (d + 1) → ℝ} (hτ : Function.Injective τ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1))
    (hgen : ∀ a', a' ≠ a → (μ a').2 ≠ τ i)
    (hsite : N.strand (N.footEdge w (i, β)) = N.strand (μ a).1) :
    N.jumpClass w τ μ a (i, β) (2 * (p : ℕ)) =
      N.cfgClass (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
        (Fin.insertNth p (N.footEdge w (i, !β), τ i)
          (Function.update μ a (N.footEdge w (i, β), τ i))) := by
  unfold jumpClass cfgClass
  refine (keyedClass_reindex (starKinds m) ?_ (jumpEquiv i β p) (jumpEquiv_otherFoot i β p)
    ?_ ?_).symm
  · -- the feet of the diagram with the foot on `*` stand at different places
    refine (N.keyInj_cfg hw hτ μ).moved ?_ ?_ ?_
    · rw [cfgSite_inr_false, cfgSite_inl, hsite]
    · rw [cfgSite_inr_false]
      simp
    · rintro ⟨j | a', b⟩ hx
      · rw [cfgSite_inl] at hx
        exact absurd hx (by simp)
      · cases b
        · rw [cfgSite_inr_false] at hx
          exact absurd hx (by simp)
        · rw [cfgKey_inr_true]
          intro h
          have := starKey_injective h
          omega
  · -- the strands of the feet
    rintro ⟨j | c, b⟩
    · rw [jumpEquiv_inl, Function.update_of_ne (by simp [Fin.succAbove_ne])]
      rfl
    · cases b
      · refine Fin.succAboveCases p ?_ ?_ c
        · rw [jumpEquiv_inr_same, Function.update_of_ne (by cases β <;> simp), cfgSite_inr_false,
            Fin.insertNth_apply_same]
          rfl
        · intro a'
          rw [jumpEquiv_inr_succAbove, Function.update_of_ne (by simp), cfgSite_inr_false,
            cfgSite_inr_false, Fin.insertNth_apply_succAbove]
          by_cases ha : a' = a
          · rw [ha, Function.update_self, hsite]
          · rw [Function.update_of_ne ha]
      · refine Fin.succAboveCases p ?_ ?_ c
        · rw [jumpEquiv_inr_same]
          exact Function.update_self _ _ _
        · intro a'
          rw [jumpEquiv_inr_succAbove, Function.update_of_ne (by simp)]
          rfl
  · -- the comparisons of the places
    intro x y hs hk
    rcases jump_cases w τ μ a i β p x with
      ⟨s, e, h, ρ', ρ, hsx, hkx, hgx, hx⟩ | ⟨hsx, v', v, hkx, hgx, hx⟩
    · rcases jump_cases w τ μ a i β p y with
        ⟨s', e', h', σ', σ, hsy, hky, hgy, hy⟩ | ⟨hsy, u', u, hky, hgy, hy⟩
      · rw [hgx, hgy]
        rw [hkx, hky] at hk
        refine edgeKey_le_edgeKey_of hk fun _ hh hρ => ?_
        rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨a', ha', rfl, rfl, rfl⟩
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨a'', -, -, rfl, rfl⟩
          · omega
          · exact absurd hh (hgen a' ha')
          · have h1 := val_succAbove_eq p a'
            have h2 := val_succAbove_eq p a''
            split_ifs at h1 h2 <;> omega
      · rw [hsx, hsy] at hs
        exact absurd hs (by simp)
    · rcases jump_cases w τ μ a i β p y with
        ⟨s', e', h', σ', σ, hsy, hky, hgy, hy⟩ | ⟨hsy, u', u, hky, hgy, hy⟩
      · rw [hsx, hsy] at hs
        exact absurd hs (by simp)
      · rw [hgx, hgy, starKey_le_starKey]
        rw [hkx, hky, starKey_le_starKey] at hk
        rcases hx with ⟨rfl, rfl⟩ | ⟨a', rfl, rfl⟩
        · rcases hy with ⟨rfl, rfl⟩ | ⟨a'', rfl, rfl⟩
          · omega
          · have h2 := val_succAbove_eq p a''
            split_ifs at h2 <;> omega
        · rcases hy with ⟨rfl, rfl⟩ | ⟨a'', rfl, rfl⟩
          · have h1 := val_succAbove_eq p a'
            split_ifs at h1 <;> omega
          · have h1 := val_succAbove_eq p a'
            have h2 := val_succAbove_eq p a''
            split_ifs at h1 h2 <;> omega

end StringPicture

end Milnor

end Kontsevich

end
