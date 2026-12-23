import Canon.Topology.Knot.Polynomial.Existence.Values

/-!
# Crossing changes of oriented link codes and finite differences of skein values

Two oriented link codes are compared by a *correspondence of legs* (`LegIso`): a bijection of
their legs that keeps the edges, the cyclic order of the four legs at each crossing, the
orientation and the number of free circles. At a crossing such a correspondence turns the legs by
a multiple of a quarter turn. Where it turns them by a half turn or not at all, the over strand
stays over; where it turns them by a quarter turn, the over strand and the under strand are
exchanged, that is, the crossing is switched.

For a planar code `s`, a set `S` of `n` of its crossings and codes `t σ`, one for each subset `σ`
of `S`, that are `s` with exactly the crossings in `σ` switched, the alternating sum
`∑_{σ ⊆ S} (-1)^{|σ|} v (t σ)` of the skein value `v` is a multiple of `zⁿ`
(`Params.exists_sum_powerset_eq_pow_mul`): each switch costs one factor `z` by the skein relation.
For two crossings the alternating sum is `± z²` times the value of the code with both crossings
smoothed (`Params.value_sub_sub_add`).

With Conway's parameters the constant coefficient of the value of a code is `1` when the code has
one component and `0` otherwise (`coeff_zero_value_conwayParams`).
-/

namespace Khovanov.Code

open LinkCode

/-- A correspondence of the legs of two oriented codes that keeps the edges, the cyclic order of
the legs at each crossing, the orientation and the number of free circles. -/
structure LegIso (s t : OCode) where
  /-- The correspondence of the legs. -/
  L : s.Leg ≃ t.Leg
  α_eq : ∀ d, t.M.α (L d) = L (s.M.α d)
  rot : ∀ c i, L (c, i + 1) = ((L (c, i)).1, (L (c, i)).2 + 1)
  free_eq : s.M.free = t.M.free
  out_eq : ∀ d, t.o.out (L d) = s.o.out d

namespace LegIso

variable {s t u : OCode}

/-- The number of quarter turns by which the legs at the crossing `c` are turned. -/
def r (φ : LegIso s t) (c : s.M.C) : ZMod 4 := (φ.L (c, 0)).2

theorem L_apply (φ : LegIso s t) (c : s.M.C) (i : ZMod 4) :
    φ.L (c, i) = ((φ.L (c, 0)).1, i + φ.r c) :=
  legKey φ.L φ.rot c i

/-- The correspondence of the crossings. -/
def e (φ : LegIso s t) : s.M.C ≃ t.M.C where
  toFun c := (φ.L (c, 0)).1
  invFun c := (φ.L.symm (c, 0)).1
  left_inv c := by
    have h := φ.L_apply c (-(φ.r c))
    rw [neg_add_cancel] at h
    simp only [← h, Equiv.symm_apply_apply]
  right_inv c := by
    have h := φ.L_apply (φ.L.symm (c, 0)).1 (φ.L.symm (c, 0)).2
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at h
    exact (congrArg Prod.fst h).symm

theorem L_eq (φ : LegIso s t) (c : s.M.C) (i : ZMod 4) : φ.L (c, i) = (φ.e c, i + φ.r c) :=
  φ.L_apply c i

/-- The legs at `c` are turned by a half turn or not at all: the crossing is not switched. -/
def IsEven (φ : LegIso s t) (c : s.M.C) : Prop := φ.r c = 0 ∨ φ.r c = 2

/-- The identity correspondence. -/
def refl (s : OCode) : LegIso s s where
  L := Equiv.refl _
  α_eq _ := rfl
  rot _ _ := rfl
  free_eq := rfl
  out_eq _ := rfl

/-- The inverse correspondence. -/
def symm (φ : LegIso s t) : LegIso t s where
  L := φ.L.symm
  α_eq d := by rw [Equiv.eq_symm_apply, ← φ.α_eq, Equiv.apply_symm_apply]
  rot c i := by
    rw [Equiv.symm_apply_eq, φ.rot, Prod.mk.eta, Equiv.apply_symm_apply]
  free_eq := φ.free_eq.symm
  out_eq d := by rw [← φ.out_eq, Equiv.apply_symm_apply]

/-- The composite correspondence. -/
def trans (φ : LegIso s t) (ψ : LegIso t u) : LegIso s u where
  L := φ.L.trans ψ.L
  α_eq d := by simp only [Equiv.trans_apply]; rw [ψ.α_eq, φ.α_eq]
  rot c i := by simp only [Equiv.trans_apply]; rw [φ.rot, ψ.rot]
  free_eq := φ.free_eq.trans ψ.free_eq
  out_eq d := by simp only [Equiv.trans_apply]; rw [ψ.out_eq, φ.out_eq]

theorem refl_e (s : OCode) (c : s.M.C) : (refl s).e c = c := rfl

theorem refl_isEven (s : OCode) (c : s.M.C) : (refl s).IsEven c := Or.inl rfl

theorem symm_e (φ : LegIso s t) (c : s.M.C) : φ.symm.e (φ.e c) = c := φ.e.symm_apply_apply c

theorem symm_r (φ : LegIso s t) (c : s.M.C) : φ.symm.r (φ.e c) = -φ.r c := by
  have h := φ.L_eq c (-(φ.r c))
  rw [neg_add_cancel] at h
  show (φ.L.symm (φ.e c, 0)).2 = _
  rw [← h, Equiv.symm_apply_apply]

theorem trans_e (φ : LegIso s t) (ψ : LegIso t u) (c : s.M.C) :
    (φ.trans ψ).e c = ψ.e (φ.e c) := by
  show (ψ.L (φ.L (c, 0))).1 = _
  rw [φ.L_eq, ψ.L_eq]

theorem trans_r (φ : LegIso s t) (ψ : LegIso t u) (c : s.M.C) :
    (φ.trans ψ).r c = φ.r c + ψ.r (φ.e c) := by
  show (ψ.L (φ.L (c, 0))).2 = _
  rw [φ.L_eq, ψ.L_eq, zero_add]

theorem symm_isEven (φ : LegIso s t) (c : s.M.C) : φ.symm.IsEven (φ.e c) ↔ φ.IsEven c := by
  have key : ∀ a : ZMod 4, (-a = 0 ∨ -a = 2) ↔ (a = 0 ∨ a = 2) := by decide
  unfold IsEven
  rw [symm_r]
  exact key _

theorem trans_isEven (φ : LegIso s t) (ψ : LegIso t u) (c : s.M.C) :
    (φ.trans ψ).IsEven c ↔ (φ.IsEven c ↔ ψ.IsEven (φ.e c)) := by
  have key : ∀ a b : ZMod 4, (a + b = 0 ∨ a + b = 2) ↔ ((a = 0 ∨ a = 2) ↔ (b = 0 ∨ b = 2)) := by
    decide
  unfold IsEven
  rw [trans_r]
  exact key _ _

/-- A correspondence that switches no crossing is an oriented isomorphism. -/
def toOIso (φ : LegIso s t) (h : ∀ c, φ.IsEven c) : OIso s.o t.o :=
  OIso.ofLegEquiv φ.L φ.α_eq φ.rot h φ.free_eq φ.out_eq

theorem planar (φ : LegIso s t) (h : s.M.Planar) : t.M.Planar :=
  planar_of_legEquiv φ.L φ.α_eq φ.rot h

/-- The crossing change at `c`, as a correspondence of legs. -/
def switch (s : OCode) (c : s.M.C) : LegIso s (s.switch c) where
  L := s.M.turnEquiv c 1
  α_eq := s.M.switch_α_turn c
  rot := s.M.turn_rot c 1
  free_eq := rfl
  out_eq d := by
    change s.o.out (s.M.turn c (-1) (s.M.turn c 1 d)) = _
    rw [turn_neg_turn]

theorem switch_e (s : OCode) (c x : s.M.C) : (switch s c).e x = x :=
  s.M.turn_fst c 1 (x, 0)

theorem switch_isEven (s : OCode) (c x : s.M.C) : (switch s c).IsEven x ↔ x ≠ c := by
  have h : (switch s c).r x = 0 + if x = c then 1 else 0 :=
    congrArg Prod.snd (s.M.turn_eq c 1 (x, 0))
  unfold IsEven
  rw [h]
  by_cases hx : x = c
  · simp only [hx, if_true, ne_eq, not_true_eq_false, iff_false]
    decide
  · simp only [hx, if_false, ne_eq, not_false_eq_true, iff_true]
    decide

/-- A crossing that is not switched keeps its sign. -/
theorem sign_eq (φ : LegIso s t) (c : s.M.C) (h : φ.IsEven c) : t.sign (φ.e c) = s.sign c := by
  have hj : ∀ j, t.o.out (φ.e c, j) = s.o.out (c, j - φ.r c) := fun j => by
    have := φ.out_eq (c, j - φ.r c)
    rwa [φ.L_eq, sub_add_cancel] at this
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  set a := s.o.out (c, 0) with ha
  set b := s.o.out (c, 1) with hb
  have hF : ∀ j, s.o.out (c, j) = crossF a b j := by
    intro j; fin_cases j
    · exact ha.symm
    · exact hb.symm
    · exact h2
    · exact h3
  unfold OCode.sign LinkCode.sign
  simp only [hj, hF]
  have key : ∀ (a b : Bool) (r : ZMod 4), (r = 0 ∨ r = 2) →
      (if crossF a b ((if crossF a b (0 - r) = true then 3 else 1) - r) = true then 1 else -1
        : ℤˣ) = if crossF a b (if crossF a b 0 = true then 3 else 1) = true then 1 else -1 := by
    decide
  exact key a b _ h

/-- A correspondence of legs passes to the oriented smoothings at a crossing that it does not
switch; the other crossings are switched or not as before. -/
theorem exists_smooth (φ : LegIso s t) (c : s.M.C) (h : φ.IsEven c) :
    ∃ ψ : LegIso (s.smooth c) (t.smooth (φ.e c)), ∀ x, ψ.IsEven x ↔ φ.IsEven x.1 := by
  have hL : ∀ d, (φ.L d).1 = φ.e d.1 := fun d => by
    obtain ⟨x, i⟩ := d
    rw [φ.L_eq]
  have hS : ∀ c', φ.e c' ∈ ({φ.e c} : Finset t.M.C) ↔ c' ∈ ({c} : Finset s.M.C) := by simp
  have key : ∀ (b b' : Bool), b = b' → ∀ h₁ h₂, ∃ ψ : LegIso
      ⟨s.M.splice {c} (fun d => (d.1, smoothConn b d.2)),
        s.o.splice {c} (fun d => (d.1, smoothConn b d.2)) h₁⟩
      ⟨t.M.splice {φ.e c} (fun d => (d.1, smoothConn b' d.2)),
        t.o.splice {φ.e c} (fun d => (d.1, smoothConn b' d.2)) h₂⟩,
      ∀ x, ψ.IsEven x ↔ φ.IsEven x.1 := by
    rintro b _ rfl h₁ h₂
    have hconn : ∀ d, t.M.effConn {φ.e c} (fun d => (d.1, smoothConn b d.2)) (φ.L d) =
        φ.L (s.M.effConn {c} (fun d => (d.1, smoothConn b d.2)) d) := by
      rintro ⟨x, i⟩
      by_cases hx : x = c
      · subst hx
        rw [effConn_of_mem _ _ _ (t.M.connOK_smooth (φ.e x) b) _
            (by rw [φ.L_eq]; exact Finset.mem_singleton_self _),
          effConn_of_mem _ _ _ (s.M.connOK_smooth x b) _ (Finset.mem_singleton_self _)]
        simp only [φ.L_eq]
        rw [Params.P2.smoothConn_add b i _ h]
      · rw [effConn_of_not_mem _ _ _ _ (by rw [φ.L_eq]; simpa using hx),
          effConn_of_not_mem _ _ _ _ (by simpa using hx)]
    exact ⟨
      { L := spliceLeg φ.e φ.L hL hS _ _
        α_eq := splice_α_conj φ.e φ.L hL φ.α_eq hS hconn
        rot := fun x i =>
          Prod.ext (Subtype.ext (by simp [spliceLeg, φ.rot])) (by simp [spliceLeg, φ.rot])
        free_eq := by
          show (s.M.splice {c} _).free = (t.M.splice {φ.e c} _).free
          simp only [splice]
          rw [φ.free_eq, loopOrbits_conj φ.e φ.L hL φ.α_eq hS hconn]
        out_eq := fun d => φ.out_eq (d.1.1, d.2) },
      fun x => Iff.rfl⟩
  refine key _ _ ?_ (Params.P2.smooth_out_ok s.M s.o c) (Params.P2.smooth_out_ok t.M t.o (φ.e c))
  have := φ.sign_eq c h
  change t.M.sign t.o (φ.e c) = s.M.sign s.o c at this
  rw [this]

end LegIso

namespace Params

open OCode

variable {R : Type*} [CommRing R] (P : Params R)

/-- The skein relation between two codes that differ by the switch of one crossing: if `t₁` is
`s` with some crossings switched but not `c`, and `t₂` is `s` with the same crossings and `c`
switched, the values of `t₁` and `t₂` differ by `± z` times the value of `t₁` smoothed at `c`. -/
theorem value_eq_value_add {s t₁ t₂ : OCode} (hs : s.M.Planar) (φ₁ : LegIso s t₁)
    (φ₂ : LegIso s t₂) (c : s.M.C) (h₁ : φ₁.IsEven c) (h₂ : ¬ φ₂.IsEven c)
    (h : ∀ x, x ≠ c → (φ₁.IsEven x ↔ φ₂.IsEven x)) :
    P.value t₁ = P.value t₂ + (s.sign c : ℤ) * P.z * P.value (t₁.smooth (φ₁.e c)) := by
  have ht₁ := φ₁.planar hs
  have ht₂ := φ₂.planar hs
  have hχ : ∀ y, ((φ₂.symm.trans φ₁).trans (LegIso.switch t₁ (φ₁.e c))).IsEven y := by
    intro y
    obtain ⟨x, rfl⟩ := φ₂.e.surjective y
    rw [LegIso.trans_isEven, LegIso.trans_isEven, LegIso.symm_isEven, LegIso.trans_e,
      LegIso.symm_e, LegIso.switch_isEven]
    by_cases hx : x = c
    · subst hx
      simp [h₁, h₂]
    · simp [h x hx, hx]
  rw [P.value_skein t₁ ht₁ (φ₁.e c), φ₁.sign_eq c h₁,
    P.value_oiso P.ih_all t₂ _ ht₂ (planar_switch t₁ (φ₁.e c) ht₁) (LegIso.toOIso _ hχ)]

/-- **Finite differences of a skein value.** Let `s` be a planar code, `S` a set of `n` of its
crossings, and `w σ`, for each subset `σ` of `S`, the value of a code that is `s` with exactly
the crossings in `σ` switched. Then `∑_{σ ⊆ S} (-1)^{|σ|} w σ` is a multiple of `zⁿ`. -/
theorem exists_sum_powerset_eq_pow_mul : ∀ (n : ℕ) (s : OCode), s.M.Planar →
    ∀ (S : Finset s.M.C), S.card = n → ∀ w : Finset s.M.C → R,
      (∀ σ ⊆ S, ∃ (t : OCode) (φ : LegIso s t), (∀ x, φ.IsEven x ↔ x ∉ σ) ∧ w σ = P.value t) →
        ∃ r : R, ∑ σ ∈ S.powerset, (-1 : ℤ) ^ σ.card • w σ = P.z ^ n * r := by
  intro n
  induction n with
  | zero =>
    intro s _ S hS w _
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨w ∅, by simp⟩
  | succ n ih =>
    intro s hs S hS w H
    obtain ⟨c, hc⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hcS : c ∉ S.erase c := Finset.notMem_erase c S
    have hcard : (S.erase c).card = n := by rw [Finset.card_erase_of_mem hc, hS]; rfl
    have hsub : ∀ σ ∈ (S.erase c).powerset, σ ⊆ S ∧ insert c σ ⊆ S ∧ c ∉ σ := fun σ hσ => by
      rw [Finset.mem_powerset] at hσ
      exact ⟨hσ.trans (Finset.erase_subset c S),
        Finset.insert_subset hc (hσ.trans (Finset.erase_subset c S)), fun h => hcS (hσ h)⟩
    choose t φ hφ hw using H
    -- the crossings other than `c` are the crossings of the code smoothed at `c`
    have hp : ∀ σ : Finset s.M.C, c ∉ σ → ∀ x ∈ σ, x ∉ ({c} : Finset s.M.C) :=
      fun σ hσ x hx h => hσ (by rwa [Finset.mem_singleton.1 h] at hx)
    have hup : ∀ τ : Finset {x // x ∉ ({c} : Finset s.M.C)},
        τ ⊆ (S.erase c).subtype (fun x => x ∉ ({c} : Finset s.M.C)) →
          τ.map (Function.Embedding.subtype _) ⊆ S := fun τ hτ x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_of_mem_erase (Finset.mem_subtype.1 (hτ hy))
    have hcup : ∀ τ : Finset {x // x ∉ ({c} : Finset s.M.C)},
        c ∉ τ.map (Function.Embedding.subtype _) := fun τ hx => by
      obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hx
      exact y.2 (Finset.mem_singleton.2 hy)
    obtain ⟨w', hw'⟩ : ∃ w' : Finset {x // x ∉ ({c} : Finset s.M.C)} → R,
        ∀ (τ : Finset {x // x ∉ ({c} : Finset s.M.C)})
          (hτ : τ ⊆ (S.erase c).subtype (fun x => x ∉ ({c} : Finset s.M.C))),
          w' τ = P.value ((t _ (hup τ hτ)).smooth ((φ _ (hup τ hτ)).e c)) :=
      ⟨fun τ => if hτ : τ ⊆ (S.erase c).subtype (fun x => x ∉ ({c} : Finset s.M.C)) then
        P.value ((t _ (hup τ hτ)).smooth ((φ _ (hup τ hτ)).e c)) else 0, fun τ hτ => dif_pos hτ⟩
    obtain ⟨r, hr⟩ := ih (s.smooth c) (planar_smooth s c hs)
      ((S.erase c).subtype (fun x => x ∉ ({c} : Finset s.M.C)))
      (by
        show (Finset.subtype (fun x => x ∉ ({c} : Finset s.M.C)) (S.erase c)).card = n
        rw [Finset.card_subtype, Finset.filter_true_of_mem (hp _ hcS), hcard])
      w' (fun τ hτ => by
        obtain ⟨ψ, hψ⟩ := (φ _ (hup τ hτ)).exists_smooth c ((hφ _ (hup τ hτ) c).2 (hcup τ))
        refine ⟨_, ψ, fun x => ?_, hw' τ hτ⟩
        rw [hψ, hφ]
        exact not_congr (Finset.mem_map' (Function.Embedding.subtype _)))
    have hr' : ∑ τ ∈ ((S.erase c).subtype (fun x => x ∉ ({c} : Finset s.M.C))).powerset,
        (-1 : ℤ) ^ τ.card • w' τ = P.z ^ n * r := hr
    refine ⟨(s.sign c : ℤ) * r, ?_⟩
    have hstep : ∀ σ ∈ (S.erase c).powerset, w σ - w (insert c σ) =
        (s.sign c : ℤ) * P.z * w' (σ.subtype (fun x => x ∉ ({c} : Finset s.M.C))) := by
      intro σ hσ
      obtain ⟨h1, h2, h3⟩ := hsub σ hσ
      have key := P.value_eq_value_add hs (φ σ h1) (φ (insert c σ) h2) c ((hφ σ h1 c).2 h3)
        (fun h => (hφ (insert c σ) h2 c).1 h (Finset.mem_insert_self c σ))
        (fun x hx => by
          rw [hφ, hφ, Finset.mem_insert, not_or]
          exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩)
      have hval : ∀ (ρ : Finset s.M.C) (h' : ρ ⊆ S), ρ = σ →
          P.value ((t ρ h').smooth ((φ ρ h').e c)) =
            P.value ((t σ h1).smooth ((φ σ h1).e c)) := by
        rintro ρ h' rfl
        rfl
      rw [hw σ h1, hw (insert c σ) h2, key,
        hw' _ (Finset.subtype_mono (Finset.mem_powerset.1 hσ)),
        hval ((σ.subtype (fun x => x ∉ ({c} : Finset s.M.C))).map (Function.Embedding.subtype _)) _
          (by rw [Finset.subtype_map, Finset.filter_true_of_mem (hp σ h3)])]
      ring
    have hbij : ∑ σ ∈ (S.erase c).powerset,
        (-1 : ℤ) ^ σ.card • w' (σ.subtype (fun x => x ∉ ({c} : Finset s.M.C))) =
        ∑ τ ∈ ((S.erase c).subtype (fun x => x ∉ ({c} : Finset s.M.C))).powerset,
          (-1 : ℤ) ^ τ.card • w' τ := by
      refine Finset.sum_nbij' (fun σ => σ.subtype (fun x => x ∉ ({c} : Finset s.M.C)))
        (fun τ => τ.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        exact Finset.mem_powerset.2 (Finset.subtype_mono (Finset.mem_powerset.1 hσ))
      · intro τ hτ
        rw [Finset.mem_powerset] at hτ ⊢
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        exact Finset.mem_subtype.1 (hτ hy)
      · intro σ hσ
        show (σ.subtype _).map (Function.Embedding.subtype _) = σ
        rw [Finset.subtype_map, Finset.filter_true_of_mem (hp σ (hsub σ hσ).2.2)]
      · intro τ _
        ext x
        rw [Finset.mem_subtype]
        exact Finset.mem_map' (Function.Embedding.subtype _)
      · intro σ hσ
        rw [Finset.card_subtype, Finset.filter_true_of_mem (hp σ (hsub σ hσ).2.2)]
    have hins : ∑ σ ∈ (S.erase c).powerset, (-1 : ℤ) ^ (insert c σ).card • w (insert c σ) =
        ∑ σ ∈ (S.erase c).powerset, -((-1 : ℤ) ^ σ.card • w (insert c σ)) :=
      Finset.sum_congr rfl fun σ hσ => by
        rw [Finset.card_insert_of_notMem (hsub σ hσ).2.2, pow_succ, mul_neg_one, neg_smul]
    have hterm : ∀ σ ∈ (S.erase c).powerset,
        (-1 : ℤ) ^ σ.card • w σ + -((-1 : ℤ) ^ σ.card • w (insert c σ)) =
          (s.sign c : ℤ) * P.z *
            ((-1 : ℤ) ^ σ.card • w' (σ.subtype (fun x => x ∉ ({c} : Finset s.M.C)))) := by
      intro σ hσ
      rw [← sub_eq_add_neg, ← smul_sub, hstep σ hσ, mul_smul_comm]
    rw [← Finset.insert_erase hc, Finset.sum_powerset_insert hcS, hins,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbij, hr']
    ring

/-- The alternating sum of a skein value over the four ways of switching two crossings `a`, `b`
of a planar code is `± z²` times the value of the code smoothed at both. -/
theorem value_sub_sub_add {s ta tb tab : OCode} (hs : s.M.Planar) {a : s.M.C}
    (b : (s.smooth a).M.C) (φa : LegIso s ta) (φb : LegIso s tb) (φab : LegIso s tab)
    (ha : ∀ x, φa.IsEven x ↔ x ≠ a) (hb : ∀ x, φb.IsEven x ↔ x ≠ b.1)
    (hab : ∀ x, φab.IsEven x ↔ x ≠ a ∧ x ≠ b.1) :
    P.value s - P.value ta - P.value tb + P.value tab =
      (s.sign a : ℤ) * (s.sign b.1 : ℤ) * P.z ^ 2 * P.value ((s.smooth a).smooth b) := by
  have hba : a ≠ b.1 := fun h => b.2 (by rw [← h]; exact Finset.mem_singleton_self _)
  have h1 : P.value s = P.value ta + (s.sign a : ℤ) * P.z * P.value (s.smooth a) :=
    P.value_eq_value_add hs (LegIso.refl s) φa a (LegIso.refl_isEven s a)
      (fun h => (ha a).1 h rfl) (fun x hx => by simp [LegIso.refl_isEven, ha, hx])
  have h2 := P.value_eq_value_add hs φb φab a ((hb a).2 hba)
    (fun h => ((hab a).1 h).1 rfl) (fun x hx => by simp [hb, hab, hx])
  obtain ⟨ψ, hψ⟩ := φb.exists_smooth a ((hb a).2 hba)
  have h3 : P.value (s.smooth a) = P.value (tb.smooth (φb.e a)) +
      (s.sign b.1 : ℤ) * P.z * P.value ((s.smooth a).smooth b) :=
    P.value_eq_value_add (planar_smooth s a hs) (LegIso.refl (s.smooth a)) ψ b
      (LegIso.refl_isEven _ _) (fun h => ((hb b.1).1 ((hψ b).1 h)) rfl)
      (fun x hx => by
        rw [hψ, hb]
        simp only [LegIso.refl_isEven, true_iff]
        exact fun h => hx (Subtype.ext h))
  rw [h1, h2, h3]
  ring

end Params

open Polynomial in
/-- With Conway's parameters the constant coefficient of the value of a code is `1` if the code
has one component (or none) and `0` otherwise. -/
theorem coeff_zero_value_conwayParams (s : OCode) :
    ((conwayParams (Polynomial ℤ) X).value s).coeff 0 = 0 ^ (s.ncomp - 1) := by
  have hst : ∀ t : OCode, ((conwayParams (Polynomial ℤ) X).stacked t).coeff 0 =
      0 ^ (t.ncomp - 1) := fun t => by
    simp only [Params.stacked, conwayParams, one_zpow, Units.val_one, one_mul]
    cases t.ncomp - 1 <;> simp
  have key : ∀ (L : OCode → Polynomial ℤ) (k : ℕ) (t : OCode) (b : t.Starts),
      ((conwayParams (Polynomial ℤ) X).valueAtN L t b k).coeff 0 = 0 ^ (t.ncomp - 1) := by
    intro L k
    induction k with
    | zero => intro t b; exact hst t
    | succ k ih =>
      intro t b
      rw [Params.valueAtN.eq_2]
      cases hg : t.firstBad b with
      | none => exact hst t
      | some g =>
        simp only
        rw [coeff_add, ih, Params.P5B.ncomp_switch]
        simp [conwayParams, mul_assoc]
  rw [Params.value_eq_std]
  exact key _ _ _ _

end Khovanov.Code
