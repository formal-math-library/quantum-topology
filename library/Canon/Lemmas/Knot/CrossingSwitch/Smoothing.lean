import Canon.Lemmas.Knot.CrossingSwitch.Diagram

/-!
# The code of a knot diagram smoothed at two crossings

The strands of the oriented code of a plane diagram are the components of the diagram: the
incoming leg of a pass is followed by the incoming leg of the next pass of its component
(`next_inLeg`), and any two passes of a component are joined by the successor
(`exists_succ_pow_eq`). The code of a knot diagram with a crossing has therefore one component
(`ncomp_ocode`).

Let `p₁`, `p₂`, `p₃`, `p₄` be four consecutive passes of a knot diagram `D`, the first and the
last at one crossing and the other two at two further crossings. Smoothing the crossing of `p₁`
separates the strand through `p₂` and `p₃` from the rest, so the crossing of `p₂` joins two
components of the smoothed code, and the code smoothed at both crossings has again one component
(`ncomp_smooth_smooth`). The coefficient of `X²` of the alternating sum of the Conway skein
values over the four ways of switching the two crossings is then the product of their signs
(`coeff_two_value_sub_sub_add_of_lt`).
-/

open Set

namespace Khovanov.PlaneDiagram

open Code LinkCode Params

variable {D : PlaneDiagram}

/-- The leg of the code of `D` along which the pass `p` enters its crossing. -/
noncomputable def inLeg (p : Pass D) : (ocode D).Leg := (legEquiv D).symm (p, false)

theorem legEquiv_inLeg (p : Pass D) : legEquiv D (inLeg p) = (p, false) :=
  (legEquiv D).apply_symm_apply _

theorem inLeg_fst (p : Pass D) : (inLeg p).1 = p.cross := rfl

theorem inLeg_injective : Function.Injective (inLeg : Pass D → (ocode D).Leg) := fun p q h => by
  have := congrArg (legEquiv D) h
  exact congrArg Prod.fst (((legEquiv_inLeg p).symm.trans this).trans (legEquiv_inLeg q))

theorem inc_inLeg (p : Pass D) : (ocode D).Inc (inLeg p) :=
  congrArg Prod.snd (legEquiv_inLeg p)

/-- Every incoming leg is the leg of a pass. -/
theorem eq_inLeg_of_inc {d : (ocode D).Leg} (hd : (ocode D).Inc d) :
    d = inLeg (legEquiv D d).1 :=
  (legEquiv D).eq_symm_apply.2 (Prod.ext rfl hd)

theorem legEquiv_add_two (x : D.crossings) (k : ZMod 4) :
    legEquiv D (x, k + 2) = ((legEquiv D (x, k)).1, !(legEquiv D (x, k)).2) := by
  show leg x (k + 2) = ((leg x k).1, !(leg x k).2)
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
    simp [show (1 : ZMod 4) + 2 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
      show (3 : ZMod 4) + 2 = 1 by decide]

/-- The incoming leg of a pass is followed, along the strand, by the incoming leg of the next
pass of the component. -/
theorem next_inLeg (p : Pass D) : (ocode D).next (inLeg p) = inLeg (succ D p) := by
  have h0 : legEquiv D ((inLeg p).1, (inLeg p).2) = (p, false) := legEquiv_inLeg p
  have h1 : legEquiv D ((inLeg p).1, (inLeg p).2 + 2) = (p, true) :=
    (legEquiv_add_two _ _).trans (by rw [h0]; rfl)
  show (legEquiv D).symm (germα (legEquiv D ((inLeg p).1, (inLeg p).2 + 2))) = _
  exact congrArg (legEquiv D).symm ((congrArg germα h1).trans (by simp [germα]))

theorem next_pow_inLeg (p : Pass D) (k : ℕ) :
    ((ocode D).next ^ k) (inLeg p) = inLeg ((succ D ^ k) p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    exact next_inLeg _

theorem underIn_ocode (x : D.crossings) : (ocode D).underIn x = inLeg (underPass x) := by
  have h : (ocode D).o.out (x, 0) = false := congrArg Prod.snd (leg_zero x)
  have h' : (ocode D).underIn x = (x, 0) := by
    unfold OCode.underIn
    rw [h]
    rfl
  rw [h']
  exact (legEquiv D).eq_symm_apply.2 (leg_zero x)

theorem overIn_ocode (x : D.crossings) : (ocode D).overIn x = inLeg (overPass x) := by
  have h : (ocode D).o.out (x, 1) = decide (ε x = 1) := congrArg Prod.snd (leg_one x)
  by_cases hε : ε x = 1
  · have h' : (ocode D).overIn x = (x, 3) := by
      unfold OCode.overIn
      rw [h, decide_eq_true hε]
      rfl
    rw [h']
    exact (legEquiv D).eq_symm_apply.2 ((leg_three x).trans (by simp [hε]))
  · have h' : (ocode D).overIn x = (x, 1) := by
      unfold OCode.overIn
      rw [h, decide_eq_false hε]
      rfl
    rw [h']
    exact (legEquiv D).eq_symm_apply.2 ((leg_one x).trans (by simp [hε]))

/-- Any two passes of one component are joined by the successor. -/
theorem exists_succ_pow_eq {p q : Pass D} (h : q.comp = p.comp) :
    ∃ k : ℕ, (succ D ^ k) p = q := by
  classical
  by_contra hno
  have hcomp : ∀ k : ℕ, ((succ D ^ k) p).comp = p.comp := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, succ_comp, ih]
  obtain ⟨r, hr, hmin⟩ := (Finset.univ.filter fun r : Pass D =>
    ∃ k : ℕ, (succ D ^ k) p = r).exists_min_image (fun r => gap r q)
      ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩⟩
  obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hr).2
  have hqr : q.comp = ((succ D ^ k) p).comp := h.trans (hcomp k).symm
  have h1 : gap ((succ D ^ k) p) ((succ D ^ (k + 1)) p) ≤ gap ((succ D ^ k) p) q := by
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (eq_succ_iff_min.1 rfl).2 q hqr
  have hlt : gap ((succ D ^ k) p) ((succ D ^ (k + 1)) p) < gap ((succ D ^ k) p) q :=
    lt_of_le_of_ne h1 fun e => hno ⟨k + 1, eq_of_gap_eq ((hcomp (k + 1)).trans h.symm) e⟩
  have hg : ((succ D ^ k) p).t + gap ((succ D ^ k) p) q -
      (((succ D ^ k) p).t + gap ((succ D ^ k) p) ((succ D ^ (k + 1)) p)) =
        gap ((succ D ^ (k + 1)) p) q :=
    gap_of_lifts (fract_add_gap (fract_t _)) (fract_add_gap (fract_t _)) (by linarith)
      (by linarith [gap_le_one ((succ D ^ k) p) q,
        gap_pos ((succ D ^ k) p) ((succ D ^ (k + 1)) p)])
  have := hmin ((succ D ^ (k + 1)) p) (Finset.mem_filter.2 ⟨Finset.mem_univ _, k + 1, rfl⟩)
  linarith [gap_pos ((succ D ^ k) p) ((succ D ^ (k + 1)) p)]

/-- The code of a knot diagram with a crossing has one component. -/
theorem ncomp_ocode (hn : D.n = 1) (p : Pass D) : (ocode D).ncomp = 1 := by
  have : Subsingleton (Fin D.n) := by rw [hn]; infer_instance
  have hfree : (ocode D).M.free = 0 := by
    show freeCount D = 0
    unfold freeCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ hi => hi p (Subsingleton.elim _ _)
  have hv : (ocode D).Valid [inLeg p] := by
    refine ⟨fun d hd => ?_, List.pairwise_singleton _ _,
      fun d hd => ⟨inLeg p, List.mem_singleton_self _, ?_⟩⟩
    · rw [List.mem_singleton.1 hd]
      exact inc_inLeg p
    · obtain ⟨k, hk⟩ := exists_succ_pow_eq (p := p) (q := (legEquiv D d).1)
        (Subsingleton.elim _ _)
      rw [eq_inLeg_of_inc hd, ← hk, ← next_pow_inLeg]
      exact (U0.sameCycle_iff_pow _ _).2 ⟨k, rfl⟩
  rw [OCode.ncomp, U2.ncycles_valid _ _ hv, hfree]
  rfl

theorem tau_inLeg_underPass (x : D.crossings) :
    U0.tau (ocode D) x (inLeg (underPass x)) = inLeg (overPass x) := by
  have h := (U0.tau_local (ocode D) x).1
  rwa [underIn_ocode, overIn_ocode] at h

theorem tau_inLeg_overPass (x : D.crossings) :
    U0.tau (ocode D) x (inLeg (overPass x)) = inLeg (underPass x) := by
  have h := (U0.tau_local (ocode D) x).2.1
  rwa [underIn_ocode, overIn_ocode] at h

/-- The exchange of the two strands at a crossing exchanges the incoming legs of its two
passes. -/
theorem tau_inLeg (p : Pass D) :
    U0.tau (ocode D) p.cross (inLeg p) = inLeg (partner D p) := by
  cases ho : p.over
  · have e := eq_underPass ho
    have e' : partner D p = overPass p.cross := by
      conv_lhs => rw [e]
      exact partner_partner _
    calc U0.tau (ocode D) p.cross (inLeg p)
        = U0.tau (ocode D) p.cross (inLeg (underPass p.cross)) := by rw [← e]
      _ = inLeg (overPass p.cross) := tau_inLeg_underPass _
      _ = inLeg (partner D p) := by rw [e']
  · have e := eq_overPass ho
    have e' : partner D p = underPass p.cross := by
      conv_lhs => rw [e]
      rfl
    calc U0.tau (ocode D) p.cross (inLeg p)
        = U0.tau (ocode D) p.cross (inLeg (overPass p.cross)) := by rw [← e]
      _ = inLeg (underPass p.cross) := tau_inLeg_overPass _
      _ = inLeg (partner D p) := by rw [e']

/-- Away from the smoothed crossing the strand goes on to the next pass. -/
theorem sig_inLeg_of_ne {x : D.crossings} {p : Pass D} (h : p.cross ≠ x) :
    U0.sig (ocode D) x (inLeg p) = inLeg (succ D p) :=
  (U0.sig_ne (ocode D) x (inLeg p) h).trans (next_inLeg p)

/-- At the smoothed crossing the strand goes on to the pass after the other pass of the
crossing. -/
theorem sig_inLeg (p : Pass D) :
    U0.sig (ocode D) p.cross (inLeg p) = inLeg (succ D (partner D p)) := by
  show (ocode D).next (U0.tau (ocode D) p.cross (inLeg p)) = _
  rw [tau_inLeg, next_inLeg]

section FourPasses

variable {p₁ p₂ p₃ p₄ : Pass D} (h₁₂ : succ D p₁ = p₂) (h₂₃ : succ D p₂ = p₃)
  (h₃₄ : succ D p₃ = p₄) (h₄₁ : p₄.cross = p₁.cross) (hne : p₄ ≠ p₁)
  (h₂ : p₂.cross ≠ p₁.cross) (h₃ : p₃.cross ≠ p₁.cross) (h₃₂ : p₃.cross ≠ p₂.cross)

include h₁₂ h₂₃ h₃₄ h₄₁ hne h₂ h₃ h₃₂

/-- Let `p₁`, `p₂`, `p₃`, `p₄` be consecutive passes, the first and the last at one crossing and
the other two at two further crossings. In the code smoothed at the crossing of `p₁` the two
passes of the crossing of `p₂` lie on different components. -/
theorem not_self_smooth (b : ((ocode D).smooth p₁.cross).M.C) (hb : b.1 = p₂.cross) :
    ¬ ((ocode D).smooth p₁.cross).Self b := by
  intro hself
  have hself := (U0.self_smooth (ocode D) p₁.cross b).1 hself
  rw [(congrArg (ocode D).underIn hb).trans (underIn_ocode _),
    (congrArg (ocode D).overIn hb).trans (overIn_ocode _)] at hself
  have e₂ : U0.sig (ocode D) p₁.cross (inLeg p₂) = inLeg p₃ :=
    (sig_inLeg_of_ne h₂).trans (congrArg inLeg h₂₃)
  have e₃ : U0.sig (ocode D) p₁.cross (inLeg p₃) = inLeg p₄ :=
    (sig_inLeg_of_ne h₃).trans (congrArg inLeg h₃₄)
  have e₄ : U0.sig (ocode D) p₁.cross (inLeg p₄) = inLeg p₂ := by
    have hp : partner D p₄ = p₁ := (eq_partner_of_cross_eq h₄₁.symm hne.symm).symm
    have h := sig_inLeg p₄
    rw [hp, h₁₂] at h
    rw [← h₄₁]
    exact h
  have closed : ∀ k : ℕ, (U0.sig (ocode D) p₁.cross ^ k) (inLeg p₂) = inLeg p₂ ∨
      (U0.sig (ocode D) p₁.cross ^ k) (inLeg p₂) = inLeg p₃ ∨
      (U0.sig (ocode D) p₁.cross ^ k) (inLeg p₂) = inLeg p₄ := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h | h <;> rw [h]
      · exact Or.inr (Or.inl e₂)
      · exact Or.inr (Or.inr e₃)
      · exact Or.inl e₄
  have hq : ∀ k : ℕ, (U0.sig (ocode D) p₁.cross ^ k) (inLeg p₂) ≠ inLeg (partner D p₂) := by
    intro k hk
    rcases closed k with h | h | h
    · exact partner_ne p₂ (inLeg_injective (hk.symm.trans h))
    · have := inLeg_injective (hk.symm.trans h)
      exact h₃₂ (by rw [← this, cross_partner])
    · have := inLeg_injective (hk.symm.trans h)
      exact h₂ (by rw [← cross_partner p₂, this, h₄₁])
  cases ho : p₂.over
  · have e := eq_underPass ho
    have e' : overPass p₂.cross = partner D p₂ := by
      conv_rhs => rw [e]
      exact (partner_partner _).symm
    rw [← e, e'] at hself
    obtain ⟨k, hk⟩ := hself.exists_nat_pow_eq
    exact hq k hk
  · have e := eq_overPass ho
    have e' : underPass p₂.cross = partner D p₂ := by
      conv_rhs => rw [e]
      rfl
    rw [← e, e'] at hself
    obtain ⟨k, hk⟩ := hself.symm.exists_nat_pow_eq
    exact hq k hk

/-- Let `p₁`, `p₂`, `p₃`, `p₄` be consecutive passes of a knot diagram, the first and the last at
one crossing `a` and the other two at two further crossings. The code smoothed at `a` and at the
crossing of `p₂` has one component. -/
theorem ncomp_smooth_smooth (hn : D.n = 1) {a : D.crossings} (ha : p₁.cross = a)
    (b : ((ocode D).smooth a).M.C) (hb : b.1 = p₂.cross) :
    (((ocode D).smooth a).smooth b).ncomp = 1 := by
  subst ha
  have h1 := ncomp_ocode hn p₁
  have h2 := P5B.ncomp_smooth _ b (not_self_smooth h₁₂ h₂₃ h₃₄ h₄₁ hne h₂ h₃ h₃₂ b hb)
  by_cases hs : (ocode D).Self p₁.cross
  · have h3 := P5A.ncomp_smooth _ _ hs
    omega
  · have h3 := P5B.ncomp_smooth _ _ hs
    have h4 := P1.ncomp_smooth_pos (ocode D) p₁.cross
    omega

end FourPasses

/-- The pass after the pass at the parameter `s` is the pass at the parameter `u` if `u` lies
after `s`, at most one period later, and no pass of the component lies strictly between. -/
theorem succ_mk' {i : Fin D.n} {s u : ℝ} (hs : (D.toFun i s).1 ∈ D.crossings)
    (hu : (D.toFun i u).1 ∈ D.crossings) (hsu : s < u) (hus : u ≤ s + 1)
    (hbet : ∀ v, s < v → v < u → (D.toFun i v).1 ∉ D.crossings) :
    succ D (Pass.mk' i s hs) = Pass.mk' i u hu := by
  refine ((eq_succ_iff (p := Pass.mk' i s hs) (q := Pass.mk' i u hu)).2
    ⟨rfl, s, u, rfl, rfl, hsu, hus, fun r hr v hv hv' => hbet v hv'.1 hv'.2 ?_⟩).symm
  have hr' : r.comp = i := hr
  rw [← Pass.toFun_fract, hv, ← hr']
  exact r.2.2

open Polynomial in
/-- **The second difference of the coefficient of `X²` of the Conway skein value.** Let `D` be a
knot diagram whose component passes, at the parameters `t₁ < t₂ < t₃ < t₄ < t₁ + 1`, through a
crossing `a`, a crossing `b`, a third crossing, and `a` again, and through no crossing in between.
Let `Da`, `Db` and `Dab` be diagrams with the picture of `D` and with the order of the heights
reversed exactly at `a`, at `b`, and at both. Then the coefficient of `X²` of the alternating sum
of the values of the codes of `D`, `Da`, `Db` and `Dab` is the product of the signs of `a` and
`b`. -/
theorem coeff_two_value_sub_sub_add_of_lt {D Da Db Dab : PlaneDiagram} (hn : D.n = 1)
    {i : Fin D.n} {t₁ t₂ t₃ t₄ : ℝ} {a b : D.crossings} (ha₁ : (D.toFun i t₁).1 = a)
    (hb₂ : (D.toFun i t₂).1 = b) (hc₃ : (D.toFun i t₃).1 ∈ D.crossings)
    (ha₄ : (D.toFun i t₄).1 = a) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃) (h₃₄ : t₃ < t₄)
    (h₄₁ : t₄ < t₁ + 1) (hba : b ≠ a) (hca : (D.toFun i t₃).1 ≠ a) (hcb : (D.toFun i t₃).1 ≠ b)
    (hbet : ∀ v, (D.toFun i v).1 ∈ D.crossings →
      ¬ (t₁ < v ∧ v < t₂) ∧ ¬ (t₂ < v ∧ v < t₃) ∧ ¬ (t₃ < v ∧ v < t₄))
    (hDa : ∃ h : D.n = Da.n, (∀ i t, (Da.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Da.toFun (Fin.cast h j) q).2 < (Da.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ ({(a : ℝ × ℝ)} : Set (ℝ × ℝ)))))
    (hDb : ∃ h : D.n = Db.n, (∀ i t, (Db.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Db.toFun (Fin.cast h j) q).2 < (Db.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ ({(b : ℝ × ℝ)} : Set (ℝ × ℝ)))))
    (hDab : ∃ h : D.n = Dab.n, (∀ i t, (Dab.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Dab.toFun (Fin.cast h j) q).2 < (Dab.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔
            (D.toFun i p).1 ∉ ({(a : ℝ × ℝ), (b : ℝ × ℝ)} : Set (ℝ × ℝ))))) :
    ((conwayParams (Polynomial ℤ) X).value (ocode D) -
        (conwayParams (Polynomial ℤ) X).value (ocode Da) -
        (conwayParams (Polynomial ℤ) X).value (ocode Db) +
        (conwayParams (Polynomial ℤ) X).value (ocode Dab)).coeff 2 = (ε a : ℤ) * (ε b : ℤ) := by
  have hc₁ : (D.toFun i t₁).1 ∈ D.crossings := ha₁ ▸ a.2
  have hc₂ : (D.toFun i t₂).1 ∈ D.crossings := hb₂ ▸ b.2
  have hc₄ : (D.toFun i t₄).1 ∈ D.crossings := ha₄ ▸ a.2
  have e₁ : (Pass.mk' i t₁ hc₁).cross = a :=
    Subtype.ext ((congrArg Prod.fst (Pass.pt_mk' i t₁ hc₁)).trans ha₁)
  have e₂ : (Pass.mk' i t₂ hc₂).cross = b :=
    Subtype.ext ((congrArg Prod.fst (Pass.pt_mk' i t₂ hc₂)).trans hb₂)
  have e₃ : ((Pass.mk' i t₃ hc₃).cross : ℝ × ℝ) = (D.toFun i t₃).1 :=
    congrArg Prod.fst (Pass.pt_mk' i t₃ hc₃)
  have e₄ : (Pass.mk' i t₄ hc₄).cross = a :=
    Subtype.ext ((congrArg Prod.fst (Pass.pt_mk' i t₄ hc₄)).trans ha₄)
  have hne : Pass.mk' i t₄ hc₄ ≠ Pass.mk' i t₁ hc₁ := fun e => by
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (congrArg Pass.t e)
    have h1 : (0 : ℝ) < z := by rw [← hz]; linarith
    have h2 : (z : ℝ) < 1 := by rw [← hz]; linarith
    have h1' : 0 < z := by exact_mod_cast h1
    have h2' : z < 1 := by exact_mod_cast h2
    omega
  have hone := ncomp_smooth_smooth
    (succ_mk' hc₁ hc₂ h₁₂ (by linarith) fun v hv hv' hmem => (hbet v hmem).1 ⟨hv, hv'⟩)
    (succ_mk' hc₂ hc₃ h₂₃ (by linarith) fun v hv hv' hmem => (hbet v hmem).2.1 ⟨hv, hv'⟩)
    (succ_mk' hc₃ hc₄ h₃₄ (by linarith) fun v hv hv' hmem => (hbet v hmem).2.2 ⟨hv, hv'⟩)
    (e₄.trans e₁.symm) hne (by rw [e₁, e₂]; exact hba)
    (fun e => hca (e₃.symm.trans ((congrArg Subtype.val e).trans (congrArg Subtype.val e₁))))
    (fun e => hcb (e₃.symm.trans ((congrArg Subtype.val e).trans (congrArg Subtype.val e₂))))
    hn e₁ ⟨b, Finset.notMem_singleton.2 hba⟩ e₂.symm
  rw [coeff_two_value_sub_sub_add ⟨b, Finset.notMem_singleton.2 hba⟩ hDa hDb hDab, hone]
  simp

end Khovanov.PlaneDiagram
