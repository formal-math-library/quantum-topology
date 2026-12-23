/-
Tangles below a petal with a matching on the lines and another on the outer right legs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.VertexBox
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PetalCurves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarTangles

/-!
# Gated tangles

The lines of a cable of `c + c` go below a hole to the outer `c` legs at each side of a petal of
colour `c + j`, and the legs of its inner `j` strands are joined below the hole.  A matching of the
lines is drawn under this, and a matching of the outer right legs over it.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.gatedMatching`: the matching of the lines with the legs.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_gatedArcs`: the tangles, drawn by smooth arcs in three layers.
-/

noncomputable section

open Set Function GilmerMasbaum
open Canon (PlanarMatching)
open Canon.PlanarMatching
open Canon.BHMVPlanar
open Canon.Skein

namespace FurtherTheorems.GraphLikeBasis

/-! ### Stacked matchings -/

/-- A stacked matching is found by going along the arcs.  If one comes from every point between the
two matchings to a point outside, there is no closed curve. -/
theorem comp_eq_and_loopCount_eq_zero {n m k : ℕ} {D₁ : PlanarMatching n m}
    {D₂ : PlanarMatching m k} {P : PlanarMatching n k}
    (h : ∀ x, stackSetoid D₁ D₂ (outer x) (outer (P.partner x)))
    (h' : ∀ r, ∃ x, stackSetoid D₁ D₂ (outer x) (.inr (.inl r))) :
    D₁.comp D₂ = P ∧ loopCount D₁ D₂ = 0 := by
  refine ⟨matching_ext (funext fun x =>
    (((stack_rel_iff D₁ D₂ _ _).1 (h x)).resolve_left (P.partner_ne x)).symm), ?_⟩
  have : IsEmpty {c : Quotient (stackSetoid D₁ D₂) // ∀ x : Fin n ⊕ Fin k,
      Quotient.mk (stackSetoid D₁ D₂) (outer x) ≠ c} := by
    refine ⟨fun ⟨c, hc⟩ => ?_⟩
    induction c using Quotient.inductionOn with
    | _ a => ?_
    rcases a with i | r | l
    · exact hc (.inl i) rfl
    · obtain ⟨x, hx⟩ := h' r
      exact hc x (Quotient.sound hx)
    · exact hc (.inr l) rfl
  exact Nat.card_of_isEmpty

/-! ### The legs of a petal -/

section Legs

variable {e : ℕ}

/-- The left legs come first. -/
theorem val_petalPlace_false (i : Fin e) : (petalPlace ![e] 0 false i : ℕ) = i := by
  show 0 + (i : ℕ) = i
  omega

/-- The right legs come after the left ones. -/
theorem val_petalPlace_true (i : Fin e) : (petalPlace ![e] 0 true i : ℕ) = e + i := by
  show 0 + e + (i : ℕ) = e + i
  omega

/-- The legs are counted from left to right. -/
theorem strictMono_petalRow (e : ℕ) : StrictMono (petalRow ![e]) := by
  have hm : ∀ i i' : Fin e, (i : ℕ) < i' → ((i : ℝ) + 1) / (e + 1) < ((i' : ℝ) + 1) / (e + 1) :=
    fun i i' h => div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ h) (by positivity)
  intro r r' h
  obtain ⟨b, i, rfl⟩ := exists_petalPlace_eq r
  obtain ⟨b', i', rfl⟩ := exists_petalPlace_eq r'
  rw [Fin.lt_def] at h
  rw [petalRow_petalPlace, petalRow_petalPlace]
  have h₁ := legX_mem_Ioo i
  have h₂ := legX_mem_Ioo i'
  cases b <;> cases b' <;> simp only [val_petalPlace_false, val_petalPlace_true] at h
  · rw [(legX_eq i).1, (legX_eq i').1]
    linarith [hm i i' h]
  · linarith [h₁.1.2, h₂.2.1]
  · omega
  · rw [(legX_eq i).2, (legX_eq i').2]
    linarith [hm i i' (by omega)]

end Legs

/-! ### The matching -/

section Matching

/-- The number of the legs of a petal with `c` outer and `j` inner strands. -/
theorem size_eq_petalSize (c j : ℕ) : c + (j + j) + c = petalSize ![c + j] := by
  simp only [petalSize]
  show c + (j + j) + c = 0 + (c + j) + (c + j)
  omega

/-- The legs of a petal are the outer right ones and the others. -/
def legEquiv (c j : ℕ) : Fin (c + (j + j)) ⊕ Fin c ≃ Fin (petalSize ![c + j]) :=
  finSumFinEquiv.trans (finCongr (size_eq_petalSize c j))

/-- The lines and the legs are those on the right, matched by a matching of their own, and the
others. -/
def gateEquiv (c j : ℕ) :
    (Fin c ⊕ Fin (c + (j + j))) ⊕ (Fin c ⊕ Fin c) ≃ Fin (c + c) ⊕ Fin (petalSize ![c + j]) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr (legEquiv c j))

/-- The left lines are joined to the outer left legs, and the inner legs to each other. -/
def innerPartner (c j : ℕ) : Fin c ⊕ Fin (c + (j + j)) → Fin c ⊕ Fin (c + (j + j)) :=
  Sum.elim (fun i => .inr (Fin.castAdd _ i)) (Fin.addCases .inl fun i => .inr (Fin.natAdd c i.rev))

variable {c j : ℕ} (D : PlanarMatching c c)

/-- The matching of a cable with the legs of a petal that is straight at the outer left legs and `D`
at the outer right ones, the inner legs being joined. -/
def gatedMatching (c j : ℕ) (D : PlanarMatching c c) :
    PlanarMatching (c + c) (petalSize ![c + j]) where
  partner := (gateEquiv c j).conj (Sum.map (innerPartner c j) D.partner)
  partner_involutive x := by
    obtain ⟨(i | r) | z, rfl⟩ := (gateEquiv c j).surjective x
    · simp [Equiv.conj_apply, innerPartner]
    · induction r using Fin.addCases <;> simp [Equiv.conj_apply, innerPartner]
    · simp [Equiv.conj_apply, D.partner_involutive z]
  partner_ne x := by
    obtain ⟨(i | r) | z, rfl⟩ := (gateEquiv c j).surjective x
    · simp [Equiv.conj_apply, innerPartner]
    · induction r using Fin.addCases with
      | left r => simp [Equiv.conj_apply, innerPartner]
      | right r =>
        simp [Equiv.conj_apply, innerPartner, Fin.ext_iff]
        omega
    · simp [Equiv.conj_apply, D.partner_ne z]
  noncrossing := by
    have hs := size_eq_petalSize c j
    have hr : ∀ z, boundaryPosition (gateEquiv c j (.inr z)) = c + boundaryPosition z := by
      rintro (i | i)
      · rfl
      · show c + c + (petalSize ![c + j] - 1 - (c + (j + j) + i)) = c + (c + (c - 1 - i))
        omega
    have hl : ∀ r : Fin (c + (j + j)), boundaryPosition (gateEquiv c j (.inl (.inr r))) =
        4 * c + (j + j) - 1 - r := fun r => by
      show c + c + (petalSize ![c + j] - 1 - r) = _
      omega
    have hi : ∀ i : Fin c, boundaryPosition (gateEquiv c j (.inl (.inl i))) = i := fun i => rfl
    have key : ∀ x, ∃ a b : ℕ, boundaryPosition x = a ∧ boundaryPosition
        ((gateEquiv c j).conj (Sum.map (innerPartner c j) D.partner) x) = b ∧
        (a < c ∧ b = 4 * c + (j + j) - 1 - a ∨ b < c ∧ a = 4 * c + (j + j) - 1 - b ∨
          3 * c ≤ a ∧ a < 3 * c + (j + j) ∧ a + b = 6 * c + (j + j) - 1 ∨
          ∃ z, a = c + boundaryPosition z ∧ b = c + boundaryPosition (D.partner z)) := by
      intro x
      obtain ⟨(i | r) | z, rfl⟩ := (gateEquiv c j).surjective x
      · refine ⟨_, _, rfl, rfl, .inl ?_⟩
        simp only [Equiv.conj_apply, Equiv.symm_apply_apply, Sum.map_inl, innerPartner,
          Sum.elim_inl, hi, hl]
        simp
      · induction r using Fin.addCases with
        | left r =>
          refine ⟨_, _, rfl, rfl, .inr (.inl ?_)⟩
          simp only [Equiv.conj_apply, Equiv.symm_apply_apply, Sum.map_inl, innerPartner,
            Sum.elim_inr, hi, hl, Fin.addCases_left]
          simp
        | right r =>
          refine ⟨_, _, rfl, rfl, .inr (.inr (.inl ?_))⟩
          simp only [Equiv.conj_apply, Equiv.symm_apply_apply, Sum.map_inl, innerPartner,
            Sum.elim_inr, hl, Fin.addCases_right, Fin.val_natAdd, Fin.val_rev]
          omega
      · refine ⟨_, _, rfl, rfl, .inr (.inr (.inr ⟨z, hr z, ?_⟩))⟩
        simp only [Equiv.conj_apply, Equiv.symm_apply_apply, Sum.map_inr, hr]
    have hb : ∀ z : Fin c ⊕ Fin c, boundaryPosition z < c + c := by
      rintro (i | i)
      · show (i : ℕ) < c + c
        omega
      · show c + (c - 1 - i) < c + c
        omega
    rintro x y ⟨h₁, h₂, h₃⟩
    obtain ⟨a, b, ha, hb', h⟩ := key x
    obtain ⟨a', b', ha', hb'', h'⟩ := key y
    rw [ha, ha'] at h₁
    rw [ha', hb'] at h₂
    rw [hb', hb''] at h₃
    rcases h with h | h | h | ⟨z, rfl, rfl⟩ <;> rcases h' with h' | h' | h' | ⟨w, rfl, rfl⟩
    all_goals first
      | omega
      | (have := hb z; have := hb (D.partner z); omega)
      | (have := hb w; have := hb (D.partner w); omega)
      | exact D.noncrossing z w ⟨by omega, by omega, by omega⟩

/-- The partners in terms of the lines and legs on the right and of the others. -/
theorem gatedMatching_partner (z : (Fin c ⊕ Fin (c + (j + j))) ⊕ (Fin c ⊕ Fin c)) :
    (gatedMatching c j D).partner (gateEquiv c j z) =
      gateEquiv c j (Sum.map (innerPartner c j) D.partner z) :=
  congrArg (gateEquiv c j ∘ Sum.map (innerPartner c j) D.partner) (Equiv.symm_apply_apply _ z)

/-- The outer left legs are joined to the first lines. -/
theorem gatedMatching_partner_left (z : Fin c ⊕ Fin c) :
    (gatedMatching c j D).partner
        (z.map (Fin.castAdd c) fun i => petalPlace ![c + j] 0 false (Fin.castAdd j i)) =
      z.swap.map (Fin.castAdd c) fun i => petalPlace ![c + j] 0 false (Fin.castAdd j i) := by
  have h : ∀ z : Fin c ⊕ Fin c,
      (z.map (Fin.castAdd c) fun i => petalPlace ![c + j] 0 false (Fin.castAdd j i)) =
        gateEquiv c j (.inl (z.map id (Fin.castAdd _))) := by
    rintro (i | i)
    exacts [rfl, congrArg Sum.inr (Fin.ext (val_petalPlace_false _))]
  rw [h, h, gatedMatching_partner]
  rcases z with i | i <;> simp [innerPartner]

/-- The outer right legs and the last lines are joined by the given matching. -/
theorem gatedMatching_partner_right (z : Fin c ⊕ Fin c) :
    (gatedMatching c j D).partner
        (z.map (Fin.natAdd c) fun i => petalPlace ![c + j] 0 true (i.addNat j)) =
      (D.partner z).map (Fin.natAdd c) fun i => petalPlace ![c + j] 0 true (i.addNat j) := by
  have h : ∀ z : Fin c ⊕ Fin c,
      (z.map (Fin.natAdd c) fun i => petalPlace ![c + j] 0 true (i.addNat j)) =
        gateEquiv c j (.inr z) := by
    rintro (i | i)
    · rfl
    · refine congrArg Sum.inr (Fin.ext ((val_petalPlace_true _).trans ?_))
      show c + j + (i + j) = c + (j + j) + i
      omega
  rw [h, h, gatedMatching_partner, Sum.map_inr]

/-- The inner legs are joined as the strands of the petal join them. -/
theorem gatedMatching_partner_inner (i : Fin j) :
    (gatedMatching c j D).partner (.inr (petalPlace ![c + j] 0 false (Fin.natAdd c i))) =
      .inr (petalPlace ![c + j] 0 true (Fin.natAdd c i).rev) := by
  have h₁ : Sum.inr (petalPlace ![c + j] 0 false (Fin.natAdd c i)) =
      gateEquiv c j (.inl (.inr (Fin.natAdd c (Fin.castAdd j i)))) :=
    congrArg Sum.inr (Fin.ext (val_petalPlace_false _))
  have h₂ : Sum.inr (petalPlace ![c + j] 0 true (Fin.natAdd c i).rev) =
      gateEquiv c j (.inl (.inr (Fin.natAdd c (Fin.castAdd j i).rev))) := by
    refine congrArg Sum.inr (Fin.ext ((val_petalPlace_true _).trans ?_))
    show c + j + (c + j - (c + i + 1)) = c + (j + j - (i + 1))
    omega
  rw [h₁, h₂, gatedMatching_partner]
  simp [innerPartner]

/-- The ends of lines between two copies of the legs: those at the outer right legs, and the
others. -/
def copyEquiv (c j : ℕ) : (Fin (c + (j + j)) ⊕ Fin (c + (j + j))) ⊕ (Fin c ⊕ Fin c) ≃
    Fin (petalSize ![c + j]) ⊕ Fin (petalSize ![c + j]) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((legEquiv c j).sumCongr (legEquiv c j))

/-- The matching of the outer right legs may be put on top. -/
theorem gatedMatching_comp {E : PlanarMatching (petalSize ![c + j]) (petalSize ![c + j])}
    (hE : E.partner = (copyEquiv c j).conj (Sum.map Sum.swap D.partner)) :
    (gatedMatching c j (PlanarMatching.id c)).comp E = gatedMatching c j D ∧
      loopCount (gatedMatching c j (PlanarMatching.id c)) E = 0 := by
  set G := gatedMatching c j (PlanarMatching.id c)
  -- the arcs of the two layers
  have hlow : ∀ z, stackSetoid G E ((gateEquiv c j z).map id .inl)
      ((gateEquiv c j (Sum.map (innerPartner c j) Sum.swap z)).map id .inl) := fun z => by
    have h : ∀ z, stackSetoid G E (z.map id .inl) ((G.partner z).map id .inl) := by
      rintro (i | r) <;> exact .rel _ _ (.inl rfl)
    exact gatedMatching_partner (PlanarMatching.id c) z ▸ h _
  have hup : ∀ z, stackSetoid G E (.inr (copyEquiv c j z))
      (.inr (copyEquiv c j (Sum.map Sum.swap D.partner z))) := fun z =>
    .rel _ _ (.inr (congrArg Sum.inr (by rw [hE, Equiv.conj_apply, Equiv.symm_apply_apply])))
  -- the ends above and below an outer right leg, and the two ends of a line at another leg
  have hr : ∀ w : Fin c ⊕ Fin c, stackSetoid G E (outer (gateEquiv c j (.inr w)))
      (.inr (copyEquiv c j (.inr w))) := by
    rintro (k | k)
    exacts [hlow (.inr (.inl k)), .refl _]
  have hl : ∀ r, stackSetoid G E (outer (gateEquiv c j (.inl (.inr r))))
      (.inr (copyEquiv c j (.inl (.inl r)))) := fun r => hup (.inl (.inr r))
  have tr : ∀ {x y z}, stackSetoid G E x y → stackSetoid G E y z → stackSetoid G E x z :=
    (stackSetoid G E).trans'
  have sy : ∀ {x y}, stackSetoid G E x y → stackSetoid G E y x := (stackSetoid G E).symm'
  refine comp_eq_and_loopCount_eq_zero ((gateEquiv c j).surjective.forall.2 fun z => ?_)
    ((legEquiv c j).surjective.forall.2 fun r => ?_)
  · rw [gatedMatching_partner]
    rcases z with (i | r) | w
    · exact tr (hlow (.inl (.inl i))) (sy (hl (Fin.castAdd _ i)))
    · have h := tr (hl r) (hlow (.inl (.inr r)))
      induction r using Fin.addCases with
      | left i =>
        simp only [Sum.map_inl, innerPartner, Sum.elim_inr, Fin.addCases_left] at h ⊢
        exact h
      | right i =>
        simp only [Sum.map_inl, innerPartner, Sum.elim_inr, Fin.addCases_right] at h ⊢
        exact tr h (sy (hl _))
    · exact tr (tr (hr w) (hup (.inr w))) (sy (hr _))
  · rcases r with r | k
    exacts [⟨_, hl r⟩, ⟨_, hr (.inl k)⟩]

end Matching

/-! ### The arcs -/

/-- Smooth arcs remain so under an increasing affine change of the levels. -/
theorem isArcSystem_rescale {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {lo hi u w : ℝ}
    {P : PlanarMatching m n} {γ : Fin m ⊕ Fin n → ℝ → ℝ × ℝ} (h : IsArcSystem x y lo hi u w P γ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) : IsArcSystem x y (a * lo + b) (a * hi + b) u w P
      fun z t => ((γ z t).1, a * (γ z t).2 + b) where
  contDiff z := (h.contDiff z).fst.prodMk
    ((contDiff_const.mul (h.contDiff z).snd).add contDiff_const)
  deriv_ne_zero z t e := h.deriv_ne_zero z t <| by
    have hd := ((h.contDiff z).differentiable (by simp) t).hasDerivAt
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have e' := (h₁.prodMk ((h₂.const_mul a).add_const b)).deriv.symm.trans e
    simpa [Prod.ext_iff, ha.ne'] using e'
  apply_zero z := by rcases z with i | i <;> simp [h.apply_zero, stripEnd]
  apply_partner z t := by rw [h.apply_partner]
  upright z t ht := (h.upright z t ht).trans (by rcases z with i | i <;> rfl)
  strict := ⟨fun i s hs t ht hst => by
      have : (γ (.inl i) s).2 < (γ (.inl i) t).2 := h.strict.1 i hs ht hst
      show a * _ + b < a * _ + b
      nlinarith,
    fun i s hs t ht hst => by
      have : (γ (.inr i) t).2 < (γ (.inr i) s).2 := h.strict.2 i hs ht hst
      show a * _ + b < a * _ + b
      nlinarith⟩
  abs_fst_lt := h.abs_fst_lt
  mem_strip z t ht := by
    obtain ⟨h₁, h₂⟩ := h.mem_strip z t ht
    constructor <;> nlinarith
  eq_or_eq z z' s t hs ht e := h.eq_or_eq z z' s t hs ht <| by
    simpa [Prod.ext_iff, ha.ne'] using e

/-- The place of a leg of a petal other than the outer right ones. -/
def otherLeg (c j : ℕ) (r : Fin (c + (j + j))) : ℝ :=
  petalRow ![c + j] (Fin.cast (size_eq_petalSize c j) (Fin.castAdd c r))

/-- The place of an outer right leg of a petal. -/
def outerLeg (c j : ℕ) (k : Fin c) : ℝ := legX ![c + j] 0 true (k.addNat j)

/-- It is a place of the row of the petal. -/
theorem outerLeg_eq (c j : ℕ) (k : Fin c) : outerLeg c j k =
    petalRow ![c + j] (Fin.cast (size_eq_petalSize c j) (Fin.natAdd (c + (j + j)) k)) := by
  refine (petalRow_petalPlace _ true _).symm.trans (congrArg _ (Fin.ext ?_))
  refine (val_petalPlace_true _).trans ?_
  show c + j + (k + j) = c + (j + j) + k
  omega

/-- Lines at the other legs beside arcs at the outer right ones. -/
theorem exists_besideLines {c j : ℕ} {m w lo hi : ℝ} (hlh : lo < hi)
    (hm : ∀ r, otherLeg c j r ≤ m - w) {D : PlanarMatching c c} {γ : Fin c ⊕ Fin c → ℝ → ℝ × ℝ}
    (hγ : IsArcSystem (outerLeg c j) (outerLeg c j) lo hi m w D γ) :
    ∃ E : PlanarMatching (petalSize ![c + j]) (petalSize ![c + j]),
      E.partner = (copyEquiv c j).conj (Sum.map Sum.swap D.partner) ∧
      IsPlanarTangle (petalRow ![c + j]) (petalRow ![c + j]) lo hi
        ({p | p.2 ∈ Icc lo hi ∧ ∃ r, p.1 = otherLeg c j r} ∪ ⋃ z, γ z '' Icc 0 1) E 0 := by
  set ρ := copyEquiv c j
  have hs := strictMono_petalRow (c + j)
  have hend : ∀ z, stripEnd (petalRow ![c + j]) (petalRow ![c + j]) lo hi (ρ z) =
      Sum.elim (stripEnd (otherLeg c j) (otherLeg c j) lo hi)
        (stripEnd (outerLeg c j) (outerLeg c j) lo hi) z := by
    rintro ((r | r) | (k | k))
    exacts [rfl, rfl, Prod.ext (outerLeg_eq c j k).symm rfl, Prod.ext (outerLeg_eq c j k).symm rfl]
  let K : Fin (petalSize ![c + j]) ⊕ Fin (petalSize ![c + j]) → Set (ℝ × ℝ) := fun z =>
    Sum.elim (fun w => {otherLeg c j (w.elim id id)} ×ˢ Icc lo hi) (fun w => γ w '' Icc 0 1)
      (ρ.symm z)
  have hK : ∀ z, K (ρ z) = Sum.elim (fun w => {otherLeg c j (w.elim id id)} ×ˢ Icc lo hi)
      (fun w => γ w '' Icc 0 1) z := fun z => by simp only [K, Equiv.symm_apply_apply]
  have hcol : ∀ {r w p}, p ∈ γ w '' Icc 0 1 → p.1 ≠ otherLeg c j r := fun {r w p} hp e => by
    linarith [hm r, (abs_lt.1 (arc_bounds hγ hlh.le hp).1).1]
  set f := ρ.conj (Sum.map Sum.swap D.partner)
  have hf : ∀ z, f (ρ z) = ρ (Sum.map Sum.swap D.partner z) := fun z => by
    simp only [f, Equiv.conj_apply, Equiv.symm_apply_apply]
  obtain ⟨E, hE, hT⟩ := exists_isPlanarTangle_of_pieces (K := K) (f := f) hlh hs hs
    (ρ.surjective.forall.2 fun z => by
      rw [hf, hf]
      rcases z with z | z
      exacts [congrArg (ρ ∘ .inl) (Sum.swap_swap z), congrArg (ρ ∘ .inr) (D.partner_involutive z)])
    (ρ.surjective.forall.2 fun z => by
      rw [hf, ρ.injective.ne_iff]
      rcases z with (r | r) | z
      exacts [by simp, by simp, fun e => D.partner_ne z (Sum.inr_injective e)])
    (ρ.surjective.forall.2 fun z => by
      rw [hK]
      rcases z with w | w
      exacts [isCompact_singleton.prod isCompact_Icc, (arc_spec hγ w).1.1])
    (ρ.surjective.forall.2 fun z => by
      rw [hK]
      rcases z with w | w
      exacts [((convex_singleton _).prod (convex_Icc lo hi)).isPathConnected
          ⟨(_, lo), rfl, left_mem_Icc.2 hlh.le⟩,
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image (hγ.contDiff w).continuous])
    (ρ.surjective.forall.2 fun z => by
      rw [hK, hend]
      rcases z with (r | r) | w
      exacts [⟨rfl, left_mem_Icc.2 hlh.le⟩, ⟨rfl, right_mem_Icc.2 hlh.le⟩, (arc_spec hγ w).2.2])
    (ρ.surjective.forall.2 fun z => by
      rw [hf, hK, hK]
      rcases z with (r | r) | w
      exacts [rfl, rfl, (arc_spec hγ w).2.1])
    (ρ.surjective.forall.2 fun z => by
      rw [hK]
      rcases z with w | w
      exacts [fun p hp => hp.2, fun p hp => (arc_bounds hγ hlh.le hp).2.1])
    (ρ.surjective.forall.2 fun z => by
      rw [hf, hK, hend, hend]
      rcases z with (r | r) | w
      · exact fun p hp e => e.imp (Prod.ext hp.1) (Prod.ext hp.1)
      · exact fun p hp e => e.symm.imp (Prod.ext hp.1) (Prod.ext hp.1)
      · intro p hp e
        obtain ⟨w', rfl | rfl, h⟩ := (arc_bounds hγ hlh.le hp).2.2 e
        exacts [.inl h, .inr h])
    (ρ.surjective.forall.2 fun z => ρ.surjective.forall.2 fun z' => by
      rw [hf, hK, hK, ρ.injective.ne_iff, ρ.injective.ne_iff]
      intro h h'
      rcases z with w | w <;> rcases z' with w' | w'
      · refine Set.disjoint_left.2 fun p hp hp' => ?_
        have e : w.elim id id = w'.elim id id :=
          Fin.castAdd_injective _ _ (Fin.cast_injective _ (hs.injective (hp.1.symm.trans hp'.1)))
        rcases w with r | r <;> rcases w' with r' | r' <;> obtain rfl : r = r' := e
        exacts [h rfl, h' rfl, h' rfl, h rfl]
      · exact Set.disjoint_left.2 fun p hp hp' => hcol hp' hp.1
      · exact Set.disjoint_left.2 fun p hp hp' => hcol hp hp'.1
      · exact disjoint_arc hγ (fun e => h (congrArg _ e)) fun e => h' (congrArg _ e))
  refine ⟨E, hE, ?_⟩
  convert hT using 1
  rw [← ρ.surjective.iUnion_comp, iUnion_sum (s := fun z => K (ρ z))]
  refine congrArg₂ _ (Set.ext fun p => ?_) (iUnion_congr fun w => (hK (.inr w)).symm)
  simp only [hK, mem_iUnion]
  exact ⟨fun ⟨h, r, e⟩ => ⟨.inl r, e, h⟩, fun ⟨w, e, h⟩ => ⟨h, _, e⟩⟩

/-- There is a column at the outer right legs of a petal, right of the other ones. -/
theorem exists_column (c j : ℕ) : ∃ m w : ℝ, 0 < w ∧ 81 / 20 ≤ m - w ∧ m + w = 21 / 5 ∧
    (∀ r, otherLeg c j r ≤ m - w) ∧ ∀ k, |outerLeg c j k - m| < w := by
  have hlt : ∀ r, petalRow ![c + j] r < 21 / 5 := fun r => by
    linarith [(abs_lt.1 (abs_petalRow_sub_lt ![c + j] r)).2]
  obtain ⟨u, hu, hu', hr, hk⟩ : ∃ u : ℝ, 81 / 20 ≤ u ∧ u < 21 / 5 ∧ (∀ r, otherLeg c j r ≤ u) ∧
      ∀ k, u < outerLeg c j k := by
    have hk : ∀ k, 81 / 20 < outerLeg c j k := fun k => (legX_mem_Ioo (k.addNat j)).2.1
    rcases isEmpty_or_nonempty (Fin (c + (j + j))) with h | h
    · exact ⟨81 / 20, le_rfl, by norm_num, fun r => h.elim r, hk⟩
    · obtain ⟨r₀, hr₀⟩ := Finite.exists_max (otherLeg c j)
      refine ⟨max (81 / 20) (otherLeg c j r₀), le_max_left .., max_lt (by norm_num) (hlt _),
        fun r => (hr₀ r).trans (le_max_right ..), fun k => max_lt (hk k) ?_⟩
      rw [outerLeg_eq]
      refine strictMono_petalRow (c + j) (Fin.lt_def.2 ?_)
      show (r₀ : ℕ) < c + (j + j) + k
      omega
  refine ⟨(21 / 5 + u) / 2, (21 / 5 - u) / 2, by linarith, by linarith, by ring,
    fun r => (hr r).trans (by linarith), fun k => abs_lt.2 ⟨by linarith [hk k], ?_⟩⟩
  rw [outerLeg_eq]
  linarith [hlt (Fin.cast (size_eq_petalSize c j) (Fin.natAdd (c + (j + j)) k))]

/-- **Gated tangles.**  Below a petal there are smooth arcs, clear of the hole, from the lines of a
cable to its outer legs and between its inner ones.  Under them any matching of the lines is drawn,
and over them, beside straight lines, any matching of the outer right legs.  The whole makes with
the strands of the petal and the lines below it the track of a flat picture clear of the hole. -/
theorem exists_gatedArcs (c j : ℕ) : ∃ γ₁,
    IsArcSystem (fun r => 3 + 3 / 2 * Skein.cableCentre (c + c) r) (petalRow ![c + j]) (-(5 / 3))
        (-1) 3 (3 / 2) (gatedMatching c j (PlanarMatching.id c)) γ₁ ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) 1, 1 + 1 / 20 < ((γ₁ z t).1 - 3) ^ 2 + (γ₁ z t).2 ^ 2) ∧
      ∀ (D₀ : PlanarMatching (c + c) (c + c)) (D₁ : PlanarMatching c c), ∃ γ₀ γ₂,
        IsArcSystem (fun r => 3 + 3 / 2 * Skein.cableCentre (c + c) r)
            (fun r => 3 + 3 / 2 * Skein.cableCentre (c + c) r) (-2) (-(5 / 3)) 3 (3 / 2) D₀ γ₀ ∧
          (∃ m w : ℝ, 81 / 20 ≤ m - w ∧ m + w = 21 / 5 ∧ (∀ r, otherLeg c j r ≤ m - w) ∧
            IsArcSystem (outerLeg c j) (outerLeg c j) (-1) (-(4 / 5)) m w D₁ γ₂) ∧
          let T := ((⋃ z, γ₀ z '' Icc 0 1) ∪ ⋃ z, γ₁ z '' Icc 0 1) ∪
            ({p | p.2 ∈ Icc (-1) (-(4 / 5)) ∧ ∃ r, p.1 = otherLeg c j r} ∪ ⋃ z, γ₂ z '' Icc 0 1)
          IsPlanarTangle (fun r => 3 + 3 / 2 * Skein.cableCentre (c + c) r) (petalRow ![c + j]) (-2)
              (-(4 / 5)) T (D₀.comp (gatedMatching c j D₁)) (loopCount D₀ (gatedMatching c j D₁)) ∧
            (∀ z ∈ T, |z.1 - 3| < 3 / 2) ∧
            (∀ z ∈ lowerSet (c + j) (c + c) T,
              z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2) ∧
            ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (δ : ι → ℝ → ℝ × ℝ),
              IsPictureTrack (c + c) 0 (lowerSet (c + j) (c + c) T) succ δ := by
  obtain ⟨hmono, hwin⟩ := strictMono_line_and_abs_lt (lam := 3 / 2) ⟨by norm_num, le_rfl⟩ (c + c)
  obtain ⟨γ, hγ, hclear⟩ := exists_clearArcs (c + j) (c + c)
    (gatedMatching c j (PlanarMatching.id c))
  have hγ₁ := isArcSystem_rescale hγ (show (0 : ℝ) < 5 / 9 by norm_num) (-(5 / 9))
  rw [show (5 / 9 : ℝ) * -2 + -(5 / 9) = -(5 / 3) by norm_num,
    show (5 / 9 : ℝ) * -(4 / 5) + -(5 / 9) = -1 by norm_num] at hγ₁
  have hclear₁ : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1,
      1 + 1 / 20 < ((γ z t).1 - 3) ^ 2 + (5 / 9 * (γ z t).2 + -(5 / 9)) ^ 2 := fun z t ht => by
    have h := (arc_bounds hγ (by norm_num) (mem_image_of_mem (γ z) ht)).2.1
    rcases le_total (γ z t).2 (-(5 / 4)) with h' | h'
    · nlinarith [sq_nonneg ((γ z t).1 - 3), h.1]
    · nlinarith [hclear z t ht, h.2]
  refine ⟨_, hγ₁, hclear₁, fun D₀ D₁ => ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := exists_isArcSystem hmono hmono (lo := -2) (hi := -(5 / 3)) (by norm_num)
    (by norm_num) hwin hwin D₀
  obtain ⟨m, w, hw, hm, hmw, hother, houter⟩ := exists_column c j
  have houtm : StrictMono (outerLeg c j) := fun k k' h => by
    simp only [outerLeg_eq]
    exact strictMono_petalRow (c + j) (Fin.lt_def.2 (Nat.add_lt_add_left h _))
  have hothm : StrictMono (otherLeg c j) := fun r r' h => strictMono_petalRow (c + j) h
  obtain ⟨γ₂, hγ₂⟩ := exists_isArcSystem houtm houtm (lo := -1) (hi := -(4 / 5)) (by norm_num) hw
    houter houter D₁
  refine ⟨γ₀, γ₂, hγ₀, ⟨m, w, hm, hmw, hother, hγ₂⟩, ?_⟩
  set E : Set (ℝ × ℝ) := ⋃ z, γ₀ z '' Icc 0 1
  set A : Set (ℝ × ℝ) := ⋃ z, (fun t => ((γ z t).1, 5 / 9 * (γ z t).2 + -(5 / 9))) '' Icc 0 1
  set L : Set (ℝ × ℝ) := {p | p.2 ∈ Icc (-1) (-(4 / 5)) ∧ ∃ r, p.1 = otherLeg c j r}
  set B : Set (ℝ × ℝ) := ⋃ z, γ₂ z '' Icc 0 1
  rw [union_assoc]
  have hfar : ∀ v ∈ Icc (-2 : ℝ) (-(4 / 5)), |v| ≠ 24 := fun v hv e => by
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have hBwin : ∀ p ∈ B, m - w < p.1 ∧ p.1 < m + w := fun p hp => by
    obtain ⟨z, t, -, rfl⟩ := mem_iUnion.1 hp
    have := abs_lt.1 (hγ₂.abs_fst_lt z t)
    constructor <;> linarith
  have hd : Disjoint L B := Set.disjoint_left.2 fun p ⟨_, r, hr⟩ hp => by
    linarith [hother r, (hBwin p hp).1]
  obtain ⟨P, hP, htop⟩ := exists_besideLines (by norm_num) hother hγ₂
  have hupper := tangle_stack (by norm_num) (by norm_num) (strictMono_petalRow (c + j)).injective
    (hγ₁.isPlanarTangle (by norm_num)) htop
  rw [(gatedMatching_comp D₁ hP).1, (gatedMatching_comp D₁ hP).2] at hupper
  have ht := tangle_stack (by norm_num) (by norm_num) hmono.injective
    (hγ₀.isPlanarTangle (by norm_num)) hupper
  simp only [zero_add] at ht
  have hrange : range (otherLeg c j) ∪ range (outerLeg c j) = range (petalRow ![c + j]) := by
    ext u
    constructor
    · rintro (⟨r, rfl⟩ | ⟨k, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, (outerLeg_eq c j k).symm⟩]
    · rintro ⟨r, rfl⟩
      obtain ⟨r, rfl⟩ := (finCongr (size_eq_petalSize c j)).surjective r
      induction r using Fin.addCases with
      | left r => exact .inl ⟨r, rfl⟩
      | right k => exact .inr ⟨k, outerLeg_eq c j k⟩
  have hweb := (hasWeb_lines hothm.injective (show (-1 : ℝ) < -(4 / 5) by norm_num) fun v hv e =>
    absurd e (hfar v ⟨by linarith [hv.1], hv.2⟩)).beside (hasWeb_arcs hγ₂ (by norm_num) fun v hv =>
      hfar v ⟨by linarith [hv.1], hv.2⟩) hd
  rw [hrange] at hweb
  have hweb' := (hasWeb_arcs hγ₀ (by norm_num) fun v hv => hfar v ⟨hv.1, by linarith [hv.2]⟩).stack
    ((hasWeb_arcs hγ₁ (by norm_num) fun v hv =>
      hfar v ⟨by linarith [hv.1], by linarith [hv.2]⟩).stack hweb (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  have hT : ∀ z ∈ E ∪ (A ∪ (L ∪ B)), |z.1 - 3| < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2 := by
    rintro z (hz | hz | ⟨⟨h₁, h₂⟩, r, hr⟩ | hz)
    · obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 hz
      have h := (arc_bounds hγ₀ (by norm_num) (mem_image_of_mem (γ₀ q) ht)).2.1
      exact ⟨hγ₀.abs_fst_lt q t, by nlinarith [sq_nonneg ((γ₀ q t).1 - 3), h.2]⟩
    · obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 hz
      exact ⟨hγ₁.abs_fst_lt q t, hclear₁ q t ht⟩
    · have h : 21 / 20 < |otherLeg c j r - 3| := lt_abs_petalRow_sub ..
      rw [hr]
      exact ⟨(abs_petalRow_sub_lt ..).trans (by norm_num),
        by rw [← sq_abs]; nlinarith [sq_nonneg z.2, h]⟩
    · obtain ⟨h₁, h₂⟩ := hBwin z hz
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by nlinarith [sq_nonneg z.2]⟩
  refine ⟨ht, fun z hz => (hT z hz).1, exists_lowerTrack ⟨c, rfl⟩ ?_ hT⟩
  simpa only [strandPlace_zero] using hweb'

end FurtherTheorems.GraphLikeBasis

end
