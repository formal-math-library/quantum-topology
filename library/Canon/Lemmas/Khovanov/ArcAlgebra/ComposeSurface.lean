import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionSurface
import Canon.Lemmas.Khovanov.ArcAlgebra.StackCircles

/-!
# The surface that contracts the middle line

The surface of Khovanov's contraction `ψ` of two stacked resolutions is a chain of saddles, one
for each arc of the middle matching.  So it has a presentation whose components and numbers of
saddles are those in the definition of `KhovanovArc.composeSurfaceCoeff`.

## Main results

* `KhovanovArc.nonempty_composePresentation`.
-/

noncomputable section

open TangleB Finset

namespace KhovanovArc

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}

variable (D₂ D₁) in
/-- The number of saddles in a component of the surface that contracts the middle line. -/
def middleSaddles (f₂ : D₂.Dart → D₂.Dart) (f₁ : D₁.Dart → D₁.Dart)
    (p : Quotient (pairSetoid D₂ D₁ f₂ f₁)) : ℕ :=
  (univ.filter fun j : Fin (2 * m) =>
    Quotient.mk (pairSetoid D₂ D₁ f₂ f₁) (Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))) = p).card / 2

variable {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} {c : Matching n}
  {d : Matching m} {e : Matching k}

/-- The contraction surface is finer than the one over the open middle line. -/
theorem openSetoid_le :
    openSetoid D₂ D₁ s₂ s₁ c e ≤ pairSetoid D₂ D₁ (closing D₂ s₂ d e) (closing D₁ s₁ c d) := by
  intro p q h
  induction h with
  | rel p q h =>
    rcases p with p | p <;> rcases q with q | q
    · rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rcases x with x | i | j
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h
    · exact h.elim
    · rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rcases x with x | i | j
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The component of a circle of the stack contains the points of that circle. -/
theorem pieceOfStack_symm_mk (hs : s = Fin.append s₂ s₁) (w : PairPoint D₂ D₁) :
    pieceOfStack (d := d) hs ((stackCircleEquiv (c := c) (e := e) hs).symm (Quotient.mk _ w)) =
      Quotient.mk _ w := by
  obtain ⟨p, hp⟩ := exists_openSetoid_stackPoint (s₂ := s₂) (s₁ := s₁) (c := c) (e := e) w
  have h : (stackCircleEquiv (c := c) (e := e) hs).symm (Quotient.mk _ w) = Quotient.mk _ p :=
    (Equiv.symm_apply_eq _).2 (Quotient.sound (Setoid.symm' _ hp))
  rw [h]
  exact Quotient.sound (openSetoid_le hp)

/-- The surface that contracts the middle line has a presentation. -/
theorem nonempty_composePresentation (hs : s = Fin.append s₂ s₁) (c : Matching n) (d : Matching m)
    (e : Matching k) :
    let f₂ := closing D₂ s₂ d e
    let f₁ := closing D₁ s₁ c d
    Nonempty (EdgeProduct.Presentation
      (Sum.elim (pieceOfUpper f₂ f₁) (pieceOfLower f₂ f₁) :
        Circle D₂ s₂ d e ⊕ Circle D₁ s₁ c d → Quotient (pairSetoid D₂ D₁ f₂ f₁))
      (pieceOfStack (c := c) (d := d) (e := e) hs) (middleSaddles D₂ D₁ f₂ f₁)) := by
  intro f₂ f₁
  classical
  obtain ⟨χ₁, hedge₁, hclose₁, -, -, htop⟩ := exists_closing_colour_alternating D₁
  obtain ⟨χ₂, hedge₂, hclose₂, -, hbot, -⟩ := exists_closing_colour_alternating D₂
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ i : Fin (2 * m),
      xor b (χ₂ (Sum.inr (Sum.inl i))) = !χ₁ (Sum.inr (Sum.inr i)) := by
    rcases isEmpty_or_nonempty (Fin (2 * m)) with h | ⟨⟨i₀⟩⟩
    · exact ⟨false, fun i => (h.false i).elim⟩
    refine ⟨xor (χ₂ (Sum.inr (Sum.inl i₀))) (!χ₁ (Sum.inr (Sum.inr i₀))), fun i => ?_⟩
    by_cases hp : i₀.val % 2 = i.val % 2
    · have hd := d.val_partner_parity i₀
      have e₁ := (hbot (d.partner i₀) i (by omega)).trans
        (congrArg (!·) (hbot i₀ (d.partner i₀) hd.symm))
      have e₂ := (htop (d.partner i₀) i (by omega)).trans
        (congrArg (!·) (htop i₀ (d.partner i₀) hd.symm))
      rw [e₁, e₂]
      cases χ₁ (Sum.inr (Sum.inr i₀)) <;> cases χ₂ (Sum.inr (Sum.inl i₀)) <;> rfl
    · rw [hbot i₀ i hp, htop i₀ i hp]
      cases χ₁ (Sum.inr (Sum.inr i₀)) <;> cases χ₂ (Sum.inr (Sum.inl i₀)) <;> rfl
  let T : Fin (2 * m) → (D₁.Dart ⊕ Fin D₁.loops × Bool) ⊕ (D₂.Dart ⊕ Fin D₂.loops × Bool) :=
    fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))
  let B : Fin (2 * m) → (D₁.Dart ⊕ Fin D₁.loops × Bool) ⊕ (D₂.Dart ⊕ Fin D₂.loops × Bool) :=
    fun i => Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))
  let P := Sum.map (withLoops D₁ D₁.edge) (withLoops D₂ D₂.edge)
  let Q := Sum.map (withLoops D₁ f₁) (withLoops D₂ f₂)
  let col := Sum.elim (doubledColour D₁ χ₁) (doubledColour D₂ fun x => xor b (χ₂ x))
  let ps := (univ.filter fun i => i < d.partner i).toList.map fun i => (T i, B (d.partner i))
  have flip₂ : ∀ {g : D₂.Dart → D₂.Dart}, (∀ x, χ₂ (g x) = !χ₂ x) →
      ∀ x, xor b (χ₂ (g x)) = !xor b (χ₂ x) := fun hg x => by
    rw [hg]; cases b <;> cases χ₂ x <;> rfl
  have hP : Function.Involutive P := by
    rintro (z | z)
    · exact congrArg Sum.inl (involutive_withLoops D₁.edge_edge z)
    · exact congrArg Sum.inr (involutive_withLoops D₂.edge_edge z)
  have fP : ∀ z, col (P z) = !col z := by
    rintro (z | z)
    · exact doubledColour_withLoops hedge₁ z
    · exact doubledColour_withLoops (flip₂ hedge₂) z
  have hQ : Function.Involutive Q := by
    rintro (z | z)
    · exact congrArg Sum.inl (involutive_withLoops (closing_involutive D₁ s₁ c d) z)
    · exact congrArg Sum.inr (involutive_withLoops (closing_involutive D₂ s₂ d e) z)
  have fQ : ∀ z, col (Q z) = !col z := by
    rintro (z | z)
    · exact doubledColour_withLoops (hclose₁ s₁ c d) z
    · exact doubledColour_withLoops (flip₂ (hclose₂ s₂ d e)) z
  have hQT : ∀ i, Q (T i) = T (d.partner i) := fun i => rfl
  have hQB : ∀ i, Q (B i) = B (d.partner i) := fun i => rfl
  -- the four points of a pair lie over the two ends of its arc
  have htouch : ∀ i z, PairingSaddle.Touches Q (T i, B (d.partner i)) z ↔
      ∃ j, (j = i ∨ j = d.partner i) ∧ (z = T j ∨ z = B j) := fun i z => by
    simp only [PairingSaddle.Touches, hQT, hQB, d.partner_partner, or_and_right, exists_or,
      exists_eq_left]
    tauto
  have hsame : ∀ {i i' j : Fin (2 * m)}, i < d.partner i → i' < d.partner i' →
      (j = i ∨ j = d.partner i) → (j = i' ∨ j = d.partner i') → i = i' := by
    intro i i' j hi hi' h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂
    · exact h₂
    · rw [h₂, d.partner_partner] at hi; exact absurd hi' (lt_asymm hi)
    · rw [← h₂, d.partner_partner] at hi'; exact absurd hi (lt_asymm hi')
    · exact Function.Involutive.injective d.partner_partner h₂
  have hd : ps.Pairwise fun u v =>
      ∀ z, PairingSaddle.Touches Q u z → ¬PairingSaddle.Touches Q v z := by
    refine List.pairwise_map.2 ((Finset.nodup_toList _).imp_of_mem fun {i i'} hi hi' hne z => ?_)
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [htouch, htouch]
    rintro ⟨j, hj, hz⟩ ⟨j', hj', hz'⟩
    have : j = j' := by
      rcases hz with rfl | rfl <;> rcases hz' with hz' | hz' <;>
        simp only [T, B, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hz' <;> exact hz'
    exact hne (hsame hi hi' hj (this ▸ hj'))
  have hps : ∀ u ∈ ps, col u.1 = col u.2 ∧ u.1 ≠ u.2 := fun u hu => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    refine ⟨?_, Sum.inl_ne_inr⟩
    show χ₁ (Sum.inr (Sum.inr i)) = xor b (χ₂ (Sum.inr (Sum.inl (d.partner i))))
    rw [hb, htop i _ (d.val_partner_parity i).symm, Bool.not_not]
  -- at the end the two middle lines are joined
  have hin : ∀ j, PairingSaddle.repairs Q ps (T j) = B j ∧
      PairingSaddle.repairs Q ps (B j) = T j := by
    intro j
    obtain ⟨i, hi, hj⟩ : ∃ i, i < d.partner i ∧ (j = i ∨ j = d.partner i) := by
      rcases lt_or_gt_of_ne (d.partner_ne j).symm with h | h
      · exact ⟨j, h, .inl rfl⟩
      · exact ⟨d.partner j, by rwa [d.partner_partner], .inr (d.partner_partner j).symm⟩
    have hu : (T i, B (d.partner i)) ∈ ps := List.mem_map.2 ⟨i, by simp [hi], rfl⟩
    obtain ⟨e₁, e₂, e₃, e₄, -⟩ :=
      PairingSaddle.repair_apply (P := P) ⟨hP, hQ, fP, fQ, (hps _ hu).1, (hps _ hu).2⟩
    simp only [hQT, hQB, d.partner_partner] at e₁ e₂ e₃ e₄
    rw [PairingSaddle.repairs_of_touches hd hu ((htouch i _).2 ⟨j, hj, .inl rfl⟩),
      PairingSaddle.repairs_of_touches hd hu ((htouch i _).2 ⟨j, hj, .inr rfl⟩)]
    rcases hj with rfl | rfl
    · exact ⟨e₁, e₄⟩
    · exact ⟨e₃, e₂⟩
  have hout : ∀ z, (∀ j, z ≠ T j ∧ z ≠ B j) → PairingSaddle.repairs Q ps z = Q z := fun z hz =>
    PairingSaddle.repairs_of_not_touches hd fun u hu ht => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
      obtain ⟨j, -, hj⟩ := (htouch i z).1 ht
      exact hj.elim (hz j).1 (hz j).2
  let π : (D₁.Dart ⊕ Fin D₁.loops × Bool) ⊕ (D₂.Dart ⊕ Fin D₂.loops × Bool) → PairPoint D₂ D₁ :=
    Sum.map (toPoint D₁) (toPoint D₂)
  let σ : PairPoint D₂ D₁ → (D₁.Dart ⊕ Fin D₁.loops × Bool) ⊕ (D₂.Dart ⊕ Fin D₂.loops × Bool) :=
    Sum.map (ofPoint D₁) (ofPoint D₂)
  have hπσ : ∀ w, π (σ w) = w := by rintro ((w | w) | (w | w)) <;> rfl
  let f : (D₁.Dart ⊕ Fin D₁.loops × Bool) ⊕ (D₂.Dart ⊕ Fin D₂.loops × Bool) →
      Circle D₂ s₂ d e ⊕ Circle D₁ s₁ c d :=
    Sum.elim (fun z => Sum.inr (Quotient.mk _ (toPoint D₁ z)))
      fun z => Sum.inl (Quotient.mk _ (toPoint D₂ z))
  let g := fun z =>
    (stackCircleEquiv (c := c) (e := e) hs).symm (Quotient.mk _ (π z))
  have hfs : Function.Surjective f := by
    rintro (C | C)
    · obtain ⟨z, rfl⟩ := mk_toPoint_surjective _ C; exact ⟨Sum.inr z, rfl⟩
    · obtain ⟨z, rfl⟩ := mk_toPoint_surjective _ C; exact ⟨Sum.inl z, rfl⟩
  have hgs : Function.Surjective g := (Equiv.surjective _).comp fun C => by
    induction C using Quotient.inductionOn with
    | h w => exact ⟨σ w, congrArg _ (hπσ w)⟩
  have lin₁ : ∀ {u v}, PairingSaddle.SameCircle (withLoops D₁ D₁.edge) (withLoops D₁ f₁) u v →
      PairingSaddle.SameCircle P Q (Sum.inl u) (Sum.inl v) := fun h => by
    induction h with
    | rel u v h => exact .rel _ _ (h.imp (congrArg Sum.inl) (congrArg Sum.inl))
    | refl u => exact .refl _
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  have lin₂ : ∀ {u v}, PairingSaddle.SameCircle (withLoops D₂ D₂.edge) (withLoops D₂ f₂) u v →
      PairingSaddle.SameCircle P Q (Sum.inr u) (Sum.inr v) := fun h => by
    induction h with
    | rel u v h => exact .rel _ _ (h.imp (congrArg Sum.inr) (congrArg Sum.inr))
    | refl u => exact .refl _
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  have hf : ∀ u v, f u = f v ↔ PairingSaddle.SameCircle P Q u v := by
    refine PairingSaddle.eq_iff_sameCircle ?_ ?_ ?_
    · rintro (z | z)
      · exact congrArg Sum.inr ((mk_toPoint_eq_iff f₁ _ _).2 (.rel _ _ (.inl rfl))).symm
      · exact congrArg Sum.inl ((mk_toPoint_eq_iff f₂ _ _).2 (.rel _ _ (.inl rfl))).symm
    · rintro (z | z)
      · exact congrArg Sum.inr ((mk_toPoint_eq_iff f₁ _ _).2 (.rel _ _ (.inr rfl))).symm
      · exact congrArg Sum.inl ((mk_toPoint_eq_iff f₂ _ _).2 (.rel _ _ (.inr rfl))).symm
    · rintro (z | z) (z' | z') hz
      · exact lin₁ ((mk_toPoint_eq_iff f₁ z z').1 (Sum.inr_injective hz))
      · exact absurd hz Sum.inr_ne_inl
      · exact absurd hz Sum.inl_ne_inr
      · exact lin₂ ((mk_toPoint_eq_iff f₂ z z').1 (Sum.inl_injective hz))
  have gstep : ∀ {u v}, PairingSaddle.repairs Q ps u = v →
      PairingSaddle.SameCircle P (PairingSaddle.repairs Q ps) u v := fun h => .rel _ _ (.inr h)
  have hσg : ∀ z, PairingSaddle.SameCircle P (PairingSaddle.repairs Q ps) z (σ (π z)) := by
    rintro ((z | ⟨l, _ | _⟩) | (z | ⟨l, _ | _⟩))
    all_goals first
      | exact .refl _
      | exact .rel _ _ (.inl rfl)
  have hg : ∀ u v, g u = g v ↔ PairingSaddle.SameCircle P (PairingSaddle.repairs Q ps) u v := by
    refine fun u v => (Equiv.apply_eq_iff_eq _).trans (PairingSaddle.eq_iff_sameCircle
      (f := fun z => Quotient.mk (openSetoid D₂ D₁ s₂ s₁ c e) (π z)) ?_ ?_ ?_ u v)
    · rintro ((x | l) | (x | l))
      · exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      · rfl
      · exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      · rfl
    · intro z
      by_cases hz : ∃ j, z = T j ∨ z = B j
      · obtain ⟨j, rfl | rfl⟩ := hz
        · rw [(hin j).1]
          exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩))
        · rw [(hin j).2]
          exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩)
      · push Not at hz
        rw [hout z hz]
        rcases z with ((x | i | j) | l) | ((x | i | j) | l)
        · exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
        · exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
        · exact absurd rfl (hz j).1
        · rfl
        · exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
        · exact absurd rfl (hz i).2
        · exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
        · rfl
    · have key : ∀ w w', openSetoid D₂ D₁ s₂ s₁ c e w w' →
          PairingSaddle.SameCircle P (PairingSaddle.repairs Q ps) (σ w) (σ w') := fun w w' hw => by
        induction hw with
        | rel w w' hw =>
          rcases w with w | w <;> rcases w' with w' | w'
          · rcases w with x | l <;> rcases w' with x' | l' <;> try exact hw.elim
            rcases hw with rfl | rfl
            · exact .rel _ _ (.inl rfl)
            · rcases x with x | i | j
              · exact gstep (hout _ fun j => ⟨by simp [σ, T, ofPoint], by simp [σ, B, ofPoint]⟩)
              · exact gstep (hout _ fun j => ⟨by simp [σ, T, ofPoint], by simp [σ, B, ofPoint]⟩)
              · exact .refl _
          · obtain ⟨j, rfl, rfl⟩ := hw
            exact gstep (hin j).1
          · exact hw.elim
          · rcases w with x | l <;> rcases w' with x' | l' <;> try exact hw.elim
            rcases hw with rfl | rfl
            · exact .rel _ _ (.inl rfl)
            · rcases x with x | i | j
              · exact gstep (hout _ fun j => ⟨by simp [σ, T, ofPoint], by simp [σ, B, ofPoint]⟩)
              · exact .refl _
              · exact gstep (hout _ fun j => ⟨by simp [σ, T, ofPoint], by simp [σ, B, ofPoint]⟩)
        | refl w => exact .refl _
        | symm w w' _ ih => exact ih.symm
        | trans w w' w'' _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
      exact fun u v huv => (hσg u).trans _ _ _ ((key _ _ (Quotient.exact huv)).trans _ _ _
        ((hσg v).symm _ _))
  obtain ⟨L, hL⟩ :=
    PairingSaddle.exists_isSurface_repairs hP fP hQ fQ hps hd f g hf hg hfs hgs
  have hκ : Function.Surjective fun z => Quotient.mk (pairSetoid D₂ D₁ f₂ f₁) (π z) := fun C => by
    induction C using Quotient.inductionOn with
    | h w => exact ⟨σ w, congrArg _ (hπσ w)⟩
  refine nonempty_presentation_of_isSurface hL hfs hgs (fun z => Quotient.mk _ (π z)) hκ _ _ ?_
    (fun z => pieceOfStack_symm_mk hs (π z)) (fun u v huv => ?_) _ fun p => ?_
  · rintro (z | z) <;> rfl
  · have hσ : ∀ z, (Setoid.ker f ⊔ Setoid.ker g) z (σ (π z)) := fun z =>
      (le_sup_right : Setoid.ker g ≤ _) ((hg _ _).2 (hσg z))
    have hfσ : ∀ {w w'}, PairingSaddle.SameCircle P Q (σ w) (σ w') →
        (Setoid.ker f ⊔ Setoid.ker g) (σ w) (σ w') := fun h =>
      (le_sup_left : Setoid.ker f ≤ _) ((hf _ _).2 h)
    have key : ∀ w w', pairSetoid D₂ D₁ f₂ f₁ w w' →
        (Setoid.ker f ⊔ Setoid.ker g) (σ w) (σ w') := fun w w' hw => by
      induction hw with
      | rel w w' hw =>
        rcases w with w | w <;> rcases w' with w' | w'
        · rcases w with x | l <;> rcases w' with x' | l' <;> try exact hw.elim
          exact hfσ (.rel _ _ (hw.imp (fun h => congrArg (Sum.inl ∘ Sum.inl) h.symm)
            fun h => congrArg (Sum.inl ∘ Sum.inl) h.symm))
        · obtain ⟨j, rfl, rfl⟩ := hw
          exact (le_sup_right : Setoid.ker g ≤ _) ((hg _ _).2 (gstep (hin j).1))
        · exact hw.elim
        · rcases w with x | l <;> rcases w' with x' | l' <;> try exact hw.elim
          exact hfσ (.rel _ _ (hw.imp (fun h => congrArg (Sum.inr ∘ Sum.inl) h.symm)
            fun h => congrArg (Sum.inr ∘ Sum.inl) h.symm))
      | refl w => exact Setoid.refl' _ _
      | symm w w' _ ih => exact Setoid.symm' _ ih
      | trans w w' w'' _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
    exact Setoid.trans' _ (hσ u)
      (Setoid.trans' _ (key _ _ (Quotient.exact huv)) (Setoid.symm' _ (hσ v)))
  · rw [middleSaddles, card_filter_eq_two_mul d (F := fun i => Quotient.mk
      (pairSetoid D₂ D₁ f₂ f₁) (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))) fun i => Quotient.sound
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))),
      Nat.mul_div_cancel_left _ two_pos]
    simp only [ps, List.map_map, Multiset.coe_countP, List.countP_map]
    show _ = List.countP (fun i => decide (Quotient.mk (pairSetoid D₂ D₁ f₂ f₁)
      (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))) = p)) _
    rw [← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter,
      ← Finset.filter_val, Finset.filter_filter]
    rfl

end KhovanovArc
