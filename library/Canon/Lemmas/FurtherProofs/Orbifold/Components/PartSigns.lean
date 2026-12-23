/-
The signs over four-orbifolds with an end whose slice is divided into parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.JoinedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SharedHalves
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.AttachedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndStretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CylinderForm

/-!
# Signs and the parts of a slice

A slice is the disjoint union of parts.  A four-orbifold with this slice at an end also has one end
for each part.  Both lists of ends have signs which belong to the same two-form.  These signs agree
up to a sign which depends only on the limit over the slice, and not on the four-orbifold.

The proof joins the end to a cylinder over the slice, as a whole and in parts.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts D DP j`: a slice with signs `D` is the
  union of parts with signs `DP`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsDivided`: ends with the parts of a slice.
* `FurtherProofs.Orbifold.IsStatic`: ends of a cylinder over the slice.
* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns r c`: the signs `c` compare
  the signs over the cylinder.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.exists_arePartSigns`: they exist.
* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.eq_of_incoming`,
  `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.eq_of_outgoing`: **they
  compare the signs over all four-orbifolds.**
-/

open Filter Function MeasureTheory Set
open FurtherProofs.InstantonKnot (ImaginaryForm IsMultiple corner isInvertible_carried liftForm
  pathForm)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.Orbifold.LongNeck (AreGluedForms bothLabels bothSigns)
open SliceDatum (AreLocalParts Label)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Two families of ends of different signs: the signs and the places in the order are enough. -/
theorem eq_of_sign_eq {κ κ' : Type*} {δ δ' : ℝ} (hδ : δ ≠ δ') {r : κ ⊕ κ' → ℕ}
    (hr : Injective fun k => r (.inl k)) (hr' : Injective fun k => r (.inr k)) :
    ∀ j k, Sum.elim (fun _ : κ => δ) (fun _ : κ' => δ') j = Sum.elim (fun _ => δ) (fun _ => δ') k →
      r j = r k → j = k := by
  rintro (j | j) (k | k) h h'
  · exact congrArg _ (hr h')
  · exact absurd h hδ
  · exact absurd h hδ.symm
  · exact congrArg _ (hr' h')

section Neck

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {v : ∀ k, (N k).UnitForm} {w : F.TwoForm}

omit [I.Boundaryless] [T2Space M] in
/-- The two-form on the halves of a late neck. -/
theorem eventually_areGluedForms (hw : W.IsAtEnds v w) (k : κ) :
    ∀ᶠ r : Ioi (0 : ℝ) in atTop, AreGluedForms (W.endNeck k r.2) w (v k).twoForm w := by
  obtain ⟨R, hR⟩ := hw
  filter_upwards [eventually_ge_atTop (⟨max (2 * R) 1, by simp⟩ : Ioi (0 : ℝ))] with r hr
  have h1 : 2 * R ≤ r.1 := (le_max_left _ _).trans hr
  have h0 : 0 < r.1 := r.2
  refine ⟨fun _ _ => rfl, fun p hp => hR k (p.1 + ε k * (2 * r.1 + 3), p.2) ?_⟩
  rw [PropertyP.lateTime_lt_iff (by linarith)] at hp
  rw [mul_add, ← mul_assoc, W.sign_mul_self k]
  linarith

end Neck

variable {N : SliceDatum J} {π : Type*} {P : π → SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice}

/-- The slice `N` is the disjoint union of the parts `P a`, and the signs belong to the same
one-form. -/
structure SliceDatum.NormalSigns.HasParts (D : N.NormalSigns) (DP : ∀ a, (P a).NormalSigns)
    (j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice) : Prop extends
      AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j where
  toFun_unitForm (a : π) (y : (P a).Slice) :
    (DP a).unitForm.toFun y = D.unitForm.toFun (j a y)

/-- The ends `W'` are the ends `W` with the parts of the first slice. -/
structure QuaternionBundle.Ends.IsDivided {κ : Type*} {K : κ → SliceDatum J} {δ : ℝ} {ε : κ → ℝ}
    (W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => δ) ε))
    (W' : F.Ends (Sum.elim P K) (Sum.elim (fun _ => δ) ε))
    (j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice) : Prop where
  map_inl (a : π) (p : ℝ × (P a).Slice) :
    (W'.endAt (.inl a)).map p = (W.endAt (.inl 0)).map (p.1, j a p.2)
  map_inr (k : κ) (p : ℝ × (K k).Slice) : (W'.endAt (.inr k)).map p = (W.endAt (.inr k)).map p

namespace SliceDatum.NormalSigns.HasParts

variable {D : N.NormalSigns} {DP : ∀ a, (P a).NormalSigns} (h : D.HasParts DP j)
include h

section Divide

variable {κ : Type*} {K : κ → SliceDatum J} {δ : ℝ} {ε : κ → ℝ}

/-- The ends with the parts of the first slice. -/
def divide (W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => δ) ε)) :
    F.Ends (Sum.elim P K) (Sum.elim (fun _ => δ) ε) :=
  W.divide (h.toAreLocalParts.sum (areLocalParts_refl K)).toAreParts
    (Sum.rec (fun _ => rfl) fun _ => rfl)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] in
theorem isDivided (W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => δ) ε)) :
    W.IsDivided (h.divide W) j :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit [I.Boundaryless] [T2Space M] in
theorem isAtEnds {DK : ∀ k, (K k).NormalSigns} {w : F.TwoForm}
    {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => δ) ε)}
    {W' : F.Ends (Sum.elim P K) (Sum.elim (fun _ => δ) ε)} (hW : W.IsDivided W' j)
    (hw : W.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) DK k).unitForm) w) :
    W'.IsAtEnds (fun k => (bothSigns DP DK k).unitForm) w := by
  obtain ⟨R, hR⟩ := hw
  exact ⟨R, Sum.rec (fun a p hp => (congrArg w.toFun (hW.map_inl a p)).trans
    ((hR (.inl 0) (p.1, j a p.2) hp).trans (h.toFun_unitForm a p.2).symm)) fun k p hp =>
      (congrArg w.toFun (hW.map_inr k p)).trans (hR (.inr k) p hp)⟩

end Divide

end SliceDatum.NormalSigns.HasParts

section Cylinder

variable {D : N.NormalSigns} {DP : ∀ a, (P a).NormalSigns} {ε : Fin 1 ⊕ Fin 1 → ℝ}
  {V : N.bundle.cylinder.Ends (Sum.elim (fun _ : Fin 1 => N) fun _ : Fin 1 => N) ε}

/-- The ends of a cylinder begin at some times. -/
structure IsStatic
    (V : N.bundle.cylinder.Ends (Sum.elim (fun _ : Fin 1 => N) fun _ : Fin 1 => N) ε) : Prop where
  inl (k : Fin 1) (p : ℝ × N.Slice) : ((V.endAt (.inl k)).map p).2 = p.2
  inr (k : Fin 1) (p : ℝ × N.Slice) : ((V.endAt (.inr k)).map p).2 = p.2
  isCylindrical : (N.family Unit).IsCylindrical V

private theorem isStatic_cylinder : IsStatic N.cylinder :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, N.isCylindricalAfter_family.isCylindrical⟩

private theorem isStatic_laterCylinder (c : ℝ) : IsStatic (N.laterCylinder c) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, N.isCylindrical_laterCylinder c⟩

theorem isStatic_swap_laterCylinder (c : ℝ) : IsStatic (N.laterCylinder c).swap :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, (N.isCylindrical_laterCylinder c).swap⟩

theorem IsStatic.isAtEnds (hV : IsStatic V) :
    V.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D) k).unitForm)
      D.unitForm.twoForm :=
  ⟨0, Sum.rec (fun k p _ => congrArg D.unitForm.toFun (hV.inl k p)) fun k p _ =>
    congrArg D.unitForm.toFun (hV.inr k p)⟩

private theorem IsStatic.constant_mem_near (hV : IsStatic V) (b : {b // N.term.IsCritical b}) :
    (pathForm fun _ => b.1) ∈ V.near fun | .inl _ => b | .inr _ => b :=
  ⟨_, 0, b.2.1.path.isConnection_pathForm, .refl _ _,
    Sum.rec (fun k t y _ => congrArg (fun y => liftForm (b.1 y)) (hV.inl k (t, y))) fun k t y _ =>
      congrArg (fun y => liftForm (b.1 y)) (hV.inr k (t, y))⟩

theorem bothLabels_inl {η κ : Type*} {K : η → SliceDatum J} {L : κ → SliceDatum J}
    {DK : ∀ k, (K k).NormalSigns} {DL : ∀ k, (L k).NormalSigns}
    (B : ∀ k, {B // (Sum.elim K L k).term.IsCritical B}) :
    (fun k => .inl (B k) : ∀ k, Label (bothSigns DK DL k).unitForm) =
      bothLabels (fun k => .inl (B (.inl k))) fun k => .inl (B (.inr k)) :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)

/-- The linearised equation at a constant connection. -/
theorem IsStatic.operator_mem (hV : IsStatic V) (b : {b // N.term.IsCritical b}) :
    (N.family Unit).operator () (pathForm fun _ => b.1) ∈ V.labelClass (bothLabels
      (DK := fun _ => D) (DN := fun _ => D) (fun _ => .inl b) fun _ => .inl b) 1 := by
  have h1 := hV.isCylindrical.operator_mem_labelClass
    (v := fun k => (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D) k).unitForm) (l := ())
    (SliceDatum.isField_constant b.2.1) (hV.constant_mem_near b)
  rw [bothLabels_inl] at h1
  exact h1

section Divide

variable {δ δ' : ℝ} {V : N.bundle.cylinder.Ends
    (Sum.elim (fun _ : Fin 1 => N) fun _ : Fin 1 => N) (Sum.elim (fun _ => δ) fun _ => δ')}
  (hV : IsStatic V) (h : D.HasParts DP j) (b : {b // N.term.IsCritical b})
include hV

private theorem IsStatic.constant_mem_near_divide : (pathForm fun _ => b.1) ∈ (h.divide V).near
    fun | .inl a => h.restrict a b | .inr _ => b :=
  ⟨_, 0, b.2.1.path.isConnection_pathForm, .refl _ _, Sum.rec (fun a t y _ =>
    congrArg (fun y => liftForm (b.1 y)) (hV.inl 0 (t, j a y))) fun k t y _ =>
      congrArg (fun y => liftForm (b.1 y)) (hV.inr k (t, y))⟩

theorem IsStatic.operator_mem_divide [Fintype π] :
    (N.family Unit).operator () (pathForm fun _ => b.1) ∈ (h.divide V).labelClass (bothLabels
      (DK := DP) (DN := fun _ => D) (fun a => .inl (h.restrict a b)) fun _ => .inl b) 1 := by
  have h1 := (hV.isCylindrical.divide (Sum.rec (fun _ => rfl) fun _ => rfl) (h.toAreLocalParts.sum
    (SliceDatum.areLocalParts_refl fun _ : Fin 1 => N))).operator_mem_labelClass
    (v := fun k => (bothSigns DP (fun _ : Fin 1 => D) k).unitForm) (l := ())
    (SliceDatum.isField_constant b.2.1) (hV.constant_mem_near_divide h b)
  rw [bothLabels_inl] at h1
  exact h1

omit h b in
/-- The signs for whole ends. -/
theorem IsStatic.exists_areFormSigns (hδ : δ ≠ δ') (D : N.NormalSigns)
    (hN : N.term.IsRegular) :
    ∃ σ, V.AreFormSigns (bothSigns (fun _ : Fin 1 => D) fun _ : Fin 1 => D) (fun _ => 0)
      D.unitForm.twoForm σ :=
  hV.isAtEnds.exists_areFormSigns (Sum.rec (fun _ => hN) fun _ => hN)
    (eq_of_sign_eq hδ (injective_of_subsingleton _) (injective_of_subsingleton _))

omit b in
/-- The signs for ends in parts. -/
theorem IsStatic.exists_areFormSigns_divide [Fintype π] [DecidableEq π] (hδ : δ ≠ δ')
    {r : π → ℕ} (hr : Injective r) (hN : N.term.IsRegular) (hP : ∀ a, (P a).term.IsRegular) :
    ∃ σ, (h.divide V).AreFormSigns (bothSigns DP fun _ : Fin 1 => D) (Sum.elim r fun _ => 0)
      D.unitForm.twoForm σ :=
  (h.isAtEnds (h.isDivided V) hV.isAtEnds).exists_areFormSigns (Sum.rec hP fun _ => hN)
    (eq_of_sign_eq hδ hr (injective_of_subsingleton _))

end Divide

private theorem IsStatic.exists_corner_eq (hV : IsStatic V) (D : N.NormalSigns)
    (hN : N.term.IsRegular) (b : {b // N.term.IsCritical b}) :
    ∃ (p q : ℕ) (S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)),
      corner S = (N.family Unit).operator () (pathForm fun _ => b.1) ∧ S.IsInvertible :=
  ((V.hasEnds_isMoving (v := fun k => (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D)
    k).unitForm) (Sum.rec (fun _ => hN) fun _ => hN)).2 _).isOperatorClass _
      |>.exists_corner_eq (hV.operator_mem b)

section Halves

variable (h : D.HasParts DP j) {κ : Type*} {K : κ → SliceDatum J} [Fintype κ] [DecidableEq κ]
  [Fintype π] [DecidableEq π]
  {DK : ∀ k, (K k).NormalSigns} (hN : N.term.IsRegular) (hP : ∀ a, (P a).term.IsRegular)
  (hK : ∀ k, (K k).term.IsRegular) {w : F.TwoForm} {r₁ : Fin 1 ⊕ κ → ℕ} {r₂ : Fin 1 ⊕ Fin 1 → ℕ}
  {r₁' : π ⊕ κ → ℕ} {r₂' : π ⊕ Fin 1 → ℕ}
  (hr₁ : Injective fun k => r₁ (.inr k))
  (hr₁' : ∀ k k', r₁ (.inr k) < r₁ (.inr k') ↔ r₁' (.inr k) < r₁' (.inr k'))
  (hr₂' : ∀ k k', r₁' (.inl k) < r₁' (.inl k') ↔ r₂' (.inl k) < r₂' (.inl k')) {σ₁ σ₁' σ₂ σ₂'}
  {x : ∀ k, Label (bothSigns (fun _ : Fin 1 => D) DK k).unitForm}
  {y : ∀ k, Label (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D) k).unitForm}
  {x' : ∀ k, Label (bothSigns DP DK k).unitForm}
  {y' : ∀ k, Label (bothSigns DP (fun _ : Fin 1 => D) k).unitForm}
  (hxy : ∀ k : Fin 1, x (.inl k) = y (.inl k)) (hxy' : ∀ k : π, x' (.inl k) = y' (.inl k))
  (hx : ∀ k : κ, x (.inr k) = x' (.inr k)) (hy : ∀ k : Fin 1, y (.inr k) = y' (.inr k))
  {p₁ q₁ p₂ q₂ : ℕ}
  {S₁ : F.imaginaryForms.jets × (Fin p₁ → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q₁ → ℝ)}
  {S₂ : N.bundle.cylinder.imaginaryForms.jets × (Fin p₂ → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q₂ → ℝ)}
  (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
include h hN hP hK hr₁ hr₁' hr₂' hxy hxy' hx hy i₁ i₂

/-- The signs if the parts belong to an outgoing end and to an incoming end of the cylinder. -/
private theorem mul_eq_mul_outgoing
    {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => 1) fun _ => -1)}
    {W' : F.Ends (Sum.elim P K) (Sum.elim (fun _ => 1) fun _ => -1)} (hW : W.IsDivided W' j)
    (hw : W.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) DK k).unitForm) w)
    (hσ₁ : W.AreFormSigns (bothSigns (fun _ : Fin 1 => D) DK) r₁ w σ₁)
    (hσ₁' : W'.AreFormSigns (bothSigns DP DK) r₁' w σ₁')
    (hσ₂ : (N.laterCylinder 4).AreFormSigns (bothSigns (fun _ : Fin 1 => D) fun _ : Fin 1 => D) r₂
      D.unitForm.twoForm σ₂)
    (hσ₂' : (h.divide (N.laterCylinder 4)).AreFormSigns (bothSigns DP fun _ : Fin 1 => D) r₂'
      D.unitForm.twoForm σ₂')
    (h₃ : corner S₁ ∈ W.labelClass x 1) (h₃' : corner S₁ ∈ W'.labelClass x' 1)
    (h₄ : corner S₂ ∈ (N.laterCylinder 4).labelClass y 1)
    (h₄' : corner S₂ ∈ (h.divide (N.laterCylinder 4)).labelClass y' 1) :
    σ₁ x 1 S₁ * σ₂ y 1 S₂ = σ₁' x' 1 S₁ * σ₂' y' 1 S₂ := by
  have hX (r : Ioi (0 : ℝ)) : (W.endNeck (.inl 0) r.2).JoinsEnds F W (N.laterCylinder 4) :=
    (W.joinsEnds_endNeck (.inl 0) r.2 rfl).divide
      (SliceDatum.areLocalParts_refl fun _ : Fin 1 => N).toAreParts
      (fun e _ => by rw [Subsingleton.elim e 0]; rfl) fun _ _ => rfl
  have hX' (r : Ioi (0 : ℝ)) :
      (W.endNeck (.inl 0) r.2).JoinsEnds F W' (h.divide (N.laterCylinder 4)) :=
    (hX r).divide h.toAreParts hW.map_inl fun _ _ => rfl
  choose W₁ hW₁ using fun r => (hX r).exists_hasOuterEnds
  have hW₁' (r : Ioi (0 : ℝ)) : (W.endNeck (.inl 0) r.2).HasOuterEnds W'
      (h.divide (N.laterCylinder 4)) (W₁ r) :=
    ⟨fun k p hp => ((hW₁ r).apply_left k p hp).trans (congrArg _ (hW.map_inr k p).symm),
      (hW₁ r).apply_right⟩
  have hw₁ (r : Ioi (0 : ℝ)) :
      (W₁ r).IsAtEnds (fun k => (bothSigns DK (fun _ : Fin 1 => D) k).unitForm) w := by
    obtain ⟨R, hR⟩ := hw
    have hr : 0 < r.1 := r.2
    refine ⟨max R 0, Sum.rec (fun k p hp => ?_) fun k p hp => ?_⟩
    · rw [(hW₁ r).apply_left k p ((le_max_right _ _).trans_lt hp)]
      exact hR (.inr k) p ((le_max_left _ _).trans_lt hp)
    · rw [(hW₁ r).apply_right k p ((le_max_right _ _).trans_lt hp)]
      refine hR (.inl 0) (p.1 + 1 + 4 + 1 * (2 * r.1 + 3), p.2) ?_
      have h1 : R < 1 * p.1 := (le_max_left _ _).trans_lt hp
      change R < 1 * (p.1 + 1 + 4 + 1 * (2 * r.1 + 3))
      linarith
  choose σ hσ using fun r => (hw₁ r).exists_areFormSigns (D := bothSigns DK fun _ : Fin 1 => D)
    (r := Sum.elim (fun k => r₁ (.inr k)) fun _ => 0) (Sum.rec hK fun _ => hN)
    (eq_of_sign_eq (by norm_num) hr₁ (injective_of_subsingleton _))
  have hV := (isStatic_laterCylinder (N := N) 4).isAtEnds (D := D)
  exact LongNeck.mul_eq_mul (X := fun r => W.endNeck (.inl 0) r.2) (map_val_Ioi_atTop 0).le
    (fun _ => hN) hP hK (fun _ => hN) (eventually_areGluedForms hw (.inl 0)) hw₁ hσ hX hW₁ hX' hW₁'
    hw hV (h.isAtEnds hW hw) (h.isAtEnds (h.isDivided _) hV) (by simp) hr₂' (fun _ _ => .rfl) hr₁'
    (by simp) (by simp) hσ₁ hσ₂ hσ₁' hσ₂' hxy hxy' hx hy h₃ h₃' h₄
    h₄' i₁ i₂

/-- The signs if the parts belong to an incoming end and to an outgoing end of the cylinder. -/
private theorem mul_eq_mul_incoming
    {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => -1) fun _ => 1)}
    {W' : F.Ends (Sum.elim P K) (Sum.elim (fun _ => -1) fun _ => 1)} (hW : W.IsDivided W' j)
    (hw : W.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) DK k).unitForm) w)
    (hσ₁ : W.AreFormSigns (bothSigns (fun _ : Fin 1 => D) DK) r₁ w σ₁)
    (hσ₁' : W'.AreFormSigns (bothSigns DP DK) r₁' w σ₁')
    (hσ₂ : (N.laterCylinder (-4)).swap.AreFormSigns (bothSigns (fun _ : Fin 1 => D)
      fun _ : Fin 1 => D) r₂ D.unitForm.twoForm σ₂)
    (hσ₂' : (h.divide (N.laterCylinder (-4)).swap).AreFormSigns (bothSigns DP fun _ : Fin 1 => D)
      r₂' D.unitForm.twoForm σ₂')
    (h₃ : corner S₁ ∈ W.labelClass x 1) (h₃' : corner S₁ ∈ W'.labelClass x' 1)
    (h₄ : corner S₂ ∈ (N.laterCylinder (-4)).swap.labelClass y 1)
    (h₄' : corner S₂ ∈ (h.divide (N.laterCylinder (-4)).swap).labelClass y' 1) :
    σ₂ y 1 S₂ * σ₁ x 1 S₁ = σ₂' y' 1 S₂ * σ₁' x' 1 S₁ := by
  have hX (r : Ioi (0 : ℝ)) :
      (W.endNeck (.inl 0) r.2).swap.JoinsEnds F (N.laterCylinder (-4)).swap W :=
    (W.joinsEnds_swap_endNeck (.inl 0) r.2 rfl).divide
      (SliceDatum.areLocalParts_refl fun _ : Fin 1 => N).toAreParts
      (fun _ _ => rfl) fun e _ => by rw [Subsingleton.elim e 0]; rfl
  have hX' (r : Ioi (0 : ℝ)) : (W.endNeck (.inl 0) r.2).swap.JoinsEnds F
      (h.divide (N.laterCylinder (-4)).swap) W' :=
    (hX r).divide h.toAreParts (fun _ _ => rfl) hW.map_inl
  choose W₁ hW₁ using fun r => (hX r).exists_hasOuterEnds
  have hW₁' (r : Ioi (0 : ℝ)) : (W.endNeck (.inl 0) r.2).swap.HasOuterEnds
      (h.divide (N.laterCylinder (-4)).swap) W' (W₁ r) :=
    ⟨(hW₁ r).apply_left, fun k p hp =>
      ((hW₁ r).apply_right k p hp).trans (congrArg _ (hW.map_inr k p).symm)⟩
  have hw₁ (r : Ioi (0 : ℝ)) :
      (W₁ r).IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) DK k).unitForm) w := by
    obtain ⟨R, hR⟩ := hw
    have hr : 0 < r.1 := r.2
    refine ⟨max R 0, Sum.rec (fun k p hp => ?_) fun k p hp => ?_⟩
    · rw [(hW₁ r).apply_left k p ((le_max_right _ _).trans_lt hp)]
      refine hR (.inl 0) (p.1 + -1 + -4 + -1 * (2 * r.1 + 3), p.2) ?_
      have h1 : R < -1 * p.1 := (le_max_left _ _).trans_lt hp
      change R < -1 * (p.1 + -1 + -4 + -1 * (2 * r.1 + 3))
      linarith
    · rw [(hW₁ r).apply_right k p ((le_max_right _ _).trans_lt hp)]
      exact hR (.inr k) p ((le_max_left _ _).trans_lt hp)
  choose σ hσ using fun r => (hw₁ r).exists_areFormSigns (D := bothSigns (fun _ : Fin 1 => D) DK)
    (r := Sum.elim (fun _ => 0) fun k => r₁ (.inr k)) (Sum.rec (fun _ => hN) hK)
    (eq_of_sign_eq (by norm_num) (injective_of_subsingleton _) hr₁)
  have hV := (isStatic_swap_laterCylinder (N := N) (-4)).isAtEnds (D := D)
  exact LongNeck.mul_eq_mul (X := fun r => (W.endNeck (.inl 0) r.2).swap) (r₁ := r₂) (r₂ := r₁)
    (r₁' := r₂') (r₂' := r₁') (map_val_Ioi_atTop 0).le
    (fun _ => hN) hP (fun _ => hN) hK ((eventually_areGluedForms hw (.inl 0)).mono fun _ h =>
      ⟨h.right, h.left⟩) hw₁ hσ hX hW₁ hX' hW₁' hV hw (h.isAtEnds (h.isDivided _) hV)
    (h.isAtEnds hW hw) (by simp) (fun k k' => (hr₂' k k').symm) (by simp)
    (by simp) (fun _ _ => .rfl) hr₁' hσ₂ hσ₁ hσ₂' hσ₁' (fun k => (hxy k).symm)
    (fun k => (hxy' k).symm) hy hx h₄ h₄' h₃ h₃' i₂ i₁

end Halves

private theorem eq_mul_of_mul_eq {a a' b b' x x' c : ℤ} (h : a * x = a' * x') (h' : a * b = a' * b')
    (hc : b' = c * b) (hb : b * b = 1) (ha : a' * a' = 1) : x' = c * x := by
  subst hc
  linear_combination -a' * h + a' * x * b * h' - a' * x * (a - a' * c) * hb + (c * x - x') * ha

private theorem eq_mul_of_mul_eq' {b b' x x' c : ℤ} (h : x * b = x' * b') (h' : b' = c * b)
    (hb : b * b = 1) (hc : c * c = 1) : x' = c * x := by
  subst h'
  linear_combination -c * b * h + (c * x - x' * c * c) * hb - x' * hc

namespace SliceDatum.NormalSigns.HasParts

variable [Fintype π] [DecidableEq π] (h : D.HasParts DP j) {r : π → ℕ}

/-- The signs `c` of the limits compare the signs over the cylinder for whole ends with those for
incoming ends in parts, which have the order `r`. -/
def ArePartSigns (r : π → ℕ) (c : N.CriticalClass → ℤˣ) : Prop :=
  ∀ ⦃σ σ'⦄, N.cylinder.AreFormSigns (bothSigns (fun _ : Fin 1 => D) fun _ : Fin 1 => D)
      (fun _ => 0) D.unitForm.twoForm σ →
    (h.divide N.cylinder).AreFormSigns (bothSigns DP fun _ : Fin 1 => D) (Sum.elim r fun _ => 0)
      D.unitForm.twoForm σ' →
    ∀ b, IsMultiple (c ⟦b⟧)
      (N.cylinder.labelClass (bothLabels (DK := fun _ => D) (DN := fun _ => D) (fun _ => .inl b)
        fun _ => .inl b) 1)
      (σ (bothLabels (fun _ => .inl b) fun _ => .inl b) 1)
      (σ' (bothLabels (fun a => .inl (h.restrict a b)) fun _ => .inl b) 1)

omit [DecidableEq π] in
/-- Operators over the cylinder with given whole limits. -/
private theorem mem_labelClass_divide (hN : N.term.IsRegular) (b : {b // N.term.IsCritical b})
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (hK : K ∈ N.cylinder.labelClass (bothLabels (DK := fun _ => D) (DN := fun _ => D)
      (fun _ => .inl b) fun _ => .inl b) 1) :
    K ∈ (h.divide N.cylinder).labelClass (bothLabels (DK := DP) (DN := fun _ => D)
      (fun a => .inl (h.restrict a b)) fun _ => .inl b) 1 := by
  have h1 := (((N.cylinder.hasEnds_isMoving
    (v := fun k => (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D) k).unitForm)
      (Sum.rec (fun _ => hN) fun _ => hN)).2 _).isOperatorClass 1).sub_mem
        (isStatic_cylinder.operator_mem b) hK
  have h2 := QuaternionBundle.Ends.add_mem_labelClass (isStatic_cylinder.operator_mem_divide h b) h1
  rwa [add_sub_cancel] at h2

/-- **Signs of the limits exist.** -/
theorem exists_arePartSigns (hN : N.term.IsRegular) (hP : ∀ a, (P a).term.IsRegular)
    (hr : Injective r) : ∃ c, h.ArePartSigns r c := by
  have hV := isStatic_cylinder (N := N)
  obtain ⟨σ, hσ⟩ := hV.exists_areFormSigns (by norm_num) D hN
  obtain ⟨σ', hσ'⟩ := hV.exists_areFormSigns_divide h (by norm_num) hr hN hP
  choose e he he' using fun b => ((hσ.areLabelSigns.orientsMoving
    (bothLabels (fun _ => .inl b) fun _ => .inl b)).orients 1).exists_isMultiple
      (τ := σ' (bothLabels (fun a => .inl (h.restrict a b)) fun _ => .inl b) 1) ⟨fun h1 h2 =>
        ((hσ'.areLabelSigns.orientsMoving _).orients 1).mul_eq_sign
          (h.mem_labelClass_divide hN b h1) (h.mem_labelClass_divide hN b h2)⟩
      ((hσ.areLabelSigns.orientsMoving _).isOperatorClass 1)
  have h1 (b b' : {b // N.term.IsCritical b}) (hb : N.bundle.IsGaugeEquivalent b.1 b'.1) :
      e b = e b' := by
    obtain ⟨g, hg⟩ := QuaternionBundle.exists_boundedGaugeGroup (SliceDatum.isField_constant b.2.1)
      (SliceDatum.isField_constant b'.2.1) (SliceDatum.isGaugeEquivalent_constant hb)
    let A : N.bundle.cylinder.Field := ⟨_, SliceDatum.isField_constant b.2.1⟩
    have hg' : (g⁻¹ • A).1 = pathForm fun _ => b'.1 :=
      (congrArg (fun g : N.bundle.cylinder.boundedGaugeGroup =>
        N.bundle.cylinder.gaugeTransform g.1.1 A.1) (inv_inv g)).trans hg
    have h2 := (hσ.areLabelSigns.areGaugeSigns (Sum.rec (fun _ => hN) fun _ => hN)
      hV.isAtEnds.hasComplexSigns).carriesSigns (x := A) g⁻¹ 1
        (hV.constant_mem_near b) (show (g⁻¹ • A).1 ∈ _ from hg' ▸ hV.constant_mem_near b')
    have h3 := (hσ'.areLabelSigns.areGaugeSigns (Sum.rec hP fun _ => hN)
      (h.isAtEnds (h.isDivided _) hV.isAtEnds).hasComplexSigns).carriesSigns (x := A) g⁻¹ 1
        (hV.constant_mem_near_divide h b)
        (show (g⁻¹ • A).1 ∈ _ from hg' ▸ hV.constant_mem_near_divide h b')
    rw [bothLabels_inl, bothLabels_inl] at h2 h3
    obtain ⟨p, q, S, hS, i⟩ := hV.exists_corner_eq D hN b
    have h4 := hS ▸ hV.operator_mem (D := D) b
    have h5 := (he' b S h4 i).symm.trans
      ((h3.sign_eq (hS ▸ hV.operator_mem_divide h b) i).symm.trans
        ((he' b' _ (h2.corner_mem h4) (isInvertible_carried i)).trans
          (congrArg (e b' * ·) (h2.sign_eq h4 i))))
    have h6 := ((hσ.areLabelSigns.orientsMoving _).orients 1).mul_self h4 i
    exact mul_right_cancel₀ (left_ne_zero_of_mul (h6.trans_ne one_ne_zero)) h5
  refine ⟨fun x => ⟨e x.out, e x.out, he _, he _⟩, fun τ τ' hτ hτ' b p q S hS i => ?_⟩
  have h2 := h1 _ _ (Quotient.exact (Quotient.out_eq (⟦b⟧ : N.CriticalClass)))
  have h3 := he' b S hS i
  have h4 := hσ.isMultiple hτ (Sum.rec (fun _ => hN) fun _ => hN) _ _ S hS i
  have h5 := hσ'.isMultiple hτ' (Sum.rec hP fun _ => hN) _ _ S (h.mem_labelClass_divide hN b hS) i
  rw [h5, h4, one_mul, one_mul, h3]
  exact congrArg (· * _) h2.symm

variable {h} {c : N.CriticalClass → ℤˣ} (hc : h.ArePartSigns r c) (hr : Injective r)
  (hN : N.term.IsRegular) (hP : ∀ a, (P a).term.IsRegular) {κ : Type*} {K : κ → SliceDatum J}
  [Fintype κ] [DecidableEq κ] {DK : ∀ k, (K k).NormalSigns} (hK : ∀ k, (K k).term.IsRegular)
  {w : F.TwoForm} {r₁ : Fin 1 ⊕ κ → ℕ} {r₁' : π ⊕ κ → ℕ}
  (hr₁ : Injective fun k => r₁ (.inr k))
  (hr₁' : ∀ k k', r₁ (.inr k) < r₁ (.inr k') ↔ r₁' (.inr k) < r₁' (.inr k'))
  (hr₂' : ∀ k k', r₁' (.inl k) < r₁' (.inl k') ↔ r k < r k') {σ₁ σ₁'}
  {b : {b // N.term.IsCritical b}} {y : ∀ k, Label (DK k).unitForm} {p q : ℕ}
  {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
  (i : S.IsInvertible)
include hc hr hN hP hK hr₁ hr₁' hr₂' i

/-- **The signs for whole incoming ends** and for ends in parts. -/
theorem ArePartSigns.eq_of_incoming
    {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => -1) fun _ => 1)}
    {W' : F.Ends (Sum.elim P K) (Sum.elim (fun _ => -1) fun _ => 1)} (hW : W.IsDivided W' j)
    (hw : W.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) DK k).unitForm) w)
    (hσ₁ : W.AreFormSigns (bothSigns (fun _ : Fin 1 => D) DK) r₁ w σ₁)
    (hσ₁' : W'.AreFormSigns (bothSigns DP DK) r₁' w σ₁')
    (h₃ : corner S ∈ W.labelClass (bothLabels (DK := fun _ => D) (fun _ => .inl b) y) 1)
    (h₃' : corner S ∈ W'.labelClass (bothLabels (DK := DP) (fun a => .inl (h.restrict a b)) y) 1) :
    σ₁' (bothLabels (fun a => .inl (h.restrict a b)) y) 1 S =
      c ⟦b⟧ * σ₁ (bothLabels (fun _ => .inl b) y) 1 S := by
  have hV := isStatic_swap_laterCylinder (N := N) (-4)
  have hV₀ := isStatic_cylinder (N := N)
  obtain ⟨σ₂, hσ₂⟩ := hV.exists_areFormSigns (by norm_num) D hN
  obtain ⟨σ₂', hσ₂'⟩ := hV.exists_areFormSigns_divide h (by norm_num) hr hN hP
  obtain ⟨σ₃, hσ₃⟩ := hV₀.exists_areFormSigns (by norm_num) D hN
  obtain ⟨σ₃', hσ₃'⟩ := hV₀.exists_areFormSigns_divide h (by norm_num) hr hN hP
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := hV.exists_corner_eq D hN b
  obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := hV₀.exists_corner_eq D hN b
  have h4 := hS₂ ▸ hV.operator_mem (D := D) b
  have h4' := hS₂ ▸ hV.operator_mem_divide h b
  have h5 := hS₃ ▸ hV₀.operator_mem (D := D) b
  have h5' := hS₃ ▸ hV₀.operator_mem_divide h b
  have h6 := mul_eq_mul_incoming h hN hP hK hr₁ hr₁' hr₂' (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) i i₂ hW hw hσ₁ hσ₁' hσ₂ hσ₂' h₃ h₃' h4 h4'
  have h7 := mul_eq_mul_incoming h hN hP (fun _ => hN) (injective_of_subsingleton _)
    (by simp) (fun _ _ => .rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) i₃ i₂
    (h.isDivided _) hV₀.isAtEnds hσ₃ hσ₃' hσ₂ hσ₂' h5 h5' h4 h4'
  exact eq_mul_of_mul_eq h6 h7 (hc hσ₃ hσ₃' b S₃ h5 i₃)
    (((hσ₃.areLabelSigns.orientsMoving _).orients 1).mul_self h5 i₃)
    (((hσ₂'.areLabelSigns.orientsMoving _).orients 1).mul_self h4' i₂)

/-- **The signs for whole outgoing ends** and for ends in parts. -/
theorem ArePartSigns.eq_of_outgoing
    {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => 1) fun _ => -1)}
    {W' : F.Ends (Sum.elim P K) (Sum.elim (fun _ => 1) fun _ => -1)} (hW : W.IsDivided W' j)
    (hw : W.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) DK k).unitForm) w)
    (hσ₁ : W.AreFormSigns (bothSigns (fun _ : Fin 1 => D) DK) r₁ w σ₁)
    (hσ₁' : W'.AreFormSigns (bothSigns DP DK) r₁' w σ₁')
    (h₃ : corner S ∈ W.labelClass (bothLabels (DK := fun _ => D) (fun _ => .inl b) y) 1)
    (h₃' : corner S ∈ W'.labelClass (bothLabels (DK := DP) (fun a => .inl (h.restrict a b)) y) 1) :
    σ₁' (bothLabels (fun a => .inl (h.restrict a b)) y) 1 S =
      c ⟦b⟧ * σ₁ (bothLabels (fun _ => .inl b) y) 1 S := by
  have hV := isStatic_laterCylinder (N := N) 4
  obtain ⟨σ₂, hσ₂⟩ := hV.exists_areFormSigns (by norm_num) D hN
  obtain ⟨σ₂', hσ₂'⟩ := hV.exists_areFormSigns_divide h (by norm_num) hr hN hP
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := hV.exists_corner_eq D hN b
  have h4 := hS₂ ▸ hV.operator_mem (D := D) b
  have h4' := hS₂ ▸ hV.operator_mem_divide h b
  have h6 := mul_eq_mul_outgoing h hN hP hK hr₁ hr₁' hr₂' (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) i i₂ hW hw hσ₁ hσ₁' hσ₂ hσ₂' h₃ h₃' h4 h4'
  have h7 := hc.eq_of_incoming hr hN hP (fun _ => hN) (injective_of_subsingleton _) (by simp)
    (fun _ _ => .rfl) i₂ (h.isDivided _) hV.isAtEnds hσ₂ hσ₂' h4 h4'
  exact eq_mul_of_mul_eq' h6 h7 (((hσ₂.areLabelSigns.orientsMoving _).orients 1).mul_self h4 i₂)
    (Int.units_coe_mul_self _)

end SliceDatum.NormalSigns.HasParts

end Cylinder

end FurtherProofs.Orbifold
