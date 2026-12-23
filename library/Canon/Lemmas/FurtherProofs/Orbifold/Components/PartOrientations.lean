/-
The linearised equations over four-orbifolds with two ends whose slices are divided into parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SwappedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueSigns

/-!
# Orientations and the parts of the slices

A cobordism has one incoming and one outgoing end, and their slices are disjoint unions of parts.
So it is also a cobordism between the parts.  The linearised equations have orientations which
belong to the same two-form, for whole ends and for ends in parts.  They agree up to the signs of
the two limits, which do not depend on the cobordism.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.withLimits_eq`: the connections with
  given limits.
* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.isMultiple`: **the
  orientations for whole ends and for ends in parts.**
-/

open Function MeasureTheory Set
open FurtherProofs.InstantonKnot (ImaginaryForm carried corner corner_carried isInvertible_carried
  liftForm)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.Orbifold.LongNeck (bothLabels bothSigns)
open SliceDatum (Label)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle.Ends

section Classes

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {W : F.Ends N ε}
  {W' : F.Ends N' ε'} {v : ∀ k, (N k).UnitForm} {v' : ∀ k, (N' k).UnitForm}
  {x : ∀ k, Label (v k)} {x' : ∀ k, Label (v' k)} (hN : ∀ k, (N k).term.IsRegular)
  (hN' : ∀ k, (N' k).term.IsRegular)
  {K : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {G₀ : T.Metric}
  (hK : K ∈ W.labelClass x G₀) (hK' : K ∈ W'.labelClass x' G₀)
include hN hN' hK hK'

private theorem labelClass_subset (G : T.Metric) : W.labelClass x G ⊆ W'.labelClass x' G := by
  intro U hU
  have h := (W.hasEnds_isMoving hN).2 x
  have h1 := add_mem_labelClass (((W'.hasEnds_isMoving hN').2 x').add_mem hK' G)
    ((h.isOperatorClass G).sub_mem (h.add_mem hK G) hU)
  rwa [add_sub_cancel] at h1

/-- Classes of operators with given limits at two lists of ends agree if they have a common
element. -/
theorem labelClass_eq_of_mem : W.labelClass x = W'.labelClass x' :=
  funext fun G => (labelClass_subset hN hN' hK hK' G).antisymm (labelClass_subset hN' hN hK' hK G)

end Classes

end QuaternionBundle.Ends

section TwoSided

variable {N N' : SliceDatum J} {π π' : Type*} [Fintype π] [Fintype π'] [DecidableEq π]
  [DecidableEq π'] {P : π → SliceDatum J} {P' : π' → SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice}
  {j' : ∀ a, OpenPartialHomeomorph (P' a).Slice N'.Slice} {D : N.NormalSigns} {D' : N'.NormalSigns}
  {DP : ∀ a, (P a).NormalSigns} {DP' : ∀ a, (P' a).NormalSigns} {h : D.HasParts DP j}
  {h' : D'.HasParts DP' j'} {r : π → ℕ} {r' : π' → ℕ} {c : N.CriticalClass → ℤˣ}
  {c' : N'.CriticalClass → ℤˣ} (hc : h.ArePartSigns r c) (hc' : h'.ArePartSigns r' c')
  (hr : Injective r) (hr' : Injective r') (hN : N.term.IsRegular)
  (hN' : N'.term.IsRegular) (hP : ∀ a, (P a).term.IsRegular) (hP' : ∀ a, (P' a).term.IsRegular)
  {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) fun _ : Fin 1 => N')
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {W' : F.Ends (Sum.elim P P') (Sum.elim (fun _ => -1) fun _ => 1)}
  (hi : ∀ a p, (W'.endAt (.inl a)).map p = (W.endAt (.inl 0)).map (p.1, j a p.2))
  (ho : ∀ a p, (W'.endAt (.inr a)).map p = (W.endAt (.inr 0)).map (p.1, j' a p.2)) {w : F.TwoForm}
  (hw : W.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D') k).unitForm) w)
  {σ σ'} (hσ : W.AreFormSigns (bothSigns (fun _ : Fin 1 => D) fun _ : Fin 1 => D') (fun _ => 0) w σ)
  (hσ' : W'.AreFormSigns (bothSigns DP DP') (Sum.elim r r') w σ') {b : {b // N.term.IsCritical b}}
  {b' : {b // N'.term.IsCritical b}} {p q : ℕ}
  {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
  (i : S.IsInvertible)
  (h₁ : corner S ∈ W.labelClass (bothLabels (DK := fun _ => D) (DN := fun _ => D')
    (fun _ => .inl b) fun _ => .inl b') 1)
  (h₂ : corner S ∈ (h.divide W).labelClass (bothLabels (DK := DP) (DN := fun _ => D')
    (fun a => .inl (h.restrict a b)) fun _ => .inl b') 1)
  (h₃ : corner S ∈ W'.labelClass (bothLabels (DK := DP) (DN := DP')
    (fun a => .inl (h.restrict a b)) fun a => .inl (h'.restrict a b')) 1)
include hc hc' hr hr' hN hN' hP hP' hi ho hw hσ hσ' i h₁ h₂ h₃

/-- **The signs for whole ends** and for ends in parts. -/
private theorem eq_mul_of_parts :
    σ' (bothLabels (fun a => .inl (h.restrict a b)) fun a => .inl (h'.restrict a b')) 1 S =
      c ⟦b⟧ * c' ⟦b'⟧ * σ (bothLabels (fun _ => .inl b) fun _ => .inl b') 1 S := by
  have hw₁ := h.isAtEnds (h.isDivided W) hw
  obtain ⟨σ₁, hσ₁⟩ := hw₁.exists_areFormSigns (r := Sum.elim r fun _ => 0)
    (Sum.rec hP fun _ => hN') (eq_of_sign_eq (by norm_num) hr (injective_of_subsingleton _))
  have h4 := hc.eq_of_incoming hr hN hP (fun _ => hN') (injective_of_subsingleton _) (by simp)
    (fun _ _ => .rfl) i (h.isDivided W) hw hσ hσ₁ h₁ h₂
  have h5 := hc'.eq_of_outgoing hr' hN' hP' hP (W := (h.divide W).swap) (W' := W'.swap)
    hr (fun _ _ => .rfl) (fun _ _ => .rfl) i ⟨ho, hi⟩ hw₁.swap hσ₁.swap hσ'.swap
    (b := b') (y := fun a => .inl (h.restrict a b))
    (by rwa [QuaternionBundle.Ends.labelClass_swap, swapLabels_bothLabels])
    (by rwa [QuaternionBundle.Ends.labelClass_swap, swapLabels_bothLabels])
  rw [swapLabels_bothLabels, swapLabels_bothLabels] at h5
  rw [h5, h4]
  ring

end TwoSided

section Orientations

variable {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {Q : Family F Λ}
  {x : ∀ k, (N k).CriticalClass} {K : Set (M → PropertyP.FormSpace)} (hx : W.withLimits x ⊆ K)
  {o : Q.Signs (W.withLimits x)} {o' : Q.Signs K}

/-- Orientations of the linearised equations at the connections with limits agree up to a sign if
they do so at the connections which tend to given critical connections. -/
theorem isMultiple_mono_of_near (ho : o.IsInvariant) (ho' : o'.IsInvariant) {e : ℤˣ}
    (h : ∀ B : ∀ k, {B // (N k).term.IsCritical B}, (fun k => ⟦B k⟧) = x →
      ∀ z : T.FieldSpace {z : Λ × (M → PropertyP.FormSpace) | z.2 ∈ W.withLimits x},
        F.theory.IsField z.1.2 → z.1.2 ∈ W.near B → ∀ {p q : ℕ}
          (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
            Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)),
          corner S = Q.operator z.1.1 z.1.2 → S.IsInvertible →
            o'.sign ⟨z.1, hx z.2⟩ S = e * o.sign z S) :
    o.IsMultiple e (o'.mono fun _ hz => hx hz) := by
  intro z p q S hS hi
  have hA := Q.isField_of_isInvertible hS hi
  obtain ⟨B, g, rfl, hA', hB⟩ := QuaternionBundle.Ends.exists_gaugeTransform_mem_near hA z.2
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  have h1 : corner (carried (F.jetAction g) (F.lpAction g) S) =
      Q.operator z.1.1 (F.gaugeTransform (fun y => (g.1.1 y)⁻¹) z.1.2) :=
    (corner_carried (a := F.jetAction g) (b := F.lpAction g) S).trans
      ((congrArg (fun U => (F.lpAction g).toContinuousLinearMap ∘L U ∘L
        (F.jetAction g).symm.toContinuousLinearMap) hS).trans
          (Q.operator_smul hC z.1.1 g ⟨z.1.2, hA⟩).symm)
  exact ((ho' g ⟨z.1, hx z.2⟩ ⟨_, hx (W.near_subset B hB)⟩ hA rfl hS hi).symm.trans
    (h B rfl ⟨(z.1.1, _), W.near_subset B hB⟩ hA' hB _ h1 (isInvertible_carried hi))).trans
      (congrArg ((e : ℤ) * ·) (ho g z _ hA rfl hS hi))

end Orientations

section Parts

variable {N N' : SliceDatum J} {π π' : Type*} [Fintype π] [Fintype π'] [DecidableEq π]
  [DecidableEq π'] {P : π → SliceDatum J} {P' : π' → SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice}
  {j' : ∀ a, OpenPartialHomeomorph (P' a).Slice N'.Slice} {D : N.NormalSigns} {D' : N'.NormalSigns}
  {DP : ∀ a, (P a).NormalSigns} {DP' : ∀ a, (P' a).NormalSigns} {h : D.HasParts DP j}
  {h' : D'.HasParts DP' j'} {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) fun _ : Fin 1 => N')
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {W' : F.Ends (Sum.elim P P') (Sum.elim (fun _ => -1) fun _ => 1)}
  (hi : ∀ a p, (W'.endAt (.inl a)).map p = (W.endAt (.inl 0)).map (p.1, j a p.2))
  (ho : ∀ a p, (W'.endAt (.inr a)).map p = (W.endAt (.inr 0)).map (p.1, j' a p.2))
  {r : π → ℕ} {r' : π' → ℕ} {c : N.CriticalClass → ℤˣ}
  {c' : N'.CriticalClass → ℤˣ} (hc : h.ArePartSigns r c) (hc' : h'.ArePartSigns r' c')
  (hr : Injective r) (hr' : Injective r') (hN : N.term.IsRegular)
  (hN' : N'.term.IsRegular) (hP : ∀ a, (P a).term.IsRegular) (hP' : ∀ a, (P' a).term.IsRegular)
  {w : F.TwoForm}
  (hw : W.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D') k).unitForm) w)
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {Q : Family F Λ}
  (hQ : Q.IsCylindrical W) (hQ' : Q.IsCylindrical W') {o : ∀ x, Q.Signs (W.withLimits x)}
  {o' : ∀ x, Q.Signs (W'.withLimits x)} (hoi : ∀ x, (o x).IsInvariant)
  (hoi' : ∀ x, (o' x).IsInvariant)
  (hoσ : W.IsOrientedBy (bothSigns (fun _ : Fin 1 => D) fun _ : Fin 1 => D') (fun _ => 0) w o)
  (hoσ' : W'.IsOrientedBy (bothSigns DP DP') (Sum.elim r r') w o')
  {x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N') k).CriticalClass}
  {x' : ∀ e, (Sum.elim P P' e).CriticalClass}
  (hx : ∀ a, x' (.inl a) = h.restrictClass a (x (.inl 0)))
  (hx' : ∀ a, x' (.inr a) = h'.restrictClass a (x (.inr 0)))
  (hxx' : W.withLimits x ⊆ W'.withLimits x')
include hi ho hc hc' hr hr' hN hN' hP hP' hw hQ hQ' hoi hoi' hoσ hoσ' hx hx'

private theorem isMultiple_of_parts : (o x).IsMultiple (c (x (.inl 0)) * c' (x (.inr 0)))
    ((o' x').mono fun _ hz => hxx' hz) := by
  obtain ⟨σ, hσ, hoσ⟩ := hoσ
  obtain ⟨σ', hσ', hoσ'⟩ := hoσ'
  refine isMultiple_mono_of_near hxx' (hoi x) (hoi' _) fun B hB z hz hzB p q S hS i => ?_
  subst hB
  obtain ⟨b, b', rfl⟩ : ∃ (b : {b // N.term.IsCritical b}) (b' : {b // N'.term.IsCritical b}),
      B = fun | .inl _ => b | .inr _ => b' :=
    ⟨B (.inl 0), B (.inr 0), funext fun k => by
      rcases k with k | k <;> obtain rfl : k = 0 := Subsingleton.elim k 0 <;> rfl⟩
  let B' : ∀ e, {B // (Sum.elim P P' e).term.IsCritical B}
    | .inl a => h.restrict a b
    | .inr a => h'.restrict a b'
  have hB' : z.1.2 ∈ W'.near B' := by
    obtain ⟨A₀, R, hA₀, hn, h1⟩ := hzB
    exact ⟨A₀, R, hA₀, hn, Sum.rec
      (fun a t y ht => (congrArg A₀ (hi a (t, y))).trans (h1 (.inl 0) t (j a y) ht))
      fun a t y ht => (congrArg A₀ (ho a (t, y))).trans (h1 (.inr 0) t (j' a y) ht)⟩
  let G := hQ.metricAt z.1.1
  have h1 := hoσ z.1.1 G rfl _ hz hzB S hS i
  have h2 (x') (hx' : x' = fun e => ⟦B' e⟧) (hz' : z.1.2 ∈ W'.withLimits x') :
      (o' x').sign ⟨z.1, hz'⟩ S = σ' (fun k => .inl (B' k)) G S := by
    subst hx'
    exact (hoσ' z.1.1 G rfl B' hz hB' S hS i).symm
  have h3 := hQ.operator_mem_labelClass (v := fun k => (bothSigns (fun _ : Fin 1 => D)
    (fun _ : Fin 1 => D') k).unitForm) (l := z.1.1) hz hzB
  have h4 := hQ'.operator_mem_labelClass (v := fun k => (bothSigns DP DP' k).unitForm)
    (l := z.1.1) hz hB'
  have h5 := (hQ.divide (ε' := Sum.elim (fun _ => -1) fun _ => 1)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (h.toAreLocalParts.sum
      (SliceDatum.areLocalParts_refl fun _ : Fin 1 => N'))).operator_mem_labelClass
    (v := fun k => (bothSigns DP (fun _ : Fin 1 => D') k).unitForm) (l := z.1.1)
    (B := fun | .inl a => h.restrict a b | .inr _ => b') hz (by
      obtain ⟨A₀, R, hA₀, hn, h5⟩ := hzB
      exact ⟨A₀, R, hA₀, hn, Sum.rec (fun a t y => h5 (.inl 0) t (j a y)) fun k => h5 (.inr k)⟩)
  refine (h2 x' (funext (Sum.rec hx hx')) _).trans (Eq.trans ?_ (congrArg _ h1))
  rw [bothLabels_inl] at h3 h4 h5 ⊢
  rw [bothLabels_inl]
  have h6 := QuaternionBundle.Ends.labelClass_eq_of_mem (Sum.rec (fun _ => hN) fun _ => hN')
    (Sum.rec hP hP') h3 h4
  have h7 := QuaternionBundle.Ends.labelClass_eq_of_mem (Sum.rec (fun _ => hN) fun _ => hN')
    (Sum.rec hP fun _ => hN') h3 h5
  refine (hσ.areLabelSigns.orientsMoving _).isMultiple (h6 ▸ hσ'.areLabelSigns.orientsMoving _)
    (c := (c ⟦b⟧ : ℤ) * c' ⟦b'⟧) (z₀ := 1) (fun p q S hS i => ?_) G S (hS ▸ h3) i
  exact eq_mul_of_parts hc hc' hr hr' hN hN' hP hP' hi ho hw hσ hσ' i hS
    ((congrFun h7 1).subset hS) ((congrFun h6 1).subset hS)

end Parts

namespace SliceDatum.NormalSigns.HasParts

variable {N N' : SliceDatum J} {π π' : Type*} {P : π ⊕ π' → SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P (.inl a)).Slice N.Slice}
  {j' : ∀ a, OpenPartialHomeomorph (P (.inr a)).Slice N'.Slice} {D : N.NormalSigns}
  {D' : N'.NormalSigns} {DP : ∀ e, (P e).NormalSigns} {h : D.HasParts (fun a => DP (.inl a)) j}
  {h' : D'.HasParts (fun a => DP (.inr a)) j'}
  {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) fun _ : Fin 1 => N')
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {W' : F.Ends P (Sum.elim (fun _ => -1) fun _ => 1)}
  (hi : ∀ a p, (W'.endAt (.inl a)).map p = (W.endAt (.inl 0)).map (p.1, j a p.2))
  (ho : ∀ a p, (W'.endAt (.inr a)).map p = (W.endAt (.inr 0)).map (p.1, j' a p.2))
  {x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N') k).CriticalClass}
  {x' : ∀ e, (P e).CriticalClass} (hx : ∀ a, x' (.inl a) = h.restrictClass a (x (.inl 0)))
  (hx' : ∀ a, x' (.inr a) = h'.restrictClass a (x (.inr 0)))
include hi ho hx hx'

omit [I.Boundaryless] [T2Space M] in
/-- **The connections with given limits** at whole ends and at ends in parts. -/
theorem withLimits_eq : W'.withLimits x' = W.withLimits x := by
  obtain ⟨P, P', rfl⟩ : ∃ P₁ P₂, P = Sum.elim P₁ P₂ := ⟨_, _, (Sum.elim_comp_inl_inr P).symm⟩
  have hS := h.toAreLocalParts.sum h'.toAreLocalParts
  have h2 : x' = fun e => hS.restrictClass e (x (Sum.map _ _ e)) := funext (Sum.rec hx hx')
  rw [← W.withLimits_divide (ε' := Sum.elim (fun _ => -1) fun _ => 1)
    (Sum.rec (fun _ => rfl) fun _ => rfl) hS x, h2]
  refine ext fun A => exists₂_congr fun A₀ R => and_congr_right' (and_congr_right'
    (forall_congr' (Sum.rec (fun a => ?_) fun a => ?_)))
  · exact exists_congr fun B => and_congr_right' (forall₃_congr fun t y _ =>
      (congrArg (fun x => A₀ x = liftForm (B.1 y)) (hi a (t, y))).to_iff)
  · exact exists_congr fun B => and_congr_right' (forall₃_congr fun t y _ =>
      (congrArg (fun x => A₀ x = liftForm (B.1 y)) (ho a (t, y))).to_iff)

variable [Fintype π] [Fintype π'] [DecidableEq π] [DecidableEq π'] {r : π ⊕ π' → ℕ}
  {c : N.CriticalClass → ℤˣ} {c' : N'.CriticalClass → ℤˣ}
  (hc : h.ArePartSigns (fun a => r (.inl a)) c) (hc' : h'.ArePartSigns (fun a => r (.inr a)) c')
  (hr : Injective fun a => r (.inl a)) (hr' : Injective fun a => r (.inr a))
  (hN : N.term.IsRegular) (hN' : N'.term.IsRegular) (hP : ∀ e, (P e).term.IsRegular) {w : F.TwoForm}
  (hw : W.IsAtEnds (fun k => (bothSigns (fun _ : Fin 1 => D) (fun _ : Fin 1 => D') k).unitForm) w)
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {Q : Family F Λ}
  (hQ : Q.IsCylindrical W) (hQ' : Q.IsCylindrical W') {o : ∀ x, Q.Signs (W.withLimits x)}
  {o' : ∀ x, Q.Signs (W'.withLimits x)} (hoi : ∀ x, (o x).IsInvariant)
  (hoi' : ∀ x, (o' x).IsInvariant)
  (hoσ : W.IsOrientedBy (bothSigns (fun _ : Fin 1 => D) fun _ : Fin 1 => D') (fun _ => 0) w o)
  (hoσ' : W'.IsOrientedBy DP r w o')
include hc hc' hr hr' hN hN' hP hw hQ hQ' hoi hoi' hoσ hoσ'

/-- **The orientations for whole ends** and for ends in parts. -/
theorem ArePartSigns.isMultiple : (o x).IsMultiple (c (x (.inl 0)) * c' (x (.inr 0)))
    ((o' x').mono fun _ hz => (withLimits_eq (h := h) (h' := h') hi ho hx hx').ge hz) := by
  obtain ⟨P, P', rfl⟩ : ∃ P₁ P₂, P = Sum.elim P₁ P₂ := ⟨_, _, (Sum.elim_comp_inl_inr P).symm⟩
  obtain ⟨DP, DP', rfl⟩ : ∃ D₁ D₂, DP = bothSigns D₁ D₂ :=
    ⟨fun a => DP (.inl a), fun a => DP (.inr a), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  obtain ⟨r, r', rfl⟩ : ∃ r₁ r₂, r = Sum.elim r₁ r₂ := ⟨_, _, (Sum.elim_comp_inl_inr r).symm⟩
  exact isMultiple_of_parts hi ho hc hc' hr hr' hN hN' (fun a => hP (.inl a)) (fun a => hP (.inr a))
    hw hQ hQ' hoi hoi' hoσ hoσ' hx hx' _

end SliceDatum.NormalSigns.HasParts

end FurtherProofs.Orbifold
