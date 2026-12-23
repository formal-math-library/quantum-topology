/-
The signs over four-orbifolds with two families of ends, in the other order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CylinderEnds

/-!
# The order of two families of ends

The ends of a four-orbifold are listed in two families.  The signs which belong to a two-form do not
depend on the family which comes first.

## Main definition

* `FurtherProofs.Orbifold.swapLabels`: the limits in the other order.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.labelClass_swap`: the operators with given limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.swap`: **the signs.**
-/

open Filter Function MeasureTheory Set
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm Multiplies core endClass)
open FurtherProofs.PropertyP (neckLeft)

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
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ' : Type*} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {D : ∀ k, (N k).NormalSigns} {D' : ∀ k, (N' k).NormalSigns} {ε : κ → ℝ}
  {ε' : κ' → ℝ}

/-- The limits for two families of slices in the other order. -/
def swapLabels (x : ∀ k, Label (bothSigns D' D k).unitForm) :
    ∀ k, Label (bothSigns D D' k).unitForm :=
  bothLabels (fun k => x (.inr k)) fun k => x (.inl k)

theorem swapLabels_bothLabels (x : ∀ k, Label (D k).unitForm) (y : ∀ k, Label (D' k).unitForm) :
    swapLabels (bothLabels y x) = bothLabels x y := rfl

namespace QuaternionBundle.Ends

variable {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

private theorem pieces_swap_inl (k : κ') : W.swap.pieces (.inl k) = W.pieces (.inr k) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  funext r
  refine LongNeck.pieces_eq (fun x => congrArg (fun t => neckLeft (t / r.1 - 1)) ?_)
    (fun _ => rfl) fun _ => rfl
  unfold lateTimeOn
  rw [biUnion_singleton, biUnion_singleton]
  rfl

private theorem pieces_swap_inr (k : κ) : W.swap.pieces (.inr k) = W.pieces (.inl k) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  funext r
  refine LongNeck.pieces_eq (fun x => congrArg (fun t => neckLeft (t / r.1 - 1)) ?_)
    (fun _ => rfl) fun _ => rfl
  unfold lateTimeOn
  rw [biUnion_singleton, biUnion_singleton]
  rfl

variable [Fintype κ] [Fintype κ']

/-- The operators with given limits do not depend on the order of the ends. -/
theorem labelClass_swap (x : ∀ k, Label (bothSigns D' D k).unitForm) (G : T.Metric) :
    W.swap.labelClass x G = W.labelClass (swapLabels x) G := by
  have h1 : core W.swap.pieces = core W.pieces := funext fun a => by
    rw [core, core, Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
    exact congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun k _ => by rw [pieces_swap_inr k]; rfl)
      (Finset.sum_congr rfl fun k _ => by rw [pieces_swap_inl k]; rfl))
  unfold labelClass endClass
  rw [h1]
  ext K
  refine and_congr_right fun _ => ⟨fun h => Sum.rec (fun k => ?_) fun k => ?_, fun h => Sum.rec
    (fun k => ?_) fun k => ?_⟩
  · exact pieces_swap_inr (W := W) k ▸ h (.inr k)
  · exact pieces_swap_inl (W := W) k ▸ h (.inl k)
  · exact (pieces_swap_inl (W := W) k).symm ▸ h (.inr k)
  · exact (pieces_swap_inr (W := W) k).symm ▸ h (.inl k)

variable {w : F.TwoForm}

omit [Fintype κ] [Fintype κ'] [I.Boundaryless] [T2Space M] in
/-- The two-form at the ends in the other order. -/
theorem IsAtEnds.swap (hw : W.IsAtEnds (fun k => (bothSigns D D' k).unitForm) w) :
    W.swap.IsAtEnds (fun k => (bothSigns D' D k).unitForm) w :=
  hw.imp fun _ h => Sum.rec (fun k => h (.inr k)) fun k => h (.inl k)

variable [DecidableEq κ] [DecidableEq κ'] {r : κ ⊕ κ' → ℕ}
  {σ : (∀ k, Label (bothSigns D D' k).unitForm) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}

omit [Fintype κ] [Fintype κ'] in
private theorem swapLabels_update_inl (x : ∀ k, Label (bothSigns D' D k).unitForm) (k : κ')
    (t : Label (D' k).unitForm) :
    swapLabels (update x (.inl k) t) = update (swapLabels x) (.inr k) t := by
  refine funext (Sum.rec (fun j => ?_) fun j => ?_)
  · exact (update_of_ne Sum.inr_ne_inl t x).trans
      (update_of_ne Sum.inl_ne_inr t (swapLabels x)).symm
  · rcases eq_or_ne j k with rfl | h
    · exact (update_self (Sum.inl j) t x).trans (update_self (Sum.inr j) t (swapLabels x)).symm
    · exact (update_of_ne (Sum.inl_injective.ne h) t x).trans
        (update_of_ne (Sum.inr_injective.ne h) t (swapLabels x)).symm

omit [Fintype κ] [Fintype κ'] in
private theorem swapLabels_update_inr (x : ∀ k, Label (bothSigns D' D k).unitForm) (k : κ)
    (t : Label (D k).unitForm) :
    swapLabels (update x (.inr k) t) = update (swapLabels x) (.inl k) t := by
  refine funext (Sum.rec (fun j => ?_) fun j => ?_)
  · rcases eq_or_ne j k with rfl | h
    · exact (update_self (Sum.inr j) t x).trans (update_self (Sum.inl j) t (swapLabels x)).symm
    · exact (update_of_ne (Sum.inr_injective.ne h) t x).trans
        (update_of_ne (Sum.inl_injective.ne h) t (swapLabels x)).symm
  · exact (update_of_ne Sum.inl_ne_inr t x).trans
      (update_of_ne Sum.inr_ne_inl t (swapLabels x)).symm

omit [DecidableEq κ] [DecidableEq κ'] in
private theorem sum_degree_swapLabels (x : ∀ k, Label (bothSigns D' D k).unitForm) :
    ∑ k, (bothSigns D' D k).degree (x k) = ∑ k, (bothSigns D D' k).degree (swapLabels x k) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
  rfl

omit [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
/-- The sums of the degrees at earlier ends. -/
private theorem finsum_swapLabels (x : ∀ k, Label (bothSigns D' D k).unitForm) (e : ℝ) (n : ℕ) :
    (∑ᶠ (j) (_ : Sum.elim ε' ε j = e ∧
      OrderDual.toDual ((r ∘ Sum.swap) j) < OrderDual.toDual n), (bothSigns D' D j).degree (x j)) =
    ∑ᶠ (j) (_ : Sum.elim ε ε' j = e ∧ OrderDual.toDual (r j) < OrderDual.toDual n),
      (bothSigns D D' j).degree (swapLabels x j) :=
  (finsum_congr (Sum.rec (fun _ => rfl) fun _ => rfl)).trans
    (finsum_comp_equiv (Equiv.sumComm κ' κ))

omit [DecidableEq κ] [DecidableEq κ'] in
private theorem labelSign_swap_inl (x : ∀ k, Label (bothSigns D' D k).unitForm) (k : κ')
    (t : Label (D' k).unitForm) : labelSign (Sum.elim ε' ε) (r ∘ Sum.swap)
      (fun k => (bothSigns D' D k).degree) 0 x (.inl k) t =
      labelSign (Sum.elim ε ε') r (fun k => (bothSigns D D' k).degree) 0 (swapLabels x) (.inr k)
        t :=
  congrArg₂ (fun a b : ZMod 2 => (if ε' k = 1 then (-1 : ℤ) ^ (((D' k).degree (x (.inl k)) +
    (D' k).degree t) * (0 + a)).val else 1) * (-1) ^ (((D' k).degree (x (.inl k)) +
      (D' k).degree t) * b).val) (sum_degree_swapLabels x) (finsum_swapLabels x _ _)

omit [DecidableEq κ] [DecidableEq κ'] in
private theorem labelSign_swap_inr (x : ∀ k, Label (bothSigns D' D k).unitForm) (k : κ)
    (t : Label (D k).unitForm) : labelSign (Sum.elim ε' ε) (r ∘ Sum.swap)
      (fun k => (bothSigns D' D k).degree) 0 x (.inr k) t =
      labelSign (Sum.elim ε ε') r (fun k => (bothSigns D D' k).degree) 0 (swapLabels x) (.inl k)
        t :=
  congrArg₂ (fun a b : ZMod 2 => (if ε k = 1 then (-1 : ℤ) ^ (((D k).degree (x (.inr k)) +
    (D k).degree t) * (0 + a)).val else 1) * (-1) ^ (((D k).degree (x (.inr k)) +
      (D k).degree t) * b).val) (sum_degree_swapLabels x) (finsum_swapLabels x _ _)

omit [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
private theorem swapLabels_smul (g : ∀ k, (Sum.elim N' N k).bundle.gaugeGroup)
    (x : ∀ k, Label (bothSigns D' D k).unitForm) :
    ∃ g' : ∀ k, (Sum.elim N N' k).bundle.gaugeGroup, (∀ k, g' (.inl k) = g (.inr k)) ∧
      (∀ k, g' (.inr k) = g (.inl k)) ∧
        swapLabels (fun k => g k • x k) = fun k => g' k • swapLabels x k :=
  ⟨Sum.rec (fun k => g (.inr k)) fun k => g (.inl k), fun _ => rfl, fun _ => rfl,
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩

omit [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
private theorem swapLabels_complex (C : ∀ k, SliceDatum.ComplexTerm (bothSigns D' D k).unitForm) :
    ∃ C' : ∀ k, SliceDatum.ComplexTerm (bothSigns D D' k).unitForm,
      swapLabels (fun k => .inr (C k)) = fun k => .inr (C' k) :=
  ⟨Sum.rec (fun k => C (.inr k)) fun k => C (.inl k), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩

/-- **The signs which belong to a two-form** do not depend on the order of the ends. -/
theorem AreFormSigns.swap (h : W.AreFormSigns (bothSigns D D') r w σ) :
    W.swap.AreFormSigns (bothSigns D' D) (r ∘ Sum.swap) w fun x => σ (swapLabels x) where
  hasParity x G := by
    rw [labelClass_swap, sum_degree_swapLabels]
    exact h.hasParity _ G
  isMultiple_complexSigns C := by
    obtain ⟨C', hC⟩ := swapLabels_complex C
    rw [labelClass_swap, hC]
    exact h.isMultiple_complexSigns C'
  areLabelSigns :=
    { orients := Sum.rec (fun k => h.areLabelSigns.orients (.inr k))
        fun k => h.areLabelSigns.orients (.inl k)
      isMultiple_smul := Sum.rec (fun k => h.areLabelSigns.isMultiple_smul (.inr k))
        fun k => h.areLabelSigns.isMultiple_smul (.inl k)
      isMultiple_complexSigns := Sum.rec (fun k => h.areLabelSigns.isMultiple_complexSigns (.inr k))
        fun k => h.areLabelSigns.isMultiple_complexSigns (.inl k)
      mul_self := fun x => Sum.rec
        (fun k t => (congrArg₂ (· * ·) (labelSign_swap_inl x k t) (labelSign_swap_inl x k t)).trans
          (h.areLabelSigns.mul_self _ (.inr k) t))
        fun k t => (congrArg₂ (· * ·) (labelSign_swap_inr x k t) (labelSign_swap_inr x k t)).trans
          (h.areLabelSigns.mul_self _ (.inl k) t)
      smul := fun g x => by
        obtain ⟨g', h1, h2, h3⟩ := swapLabels_smul g x
        refine Sum.rec (fun k t => ?_) fun k t => ?_
        · refine (labelSign_swap_inl _ k _).trans (Eq.trans ?_ (labelSign_swap_inl x k t).symm)
          rw [h3, ← h2]
          exact h.areLabelSigns.smul g' (swapLabels x) (.inr k) t
        · refine (labelSign_swap_inr _ k _).trans (Eq.trans ?_ (labelSign_swap_inr x k t).symm)
          rw [h3, ← h1]
          exact h.areLabelSigns.smul g' (swapLabels x) (.inl k) t
      eq_one := fun C => by
        obtain ⟨C', hC⟩ := swapLabels_complex C
        refine Sum.rec (fun k t => ?_) fun k t => ?_
        · refine (labelSign_swap_inl _ k _).trans ?_
          rw [hC]
          exact h.areLabelSigns.eq_one C' (.inr k) t
        · refine (labelSign_swap_inr _ k _).trans ?_
          rw [hC]
          exact h.areLabelSigns.eq_one C' (.inl k) t
      orientsMoving := fun x => by
        rw [show W.swap.labelClass x = W.labelClass (swapLabels x) from funext (labelClass_swap x)]
        exact h.areLabelSigns.orientsMoving _
      multiplies := fun x => by
        refine Sum.rec (fun k t G => ?_) fun k t G => ?_
        · rw [labelClass_swap, labelClass_swap]
          exact (congrArg₂ (fun P χ => Multiplies atTop P χ _ _ _ _ _ _) (pieces_swap_inl k)
            (labelSign_swap_inl x k t)).mpr ((congrArg (fun y => Multiplies atTop _ _
              (W.labelClass y G) (σ y G) _ _ _ _) (swapLabels_update_inl x k t)).mpr
                (h.areLabelSigns.multiplies (swapLabels x) (.inr k) t G))
        · rw [labelClass_swap, labelClass_swap]
          exact (congrArg₂ (fun P χ => Multiplies atTop P χ _ _ _ _ _ _) (pieces_swap_inr k)
            (labelSign_swap_inr x k t)).mpr ((congrArg (fun y => Multiplies atTop _ _
              (W.labelClass y G) (σ y G) _ _ _ _) (swapLabels_update_inr x k t)).mpr
                (h.areLabelSigns.multiplies (swapLabels x) (.inl k) t G)) }

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
