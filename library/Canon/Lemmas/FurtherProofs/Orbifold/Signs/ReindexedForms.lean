/-
Signs which belong to a two-form, for the ends in another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns

/-!
# Two-forms and the order of the ends

The ends of a four-orbifold may be listed in another way.  The operators with given limits at the
ends stay the same, and so do the signs which belong to a self-dual two-form.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.labelClass_comp`: the operators with given limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.isOrientedBy`: **orientations which
  belong to a two-form** do so for the ends in another order.
-/

open scoped Manifold
open Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm core endClass endSign endSigns)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open SliceDatum (ComplexTerm Label)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ κ' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ}
  {D : ∀ k, (N k).NormalSigns} {D' : ∀ k, (N' k).NormalSigns} {r : κ → ℕ} {r' : κ' → ℕ}
  {w : F.TwoForm}

/-- **Two-forms** which are given at the ends are so for the ends in another order. -/
theorem IsReindexed.isAtEnds (h : W'.IsReindexed W e) (hD : ∀ k, HEq (D' k) (D (e k)))
    (hw : W.IsAtEnds (fun k => (D k).unitForm) w) :
    W'.IsAtEnds (fun k => (D' k).unitForm) w := by
  refine h.elim (motive := fun {N' ε'} W' => ∀ D' : ∀ k, (N' k).NormalSigns,
    (∀ k, HEq (D' k) (D (e k))) → W'.IsAtEnds (fun k => (D' k).unitForm) w) (fun D' hD => ?_) D' hD
  obtain rfl : D' = fun k => D (e k) := funext fun k => eq_of_heq (hD k)
  exact hw.imp fun _ h k => h (e k)

/-- Functions on the ends in another order. -/
private theorem exists_eq_comp {κ κ' : Type*} {A : κ → Type*} (e : κ' ≃ κ) (x : ∀ k, A (e k)) :
    ∃ y : ∀ k, A k, x = fun k => y (e k) :=
  ⟨e.piCongrLeft A x, funext fun k => (e.piCongrLeft_apply_apply A x k).symm⟩

variable [I.Boundaryless] [T2Space M] [Fintype κ] [Fintype κ']

/-- **The operators with given limits** for the ends in another order. -/
theorem labelClass_comp (W : F.Ends N ε) (e : κ' ≃ κ) {v : ∀ k, (N k).UnitForm}
    (x : ∀ k, Label (v k)) (G : T.Metric) :
    (W.comp e).labelClass (v := fun k => v (e k)) (fun k => x (e k)) G = W.labelClass x G := by
  have h1 : core (W.comp e).pieces = core W.pieces := funext fun a => by
    refine congrArg (_ - ·) ((Finset.sum_congr rfl fun k _ => ?_).trans
      (e.sum_comp fun k => (W.pieces k a).tail))
    rw [(W.pieces_comp e k).1]
  refine Set.ext fun L => ?_
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [h1]
  refine and_congr_right fun _ => ⟨fun h k => ?_, fun h k => ?_⟩
  · obtain ⟨k, rfl⟩ := e.surjective k
    rw [← (W.pieces_comp e k).1]
    exact h k
  · rw [(W.pieces_comp e k).1]
    exact h (e k)

private theorem labelSign_comp {d : ∀ k, Label (D k).unitForm → ZMod 2}
    (x : ∀ k, Label (D k).unitForm) (k : κ') (t : Label (D (e k)).unitForm) :
    labelSign (v := fun k => (D (e k)).unitForm) (fun k => ε (e k)) (fun k => r (e k))
      (fun k => d (e k)) 0 (fun k => x (e k)) k t = labelSign ε r d 0 x (e k) t := by
  have h1 : ∑ k, d (e k) (x (e k)) = ∑ k, d k (x k) := e.sum_comp fun k => d k (x k)
  have h2 := finsum_comp_equiv e (f := fun j =>
    ∑ᶠ _ : ε j = ε (e k) ∧ OrderDual.toDual (r j) < OrderDual.toDual (r (e k)), d j (x j))
  simp only [labelSign, endSign, h1, h2]

variable [DecidableEq κ] [DecidableEq κ']

/-- **Signs which belong to a two-form** do so for the ends in another order. -/
private theorem AreFormSigns.comp {σ : (∀ k, Label (D k).unitForm) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (h : W.AreFormSigns D r w σ) :
    (W.comp e).AreFormSigns (fun k => D (e k)) (fun k => r (e k)) w
      fun x => σ (e.piCongrLeft (fun k => Label (D k).unitForm) x) := by
  have h1 (x : ∀ k, Label (D k).unitForm) :
      e.piCongrLeft (fun k => Label (D k).unitForm) (fun k => x (e k)) = x :=
    (e.piCongrLeft _).eq_symm_apply.1 rfl
  have hσ := h.areLabelSigns
  have hx := exists_eq_comp (A := fun k => Label (D k).unitForm) e
  have hC := exists_eq_comp (A := fun k => ComplexTerm (D k).unitForm) e
  have hs (x : ∀ k, Label (D k).unitForm) (k : κ') (t : Label (D (e k)).unitForm) :
      labelSign (v := fun k => (D (e k)).unitForm) (fun k => ε (e k)) (fun k => r (e k))
        (fun k => (D (e k)).degree) 0 (fun k => x (e k)) k t =
          labelSign ε r (fun k => (D k).degree) 0 x (e k) t :=
    labelSign_comp (d := fun k => (D k).degree) x k t
  refine ⟨fun x G => ?_, ⟨fun k => hσ.orients (e k), fun k => hσ.isMultiple_smul (e k),
    fun k => hσ.isMultiple_complexSigns (e k), fun x k t => ?_, fun g x k t => ?_, fun C k t => ?_,
    fun x => ?_, fun x k t G => ?_⟩, fun C => ?_⟩
  · obtain ⟨x, rfl⟩ := hx x
    rw [labelClass_comp, e.sum_comp fun k => (D k).degree (x k)]
    exact h.hasParity x G
  · obtain ⟨x, rfl⟩ := hx x
    exact (congrArg₂ (· * ·) (hs x k t) (hs x k t)).trans (hσ.mul_self x (e k) t)
  · obtain ⟨x, rfl⟩ := hx x
    obtain ⟨g, rfl⟩ := exists_eq_comp (A := fun k => (N k).bundle.gaugeGroup) e g
    exact (hs (fun k => g k • x k) k (g (e k) • t)).trans
      ((hσ.smul g x (e k) t).trans (hs x k t).symm)
  · obtain ⟨C, rfl⟩ := hC C
    exact (hs (fun k => .inr (C k)) k (.inr t)).trans (hσ.eq_one C (e k) t)
  · obtain ⟨x, rfl⟩ := hx x
    rw [h1, show (W.comp e).labelClass (v := fun k => (D (e k)).unitForm) (fun k => x (e k)) =
      W.labelClass x from funext fun G => W.labelClass_comp e x G]
    exact hσ.orientsMoving x
  · obtain ⟨x, rfl⟩ := hx x
    have h2 : update (fun k => x (e k)) k t = fun j => update x (e k) t (e j) :=
      (update_comp_eq_of_injective' x e.injective k t).symm
    rw [h2, hs, labelClass_comp, labelClass_comp, h1, h1, (W.pieces_comp e k).1]
    exact hσ.multiplies x (e k) t G
  · obtain ⟨C, rfl⟩ := hC C
    have h2 := W.labelClass_comp e (fun k => .inr (C k) : ∀ k, Label (D k).unitForm) 1
    have h3 := h1 fun k => .inr (C k)
    rw [h2, h3]
    exact h.isMultiple_complexSigns C

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {o : ∀ x, P.Signs (W.withLimits x)}

/-- **Orientations which belong to a two-form** do so for the ends in another order. -/
theorem IsReindexed.isOrientedBy (h : W'.IsReindexed W e) (hD : ∀ k, HEq (D' k) (D (e k)))
    (hr : ∀ k, r' k = r (e k)) (ho : W.IsOrientedBy D r w o) :
    W'.IsOrientedBy D' r' w (h.signs o) := by
  refine h.elim (motive := fun {N' ε'} W' => ∀ (h : W'.IsReindexed W e)
    (D' : ∀ k, (N' k).NormalSigns), (∀ k, HEq (D' k) (D (e k))) →
      W'.IsOrientedBy D' r' w (h.signs o)) (fun h D' hD => ?_) h D' hD
  obtain rfl : r' = fun k => r (e k) := funext hr
  obtain rfl : D' = fun k => D (e k) := funext fun k => eq_of_heq (hD k)
  obtain ⟨σ, hσ, h1⟩ := ho
  refine ⟨_, hσ.comp, fun l G hG B A hA hB p q S hS hi => ?_⟩
  obtain ⟨B, rfl⟩ := exists_eq_comp (A := fun k => {B // (N k).term.IsCritical B}) e B
  have h2 : A ∈ W.near B := by
    obtain ⟨A₀, R, hA₀, hn, h2⟩ := hB
    refine ⟨A₀, R, hA₀, hn, fun k => ?_⟩
    obtain ⟨k, rfl⟩ := e.surjective k
    exact h2 k
  have h3 : e.piCongrLeft (fun k => Label (D k).unitForm) (fun k => .inl (B (e k))) =
      fun k => .inl (B k) := (e.piCongrLeft _).eq_symm_apply.1 rfl
  have h4 {x x' : ∀ k, (N k).CriticalClass} (hx : x = x') (h : A ∈ W.withLimits x)
      (h' : A ∈ W.withLimits x') : (o x).sign ⟨(l, A), h⟩ S = (o x').sign ⟨(l, A), h'⟩ S := by
    subst hx
    rfl
  refine (congrArg (fun x => σ x G S) h3).trans ((h1 l G hG B hA h2 S hS hi).trans ?_)
  exact h4 (h.limits_eq fun _ => .rfl).symm _ _

end FurtherProofs.Orbifold.QuaternionBundle.Ends
