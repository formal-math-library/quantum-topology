/-
Exchanging the two greatest arrows of a quiver in one representation.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrderIndependence

/-!
# Exchanging the two greatest arrows

Two neighbours in the order of the arrows are exchanged within one algebra: the matrices of the
greater one are conjugated by the inverse moment matrices of the other.  The moment matrices of all
arrows but the conjugated one and the quantum moment map stay the same.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {G : Q.MatrixFamily d B}
  {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B} {e f : Q.I₁}

/-- Conjugating the greater one of two neighbours by the inverse moment matrices of the other and
exchanging them keeps the quantum moment map. -/
theorem momentProduct_exchange [DecidableEq Q.I₁] [Fintype Q.I₁] {o' : LinearOrder Q.I₁}
    [o : LinearOrder Q.I₁] (hx : IsExchange o o' e f) (h : IsLocalizedFamily q G Gs Gt) (v : Q.I₀) :
    @momentProduct k _ B _ _ Q _ d o' _ ((q : k) - ↑q⁻¹) (arrowGauge (momentMatrices h e).flip f G)
        (endGauge (momentMatrices h e).flip f Q.s Gs)
        (endGauge (momentMatrices h e).flip f Q.t Gt) v =
      momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v := by
  obtain ⟨l₁, l₂, hne, hl, hl'⟩ := hx.sort_reverse
  set φ := momentMatrices h e
  set M := arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v
  set M' := arrowMoment ((q : k) - ↑q⁻¹) (arrowGauge φ.flip f G) (endGauge φ.flip f Q.s Gs)
    (endGauge φ.flip f Q.t Gt) v
  show ((letI := o'; (Finset.univ : Finset Q.I₁).sort.reverse).map M').prod =
    ((letI := o; (Finset.univ : Finset Q.I₁).sort.reverse).map M).prod
  have hM : ∀ a, a ≠ f → M' a = M a := fun a ha =>
    arrowMoment_arrowGauge_of_ne φ.flip G Gs Gt v _ ha
  have hf : M' f = φ.matInv v * M f * φ.mat v := arrowMoment_arrowGauge_self φ.flip G Gs Gt v _
  have hsame : ∀ l : List Q.I₁, (∀ a ∈ l, a ≠ e ∧ a ≠ f) → l.map M' = l.map M := fun l h =>
    List.map_congr_left fun a ha => hM a (h a ha).2
  have he : φ.mat v = M e := rfl
  rw [hl, hl']
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    hsame _ fun a ha => hne a (List.mem_append_left _ ha),
    hsame _ fun a ha => hne a (List.mem_append_right _ ha), hf, hM e hx.ne]
  rw [← he, ← mul_assoc (φ.mat v), ← mul_assoc (φ.mat v), ← mul_assoc (φ.mat v), φ.mat_matInv,
    one_mul, mul_assoc (M f)]

/-- The order with two arrows exchanged. -/
abbrev swapOrder [DecidableEq Q.I₁] (o : LinearOrder Q.I₁) (e f : Q.I₁) : LinearOrder Q.I₁ :=
  LinearOrder.lift' (Equiv.swap e f) (Equiv.swap e f).injective

/-- A localised family for an order with greatest arrow `f` and next one `e` gives one with greatest
arrow `e` in the same algebra.  The moment matrices of `e` and the quantum moment map stay the
same. -/
theorem exists_topExchange [Fintype Q.I₁] [o : LinearOrder Q.I₁] (h : IsLocalizedFamily q G Gs Gt)
    (hef : e < f) (hf : ∀ g, g ≤ f) (he : ∀ g, g ≠ f → g ≤ e) :
    ∃ (o' : LinearOrder Q.I₁) (G' : Q.MatrixFamily d B)
      (Gs' : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
      (Gt' : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B),
      (∀ g, o'.le g e) ∧ @IsLocalizedFamily k _ q B _ _ Q _ o' d G' Gs' Gt' ∧
        (∀ v, arrowMoment ((q : k) - ↑q⁻¹) G' Gs' Gt' v e =
          arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e) ∧
        ∀ v, @momentProduct k _ B _ _ Q _ d o' _ ((q : k) - ↑q⁻¹) G' Gs' Gt' v =
          @momentProduct k _ B _ _ Q _ d o _ ((q : k) - ↑q⁻¹) G Gs Gt v := by
  have hx : IsExchange o (swapOrder o e f) e f := by
    refine ⟨hef, fun g hge hgf => ?_, fun a b => Iff.rfl⟩
    exact iff_of_false (not_lt.2 (he g hgf)) (not_lt.2 (hf g))
  refine ⟨swapOrder o e f, _, _, _, fun g => ?_, h.exchange' (swapOrder o e f) ?_ ?_ hef, fun v =>
    arrowMoment_arrowGauge_of_ne _ G Gs Gt v _ hx.ne, momentProduct_exchange hx h⟩
  · show Equiv.swap e f g ≤ Equiv.swap e f e
    rw [Equiv.swap_apply_left]
    exact hf _
  · intro a b
    rw [Equiv.swap_comm]
    rfl
  · intro g hgf hge
    exact (hx.adjacent g hge hgf).symm

end FurtherTheory.QuiverAzumaya

end
