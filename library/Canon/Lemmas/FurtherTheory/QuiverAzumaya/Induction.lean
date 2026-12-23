/-
The lower bound for the dimensions of the representations of all quivers.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CodimOne
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Commuting
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Edge
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.OneArrow
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Split
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.TopExchange

/-!
# The lower bound for the dimensions, by induction over the arrows

A representation of a quiver splits along its greatest arrow where the moment matrices of this arrow
have invertible corner blocks, and along the next one where those of the next arrow have.  These two
charts leave out a set of codimension two, so the lower bound follows from that for fewer arrows.
-/

noncomputable section

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {k : Type} [Field k] {ℓ : ℕ} {q : kˣ} {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀]
  {d : Q.I₀ → ℕ}

section Top

variable [LinearOrder Q.I₁] [Fintype Q.I₁] {p p' : Q.I₁ → Prop} [DecidablePred p]
  [DecidablePred p'] [IsAlgClosed k] {W : Type} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [Nontrivial W] {G : Q.MatrixFamily d (Module.End k W)}
  {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) (Module.End k W)}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) (Module.End k W)}

/-- **The bound for a representation over the chart of the greatest arrows.** -/
theorem le_finrank_of_split {m : ℕ} (hq : q ^ (2 * m + 1) = 1) (hc : ∀ e, p' e ↔ ¬ p e)
    (hord : ∀ e f, p' e → p f → e < f) (h₁ : HasLargeModules ℓ q (subquiver Q p) d)
    (h₂ : HasLargeModules ℓ q (subquiver Q p') d) (h : IsLocalizedFamily q G Gs Gt)
    (hcp : ∀ v, HasCorners (momentProduct (Q := subquiver Q p) ((q : k) - ↑q⁻¹)
      (restrictFamily p G) (fun e => Gs e.1) (fun e => Gt e.1) v))
    (hcv : ∀ v, HasCorners (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v)) :
    ℓ ^ (∑ e, d (Q.s e) * d (Q.t e)) ≤ Module.finrank k W := by
  obtain ⟨π₁, π₂, hπ, hc₁, hc₂⟩ := exists_commute_of_hasCorners hc hord h hcp hcv hq
  obtain ⟨S, X, _, _, _, _, _, _, _, _, ρ₁, ρ₂, hle⟩ := exists_algHom_of_commute
    (E₁ := π₁.range) (E₂ := π₂.range) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact hπ a b)
  have key : ∀ {Q' : SourceTargetQuiver.{0, 0}} [DecidableEq Q'.I₀] [LinearOrder Q'.I₁]
      [Fintype Q'.I₁] {d' : Q'.I₀ → ℕ} (h' : HasLargeModules ℓ q Q' d')
      (π : DetLocalizedQuantumQuiverAlgebra q Q' d' →ₐ[k] Module.End k W) {Y : Type}
      [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] [Nontrivial Y]
      (ρ : π.range →ₐ[k] Module.End k Y), (∀ v, HasCorners (momentValue π v)) →
        ℓ ^ (∑ e, d' (Q'.s e) * d' (Q'.t e)) ≤ Module.finrank k Y :=
    fun h' π _ _ _ _ _ ρ hπ => h'.le_finrank (ρ.comp π.rangeRestrict) fun v =>
      (hasCorners_of_map (f := π.range.val) Subtype.val_injective
        (A := (DetLocalizedQuantumQuiverAlgebra.momentMap _ _ _ v).map π.rangeRestrict)
        (hπ v)).map ρ.toRingHom
  refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul (key h₁ π₁ ρ₁ hc₁) (key h₂ π₂ ρ₂ hc₂)).trans hle)
  rw [← pow_add]
  obtain rfl : p' = fun e => ¬ p e := funext fun e => propext (hc e)
  congr 1
  convert (Fintype.sum_subtype_add_sum_subtype p fun e => d (Q.s e) * d (Q.t e)).symm

omit [LinearOrder Q.I₁] [DecidablePred p] [DecidablePred p'] in
/-- **The bound for a representation over the chart of the greatest arrow**, from the bounds for
fewer arrows. -/
theorem le_finrank_of_top [o : LinearOrder Q.I₁] {m : ℕ} (hq : q ^ (2 * m + 1) = 1)
    (ih : ∀ (p : Q.I₁ → Prop) [DecidablePred p] [LinearOrder {e // p e}], (∃ e, ¬ p e) →
      HasLargeModules ℓ q (subquiver Q p) d) {s t : Q.I₁} (hst : s ≠ t) (ht : ∀ e, e ≤ t)
    (h : IsLocalizedFamily q G Gs Gt)
    (hct : ∀ v, HasCorners (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v t))
    (hc : ∀ v, HasCorners (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v)) :
    ℓ ^ (∑ e, d (Q.s e) * d (Q.t e)) ≤ Module.finrank k W := by
  have key : ∀ (p : Q.I₁ → Prop) [DecidablePred p], (∀ e, p e ↔ e = t) →
      ℓ ^ (∑ e, d (Q.s e) * d (Q.t e)) ≤ Module.finrank k W := fun p _ hp => by
    refine le_finrank_of_split (p := p) (p' := fun e => ¬ p e) hq (fun _ => Iff.rfl)
      (fun e f he hf => (hp f).1 hf ▸ lt_of_le_of_ne (ht e) fun h => he ((hp e).2 h))
      (ih _ ⟨s, fun h => hst ((hp s).1 h)⟩) (ih _ ⟨t, not_not.2 ((hp t).2 rfl)⟩) h (fun v => ?_) hc
    rw [momentProduct_of_forall_eq (Q := subquiver Q p) (t := ⟨t, (hp t).2 rfl⟩) _ _ _ _ _
      fun e => Subtype.ext ((hp _).1 e.2)]
    exact hct v
  exact key (· = t) fun _ => Iff.rfl

/-- The same for the chart of the next arrow. -/
theorem le_finrank_of_next {m : ℕ} (hq : q ^ (2 * m + 1) = 1)
    (ih : ∀ (p : Q.I₁ → Prop) [DecidablePred p] [LinearOrder {e // p e}], (∃ e, ¬ p e) →
      HasLargeModules ℓ q (subquiver Q p) d) {s t : Q.I₁} (hst : s < t) (ht : ∀ e, e ≤ t)
    (hs : ∀ e, e ≠ t → e ≤ s) (h : IsLocalizedFamily q G Gs Gt)
    (hcs : ∀ v, HasCorners (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v s))
    (hc : ∀ v, HasCorners (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v)) :
    ℓ ^ (∑ e, d (Q.s e) * d (Q.t e)) ≤ Module.finrank k W := by
  have hne := hst.ne'
  obtain ⟨o', G', Gs', Gt', ho, h', h₁, h₂⟩ := exists_topExchange h hst ht hs
  exact le_finrank_of_top (o := o') hq ih hne ho h' (fun v => by rw [h₁]; exact hcs v)
    fun v => by rw [h₂]; exact hc v

end Top

section Step

variable [Fintype Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] {q : ℂˣ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ)

include hℓ hℓ1 hq in
/-- **The bound for a quiver with at least two arrows**, from the bounds for fewer arrows. -/
theorem hasLargeModules_of_lt {s t : Q.I₁} (hst : s < t) (ht : ∀ e, e ≤ t)
    (hs : ∀ e, e ≠ t → e ≤ s)
    (ih : ∀ (p : Q.I₁ → Prop) [DecidablePred p] [LinearOrder {e // p e}], (∃ e, ¬ p e) →
      HasLargeModules ℓ q (subquiver Q p) d) : HasLargeModules ℓ q Q d := by
  obtain ⟨m, hm⟩ := hℓ
  have hqm : q ^ (2 * m + 1) = 1 := Units.ext (by push_cast; rw [← hm, hq.pow_eq_one])
  refine hasLargeModules_of_coprime ⟨m, hm⟩ hℓ1 hq (arrowMinors_ne_zero t)
    (fun c => arrowMinors_dvd_of_dvd_mul hst.ne') fun r ρ x hr hx hc h => ?_
  let W := Fin r → ℂ
  have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
  let π : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] Module.End ℂ W :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom.comp ρ
  have hx' : ∀ z, π (frobeniusEmbedding Q d ⟨m, hm⟩ hℓ1 hq z) = algebraMap ℂ _ (x z) := fun z =>
    (congrArg (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)) (hx z)).trans
      ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom.commutes (x z))
  have h' := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q)
    (d := d) |>.map π
  have hc' := fun v => by
    have e : HasCorners ((DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map π) :=
      (hc v).map (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom.toRingHom
    rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, map_momentProduct] at e
    exact e
  refine le_trans ?_ (Module.finrank_fin_fun ℂ).le
  rcases h with h | h
  · refine le_finrank_of_top hqm ih hst.ne ht h' (fun v => ?_) hc'
    have := (hasCorners_arrowMoment_iff _ hℓ1 hq hx' v _).2 (hasCorners_of_arrowMinors_ne_zero h v)
    rwa [map_arrowMoment] at this
  · refine le_finrank_of_next hqm ih hst ht hs h' (fun v => ?_) hc'
    have := (hasCorners_arrowMoment_iff _ hℓ1 hq hx' v _).2 (hasCorners_of_arrowMinors_ne_zero h v)
    rwa [map_arrowMoment] at this

end Step

section All

variable {q : ℂˣ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
include hℓ hℓ1 hq

/-- **The bound for one arrow between different vertices.** -/
theorem hasLargeEdges_of_isPrimitiveRoot (N M : ℕ) : HasLargeEdges ℓ q N M :=
  hasLargeEdges hq hℓ (fun N M h₁ h₂ => by
    refine hasLargeModules_of_lt hℓ hℓ1 hq (Q := twoArrows) (s := (0 : Fin 2)) (t := (1 : Fin 2))
      (by decide) (by decide) (by decide) fun p _ _ ⟨e, he⟩ => ?_
    rcases isEmpty_or_nonempty {e // p e} with h | ⟨t, ht⟩
    · exact hasLargeModules_of_isEmpty (Q := subquiver twoArrows p)
    · refine hasLargeModules_of_forall_eq (Q := subquiver twoArrows p) (t := ⟨t, ht⟩)
        (fun f => Subtype.ext ?_) (fun _ => ?_) fun h => absurd h (Fin.succ_ne_zero _).symm
      · have key : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
        exact key f.1 t e (fun h => he (h ▸ f.2)) fun h => he (h ▸ ht)
      · match t with
        | ⟨0, _⟩ => exact h₁
        | ⟨1, _⟩ => exact h₂) N M

/-- **The bound for all finite quivers.** -/
theorem hasLargeModules_of_hasLargeLoops (hl : ∀ N, HasLargeLoops ℓ q N)
    (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁]
    [Fintype Q.I₁] (d : Q.I₀ → ℕ) : HasLargeModules ℓ q Q d := by
  induction h : Fintype.card Q.I₁ using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    rcases isEmpty_or_nonempty Q.I₁ with h₀ | h₀
    · exact hasLargeModules_of_isEmpty
    obtain ⟨t, ht⟩ := Finite.exists_max (id : Q.I₁ → Q.I₁)
    by_cases hs : ∃ s, s ≠ t
    · obtain ⟨s, hs, hs'⟩ := Set.exists_max_image {s | s ≠ t} id (Set.toFinite _) hs
      refine hasLargeModules_of_lt hℓ hℓ1 hq (lt_of_le_of_ne (ht s) hs) ht hs' fun p _ _ hp => ?_
      obtain ⟨e, he⟩ := hp
      exact ih _ (h ▸ Fintype.card_subtype_lt he) (subquiver Q p) d rfl
    · exact hasLargeModules_of_forall_eq (fun e => not_not.1 fun h => hs ⟨e, h⟩)
        (fun _ => hasLargeEdges_of_isPrimitiveRoot hℓ hℓ1 hq _ _) fun _ => hl _

end All

end FurtherTheory.QuiverAzumaya

end
