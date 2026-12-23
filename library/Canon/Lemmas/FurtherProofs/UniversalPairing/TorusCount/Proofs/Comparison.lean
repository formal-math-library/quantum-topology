/-
Equal numbers of tori in unions force equal classes at the tori of the common surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PairNumber

/-!
# Comparison of the numbers of tori

Two parts with a common boundary have four unions.  The numbers of bare tori and of pairs of fibre
classes of a union are sums of numbers that belong to the parts and of numbers that belong to the
tori of the common boundary, where each part has a set of classes.  So the union of two different
parts has at most as many bare tori, and at least as many pairs of fibre classes, as the two doubles
have on the average.  If both numbers are equal to the averages, then the two parts have the same
classes at every torus.

## Main results

* `UniversalPairing.IsSurfaceTree.ncard_thinPairs_eq`: the two parts of a union have the same number
  of thin pairs.
* `UniversalPairing.IsSurfaceTree.ncard_thickPairs_eq`: the same for thick pairs.
* `UniversalPairing.eq_of_torusNumbers`: the comparison.
-/

open SimpleGraph MulAction Function

namespace UniversalPairing

attribute [local instance] conjSubgroup

section Crossing

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {T : SimpleGraph V} {G E G' E' : Type*} [Group G]
  [MulAction G E] [Group G'] [MulAction G' E'] {f : G →* Γ} {ε : E → V} {f' : G' →* Γ} {ε' : E' → V}
  {v w : V} (hT : IsSurfaceTree Γ T) (hv : IsVertexModel T v f ε) (hw : IsVertexModel T w f' ε')
  (hcov : ∀ x : V, (∃ γ : Γ, γ • v = x) ∨ ∃ γ : Γ, γ • w = x)
include hT hv hw hcov

/-- The two parts of a union have the same number of thin pairs. -/
theorem IsSurfaceTree.ncard_thinPairs_eq :
    (orbit G '' thinPairs G E).ncard = (orbit G' '' thinPairs G' E').ncard :=
  (hT.ncard_thinPairs hv fun _ _ => hT.exists_smul_eq_or hcov).symm.trans
    (hT.ncard_thinPairs hw fun _ _ => hT.exists_smul_eq_or fun x => (hcov x).symm)

/-- The two parts of a union have the same number of thick pairs. -/
theorem IsSurfaceTree.ncard_thickPairs_eq :
    (orbit G '' thickPairs G E).ncard = (orbit G' '' thickPairs G' E').ncard :=
  (hT.ncard_thickPairs hv fun _ _ => hT.exists_smul_eq_or hcov).symm.trans
    (hT.ncard_thickPairs hw fun _ _ => hT.exists_smul_eq_or fun x => (hcov x).symm)

end Crossing

variable {J : Type*} [Finite J] {L : J → Type*} [∀ t, Group (L t)]
  {U : Bool → ∀ t, Set (PowerClass (L t))} {R D : Bool → Bool → ℕ} {I X P K : Bool → ℕ}

/-- **The comparison of the numbers of tori** of the four unions of two parts. -/
theorem eq_of_torusNumbers (hX : X false = X true) (hK : K false = K true)
    (hR : ∀ x y, R x y = I x + (I y + (X x + {t | U x t = ∅ ∧ U y t = ∅}.ncard)))
    (hD : ∀ x y, (torusPairs fun t => U x t ∪ U y t).Finite ∧ D x y =
      P x + (P y + (K x + (K x + (torusPairs fun t => U x t ∪ U y t).ncard)))) :
    2 * R false true ≤ R false false + R true true ∧
      D false false + D true true ≤ 2 * D false true ∧
        (2 * R false true = R false false + R true true →
          D false false + D true true = 2 * D false true → U false = U true) := by
  set N : Bool → Set J := fun x => {t | U x t = ∅}
  have hNxy : ∀ x y, {t | U x t = ∅ ∧ U y t = ∅} = N x ∩ N y := fun x y => rfl
  set Q : Bool → Set (Σ t, PowerClass (L t) × PowerClass (L t)) := fun x =>
    torusPairs fun t => U x t ∪ U x t
  set W := torusPairs fun t => U false t ∪ U true t
  have hQW : ∀ x, Q x ⊆ W := fun x s h => by
    have h' : ∀ c ∈ U x s.1 ∪ U x s.1, c ∈ U false s.1 ∪ U true s.1 := fun c hc => by
      cases x
      exacts [.inl (or_self_iff.1 hc), .inr (or_self_iff.1 hc)]
    exact ⟨h' _ h.1, h' _ h.2.1, h.2.2⟩
  have hWfin : W.Finite := (hD false true).1
  have h1 := Set.ncard_le_ncard (s := N false ∩ N true) Set.inter_subset_left
  have h2 := Set.ncard_le_ncard (s := N false ∩ N true) Set.inter_subset_right
  have h3 := Set.ncard_le_ncard (hQW false) hWfin
  have h4 := Set.ncard_le_ncard (hQW true) hWfin
  have e1 := hR false true
  have e2 := hR false false
  have e3 := hR true true
  have e4 : D false true = P false + (P true + (K false + (K false + W.ncard))) :=
    (hD false true).2
  have e5 : ∀ x, D x x = P x + (P x + (K x + (K x + (Q x).ncard))) := fun x => (hD x x).2
  have e6 := e5 true
  replace e5 := e5 false
  rw [hNxy] at e1 e2 e3
  rw [Set.inter_self] at e2 e3
  refine ⟨by omega, by omega, fun h5 h6 => ?_⟩
  have h7 : N false = N true := (Set.eq_of_subset_of_ncard_le Set.inter_subset_left
    (by omega)).symm.trans (Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega))
  have h8 : ∀ x, Q x = W := fun x => Set.eq_of_subset_of_ncard_le (hQW x) (by
    cases x <;> omega) hWfin
  have key : ∀ x t, U x t ⊆ U (!x) t := fun x t c hc => by
    by_contra hcx
    have h9 : (U (!x) t).Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
      have : t ∈ N x := by
        cases x
        exacts [h7.ge h, h7.le h]
      exact (this.le hc).elim
    obtain ⟨d, hd⟩ := h9
    have h10 : (⟨t, c, d⟩ : Σ t, PowerClass (L t) × PowerClass (L t)) ∈ Q (!x) := by
      rw [h8]
      refine ⟨?_, ?_, fun e : c = d => hcx (e ▸ hd)⟩ <;> cases x
      exacts [.inl hc, .inr hc, .inr hd, .inl hd]
    exact hcx (or_self_iff.1 h10.1)
  exact funext fun t => (key false t).antisymm (key true t)

end UniversalPairing
