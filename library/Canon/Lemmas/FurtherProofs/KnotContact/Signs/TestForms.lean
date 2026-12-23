/-
Transported signs with fewer test forms.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Fewer test forms

The transport of orientations along a family of maps uses a set of forms: the equations that frame
the maps are taken from it, and solutions depend continuously on the parameter when these forms see
it.  For Fredholm operators of Banach spaces the sign does not depend on this set, as long as the
forms separate the unknowns.

## Main results

* `FloerAnalysis.Orientation.Realisation.transportSign_iff_of_subset`.
-/

open Set SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q Q' : Set (U → ℝ)}

/-- The same Banach spaces with fewer forms. -/
def restrict (R : Realisation U0 T0 Q W E) (hQ : Q' ⊆ Q)
    (hs : ∀ u : U0, (∀ q ∈ Q', q u = 0) → u = 0) : Realisation U0 T0 Q' W E :=
  { R with
    exists_form := fun q hq => R.exists_form q (hQ hq)
    forms_separate := hs }

/-- A border with equations in a smaller set of forms is a framing for both or for none. -/
private theorem isFraming_iff_of_subset (hQ : Q' ⊆ Q) {D : U → T} {f : Border U T}
    (hf : ∀ i, (fun u => f.Q u i) ∈ Q') : f.IsFraming D U0 T0 Q ↔ f.IsFraming D U0 T0 Q' :=
  ⟨fun h => ⟨h.1, hf, h.2.2⟩, fun h => ⟨h.1, fun i => hQ (hf i), h.2.2⟩⟩

private theorem relSign_eq_of_subset (hQ : Q' ⊆ Q) {D : U → T} {f g : Border U T}
    (hf : ∀ i, (fun u => f.Q u i) ∈ Q') (hg : ∀ i, (fun u => g.Q u i) ∈ Q') :
    relSign D (U0 : Set U) T0 Q f g = relSign D (U0 : Set U) T0 Q' f g := by
  classical
  exact if_congr (and_congr (isFraming_iff_of_subset hQ hf)
    (and_congr_left' (isFraming_iff_of_subset hQ hg))) rfl rfl

/-- **Fewer test forms**: the transported sign of two borders stays the same. -/
theorem transportSign_iff_of_subset [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q W E) (hQ : Q' ⊆ Q) (hs : ∀ u : U0, (∀ q ∈ Q', q u = 0) → u = 0)
    {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E} (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t))
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t)) (hc : ContinuousOn L (Icc 0 1)) {f g : Border U T}
    (hf : ∀ i, (fun u => f.Q u i) ∈ Q') (hg : ∀ i, (fun u => g.Q u i) ∈ Q') {s : ℤ} :
    TransportSign D (U0 : Set U) T0 Q f g s ↔ TransportSign D (U0 : Set U) T0 Q' f g s := by
  have key {s : ℤ} (h : TransportSign D (U0 : Set U) T0 Q' f g s) :
      TransportSign D (U0 : Set U) T0 Q f g s := by
    obtain ⟨hlin, N, r, G, h0, h1, hm, hG, -, rfl⟩ := h
    have hr (i) : r i ∈ Icc (0 : ℝ) 1 :=
      ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩
    have hsub (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 :=
      Icc_subset_Icc (hr _).1 (hr _).2
    have hG' (i : Fin (N + 1)) : ∀ k, (fun u => (G i).Q u k) ∈ Q' :=
      (hG i _ ⟨le_rfl, hm.monotone (Fin.castSucc_le_succ i)⟩).2.1
    have hG'' (i : Fin (N + 1)) (t) (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :=
      (isFraming_iff_of_subset hQ (hG' i)).2 (hG i t ht)
    refine ⟨hlin, N, r, G, h0, h1, hm, hG'', fun i w hw y => R.continuousOn_solve
      (fun t ht => hR _ (hsub i ht)) (fun t ht => hL _ (hsub i ht)) (hc.mono (hsub i)) (hG'' i)
        w hw y, ?_⟩
    rw [relSign_eq_of_subset hQ hf (hG' _), relSign_eq_of_subset hQ (hG' _) hg,
      Finset.prod_congr rfl fun i _ => relSign_eq_of_subset hQ (hG' i.castSucc) (hG' i.succ)]
  refine ⟨fun h => ?_, key⟩
  obtain ⟨s', hs'⟩ := (R.restrict hQ hs).exists_transportSign (fun t ht =>
    ⟨(hR t ht).isLinearMap, (hR t ht).mapsTo, (hR t ht).comm, (hR t ht).regular⟩) hL hc f g
  rwa [h.eq_sign (key hs')]

end FloerAnalysis.Orientation.Realisation

end
