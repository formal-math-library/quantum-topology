import Canon.Lemmas.Khovanov.Kink
import Canon.Lemmas.Khovanov.Transverse.LabelAtTransport
import Canon.Lemmas.Links3.Proofs.Khovanov.ReversedCode
import Canon.Published3.Khovanov.CurlMap

/-!
# Khovanov's map of a curl on a relabelled code

A relabelling of codes that keeps the numbers of the darts at the crossings identifies the chains of
the two codes.  Khovanov's chain map of a positive curl is the same for both.

## Main results

* `Published3.Links.CurlRelabelling.curlMap_isoEquiv`: the chain maps agree.
* `Published3.Links.CurlRelabelling.curlMap_apply_eq_zero`: the chains that the map leads to vanish
  where the crossing of the curl has the `1`-smoothing.
-/

noncomputable section

namespace Published3.Links.CurlRelabelling

open Diagram KhovanovB ReversedCode

variable {P Q : PD} {e : P.Crossing ≃ Q.Crossing} {r : P.Crossing → ZMod 4}

/-- A relabelling keeps the relation between the enhanced states without and with the small circle
that a crossing splits off. -/
theorem isSplitOff_isoEquiv_iff (h : P.IsIsoVia Q e r) {c : P.Crossing} {w : P.Dart} {ℓ : Bool}
    {T S : EnhancedState P} :
    IsSplitOff Q (e c) (h.dartEquiv w) ℓ (EnhancedState.isoEquiv h T)
      (EnhancedState.isoEquiv h S) ↔ IsSplitOff P c w ℓ T S := by
  have hs := EnhancedState.state_isoEquiv h
  have hc := h.dartCircle_dartEquiv_eq_iff S.state
  refine and_congr (by rw [hs]) (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · rw [funext_iff, funext_iff, ← e.forall_congr_right]
    refine forall_congr' fun k => ?_
    rw [hs, Function.update_apply, Function.update_apply, hs, if_congr e.apply_eq_iff_eq rfl rfl]
  · refine h.dartEquiv.surjective.exists.trans (exists_congr fun d => ?_)
    refine and_congr e.apply_eq_iff_eq (and_congr (hc _ _) (not_congr ?_))
    rw [h.opp_dartEquiv]
    exact hc _ _
  · exact iff_of_eq (congrArg (· = ℓ) (isoEquiv_label_dartCircle h S w))
  · refine h.dartEquiv.surjective.forall.trans (forall_congr' fun d => ?_)
    refine imp_congr (not_congr (hc _ _)) ?_
    rw [isoEquiv_label_dartCircle, isoEquiv_label_dartCircle]
  · refine (finCongr h.loops_eq).surjective.forall.trans (forall_congr' fun l => iff_of_eq ?_)
    exact congrArg₂ (· = ·) (EnhancedState.isoEquiv_label h S (.inr l))
      (EnhancedState.isoEquiv_label h T (.inr l))

variable {R : Type*} [CommRing R]

/-- Labelling the small circle, on a relabelled code. -/
theorem splitOff_isoEquiv (h : P.IsIsoVia Q e r) (c : P.Crossing) (w : P.Dart) (ℓ : Bool)
    {f : EnhancedState P → R} {f' : EnhancedState Q → R}
    (hf : ∀ S, f' (EnhancedState.isoEquiv h S) = f S) (S : EnhancedState P) :
    splitOff R Q (e c) (h.dartEquiv w) ℓ f' (EnhancedState.isoEquiv h S) =
      splitOff R P c w ℓ f S := by
  refine (Equiv.sum_comp (EnhancedState.isoEquiv h) _).symm.trans
    (Finset.sum_congr rfl fun T _ => congrArg₂ (· * ·) (hf T) ?_)
  exact if_congr (isSplitOff_isoEquiv_iff h) rfl rfl

/-- Multiplication by `x` at an arc, on a relabelled code. -/
theorem basepointMap_isoEquiv (h : P.IsIsoVia Q e r) (z : P.Edge)
    {f : EnhancedState P → R} {f' : EnhancedState Q → R}
    (hf : ∀ S, f' (EnhancedState.isoEquiv h S) = f S) (S : EnhancedState P) :
    basepointMap R Q (h.edgeMap z) f' (EnhancedState.isoEquiv h S) = basepointMap R P z f S := by
  rw [basepointMap_apply, basepointMap_apply, EnhancedState.isoEquiv_label, ← isoEquiv_update, hf]

/-- The enhanced states of a smoothing of a renumbered code. -/
theorem restrict_isoEquiv (h : P.IsIsoVia Q e fun _ => 0) (c : P.Crossing) {b : Bool}
    {S : EnhancedState P} (hS : S.state c = b) :
    (EnhancedState.isoEquiv h S).restrict (e c) b =
      EnhancedState.isoEquiv (h.resolve c b) (S.restrict c b) := by
  have hS' := (EnhancedState.state_isoEquiv h S c).trans hS
  refine EnhancedState.eq_isoEquiv (h.resolve c b) _ _ (fun k => ?_) (fun u => ?_) fun l l' hl => ?_
  · exact (congrArg (EnhancedState.isoEquiv h S).state (PD.skip_skipEquiv e c k)).trans
      (EnhancedState.state_isoEquiv h S _)
  · refine (congrArg (EnhancedState.isoEquiv h S).label
      ((resolveCircle_dartCircle hS' _).trans (congrArg _ ?_))).trans
        ((isoEquiv_label_dartCircle h S (P.resolveDart c b u)).trans
          (congrArg S.label (resolveCircle_dartCircle hS u).symm))
    exact Prod.ext (PD.skip_skipEquiv e c u.1) rfl
  · have hdart : ∀ i : ZMod 4, (EnhancedState.isoEquiv h S).label
        (Q.dartCircle (EnhancedState.isoEquiv h S).state (e c, i)) =
          S.label (P.dartCircle S.state (c, i)) := fun i =>
      (congrArg (fun j => (EnhancedState.isoEquiv h S).label
        (Q.dartCircle (EnhancedState.isoEquiv h S).state (e c, j))) (add_zero i).symm).trans
          (isoEquiv_label_dartCircle h S (c, i))
    have hclosed : Q.edge (e c, 0) = Q.smooth (fun _ => b) (e c, 0) ↔
        P.edge (c, 0) = P.smooth (fun _ => b) (c, 0) := by
      have h₀ : ((e c, 0) : Q.Dart) = h.dartEquiv (c, 0) := rfl
      rw [h₀, h.edge_dartEquiv, h.smooth_dartEquiv, h.dartEquiv.apply_eq_iff_eq]
    by_cases hlt : l.1 < P.loops
    · have hlt' : l'.1 < Q.loops := by rwa [hl, ← h.loops_eq]
      refine (congrArg (EnhancedState.isoEquiv h S).label
        (resolveCircle_loopCircle_of_lt _ l' hlt')).trans (Eq.trans ?_
          (congrArg S.label (resolveCircle_loopCircle_of_lt _ l hlt)).symm)
      exact EnhancedState.labelAt_isoEquiv_inr h S ⟨l, hlt⟩ ⟨l', hlt'⟩ hl
    · have hlt' : ¬ l'.1 < Q.loops := by rwa [hl, ← h.loops_eq]
      refine (congrArg (EnhancedState.isoEquiv h S).label (dif_neg hlt')).trans (Eq.trans ?_
        (congrArg S.label (dif_neg hlt)).symm)
      rw [apply_ite (EnhancedState.isoEquiv h S).label, apply_ite S.label, hdart, hdart]
      exact if_congr (and_congr (by rw [hl, h.loops_eq]) hclosed) rfl rfl

/-- **Khovanov's map of a curl** on a renumbered code. -/
theorem curlMap_isoEquiv (h : P.IsIsoVia Q e fun _ => 0) {d : P.Dart} (hd : P.edge d = P.rot d)
    (hu : P.isOver d = false) (hd' : Q.edge (h.dartEquiv d) = Q.rot (h.dartEquiv d))
    (hu' : Q.isOver (h.dartEquiv d) = false) {z : EnhancedState (P.resolve d.1 true) → R}
    {z' : EnhancedState (Q.resolve (e d.1) true) → R}
    (hz : ∀ T, z' (EnhancedState.isoEquiv (h.resolve d.1 true) T) = z T) (S : EnhancedState P) :
    Published3.Khovanov.curlMap R hd' hu' z' (EnhancedState.isoEquiv h S) =
      Published3.Khovanov.curlMap R hd hu z S := by
  have hincl : ∀ S, resolveIncl R Q (e d.1) true z' (EnhancedState.isoEquiv h S) =
      resolveIncl R P d.1 true z S := fun S => by
    rw [resolveIncl_apply, resolveIncl_apply, EnhancedState.state_isoEquiv]
    split_ifs with hS
    · rw [restrict_isoEquiv h d.1 hS, hz]
    · rfl
  exact congrArg₂ (· - ·) (splitOff_isoEquiv h d.1 d true hincl S)
    (splitOff_isoEquiv h d.1 d false (basepointMap_isoEquiv h (P.edgeOf d) hincl) S)

/-- A chain with a small circle is supported on the `0`-smoothing that splits it off. -/
theorem splitOff_apply_eq_zero {c : P.Crossing} {w : P.Dart}
    {ℓ : Bool} (f : EnhancedState P → R) {S : EnhancedState P} (hS : S.state c = true) :
    splitOff R P c w ℓ f S = 0 :=
  Finset.sum_eq_zero fun T _ => mul_eq_zero_of_right _ <| if_neg fun h => by
    rw [h.2.1, Function.update_self] at hS
    exact Bool.false_ne_true hS

/-- The chains of a curl are supported on its `0`-smoothing. -/
theorem curlMap_apply_eq_zero {d : P.Dart}
    (hd : P.edge d = P.rot d) (hu : P.isOver d = false)
    (z : EnhancedState (P.resolve d.1 true) → R) {S : EnhancedState P} (hS : S.state d.1 = true) :
    Published3.Khovanov.curlMap R hd hu z S = 0 :=
  (congrArg₂ (· - ·) (splitOff_apply_eq_zero _ hS) (splitOff_apply_eq_zero _ hS)).trans (sub_self 0)

/-- When the last crossing changes places with the one before it and is then smoothed, the other
crossings keep their places. -/
theorem val_skipEquiv_swap {n : ℕ} {a c : Fin n} (hac : (a : ℕ) + 1 = c) (hc : (c : ℕ) + 1 = n)
    (k : Fin (n - 1)) : (PD.skipEquiv (Equiv.swap a c) c k : ℕ) = k := by
  have h := congrArg Fin.val (PD.skip_skipEquiv (Equiv.swap a c) c k)
  have hk := k.isLt
  have h₁ : (PD.skip c k : ℕ) = k := (PD.skip_val c k).trans (if_pos (by omega))
  rw [Equiv.swap_apply_right, PD.skip_val, Equiv.swap_apply_def] at h
  split_ifs at h with h₂ h₃ h₄ h₃ h₄ <;> simp only [Fin.ext_iff, h₁] at * <;> omega

/-- Two equal codes that are relabellings of each other without any change have the same enhanced
states. -/
theorem cast_isoEquiv {P Q E : PD} {e : P.Crossing ≃ Q.Crossing} (h : P.IsIsoVia Q e fun _ => 0)
    (he : ∀ k, (e k : ℕ) = k) (hP : P = E) (hQ : Q = E) (T : EnhancedState P) :
    (EnhancedState.isoEquiv h T).cast hQ = T.cast hP := by
  subst hP hQ
  obtain rfl : e = Equiv.refl _ := Equiv.ext fun k => Fin.ext (he k)
  refine (EnhancedState.eq_isoEquiv h T T (fun _ => rfl) (fun u => ?_) fun l l' hl => ?_).symm
  · exact congrArg (fun i => T.labelAt (.inl (u.1, i))) (add_zero u.2)
  · obtain rfl := Fin.ext hl
    rfl

end Published3.Links.CurlRelabelling
