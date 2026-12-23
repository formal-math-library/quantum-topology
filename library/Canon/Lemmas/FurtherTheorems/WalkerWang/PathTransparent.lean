/-
Strings that commute with the loops of two-cells.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathThreads

/-!
# Strings that commute with two-cells

A string commutes with the loop of a two-cell that does not pass its ends if it can be exchanged
with the loop in both senses alike.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.commute_op_plaquetteOp`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel
  FurtherTheorems.WalkerWang FurtherNotions.WalkerWang

universe u

namespace FurtherNotions.BoundaryStrings.StringPath

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
  {P Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K} {S : Γ.PlaquetteSystem P}
  {f : ∀ d c top, Fin (Γ.sidePoints (ofSystem S).mid (ofSystem S).corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)} {i : P → Q}
  (hchord : ∀ x, mapPoint f ((ofSystem S).chord x) = K.chord (mapPoint f x))
  (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x))
  (hstart : ∀ p, mapPoint f ((ofSystem S).start p) = K.start (i p)) {p : P}
  (hs : C.source ∉ plaquetteVertices Γ S p) (ht : C.target ∉ plaquetteVertices Γ S p)
  (hC : ∀ x ∈ C.start :: C.inner, x ∉ K.loop (i p) ∧ K.chord x ∉ K.loop (i p))
include hchord hjoin hstart hs ht hC

/-- **A string commutes with the loop of a two-cell** that does not pass its ends if the sense of
their exchanges does not matter. -/
theorem commute_op_walkerWangLoopOp {s t : M}
    (hX : ∀ e e' o top σ, endExchange B t s e e' o top (!σ) = endExchange B t s e e' o top σ) :
    Commute (T.walkerWangLoopOp B Γ b S p t) (C.op T B b s) := by
  classical
  have hP : IsTrack (track {x | x ∈ K.loop (i p)}) := isTrack_loop hchord hjoin hstart
    (fun p x hx y hy h₁ h₂ h₃ => S.eq_of_edge_eq hx hy h₁ h₂ h₃) p
  have hv := plaquetteVertices_subsystem hchord hjoin hstart (p := p)
  rw [Commute, SemiconjBy, op_eq_tensorNetwork, walkerWangLoopOp_eq_tensorNetwork S.trivalent,
    tensorNetwork_mul T.dual_dual (determinesLabels_tensor s _),
    tensorNetwork_mul T.dual_dual (determinesLabels_loopTensor S.trivalent p t)]
  obtain ⟨w, hw⟩ : ∃ w : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ, ∀ e y, w e y =
      if ∃ q ∈ track {x | x ∈ K.loop (i p)}, ∃ q' ∈ C.passes, q'.2.1 = q.2.1 ∧ Γ.edge q.2.1 = e ∧
        y.1.1 = s ∧ y.2.1 = t ∧
          junctionOld (runsAlong Γ b q'.1 q.2.1) y.1 = junctionNew (runsAlong Γ b q.1 q.2.1) y.2
      then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  refine tensorNetwork_eq_of_gauge (exchangeSlot Γ Finset.univ
      (trackExchange B b t s (track {x | x ∈ K.loop (i p)}) C.passes))
    (fun e y => match y with
      | (some a, some k) => if e ∈ Finset.univ then w e (a, k) else 0
      | _ => 1) (fun e y y' => ?_) (fun c' c g hg e => ?_)
    (mulTensor_loopTensor_eq hchord hjoin hstart hs ht hC s t _)
  · refine sum_exchangeSlot_mul (w := w e) (b.2.1 e) ((Γ.edge_flip_apply _).trans (b.2.1 e))
      (fun _ y y' => ?_) y y'
    have h := sum_trackExchange_mul (B := B) (b := b) hP (C.ne_of_mem_passes hC) (hv ▸ hs) (hv ▸ ht)
      s t (b.1 e) (fun _ _ _ _ => hX) y y'
    rw [b.2.1] at h
    rw [h, hw]
    congr
  · rcases hge : g e with ⟨_ | k, _ | j⟩
    case some.some =>
      dsimp only
      rw [if_pos (Finset.mem_univ _), hw, if_pos]
      have h := labels_of_mulTensor_loopTensor_ne_zero hchord hjoin hstart hs ht
        (Finset.prod_ne_zero_iff.1 hg (Γ.vert (b.1 e)) (Finset.mem_univ _)) (d := ⟨b.1 e, rfl⟩)
        ((congrArg g (b.2.1 e)).trans hge)
      rwa [b.2.1] at h
    all_goals rfl

/-- **A string commutes with the two-cells** that do not pass its ends if the sense of their
exchanges does not matter. -/
theorem commute_op_plaquetteOp {s : M} (hX : ∀ t e e' o top σ,
      endExchange B t s e e' o top (!σ) = endExchange B t s e e' o top σ) :
    Commute (C.op T B b s) ((ofSystem S).plaquetteOp T B b p) := by
  refine commute_smul_right (Commute.sum_right _ _ _ fun t _ => commute_smul_right ?_ _) _
  rw [loopOp_ofSystem]
  exact (commute_op_walkerWangLoopOp hchord hjoin hstart hs ht hC (hX t)).symm

end FurtherNotions.BoundaryStrings.StringPath
