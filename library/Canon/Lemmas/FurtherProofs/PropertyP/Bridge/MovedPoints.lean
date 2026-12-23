/-
Lists of fibres over the points of a connected part of the plane.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointLists

/-!
# Fibres over the points of a connected part of the plane

The number with several fibres of a map to the plane does not depend on the points, if these lie in
a connected open part of the plane: one point after the other is moved around the others.

## Main result

* `FurtherProofs.PropertyP.IsInvariant.eq_of_forall₂_isPoint_of_isPreconnected`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Counting} {X : TwistedSpace} {c : X.toPiece → ℂ} {V : Set X.toPiece} {D F : Set ℂ}
  {l : List (Place X.toPiece)} {z w : ℂ}

/-- A fibre over one more point. -/
theorem IsPlaneMap.isSeparated_cons_place (hc : IsPlaneMap c V D)
    (hl : ∀ r ∈ l, ∃ w ∈ F, r.IsPoint c V w) (hls : IsSeparated l) (hw : w ∈ D) (hwF : w ∉ F) :
    IsSeparated (hc.place hw :: l) :=
  List.pairwise_cons.2 ⟨fun r hr => by
    obtain ⟨v, hv, hrv⟩ := hl r hr
    exact (hc.isPoint_place hw).disjoint hrv fun h => hwF (h ▸ hv), hls⟩

namespace IsInvariant

variable (hn : IsInvariant n) (hX : X.IsConnected) (hc : IsPlaneMap c V D) (hD : IsOpen D)
  (hDc : IsPreconnected D)

include hn hX hD hDc

/-- A point is moved to any other one around the points of a finite set. -/
theorem eq_cons_place (hF : F.Finite) (hl : ∀ r ∈ l, ∃ w ∈ F, r.IsPoint c V w) (hz : z ∈ D)
    {p : Place X.toPiece} (hp : p.IsPoint c V z) (hpl : IsSeparated (p :: l)) (hw : w ∈ D)
    (hwF : w ∉ F) : n X (p :: l) = n X (hc.place hw :: l) := by
  have hs := fun {w} hw => hc.isSeparated_cons_place (w := w) hl (List.pairwise_cons.1 hpl).2 hw
  have hseg : ∀ {a b : ℂ} {ε : ℝ}, ball a ε ⊆ D → b ∈ ball a ε → segment ℝ a b ⊆ D :=
    fun h hb => ((convex_ball _ _).segment_subset (mem_ball_self (pos_of_mem_ball hb)) hb).trans h
  obtain ⟨ε, hε, hB⟩ := isOpen_iff.1 hD z hz
  obtain ⟨v, hv, hvF⟩ := (infinite_of_mem_nhds z (ball_mem_nhds z hε)).exists_notMem_finite hF
  refine (hn.eq_of_isPoint hX hc (hseg hB hv) hp (hc.isPoint_place (hB hv)) hpl
    (hs _ hvF)).trans ?_
  refine (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) hD hDc
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hF).induction₂'
      (fun a b => ∀ (ha : a ∈ D) (hb : b ∈ D), n X (hc.place ha :: l) = n X (hc.place hb :: l))
      (fun a ha => ?_) (fun a b d ha hb hd hab hbd ha' hd' => (hab ha' hb.1).trans (hbd hb.1 hd'))
      ⟨hB hv, hvF⟩ ⟨hw, hwF⟩ _ hw
  obtain ⟨r, hr, hr'⟩ := isOpen_iff.1 hD a ha.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb h
  have h1 := fun ha' hb' => hn.eq_of_isPoint hX hc (hseg hr' h) (hc.isPoint_place ha')
    (hc.isPoint_place hb') (hs ha' ha.2) (hs hb' hb.2)
  exact ⟨h1, fun hb' ha' => (h1 ha' hb').symm⟩

include hc in
/-- **Fibres over the points of a connected open set** may be replaced by others. -/
theorem eq_of_forall₂_isPoint_of_isPreconnected {m m' : List (Place X.toPiece)}
    (h : List.Forall₂ (fun p p' => ∃ z ∈ D, ∃ z' ∈ D, p.IsPoint c V z ∧ p'.IsPoint c V z') m m')
    (hm : IsSeparated m) (hm' : IsSeparated m') : n X m = n X m' := by
  suffices key : ∀ l : List (Place X.toPiece), (∀ r ∈ l, ∃ w, r.IsPoint c V w) →
      IsSeparated (m ++ l) → IsSeparated (m' ++ l) → n X (m ++ l) = n X (m' ++ l) by
    simpa using key [] (by simp) (by simpa) (by simpa)
  clear hm hm'
  induction h with
  | nil => exact fun _ _ _ _ => rfl
  | @cons p p' m m' hp h ih =>
    intro l hl hml hml'
    obtain ⟨z, hz, z', hz', hp, hp'⟩ := hp
    have h1 : ∀ r ∈ m ++ m' ++ l, ∃ w, r.IsPoint c V w := by
      simp only [List.forall_mem_append]
      refine ⟨⟨fun r hr => ?_, fun r hr => ?_⟩, hl⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        exact (h.get hi (h.length_eq ▸ hi)).imp fun w h => h.2.choose_spec.2.1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        exact (h.get (h.length_eq ▸ hi) hi).choose_spec.2.imp fun w h => h.2.2
    choose! w hw using h1
    -- a new point
    set F := w '' {r | r ∈ m ++ m' ++ l}
    have hF : F.Finite := (m ++ m' ++ l).finite_toSet.image w
    obtain ⟨v, hv, hvF⟩ := (infinite_of_mem_nhds z (hD.mem_nhds hz)).exists_notMem_finite hF
    have key : ∀ {k : List (Place X.toPiece)} {z p}, (∀ r ∈ k, r ∈ m ++ m') → z ∈ D →
        p.IsPoint c V z → IsSeparated (p :: k ++ l) → IsSeparated (k ++ hc.place hv :: l) ∧
          n X (p :: k ++ l) = n X (k ++ hc.place hv :: l) := fun {k z p} hk hz hp h => by
      have h1 : ∀ r ∈ k ++ l, ∃ u ∈ F, r.IsPoint c V u := fun r hr =>
        have h2 := List.mem_append.2 ((List.mem_append.1 hr).imp_left (hk r))
        ⟨_, mem_image_of_mem w h2, hw r h2⟩
      have h2 := (List.Perm.pairwise_iff (fun h => h.symm) List.perm_middle).2
        (hc.isSeparated_cons_place h1 (List.pairwise_cons.1 h).2 hv hvF)
      exact ⟨h2, (hn.eq_cons_place hX hc hD hDc hF h1 hz hp h hv hvF).trans
        (hn.perm hX h2 List.perm_middle).symm⟩
    obtain ⟨h2, h3⟩ := key (fun r => List.mem_append_left m') hz hp hml
    obtain ⟨h2', h3'⟩ := key (fun r => List.mem_append_right m) hz' hp' hml'
    rw [h3, h3']
    exact ih _ (List.forall_mem_cons.2 ⟨⟨v, hc.isPoint_place hv⟩, hl⟩) h2 h2'

end IsInvariant

end FurtherProofs.PropertyP
