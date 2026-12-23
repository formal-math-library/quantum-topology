/-
Markings, bad crossings and oriented smoothings of a diagram are carried along a relabelling.
-/
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentValue

/-!
# Markings and smoothings along a relabelling

A relabelling of an oriented diagram (`Diagram.PD.IsIsoVia`, with the directions of the strands
carried along) matches the passages of the strands through the crossings of the two diagrams.
Hence a marking of one diagram becomes a marking of the other, with the same bad crossings, and
the smoothings of corresponding crossings which respect the orientation are relabellings of each
other.

## Main results

* `LinkPoly.Descent.IsMarking.of_isIsoVia`: the transported times are a marking.
* `LinkPoly.Descent.isBad_of_isIsoVia`: corresponding crossings are bad together.
* `LinkPoly.Descent.isoCarrying_smoothed_of_isIsoVia`: the oriented smoothings at corresponding
  crossings differ by a relabelling that carries the directions.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD

section Relabel

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling carries the next passage of a strand to the next passage. -/
theorem nextPass_dartEquiv (h : D.IsIsoVia D' e r) (d : D.Dart) :
    nextPass D' (h.dartEquiv d) = h.dartEquiv (nextPass D d) := by
  rw [nextPass_apply, nextPass_apply, h.opp_dartEquiv, h.edge_dartEquiv]

/-- A relabelling carries the passages that follow or precede a passage, any number of steps
away, to those of the image. -/
theorem zpow_nextPass_dartEquiv (h : D.IsIsoVia D' e r) (k : ℤ) (d : D.Dart) :
    (nextPass D' ^ k) (h.dartEquiv d) = h.dartEquiv ((nextPass D ^ k) d) := by
  have hconj : nextPass D' = h.dartEquiv.permCongr (nextPass D) := by
    refine Equiv.ext fun d' => ?_
    rw [Equiv.permCongr_apply]
    have := nextPass_dartEquiv h (h.dartEquiv.symm d')
    rwa [Equiv.apply_symm_apply] at this
  have hpow : nextPass D' ^ k = h.dartEquiv.permCongr (nextPass D ^ k) := by
    rw [hconj]
    exact (map_zpow h.dartEquiv.permCongrHom (nextPass D) k).symm
  rw [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Two passages lie on the same component exactly when their images under a relabelling do. -/
theorem sameCycle_nextPass_dartEquiv (h : D.IsIsoVia D' e r) (i j : D.Dart) :
    (nextPass D').SameCycle (h.dartEquiv i) (h.dartEquiv j) ↔ (nextPass D).SameCycle i j := by
  constructor
  · rintro ⟨k, hk⟩
    rw [zpow_nextPass_dartEquiv h] at hk
    exact ⟨k, h.dartEquiv.injective hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [zpow_nextPass_dartEquiv h, hk]⟩

/-- The smoothing that respects the orientation is the same at corresponding crossings of two
diagrams which differ by a relabelling carrying the directions. -/
theorem orientedState_of_isIsoVia (h : D.IsIsoVia D' e r) {o : D.Orientation}
    {o' : D'.Orientation} (hout : ∀ d, o'.out (h.dartEquiv d) = o.out d) (c : D.Crossing) :
    D'.orientedState o' (e c) = D.orientedState o c := by
  have hsign : D'.sign o' (e c) = D.sign o c := by
    rw [← h.sign_mapOrientation o c]
    have h' : ∀ d', o'.out d' = (h.mapOrientation o).out d' := fun d' => by
      have h1 := hout (h.dartEquiv.symm d')
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    unfold sign
    rw [h' (e c, 0), h' (e c, 1)]
  unfold sign at hsign
  rw [D'.orientedState_apply o' (e c), D.orientedState_apply o c]
  revert hsign
  cases (o'.out (e c, 0) == o'.out (e c, 1)) <;> cases D'.oddOver (e c) <;>
    cases (o.out (c, 0) == o.out (c, 1)) <;> cases D.oddOver c <;> simp

/-- A relabelling of two diagrams induces a relabelling of their smoothings at corresponding
crossings which carries any directions of the darts that correspond under it. -/
theorem isoCarrying_resolve_of_isIsoVia (h : D.IsIsoVia D' e r) (c : D.Crossing) {b b' : Bool}
    (hb : b' = b) (dir : (D.resolve c b).Dart → Bool) (dir' : (D'.resolve (e c) b').Dart → Bool)
    (hdir : ∀ x i, dir' (skipEquiv e c x, i + r (skip c x)) = dir (x, i)) :
    IsoCarrying (D.resolve c b) (D'.resolve (e c) b') dir dir' := by
  subst hb
  have hres := h.resolve c b'
  exact ⟨hres.1, skipEquiv e c, fun x => r (skip c x), hres.2.1, hres.2.2, hdir⟩

end Relabel

/-- A relabelling which carries the directions of the strands carries a marking to a marking:
every passage keeps its time. -/
theorem IsMarking.of_isIsoVia {X Y : Σ D : PD, D.Orientation} {e : X.1.Crossing ≃ Y.1.Crossing}
    {r : X.1.Crossing → ZMod 4} (h : X.1.IsIsoVia Y.1 e r)
    (hout : ∀ d, Y.2.out (h.dartEquiv d) = X.2.out d) {t : X.1.Dart → ℕ} (ht : IsMarking X t) :
    IsMarking Y (t ∘ h.dartEquiv.symm) := by
  have hout' : ∀ d', X.2.out (h.dartEquiv.symm d') = Y.2.out d' := fun d' => by
    rw [← hout, Equiv.apply_symm_apply]
  have hnext : ∀ d', h.dartEquiv.symm (nextPass Y.1 d') = nextPass X.1 (h.dartEquiv.symm d') :=
    fun d' => by
      rw [Equiv.symm_apply_eq, ← nextPass_dartEquiv h, Equiv.apply_symm_apply]
  have hcyc : ∀ i' j', (nextPass Y.1).SameCycle i' j' ↔
      (nextPass X.1).SameCycle (h.dartEquiv.symm i') (h.dartEquiv.symm j') := fun i' j' => by
    rw [← sameCycle_nextPass_dartEquiv h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨fun i' j' hi hj hij => ?_, fun i' hi => ?_, fun i' j' hi hj hne hlt i'' j'' hi' hj' => ?_⟩
  · exact h.dartEquiv.symm.injective
      (ht.injective _ _ ((hout' i').trans hi) ((hout' j').trans hj) hij)
  · simp only [Function.comp_apply, hnext]
    rcases ht.step _ ((hout' i').trans hi) with hlt | hfall
    · exact Or.inl hlt
    · exact Or.inr fun j' hj' => hfall _ ((hcyc i' j').1 hj')
  · simp only [Function.comp_apply]
    exact ht.separated _ _ ((hout' i').trans hi) ((hout' j').trans hj)
      (fun hc => hne ((hcyc i' j').2 hc)) hlt _ _ ((hcyc i' i'').1 hi') ((hcyc j' j'').1 hj')

/-- Under a relabelling which carries the directions of the strands, a crossing is bad for the
transported times exactly when the corresponding crossing is bad for the given times. -/
theorem isBad_of_isIsoVia {X Y : Σ D : PD, D.Orientation} {e : X.1.Crossing ≃ Y.1.Crossing}
    {r : X.1.Crossing → ZMod 4} (h : X.1.IsIsoVia Y.1 e r)
    (hout : ∀ d, Y.2.out (h.dartEquiv d) = X.2.out d) (t : X.1.Dart → ℕ) (c : X.1.Crossing) :
    IsBad Y (t ∘ h.dartEquiv.symm) (e c) ↔ IsBad X t c := by
  have hd : ∀ i : ZMod 4, h.dartEquiv (c, i) = (e c, i + r c) := fun i => rfl
  have hs : ∀ i : ZMod 4, h.dartEquiv.symm (e c, i + r c) = (c, i) := fun i => by
    rw [← hd, Equiv.symm_apply_apply]
  have ho : ∀ i : ZMod 4, Y.2.out (e c, i + r c) = X.2.out (c, i) := fun i => hout (c, i)
  have hov : ∀ i : ZMod 4, Y.1.isOver (e c, i + r c) = X.1.isOver (c, i) := fun i =>
    h.isOver_dartEquiv (c, i)
  constructor
  · rintro ⟨i, j, hi, hj, hio, hju, hlt⟩
    have ei : i = (i - r c) + r c := by ring
    have ej : j = (j - r c) + r c := by ring
    rw [ei] at hi hio hlt
    rw [ej] at hj hju hlt
    simp only [Function.comp_apply, hs] at hlt
    exact ⟨i - r c, j - r c, (ho _).symm.trans hi, (ho _).symm.trans hj, (hov _).symm.trans hio,
      (hov _).symm.trans hju, hlt⟩
  · rintro ⟨i, j, hi, hj, hio, hju, hlt⟩
    refine ⟨i + r c, j + r c, (ho i).trans hi, (ho j).trans hj, (hov i).trans hio,
      (hov j).trans hju, ?_⟩
    simp only [Function.comp_apply, hs]
    exact hlt

/-- The smoothings which respect the orientation, taken at corresponding crossings of two
oriented diagrams that differ by a relabelling carrying the directions of the strands, differ by
a relabelling carrying the induced directions. -/
theorem isoCarrying_smoothed_of_isIsoVia {X Y : Σ D : PD, D.Orientation}
    {e : X.1.Crossing ≃ Y.1.Crossing} {r : X.1.Crossing → ZMod 4} (h : X.1.IsIsoVia Y.1 e r)
    (hout : ∀ d, Y.2.out (h.dartEquiv d) = X.2.out d) (c : X.1.Crossing) :
    IsoCarrying (smoothed X c).1 (smoothed Y (e c)).1 (smoothed X c).2.out
      (smoothed Y (e c)).2.out := by
  refine isoCarrying_resolve_of_isIsoVia h c (orientedState_of_isIsoVia h hout c) _ _
    fun x i => ?_
  rw [(isInduced_smoothed X c).1 (x, i), (isInduced_smoothed Y (e c)).1]
  have h1 : Y.1.resolveDart (e c) (Y.1.orientedState Y.2 (e c))
      (skipEquiv e c x, i + r (skip c x)) = h.dartEquiv (skip c x, i) :=
    Prod.ext (skip_skipEquiv e c x) rfl
  rw [h1, hout]
  rfl

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
