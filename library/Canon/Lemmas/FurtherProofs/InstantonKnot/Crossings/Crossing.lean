/-
The surgery triangle of circle closures at a crossing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.PushedClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Smoothing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.TubeSnoc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.TurnSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.TurnSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.TurnedSurgery

/-!
# The surgery triangle at a crossing

The circle around a crossing of a link links it zero times in all.  So it lies in every circle
closure of the link; surgery along its parallel gives a circle closure of the smoothing, and surgery
along the parallel with one turn gives one of the link with the crossing changed.

## Main results

* `FurtherProofs.InstantonKnot.Marked.Closes.exists_crossing`: the triangle, with the first Betti
  numbers.
-/

open scoped Manifold ContDiff
open Set Function Knot Kirby.CrossingCircle SeibergWitten.TorsionSide

noncomputable section

namespace FurtherProofs.InstantonKnot

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- No turn does not change a tube. -/
theorem turnedTube_zero {Y : Type*} (κ : ℝ × ℂ → Y) : turnedTube κ 0 = κ := by
  funext p
  simp [turnedTube]

/-- Turns of a tube add up. -/
theorem turnedTube_turnedTube {Y : Type*} (κ : ℝ × ℂ → Y) (k l : ℤ) :
    turnedTube (turnedTube κ k) l = turnedTube κ (l + k) := by
  funext p
  rw [turnedTube, turnedTube, turnedTube, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **The surgery triangle of circle closures at a crossing.**  The sign `s` is `1` when the box of
the crossing reverses orientation. -/
theorem Marked.Closes.exists_crossing {m m₀ : ℕ} {L L₁ : Link (𝓡 3) R3 m} {a b : Fin m}
    {Φ : ℝ × ℂ → R3} (hbox : IsBox L a b Φ) (s : ℤˣ)
    (hΦ : ∀ p ∈ window, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt
        (if s = 1 then -Manifold.Orientation.euclidean 3 else Manifold.Orientation.euclidean 3) Φ p)
    (hL₁ : ∀ k t, L₁ k t = twistMap Φ (L k t)) {L₀ : Link (𝓡 3) R3 m₀} (h₀ : IsSmoothing L Φ L₀)
    {A : Marked} (hA : A.Closes L.toSphere) :
    ∃ B C : Marked, B.Closes L₁.toSphere ∧ C.Closes L₀.toSphere ∧ B.betti = A.betti ∧
      C.betti = A.betti + 1 ∧ (s = 1 → A.IsTriangle B C) ∧ (s = -1 → A.IsTriangle C B) := by
  -- the crossing circle and its tube
  obtain ⟨K₃, hK₃, hc₃⟩ := hbox.exists_snoc (L' := L) hbox.notMem_crossingCircle
  have hsum : ∑ i : Fin m, K₃.toSphere.sphereLinkingNumber (Fin.last m) i.castSucc = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hbox.sum_linkingNumber_circle hK₃ hc₃)
    rw [Link.sphereLinkingNumber_toSphere, Link.linkingNumber_symm]
  have hLS : ∀ j t, K₃.toSphere j.castSucc t = L.toSphere j t := fun j t =>
    congrArg stereoInv (hK₃ j t)
  have hc : ∀ t : ℝ, K₃.toSphere (Fin.last m) t =
      stereoInv (Φ (0, 3 * Complex.exp (t * Complex.I))) := fun t => congrArg stereoInv (hc₃ t)
  generalize K₃.toSphere = LS at hsum hLS hc
  obtain ⟨T', hT', -⟩ := Tube.exists_preservesOrientation_sphereLinkingNumber_eq LS fun _ => 0
  obtain ⟨T, q, ε, hε, hq, hT, hturn, hzero, htube, -⟩ := exists_circleTurn hbox.toSphere T' hT' hc
  have hqs : q = -(s : ℤ) := turn_eq_neg_sign hbox s hΦ hT hq hε htube
  -- the surgeries in the 3-sphere
  obtain ⟨μ₁, hμ₁⟩ := TubeTurn.exists_isFramedSurgery hturn hq hT
  obtain ⟨Y, _, _, _, _, _, _, oY, G, μ, K, τ, s₁, s₂, hμ, hinj, hloc, hor, hGC, hformula⟩ :=
    exists_circleSurgery hbox hT hε htube
  obtain ⟨T₀, Ln, T₁, hT₀, hsub, hT₁, hsmooth⟩ := exists_smoothingClosure hbox h₀ T hT τ s₁ s₂ hLS
    hc hinj hloc hor hGC hformula
  obtain ⟨TS, hTS₀, hTSl⟩ := exists_tube_snoc T₀ T hLS hsub
  have hTS : TS.PreservesOrientation o3 := fun i => by
    cases i using Fin.lastCases with
    | last => rw [funext hTSl]; exact hT _
    | cast i => rw [funext (hTS₀ i)]; exact hT₀ i
  have hzero' : (TS.corePair (Fin.last m)).sphereLinkingNumber 0 1 = 0 := by
    rw [show TS.corePair (Fin.last m) = T.corePair (Fin.last m) from Link.ext fun i t => hTSl _]
    exact hzero
  have hcirc : ∀ j p, T₀ j p ∉ range (LS (Fin.last m)) := by
    rintro j p ⟨t, e⟩
    rw [← TS.core, ← hTS₀] at e
    exact (Fin.castSucc_lt_last j).ne' (TS.injective e).1
  -- the circle in the closure, off the curve
  obtain ⟨incl, act, hcl⟩ := hA.exists_isCircleClosure (Link.Equivalent.refl _) T₀ hT₀
  have hoff : ∀ p j q, TS (Fin.last m) p ≠ T₀ j q := fun p j q e => by
    rw [← hTS₀] at e
    exact (Fin.castSucc_lt_last j).ne' (TS.injective e).1
  have hoff' : ∀ p, TS (Fin.last m) p ∉ L.toSphere.carrier := fun p hp => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hp
    exact hoff p j (t, 0) (e.symm.trans (T₀.core j t).symm)
  have hmap : ∀ {incl : S3 → A.Y}, IsCircleClosure o3 T₀ A incl act →
      ∃ (K : Link (𝓡 3) A.Y 1) (TK : Tube K), TK.PreservesOrientation A.orientation ∧
        ∀ p, TK 0 p = incl (TS (Fin.last m) p) := fun h => by
    obtain ⟨K, TK, -, h1, h2⟩ := exists_mappedTube TS
      ⟨fun _ : Fin 1 => Fin.last m, fun _ _ _ => Subsingleton.elim _ _⟩
      (h.injOn.mono (iUnion_subset fun _ => range_subset_iff.2 hoff'))
      fun _ p => h.isLocalDiffeomorphAt _ (hoff' p)
    exact ⟨K, TK, h2 hTS fun _ p => h.preservesAt _ (hoff' p), h1 0⟩
  obtain ⟨K₁, TK₁, -, hTK₁⟩ := hmap hcl
  obtain ⟨incl', hcl', hdis⟩ := hcl.exists_disjoint_curve TK₁ hTK₁ hoff
  obtain ⟨K', TK, hTKo, hTK⟩ := hmap hcl'
  rw [← funext hTK] at hdis
  -- the surgeries in the closure
  have hsurg := hcl'.exists_turnedSurgery TS hTS hTS₀ hzero' hsum TK hTKo hTK hdis
  obtain ⟨B, f, ν, hB, hBc, hBb, hBcl⟩ := hsurg q (s = 1)
  obtain ⟨C, f', ν', hC, hCc, hCb, hCcl⟩ := hsurg 0 (s = -1)
  have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> decide
  rw [if_neg hq0, add_zero] at hBb
  rw [if_pos rfl] at hCb
  rw [turnedTube_zero] at hC
  refine ⟨B, C, ?_, ?_, hBb, hCb, fun h => ?_, fun h => ?_⟩
  · obtain ⟨L'', T'', hL'', hT'', hT''o⟩ := exists_mappedTube T₀ (Embedding.refl _)
      hturn.bijective.injective.injOn fun j p =>
        hturn.isLocalDiffeomorphAt _ (hcirc j p)
    have hT₁' : (T''.copy L₁.toSphere fun j t => (hbox.toSphere_twistedLink hL₁ j t).trans
        (hL'' j t).symm).PreservesOrientation o3 :=
      hT''o hT₀ fun j p => hturn.preservesAt _ (hcirc j p)
    obtain ⟨inclB, actB, h⟩ := hBcl (by rw [funext hTSl]; exact hμ₁) (T''.copy L₁.toSphere _) hT''
    exact ⟨_, inclB, actB, hT₁', h⟩
  · obtain ⟨inclC, actC, h⟩ := hCcl (N := Y) (by rw [turnedTube_zero, funext hTSl]; exact hμ) T₁ hT₁
    exact hsmooth C inclC actC h
  · subst h
    obtain rfl : q = -1 := hqs
    refine ⟨_, f, ν, f', ν', hB, ?_,
      hBc.trans (congrArg (f '' A.curve ∪ ·) (Set.ext fun _ => and_iff_right rfl)),
      by simpa using hCc⟩
    rwa [turnedTube_turnedTube, add_neg_cancel, turnedTube_zero]
  · subst h
    obtain rfl : q = 1 := hqs
    exact ⟨_, f', ν', f, ν, hC, hB,
      hCc.trans (congrArg (f' '' A.curve ∪ ·) (Set.ext fun _ => and_iff_right rfl)),
      by simpa using hBc⟩

end FurtherProofs.InstantonKnot

end
