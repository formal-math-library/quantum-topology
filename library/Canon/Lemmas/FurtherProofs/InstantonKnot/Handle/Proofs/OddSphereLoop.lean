/-
Closed curves that are odd on a sphere, and their homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.OddSphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LoopCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights

/-!
# Bundles that are odd on a sphere

If some loop crosses a surface an odd number of times, so does a closed curve that is transverse to
the surface.  The instanton homology of a bundle that is odd on a sphere vanishes, for all
auxiliary data.

## Main results

* `FurtherProofs.InstantonKnot.exists_oddCurve_of_loop`
* `FurtherProofs.InstantonKnot.subsingleton_homology_of_isOdd`
-/

noncomputable section

open Set Manifold Function
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {w : Set N} {E θ : N → ℂ}

omit [ConnectedSpace N] in
/-- **A closed curve from a loop.**  It is transverse to a given surface and has the parities of
the loop. -/
theorem exists_oddCurve_of_loop (o : Manifold.Orientation (𝓡 3) N) (hE : IsCircleMap E)
    (hE' : ∀ y, E y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0) (hEc : IsConnected {y | E y = 1})
    (hθ : IsCircleMap θ) {c : ℝ → N} (hc : IsClosedCurve univ c) {m n : ℤ} (hm : HasDegree E c m)
    (hn : HasDegree θ c n) (hm' : Odd m) (hn' : Odd n) :
    ∃ w, IsTransverseCurve (𝓡 3) E w ∧ Odd (w ∩ {y | E y = 1}).ncard ∧ IsOdd w θ := by
  obtain ⟨w, hw⟩ := exists_forall_isOdd hc
  obtain ⟨_, b, -, hb, -⟩ := id (hw hE hm hm')
  obtain ⟨F, -, hF, -, hFw, -⟩ := exists_diffeomorph_isTransverseCurve o hE hE' hEc
    hb.isTransverseCurve_neg_one isClosed_empty fun _ h => h.elim
  obtain ⟨b', -, hb'⟩ := hb.exists_image (φ := F) (fun x _ => F.isLocalDiffeomorph x)
    F.injective.injOn
  have key {η : N → ℂ} (hη : IsCircleMap η) (h : IsOdd w η) : IsOdd (F '' w) η := by
    obtain ⟨ρ, -, hρ⟩ := exists_isOdd_iff hη
    exact (hρ hb').2 (HasSign.image_of_homotopic (f := .id N) (g := (F.toHomeomorph : C(N, N)))
      hF.symm hb.isCompact (injOn_id _) F.injective.injOn (by simpa using (hρ hb).1 h))
  obtain ⟨_, b₁, _, hb₁, hd, ho⟩ := key hE (hw hE hm hm')
  exact ⟨F '' w, hFw, (hb₁.odd_ncard_iff hE hFw hd).2 ho, key hθ (hw hθ hn hn')⟩

/-- **A bundle which is odd on a sphere has no homology.** -/
theorem subsingleton_homology_of_isOdd (L : BasicLaws) {o : Manifold.Orientation (𝓡 3) N}
    (hE : IsCircleMap E) (hE' : ∀ y, E y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0)
    (hS : Surface.IsOfType {y | E y = 1} 0 0 0) (hw : IsOdd w E) {a : FloerData o w}
    (d : OrientationData a) : Subsingleton d.homology := by
  have := hS.connectedSpace
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hE.contMDiff hE.norm_eq_one hE'
    (isConnected_iff_connectedSpace.2 this)
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  obtain ⟨α, h⟩ := hw.exists_isOddSurface hE hJ hρ (hS.of_homeomorph e.symm)
  obtain ⟨a', d', h'⟩ := exists_subsingleton_homology (A := h.marked o) h
  have hid : BoundsModTwo (symmDiff (Diffeomorph.refl (𝓡 3) N ∞ '' w) w) := by
    simpa using boundsModTwo_empty
  obtain ⟨f, -⟩ := L.exists_equiv_of_diffeomorph (A := h.marked o) (B := h.marked o)
    (.refl _ N ∞) (.id _) hid d d'
  exact f.toEquiv.subsingleton

end FurtherProofs.InstantonKnot

end
