/-
Generators of one turn label on a diagram of a rational homology sphere are joined.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Proofs.EulerDiagram

/-!
# One turn label, one class

On a diagram of a rational homology sphere whose first homology has `N` elements, let a map to the
circle be `1` on the lower circles, have degree one on some loop and degree a multiple of `N`
along each upper circle.  The turn labels modulo `N` reach every residue and are kept by classes
of Whitney disks, so as many labels as classes of joined generators make generators of one label
joined.  No analytic data of the diagram enter.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.4 and Lemma 2.19.

## Main results

* `FloerAnalysis.CrossingRing.joined_of_surgeryLabel_eq`: one label, joined.
-/

open scoped Manifold ContDiff Real
open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.CrossingRing

open FurtherProofs.RationalSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {lower upper : Fin g → Circle → S} {w₀ : S}
  {H₁ H₂ : Set Y} {ι : S → Y}

/-- **Generators of one turn label are joined.** -/
theorem joined_of_surgeryLabel_eq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hD : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i : Fin (g + 1 - 1) => ι ∘ lower i)
      (fun i : Fin (g + 1 - 1) => ι ∘ upper i) (fun _ => ι w₀) ι) (hg : 0 < g)
    (ha : IsCurveFamily lower) (hb : IsCurveFamily upper) {f : C(S, Circle)}
    (hf : ∀ i z, f (lower i z) = 1) {l : C(Circle, S)} (hl : Circle.degree (f.comp l) = 1)
    {H : Fin g → ℝ → ℝ} (hH : ∀ j, IsCircleLift f (upper j) (H j)) {n : Fin g → ℤ}
    (hn : ∀ j θ, H j (θ + 2 * π) = H j θ + n j * (2 * π)) {N : ℕ} (hN : ∀ j, (n j : ZMod N) = 0)
    (hcard : Manifold3.firstHomologyOrder Y = N)
    (x y : ↥(torus (range ∘ lower) ∩ torus (range ∘ upper)))
    (hxy : surgeryLabel N upper H x.1 = surgeryLabel N upper H y.1) :
    Nonempty (WhitneyClass (torus (range ∘ lower)) (torus (range ∘ upper)) x.1 y.1) := by
  classical
  obtain ⟨a, b, u, lab, hab, -, hfin, hlabN, hlab, hodd, hturns⟩ :=
    exists_label_turns_of_isComplexHeegaardDiagram hY hD hg
  set L : ↥(torus (range ∘ lower) ∩ torus (range ∘ upper)) → ZMod N :=
    fun z => surgeryLabel N upper H z.1
  have hdeg : ∀ j, Circle.degree (f.comp (b j)) = n j := fun j =>
    Circle.degree_eq_of_lift (F := H j) (hH j).1
      (fun θ => by rw [(hH j).2 θ, ContinuousMap.comp_apply, (hab j).2.1]) (t := 0) (hn j 0)
  -- the label of a generator from angles
  have hangle : ∀ z : ↥(torus (range ∘ lower) ∩ torus (range ∘ upper)),
      ∃ (θ : Fin g → ℝ) (k : Fin g → ℤ),
      SymmetricProductSpace.mk (fun j => upper j (Circle.exp (θ j))) = z.1 ∧
      (∀ j, H j (θ j) = k j * (2 * π)) ∧ L z = ∑ j, (k j : ZMod N) := fun z => by
    choose θ hθ using fun j => Circle.exp_surjective (torusParam upper z.1 j)
    have hz : SymmetricProductSpace.mk (fun j => upper j (Circle.exp (θ j))) = z.1 := by
      simpa only [hθ] using mk_torusParam z.2.2
    obtain ⟨e, he⟩ : IsCrossingTuple (range ∘ lower) upper (torusParam upper z.1) :=
      mk_mem_torus_iff.1 (by rw [mk_torusParam z.2.2]; exact z.2.1)
    choose k hk using fun j => (hH j).exists_eq_int_mul (θ := θ j) (by
      obtain ⟨s, hs⟩ := he j
      rw [hθ, ← hs]
      exact hf _ s)
    exact ⟨θ, k, hz, hk, (congrArg (surgeryLabel N upper H) hz.symm).trans
      (surgeryLabel_eq_sum hb hn hN hk)⟩
  -- every residue is a label
  have hLsurj : Surjective L := fun r => by
    obtain ⟨z, hz⟩ := hturns N f hf (fun j => by rw [hdeg]; exact hN j) l hl x (r - L x)
    obtain ⟨θ, k, hθ, hk, hLx⟩ := hangle x
    obtain ⟨θ', k', hθ', hk', hLz⟩ := hangle z
    have h := hz θ θ' hθ hθ' hb.continuous (∑ j, (k' j - k j)) (by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [displacement_curvePath_eq f _ (hH j).1 (hH j).2, hk, hk']
      field_simp)
    refine ⟨z, ?_⟩
    push_cast at h
    rw [Finset.sum_sub_distrib, ← hLx, ← hLz, sub_left_inj] at h
    exact h
  -- the label of a class of joined generators
  choose rep hrep using fun η => Set.nonempty_of_ncard_ne_zero (hodd η).pos.ne'
  have hg' : ∀ z, L (rep (lab z)) = L z := fun z => by
    obtain ⟨φ⟩ := (hlab (rep (lab z)) z).2 (hrep (lab z))
    exact (surgeryLabel_eq_of_whitneyClass ha hb hf hH hn hN φ).symm
  have hsurj : Surjective fun η => L (rep η) := fun r => by
    obtain ⟨z, rfl⟩ := hLsurj r
    exact ⟨lab z, hg' z⟩
  have hN0 : N ≠ 0 := by rw [← hcard, ← hlabN]; exact Nat.card_pos.ne'
  have : NeZero N := ⟨hN0⟩
  have hbij := hsurj.bijective_of_nat_card_le (by rw [Nat.card_zmod, hlabN, hcard])
  exact (hlab x y).2 (hbij.1 ((hg' x).trans (hxy.trans (hg' y).symm)))

end FurtherProofs.RationalSurgery.FloerAnalysis.CrossingRing

end
