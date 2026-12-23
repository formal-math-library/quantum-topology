/-
Maps to a closed manifold made smooth by a small homotopy.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Basic

/-!
# Smooth maps close to continuous ones

A continuous map from a manifold to a closed manifold is deformed a little to a smooth map: it is
approximated in a Euclidean space and retracted.

## Main results

* `Manifold.exists_contMDiff_homotopy`: the smooth map and the small homotopy.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X]
  {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]

/-- **Smooth approximation.**  A continuous map to a closed manifold is homotopic, through maps
that are as close to it as desired, to a smooth map.  The homotopy is fixed on a closed set near
which the map is smooth. -/
theorem exists_contMDiff_homotopy (f : C(X, N)) {O : Set (N × N)} (hO : IsOpen O)
    (hOd : ∀ y, (y, y) ∈ O) {S U : Set X} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : ContMDiffOn I (𝓡 n) ∞ f U) :
    ∃ (g : C(X, N)) (F : f.HomotopyRel g S), ContMDiff I (𝓡 n) ∞ g ∧
      ∀ p : unitInterval × X, (f p.2, F p) ∈ O := by
  rcases isEmpty_or_nonempty N with hN | hN
  · have hX : IsEmpty X := ⟨fun x => hN.elim (f x)⟩
    exact ⟨f, .refl f S, fun x => (hX.elim x), fun p => (hX.elim p.2)⟩
  obtain ⟨m, ι, W, r, hι, hW, hr, hmem, hinv⟩ := exists_smooth_retraction (n := n) (M := N)
  -- the points of `W` whose retraction is close to the point
  let P : Set (N × EuclideanSpace ℝ (Fin m)) := {q | q.2 ∈ W ∧ (q.1, r q.2) ∈ O}
  have hP : IsOpen P := by
    have h : ContinuousOn (fun q : N × EuclideanSpace ℝ (Fin m) => (q.1, r q.2)) (univ ×ˢ W) :=
      continuousOn_fst.prodMk (hr.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    convert h.isOpen_inter_preimage (isOpen_univ.prod hW) hO using 1
    ext q
    simp [P]
  obtain ⟨δ, hδ, hδP⟩ : ∃ δ > 0, ∀ y z, dist z (ι y) < δ → (y, z) ∈ P := by
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := N))
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin m))))
      (hP.preimage (f := fun q => (q.1, ι q.1 + q.2)) <| continuous_fst.prodMk <|
        (hι.continuous.comp continuous_fst).add continuous_snd) fun q hq => by
          rw [mem_singleton_iff.1 hq.2 |> fun h => (Prod.ext rfl h : q = (q.1, 0))]
          exact ⟨by simpa using hmem q.1, by simpa [hinv] using hOd q.1⟩
    obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    refine ⟨δ, hδ, fun y z hz => ?_⟩
    simpa using @huv (y, z - ι y) ⟨hu trivial, hδv (by simpa [dist_eq_norm] using hz)⟩
  obtain ⟨g, hg, hgS, -⟩ := (hι.continuous.comp f.continuous).exists_contMDiff_approx_and_eqOn
    I (⊤ : ℕ∞) continuous_const (fun _ => hδ) hS hU (hι.comp_contMDiffOn hfU)
  have hseg : ∀ p : unitInterval × X,
      (f p.2, (1 - (p.1 : ℝ)) • ι (f p.2) + (p.1 : ℝ) • g p.2) ∈ P := fun p => hδP _ _ <| by
    rw [dist_eq_norm, show (1 - (p.1 : ℝ)) • ι (f p.2) + (p.1 : ℝ) • g p.2 - ι (f p.2) =
      (p.1 : ℝ) • (g p.2 - ι (f p.2)) by module, norm_smul, Real.norm_of_nonneg p.1.2.1,
      ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg p.1.2.2) (hg p.2)
  have hrg : ContMDiff I (𝓡 n) ∞ fun x => r (g x) :=
    hr.comp_contMDiff g.contMDiff fun x => by simpa using (hseg (1, x)).1
  refine ⟨⟨fun x => r (g x), hrg.continuous⟩, ⟨⟨⟨fun p => r ((1 - (p.1 : ℝ)) • ι (f p.2) +
    (p.1 : ℝ) • g p.2), hr.continuousOn.comp_continuous ?_ fun p => (hseg p).1⟩, fun x => ?_,
    fun x => ?_⟩, fun t x hx => ?_⟩, hrg, fun p => (hseg p).2⟩
  · have := hι.continuous
    have := g.contMDiff.continuous
    fun_prop
  · simp [hinv]
  · simp
  · show r ((1 - (t : ℝ)) • ι (f x) + (t : ℝ) • g x) = f x
    rw [hgS hx, Function.comp_apply, ← add_smul, sub_add_cancel, one_smul, hinv]

end Manifold
