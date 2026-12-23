/-
Admissible perturbations of the trivial bundle and the hypothesis for non-integral bundle data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.GaugeAnalysis.SphereGeneric

/-!
# Admissible perturbations and the hypothesis of the non-integral theory

For bundle data that satisfy the non-integral condition the chain complex of instanton homology is
built under one hypothesis on the perturbation.  No critical point may be reducible or degenerate,
and every trajectory from one of them to another has to be transversely cut out.

On the trivial `SU(2)` bundle of a 3-manifold the trivial connection is a reducible critical point
of every perturbed functional, so the hypothesis fails there for all perturbations at once.  Floer's
theory of homology spheres asks for it away from the trivial connection.  An admissible
perturbation is a small one with this property whose trajectories from and to the trivial
connection are regular as well.

* `FurtherNotions.InstantonFloer.HoldsOn`: the hypothesis on a set of connections.
* `FurtherNotions.InstantonFloer.not_holdsOn_criticalSet`: it never holds on the whole critical set.
* `FurtherNotions.InstantonFloer.isAdmissible_iff`: what an admissible perturbation is in its terms.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FurtherNotions.InstantonFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- The hypothesis of the non-integral theory on a set `S` of critical points: each of them is
irreducible and non-degenerate, and every trajectory between two of them is transversely cut
out. -/
def HoldsOn (π : P.Element) (S : Set (Form M)) : Prop :=
  (∀ A ∈ S, IsIrreducible e A ∧ IsNondegenerate P π A) ∧ HasRegularTrajectories P π S

/-- The connections that are gauge equivalent to the trivial one. -/
def trivialOrbit (e : OrientedFrame o) : Set (Form M) :=
  {A | ∃ g ∈ gaugeGroup M, A = gaugeTransform e g 0}

/-- **The hypothesis never holds on the whole critical set of the trivial bundle**, whatever the
perturbation: the trivial connection is critical and reducible. -/
theorem not_holdsOn_criticalSet [CompactSpace M] [Nonempty M] (π : P.Element) :
    ¬ HoldsOn P π (criticalSet P π) := fun h => by
  have h1 : (fun _ => 1 : M → ℍ[ℝ]) ∈ gaugeGroup M := ⟨contMDiff_const, fun _ => norm_one⟩
  have h0 : gaugeTransform e (fun _ => 1) (0 : Form M) = 0 := funext fun a => funext fun x => by
    simp [gaugeTransform, FarTopology.InstantonClosed.deriv_const']
  exact GaugeAnalysis.not_isIrreducible_trivialOrbit (e := e) h1
    (h0.symm ▸ (h.1 0 (FarTopology.InstantonClosed.zero_mem_criticalSet P π)).1)

/-- A gauge transform of a non-degenerate connection is non-degenerate. -/
theorem isNondegenerate_gaugeTransform [T2Space M] [CompactSpace M] (π : P.Element)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M} (hA : IsConnection A)
    (h : IsNondegenerate P π A) : IsNondegenerate P π (gaugeTransform e g A) := by
  intro u hu h0
  have hs := star_mem_gaugeGroup hg
  have h1 : ∀ x w, star (g x) * (g x * w) = w := fun x w => by
    rw [← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
  have h2 : ∀ x w, g x * (star (g x) * w) = w := fun x w => by
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
  obtain ⟨v, hv, rfl⟩ : ∃ v : Pair M, IsSmoothPair v ∧ u =
      (fun x => star (g x) * v.1 x * g x, fun a x => star (g x) * v.2 a x * g x) := by
    refine ⟨_, hu.gaugeConj hs, Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)⟩
    all_goals simp [mul_assoc, h1, star_mul_of_mem_gaugeGroup hg]
  rw [hessian_gaugeTransform P π hg hA hv] at h0
  have hz : ∀ x w, star (g x) * w * g x = 0 → w = 0 := fun x w hw => by
    have := congrArg (fun r => g x * r * star (g x)) hw
    simpa [mul_assoc, h2, mul_star_of_mem_gaugeGroup hg] using this
  obtain ⟨hb, hd⟩ := h v hv (Prod.ext
    (funext fun x => hz x _ (congrFun (congrArg Prod.fst h0) x))
    (funext fun a => funext fun x => hz x _ (congrFun (congrFun (congrArg Prod.snd h0) a) x)))
  refine ⟨by funext a x; simp [hb], funext fun a => funext fun x => ?_⟩
  have hc := congrFun (congrFun hd a) x
  simp only [covDeriv, Pi.zero_apply] at hc ⊢
  rw [deriv_conj_add_lie e hg A hv.1 a x, hc, mul_zero, zero_mul]

/-- **An admissible perturbation is a small one for which the hypothesis of the non-integral theory
holds on all critical points that are not gauge equivalent to the trivial connection**, and for
which the trajectories with an end at the trivial connection are transversely cut out as well. -/
theorem isAdmissible_iff [T2Space M] [CompactSpace M] (π : P.Element) :
    IsAdmissible P π ↔ IsSmall P π ∧ HoldsOn P π (criticalSet P π \ trivialOrbit e) ∧
      ∀ α ∈ criticalSet P π, ∀ β ∈ criticalSet P π, α ∈ trivialOrbit e ∨ β ∈ trivialOrbit e →
        ∀ A, IsFlowLine P π α β A → IsRegular P π A := by
  refine ⟨fun h => ⟨h.1, ⟨fun A hA => ⟨?_, h.2.1 A hA.1⟩, fun α hα β hβ => h.2.2 α hα.1 β hβ.1⟩,
    fun α hα β hβ _ => h.2.2 α hα β hβ⟩, fun ⟨hs, h, ht⟩ => ⟨hs, fun A hA => ?_,
      fun α hα β hβ => ?_⟩⟩
  · obtain ⟨r, hr, hall⟩ := h.1
    exact not_not.1 fun hi => hA.2 ((hall π hr).2.2 A hA.1 hi)
  · by_cases hA' : A ∈ trivialOrbit e
    · obtain ⟨r, hr, hall⟩ := hs
      obtain ⟨g, hg, rfl⟩ := hA'
      exact isNondegenerate_gaugeTransform P π hg (hall π hr).1.1 (hall π hr).2.1
    · exact (h.1 A ⟨hA, hA'⟩).2
  · by_cases hθ : α ∈ trivialOrbit e ∨ β ∈ trivialOrbit e
    · exact ht α hα β hβ hθ
    · rw [not_or] at hθ
      exact h.2 α ⟨hα, hθ.1⟩ β ⟨hβ, hθ.2⟩

end FurtherNotions.InstantonFloer
