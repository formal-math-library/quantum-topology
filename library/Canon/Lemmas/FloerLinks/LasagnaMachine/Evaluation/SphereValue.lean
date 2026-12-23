/-
The lasagna machine without quantum degrees: values of capped systems
(Evaluation, SphereValue).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Straighten
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Invariance
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereValue

/-!
# Without quantum degrees: values of capped systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereValue`,
whose other lemmas are used as they are.

## Main definitions and results

* `CappedSystem.SphereEnds.sphereValue`
* `CappedSystem.SphereEnds.sphereValue_eq`
* `CappedSystem.SphereEnds.sphereValue_invariant`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}

namespace SphereEnds

open Lasagna.GlTwo.CappedSystem Lasagna.GlTwo.CappedSystem.SphereEnds

variable [DecidableEq ι] {X : CappedSystem P ι} {τ : ℝ} {K : ι → RoundLink} {R : RoundLink}
  (E : X.SphereEnds τ K R) {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {p : P} {d : ι → ℤ} {r : ι → ℕ} {m : ℤ}

variable [Fintype ι] [FiniteDimensional ℝ P]

/-- The value at a parameter, between links of the sphere. -/
def sphereValue (p : P) (r : ι → ℕ) (e : ∑ i, d i = m) :
    MultilinearMap k (fun i => B.space (K i) (d i)) (B.space R m) :=
  (E.topClass B p m).compMultilinearMap
    ((CappedSystem.value X Bp (fun i => mid_mem i p) (E.isLevel' p) r e).compLinearMap
      fun i => E.sectClass B (mid_mem i p) (d i))

/-- **The value may be computed at any heights of the caps.** -/
theorem sphereValue_eq (hr : Function.Injective r) (e : ∑ i, d i = m) {a : ι → ℝ}
    (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) (v : ∀ i, B.space (K i) (d i)) :
    CappedSystem.SphereEnds.sphereValue E B Bp p r e v =
      E.topClass B p m
        (CappedSystem.value X Bp ha (E.isLevel' p) r e fun i => E.sectClass B (ha i) (d i) (v i))
            := by
  show E.topClass B p m (CappedSystem.value X Bp (fun i => mid_mem i p) (E.isLevel' p) r e _) = _
  congr 1
  rw [← CappedSystem.value_sectMove X Bp (fun i => mid_mem i p) (E.isLevel' p) hr e ha]
  simp only [E.sectMove_sectClass B]

/-- **The value is constant along paths of parameters.** -/
theorem sphereValue_invariant {c : ℝ → P} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1)
    (hr : Function.Injective r) (e : ∑ i, d i = m) :
    CappedSystem.SphereEnds.sphereValue E B Bp (c 1) r e = CappedSystem.SphereEnds.sphereValue E B
        Bp (c 0) r e := by
  ext v
  obtain ⟨η, hη, hcap⟩ := X.exists_margin hc.continuous hrest
  have hα := X.isTransversal_margin hc hrest hη hcap
  have hdom : ∀ i u, (c u, X.height i (c u) + η) ∈ (X.sect i).dom := fun i u => (hα i).2.2.1 u
  have hin : ∀ i, A.pathMap (hα i) (X.isLevelLink_sectLink (hdom i 0))
      (X.isLevelLink_sectLink (hdom i 1)) (d i) (E.sectClass B (hdom i 0) (d i) (v i)) =
        E.sectClass B (hdom i 1) (d i) (v i) := fun i => by
    have s' := E.input_smooth' i _ (hα i).1 (hdom i)
    refine (B.chart (X.sectLink (hdom i 1)) (d i)).symm.injective ?_
    refine (B.transport _ (E.input_preserves' i _ (hdom i 1)) (X.sectLink (hdom i 1)).round (K i)
      (E.input_image' i _ (hdom i 1) _ (X.isLevelLink_sectLink _)) (d i)).injective ?_
    refine (B.transport_pathMap (W := X.sect i) (hα i)
      (φ := fun u => E.input i (c u, X.height i (c u) + η)) s' (K := K i)
      (fun u => ⟨_, X.isLevelLink_sectLink (hdom i u),
        E.input_image' i _ (hdom i u) _ (X.isLevelLink_sectLink _)⟩)
      (X.isLevelLink_sectLink (hdom i 0)) (X.isLevelLink_sectLink (hdom i 1)) rfl rfl
      (E.input_preserves' i _ (hdom i 0)) (E.input_preserves' i _ (hdom i 1))
      (E.input_image' i _ (hdom i 0) _ (X.isLevelLink_sectLink _))
      (E.input_image' i _ (hdom i 1) _ (X.isLevelLink_sectLink _)) (d i) _).trans ?_
    simp [sectClass]
  rw [CappedSystem.SphereEnds.sphereValue_eq E B Bp hr e (fun i => hdom i 1),
      CappedSystem.SphereEnds.sphereValue_eq E B Bp hr e fun i => hdom i 0]
  have key := CappedSystem.value_invariant X Bp hc hrest (fun u => E.isLevel' (c u)) hα hdom hr e
    fun i => E.sectClass B (hdom i 0) (d i) (v i)
  simp only [hin] at key
  rw [← key]
  have s' := E.output_smooth' c hc
  exact B.transport_pathMap (W := X.family ∅)
    (LevelFamily.isTransversal_of_isRegular (γ := fun u => (c u, τ)) (hc.prodMk contDiff_const)
      (rest_sweepPath hrest) fun u => (E.isLevel' (c u)).isRegular)
    (φ := fun u => E.output (c u)) s' (K := R)
    (fun u => ⟨_, X.isLevelLink_link (E.isLevel' (c u)),
      E.output_image' (c u) _ (X.isLevelLink_link _)⟩)
    (X.isLevelLink_link (E.isLevel' (c 0))) (X.isLevelLink_link (E.isLevel' (c 1))) rfl rfl
    (E.output_preserves' _) (E.output_preserves' _)
    (E.output_image' _ _ (X.isLevelLink_link _)) (E.output_image' _ _ (X.isLevelLink_link _)) m _

end SphereEnds

end CappedSystem

end FloerLinks.LasagnaMachine

end
