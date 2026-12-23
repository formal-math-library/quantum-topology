/-
Flat connections over components with odd tori.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Part
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OddTorus
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stabilizer

/-!
# Components with odd tori

A component of an orbifold contains a torus over which the bundle is odd.  Then no flat connection
over the component is reducible.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_isOddTorus`: parallel sections vanish.
-/

open scoped Quaternion Topology
open Set TopologicalSpace

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **Flat connections are irreducible** over a component with an odd torus. -/
theorem QuaternionBundle.eq_zero_of_isOddTorus {F : QuaternionBundle T} {C : Opens X}
    (hC : IsClosed (C : Set X)) (hCc : IsPreconnected (C : Set X)) {φ : ℝ × ℝ → RegularPart I X}
    (hφ : F.onRegular.IsOddTorus φ) (h0 : (φ 0).val ∈ C) {a : C → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : (F.onPart C).IsConnection a) (hF : ∀ i m x, (F.onPart C).curvature a i m x = 0)
    {f : C → ℍ[ℝ]} (hf : (F.onPart C).IsSmooth f) (hf0 : ∀ x, (f x).re = 0)
    (h : (F.onPart C).covForm a f = 0) : f = 0 := by
  have hP := F.toMetricBundle.isClopenPart_onPart hC ⟨_, h0⟩
  obtain ⟨A, rfl, hA⟩ : ∃ A, A ∘ Subtype.val = a ∧ F.IsConnection A :=
    ⟨_, Function.extend_comp hP.injective a 0, hP.isConnection_extend ha⟩
  obtain ⟨g, hgf, hg, hgC⟩ : ∃ g : X → ℍ[ℝ], g ∘ Subtype.val = f ∧ F.IsSmooth g ∧
      ∀ x ∉ C, g =ᶠ[𝓝 x] 0 :=
    ⟨_, Function.extend_comp hP.injective f 0, hP.isSmooth_extend hf, fun x hx =>
      hP.extend_eventuallyEq f 0 (by simpa using hx)⟩
  subst hgf
  have hg0 (x) : (g x).re = 0 := by
    by_cases hx : x ∈ C
    exacts [hf0 ⟨x, hx⟩, congrArg (fun q : ℍ[ℝ] => q.re) (hgC x hx).self_of_nhds]
  have h1 : F.covForm A g = 0 := by
    rw [← gradient_recentre hA.1]
    funext x
    by_cases hx : x ∈ C
    · refine PiLp.ext fun i => (deriv_recentre hA.1 i g x).trans (Eq.trans ?_
        (congrArg (fun p : PiLp 2 fun _ : Fin n => ℍ[ℝ] => p i) (congrFun h ⟨x, hx⟩)))
      exact congrArg (· + ⁅A x i, g x⁆) (hP.deriv_comp (y := ⟨x, hx⟩) (hg.isDiffAt x) i).symm
    · exact PiLp.ext fun i => MetricBundle.deriv_eq_zero_of_notMem_tsupport i
        (notMem_tsupport_iff_eventuallyEq.2 (hgC x hx))
  have h2 (z) : (φ z).val ∈ C := isPreconnected_univ.subset_isClopen (IsClopen.preimage
    ⟨hC, C.isOpen⟩ (RegularPart.isOpenEmbedding_val.continuous.comp hφ.contMDiff.continuous))
      ⟨0, mem_univ _, h0⟩ (mem_univ z)
  have h3 : g (φ 0).val = 0 := F.apply_eq_zero_of_isOddTorus hφ hA hg hg0 h1 (fun z i j =>
    (curvature_comp hP.isIdentification (hP.mem_source ⟨_, h2 z⟩) (hA.1.isDiffAt _) i j).symm.trans
      (hF i j ⟨_, h2 z⟩)) 0
  funext x
  refine norm_eq_zero.1 ((MetricBundle.norm_eq_of_deriv_eq_zero
    (F := (F.recentre hA.1).toMetricBundle) C.isOpen hCc (fun x _ => hg.isDiffAt x)
      (fun x _ i => ?_) x.2 h0).trans (by rw [h3, norm_zero]))
  exact congrArg (fun p : PiLp 2 fun _ : Fin n => ℍ[ℝ] => p i)
    ((congrFun (gradient_recentre hA.1 g) x).trans (congrFun h1 x))

end FurtherProofs.Orbifold
