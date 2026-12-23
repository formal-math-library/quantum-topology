/-
Pairs of sections over two parts of an orbifold with zeros in a given open set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.StrataSections

/-!
# Pairs of sections with zeros in a given open set

Over two parts of an orbifold there are sections of a quaternionic bundle which differ by a given
function where the parts meet, and whose zeros are in a given open set.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_sectionPair`: pairs of sections over two parts.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]

/-- **Pairs of sections** over two parts of an orbifold which differ by `h` where the parts meet.
Their zeros are in a given open set which meets all parts of the strata. -/
theorem QuaternionBundle.exists_sectionPair {T : MetricFrame I X 4} (F : QuaternionBundle T)
    {τ : X → ℝ} (hτ : IsSmoothFunction I τ) (hτc : IsCompact {x | τ x ≤ 1}) {A : Bool → Set X}
    (hA : ∀ b, IsOpen (A b)) (hAA : ∀ x, ∃ b, x ∈ A b)
    (hA0 : ∀ x ∈ A true ∩ A false, τ x ≤ 0) {h : X → ℍ[ℝ]}
    (hh : ∀ x ∈ A true ∩ A false, F.IsSmoothAt h x ∧ ‖h x‖ = 1) {Q : Set X} (hQ : IsOpen Q)
    (hQS : ∀ U : Set X, IsClopenOnStrata I U → U.Nonempty → (U ∩ Q).Nonempty) :
    ∃ p : Bool → X → ℍ[ℝ], (∀ b, ∀ x ∈ A b, F.IsSmoothAt (p b) x ∧ (x ∉ Q → p b x ≠ 0)) ∧
      ∀ x ∈ A true ∩ A false, p true x = h x * p false x := by
  classical
  set B := A true ∩ A false
  have hB : IsOpen B := (hA true).inter (hA false)
  have h0 {x} (hx : x ∈ B) : h x ≠ 0 := norm_ne_zero_iff.1 ((hh x hx).2.trans_ne one_ne_zero)
  have h1 (x : X) : F.IsSmoothAt (fun _ => 1) x := isSmooth_one.isSmoothAt x
  -- a section stands for the first of a pair, and for `h` times the second one
  let k : X → ℍ[ℝ] := B.piecewise (fun x => (h x)⁻¹) fun _ => 1
  have hk {x} (hx : x ∈ B) : k x = (h x)⁻¹ := piecewise_eq_of_mem _ _ _ hx
  have hk' {x} (hx : x ∉ B) : k x = 1 := piecewise_eq_of_notMem _ _ _ hx
  have hk0 (x) : k x ≠ 0 := by
    by_cases hx : x ∈ B
    · exact hk hx ▸ inv_ne_zero (h0 hx)
    · exact hk' hx ▸ one_ne_zero
  let g (b : Bool) : X → ℍ[ℝ] := bif b then fun _ => 1 else k
  have hg (b x) : g b x ≠ 0 := by
    cases b
    exacts [hk0 x, one_ne_zero]
  have hgA (i j) (x) (hx : x ∈ A i ∩ A j) : F.IsSmoothAt (fun y => g i y * (g j y)⁻¹) x := by
    cases i <;> cases j
    · exact (h1 x).congr_of_eventuallyEq (.of_forall fun y => mul_inv_cancel₀ (hk0 y))
    · refine (isSmoothAt_inv (hh x hx.symm).1 (h0 hx.symm)).congr_of_eventuallyEq ?_
      filter_upwards [hB.mem_nhds hx.symm] with y hy
      rw [show g false y = _ from hk hy, show g true y = 1 from rfl, inv_one, mul_one]
    · refine (hh x hx).1.congr_of_eventuallyEq ?_
      filter_upwards [hB.mem_nhds hx] with y hy
      rw [show g false y = _ from hk hy, show g true y = 1 from rfl, one_mul, inv_inv]
    · exact (h1 x).congr_of_eventuallyEq (.of_forall fun y => mul_inv_cancel₀ one_ne_zero)
  -- a section without zeros off a compact set
  have hτo : Continuous τ :=
    (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 (ContMDiff.continuous hτ)
  let f (x : X) : ℍ[ℝ] := Real.smoothTransition (τ x - 1) • 1
  have hf (b) (x) (hx : x ∈ A b) : F.IsSmoothAt (fun y => g b y * f y) x := by
    rcases lt_or_ge (τ x) 1 with h2 | h2
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [hτo.continuousAt.eventually_lt_const h2] with y hy
      have h3 : f y = 0 := (congrArg (· • (1 : ℍ[ℝ]))
        (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hy.le))).trans (zero_smul ℝ _)
      rw [h3, mul_zero, Pi.zero_apply]
    · refine (MetricBundle.IsSmoothAt.smul (φ := fun y => Real.smoothTransition (τ y - 1)) ?_
        (h1 x)).congr_of_eventuallyEq ?_
      · exact (Real.smoothTransition.contDiff.contMDiff.comp
          (ContMDiff.sub hτ contMDiff_const)).contMDiffAt
      · filter_upwards [hτo.continuousAt.eventually_const_lt (one_pos.trans_le h2)] with y hy
        have h3 : g b y = 1 := by
          cases b
          exacts [hk' fun h => hy.not_ge (hA0 y h), rfl]
        rw [h3, one_mul]
  have hfτ (x) (hx : x ∉ {x | τ x ≤ 1}) : f x ≠ 0 := smul_ne_zero
    (Real.smoothTransition.pos_of_pos (sub_pos.2 (not_le.1 hx))).ne' one_ne_zero
  have hAX : ⋃ b, A b = univ := iUnion_eq_univ_iff.2 hAA
  have hx (x : X) : x ∈ connectedComponentIn {y | localOrder I y = localOrder I x} x :=
    mem_connectedComponentIn (F := {y | localOrder I y = localOrder I x}) rfl
  obtain ⟨f', hf', -, hfQ⟩ := F.exists_forall_zero_mem_of_localOrder hA hg hgA hQ (fun x _ =>
    ⟨_, hAX ▸ subset_univ _, isPreconnected_connectedComponentIn, hx x,
      hQS _ (T.isClopenOnStrata_localOrder x) ⟨x, hx x⟩, connectedComponentIn_subset _ _⟩) hf hτc
    (hAX ▸ subset_univ _) fun x hx h0 => (hfτ x hx h0).elim
  refine ⟨fun b x => g b x * f' x, fun b x hx => ⟨hf' b x hx, fun hxQ =>
    mul_ne_zero (hg b x) (mt (hfQ x) hxQ)⟩, fun x hx => ?_⟩
  show 1 * f' x = h x * (k x * f' x)
  rw [hk hx, mul_inv_cancel_left₀ (h0 hx), one_mul]

end FurtherProofs.Orbifold
