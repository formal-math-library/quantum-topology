/-
Changes of frames of the adjoint bundles of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.SingularForms.AdjointFrame

/-!
# Changes of frames

A connection acts on functions with values in the quaternions by commutators with its potential.  A
function with values in the automorphisms of the quaternions is a change of frames and gives the
connection another potential.  The changes which carry one potential to another one can be inverted
and multiplied, and they can be pulled back along smooth maps.

## Main definition

* `FurtherProofs.InstantonKnot.IsFrameChange`: changes from one potential to another.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {r s : M → automorphisms} {x : M}

/-- The continuous linear map of an automorphism. -/
def toClm (g : automorphisms) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := g.1.toContinuousLinearEquiv

@[simp]
theorem toClm_apply (g : automorphisms) (q : ℍ[ℝ]) : toClm g q = g.1 q := rfl

theorem contMDiffAt_toClm (h : ∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (r z).1 q) x) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun z => toClm (r z)) x :=
  contMDiffAt_clm_of_apply h

/-- The values of a smooth automorphism at a smooth function. -/
theorem contMDiffAt_apply_apply (h : ∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (r z).1 q) x)
    {f : M → ℍ[ℝ]} (hf : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (r z).1 (f z)) x :=
  (contMDiffAt_toClm h).clm_apply hf

/-- The derivative of the values of a smooth automorphism at a function. -/
theorem mfderiv_apply_apply (h : ∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (r z).1 q) x)
    {f : M → ℍ[ℝ]} (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) {X : TangentSpace I x} {a b : ℍ[ℝ]}
    (ha : mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun z => (r z).1 (f x)) x X = a)
    (hb : mfderiv I 𝓘(ℝ, ℍ[ℝ]) f x X = b) :
    mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun z => (r z).1 (f z)) x X = a + (r x).1 b := by
  let c := extChartAt I x
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ],
      HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (fun z => toClm (r z)) x L :=
    ⟨_, ((contMDiffAt_toClm h).mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have h1 {g : M → ℍ[ℝ]} {g' : E →L[ℝ] ℍ[ℝ]} (hg : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) g x g') :
      HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => toClm (r z) (g z)) x
        ((toClm (r x)).comp g' + L.flip (g x)) := by
    have h2 : HasFDerivWithinAt (fun v => toClm (r (c.symm v))) L (range I) (c x) := hL.2
    have h3 : HasFDerivWithinAt (fun v => g (c.symm v)) g' (range I) (c x) := hg.2
    have h4 := h2.clm_apply h3
    simp only [c, extChartAt_to_inv] at h4
    exact ⟨hL.1.clm_apply hg.1, h4⟩
  have h2 : L X (f x) = a := by
    have h3 := (h1 (hasMFDerivAt_const (f x) x)).mfderiv
    refine Eq.trans ?_ ((congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L X) h3).symm.trans ha)
    exact (zero_add _).symm.trans (congrArg (· + _) (map_zero (toClm (r x))).symm)
  refine (congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L X) (h1 hf.hasMFDerivAt).mfderiv).trans ?_
  rw [← h2, ← hb, add_comm]
  rfl

open scoped RealInnerProductSpace in
/-- The inverses of smooth automorphisms are smooth. -/
theorem contMDiffAt_inv_apply (h : ∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (r z).1 q) x)
    (q : ℍ[ℝ]) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (r z)⁻¹.1 q) x := by
  have h1 (g : automorphisms) : g⁻¹.1 q =
      ∑ i, ⟪g.1 (stdOrthonormalBasis ℝ ℍ[ℝ] i), q⟫ • stdOrthonormalBasis ℝ ℍ[ℝ] i := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ ℍ[ℝ]).sum_repr (g⁻¹.1 q)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [OrthonormalBasis.repr_apply_apply, ← g.1.inner_map_map]
    exact congrArg (fun v => ⟪_, v⟫ • _) (g.1.apply_symm_apply q)
  simp only [h1]
  refine contMDiffAt_finsetSum fun i _ => ?_
  exact ContDiff.comp_contMDiffAt (g := fun p : ℍ[ℝ] => ⟪p, q⟫ • stdOrthonormalBasis ℝ ℍ[ℝ] i)
    ((contDiff_id.inner ℝ contDiff_const).smul contDiff_const) (h _)

variable (x) in
/-- At the point `x` the change of frames `r` carries the connection with the potential `β` to the
one with the potential `α`. -/
structure IsFrameChange (β α : TangentSpace I x →L[ℝ] ℍ[ℝ]) (r : M → automorphisms) : Prop where
  contMDiffAt (q : ℍ[ℝ]) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (r z).1 q) x
  mfderiv_apply (q : ℍ[ℝ]) (X : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun z => (r z).1 q) x X = (r x).1 ⁅β X, q⁆ - ⁅α X, (r x).1 q⁆

namespace IsFrameChange

variable {α β γ : TangentSpace I x →L[ℝ] ℍ[ℝ]}

theorem congr (h : IsFrameChange x β α r) (hs : s =ᶠ[𝓝 x] r) : IsFrameChange x β α s where
  contMDiffAt q := (h.contMDiffAt q).congr_of_eventuallyEq
    (hs.mono fun z hz => congrArg (fun g : automorphisms => g.1 q) hz)
  mfderiv_apply q X := by
    have h1 : (fun z => (s z).1 q) =ᶠ[𝓝 x] fun z => (r z).1 q :=
      hs.mono fun z hz => congrArg (fun g : automorphisms => g.1 q) hz
    rw [h1.mfderiv_eq, hs.self_of_nhds]
    exact h.mfderiv_apply q X

theorem one (α : TangentSpace I x →L[ℝ] ℍ[ℝ]) : IsFrameChange x α α 1 where
  contMDiffAt _ := contMDiffAt_const
  mfderiv_apply q X := (congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L X)
    mfderiv_const).trans (sub_self ⁅α X, q⁆).symm

/-- The product of two changes. -/
theorem mul (hr : IsFrameChange x β α r) (hs : IsFrameChange x γ β s) :
    IsFrameChange x γ α (fun z => r z * s z) where
  contMDiffAt q := contMDiffAt_apply_apply hr.contMDiffAt (hs.contMDiffAt q)
  mfderiv_apply q X := by
    refine (mfderiv_apply_apply hr.contMDiffAt ((hs.contMDiffAt q).mdifferentiableAt (by simp))
      (hr.mfderiv_apply _ X) (hs.mfderiv_apply q X)).trans ?_
    rw [map_sub]
    exact sub_add_sub_cancel' _ _ _

/-- The inverse of a change. -/
theorem inv (h : IsFrameChange x β α r) : IsFrameChange x α β fun z => (r z)⁻¹ where
  contMDiffAt := contMDiffAt_inv_apply h.contMDiffAt
  mfderiv_apply q X := by
    have h1 := contMDiffAt_inv_apply h.contMDiffAt q
    have h2 := mfderiv_apply_apply h.contMDiffAt (h1.mdifferentiableAt (by simp))
      (h.mfderiv_apply _ X) rfl
    have h3 : (fun z => (r z).1 ((r z)⁻¹.1 q)) = fun _ => q :=
      funext fun z => (r z).1.apply_symm_apply q
    rw [h3, mfderiv_const] at h2
    refine (r x).1.injective ?_
    refine Eq.trans (eq_neg_of_add_eq_zero_right h2.symm) ?_
    rw [map_sub, neg_sub]
    refine congrArg (· - _) ?_
    refine Eq.trans ?_ ((r x).1.apply_symm_apply _).symm
    exact congrArg (fun v => ⁅α X, v⁆) ((r x).1.apply_symm_apply q)

/-- Changes of frames can be pulled back. -/
theorem comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {f : N → M} {y : N} {β α : TangentSpace I (f y) →L[ℝ] ℍ[ℝ]}
    (h : IsFrameChange (f y) β α r) (hf : ContMDiffAt I' I ∞ f y) :
    IsFrameChange y (β.comp (mfderiv I' I f y)) (α.comp (mfderiv I' I f y)) fun z => r (f z) where
  contMDiffAt q := (h.contMDiffAt q).comp y hf
  mfderiv_apply q X := by
    refine (congrArg (fun L : TangentSpace I' y →L[ℝ] ℍ[ℝ] => L X) (mfderiv_comp y
      ((h.contMDiffAt q).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)))).trans ?_
    exact h.mfderiv_apply q _

end IsFrameChange

end FurtherProofs.InstantonKnot
