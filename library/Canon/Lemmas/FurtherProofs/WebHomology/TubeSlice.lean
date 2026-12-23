/-
The boundary of a tube about a circle of the Hopf link is a slice with one generator.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Swap
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Thin
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.SplitCircles.CircleSphere
import Canon.Lemmas.FurtherProofs.SplitCircles.Degrees

/-!
# The slice at the boundary of a tube

The boundary of a tube about a circle of the Hopf link is the product of the circle and the sphere.
Its orbifold is that of two functions: the point of the circle, and a complex coordinate of the
sphere, which is zero at the poles.  There is one flat connection up to isomorphisms, which is
non-degenerate.

## Main definition

* `FurtherProofs.WebHomology.tubeFunctions`: the two functions, in one of the two orders.

## Main result

* `FurtherProofs.WebHomology.exists_tubeSlice`: **a slice with one generator**.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric Function

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace SplitCircles SkeinTriangle

/-- There are no discs. -/
private theorem isRow_empty : IsRow ∅ (1 / 4) (1 / 2) :=
  ⟨by norm_num, by norm_num, by simp, by simp⟩

private theorem isRowBump_zero : IsRowBump ∅ (1 / 4) (1 / 2) 0 where
  contDiff := contDiff_const
  nonneg x := le_rfl
  add y z := rfl
  eq_zero x h := rfl
  one_lt_iff x := by simp [discs]
  eq_one_iff x := by simp
  fderiv_ne_zero x h := by simp at h

/-- The point of the circle and the complex coordinate of the sphere, in one of the two orders. -/
def tubeFunctions (b : Bool) (z : CircleSphere) : ℂ × ℂ :=
  bif b then (⟨z.2.1 1, z.2.1 2⟩, z.1) else (z.1, ⟨z.2.1 1, z.2.1 2⟩)

private theorem tubeFunctions_true : tubeFunctions true =
    poleMap 0 ∘ Remodel.diffeomorph productChange _ := by
  funext z
  refine Prod.ext ?_ rfl
  show _ = (⟨z.2.1 1, z.2.1 2⟩ : ℂ) - _ * ((0 : ℝ) : ℂ)
  simp [tubeFunctions]

/-- Without discs there is one flat connection, up to isomorphisms. -/
private theorem exists_isRegularModTwo {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    (hN : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ)
    [CompactSpace (Cover (𝓡 3) N.Slice)]
    (ht : InstantonKnot.IsThin N.frame.cover (regular : Set (Cover (𝓡 3) N.Slice))ᶜ) {q V}
    (h : N.bundle.IsSplit (discs ∅ (1 / 4)) q V) : ∃ S : SliceTerm N.bundle,
      let N' : SliceDatum (𝓡 3) := { N with term := S }
      N'.IsRegularModTwo ∧ Nat.card N'.CriticalClass = 1 := by
  have hd : (0 : SliceTerm N.bundle).IsDiscTerm q V 0 := fun A _ t _ x => by
    have h1 (u v : ℝ × ℝ × ℝ) : N.frame.onRegular.pullArea q V
        ((0 : SliceTerm N.bundle).toFun A ∘ RegularPart.val) (t, x) u v = 0 :=
      (V _).map_eq_zero_iff.2 (Finset.sum_eq_zero fun i _ => smul_zero _)
    exact ⟨fun v => h1 _ _, by simp [h1]⟩
  have hr := h.isRegular isRow_empty ht hd continuous_const (by simp) (by simp)
  obtain ⟨s, -⟩ := h.exists_criticalClass_equiv isRow_empty ht hd continuous_const (by simp)
    (by simp)
  obtain ⟨S, h1, -, -, h2⟩ := N.exists_isRegularModTwo hN isOpen_univ isPreconnected_univ
    univ_nonempty (fun a ha f hf x _ => congrFun (hr.eq_zero_of_covForm ha
      ⟨MetricBundle.isSmooth_iff.2 fun x => (hf x trivial).1, .of_compactSpace _,
        fun x => (hf x trivial).2.1⟩ (funext fun x => (hf x trivial).2.2)) x)
    (Γ := Empty) (U := fun g => g.elim) (b := fun g => g.elim) (fun g => g.elim) fun g => g.elim
  refine ⟨S, h1, (Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight (h2 hr))
    fun _ _ => .rfl)).trans ((Nat.card_congr s).trans ?_)⟩
  simp

/-- **The boundary of a tube** is a slice with one generator. -/
theorem exists_tubeSlice (b : Bool) (o : Manifold.Orientation (𝓡 3) CircleSphere) :
    ∃ (_ : OrbifoldSpace (𝓡 3) CircleSphere) (_ : IsInvolutive (𝓡 3) CircleSphere)
      (T : MetricFrame (𝓡 3) CircleSphere 3) (F : QuaternionBundle T)
      (U : CircleSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (S : letI := borel CircleSphere
        haveI : BorelSpace CircleSphere := ⟨rfl⟩
        SliceTerm F),
      let N : SliceDatum (𝓡 3) := { Slice := CircleSphere, frame := T, bundle := F, term := S }
      N.IsRegularModTwo ∧ Nat.card N.CriticalClass = 1 ∧ F.IsHopfOver o (tubeFunctions b) U := by
  obtain ⟨_, _, _, T, F, U, q', V, hF, hV⟩ := exists_isSplit_poleMap isRowBump_zero (by norm_num) o
  rw [← tubeFunctions_true] at hF
  let _ := borel CircleSphere
  have : BorelSpace CircleSphere := ⟨rfl⟩
  let N : SliceDatum (𝓡 3) := { Slice := CircleSphere, frame := T, bundle := F, term := 0 }
  have : ConnectedSpace N.Slice := inferInstanceAs (ConnectedSpace CircleSphere)
  have : CompactSpace (Cover (𝓡 3) N.Slice) := ‹_›
  obtain ⟨S, h1, h2⟩ := exists_isRegularModTwo (N := N) (T.isSlight_compl_regular (by simp))
    (hF.isHopfSpace.isThin hF.isHopfMap T) hV
  cases b
  exacts [⟨_, ‹_›, T, F, _, S, h1, h2, hF.swap⟩, ⟨_, ‹_›, T, F, U, S, h1, h2, hF⟩]

end FurtherProofs.WebHomology
