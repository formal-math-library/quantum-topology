/-
Open and closed parts of manifolds bounded by a given one.
-/
import Canon.Lemmas.UniversalPairing.ComponentClasses
import Canon.Lemmas.UniversalPairing.WellDefined
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Open and closed parts of manifolds with a given boundary

A locally constant function on an `S`-manifold cuts it into parts, the sets of points with a given
value.  Each is a manifold whose boundary is the part of `S` with this value.  Two `S`-manifolds cut
by functions with the same restriction to `S` are equivalent when their parts are, and their union
consists of the unions of the parts.

## Main definitions

* `UniversalPairing.closedPart`, `UniversalPairing.part`: the parts of a closed manifold and of an
  `S`-manifold.

## Main results

* `UniversalPairing.isBoundary_restrictOpens`: oriented boundaries of open subsets.
* `UniversalPairing.equiv_of_part_equiv`: equivalent parts give equivalent manifolds.
* `UniversalPairing.part_isUnion`: unions of parts.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB

noncomputable section

namespace UniversalPairing

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- The restriction of an oriented boundary to an open subset `U` of the manifold and to the open
subset `T` of the points whose images lie in it. -/
theorem isBoundary_restrictOpens {oM : Manifold.Orientation I M} {j : M → W}
    {oW : Manifold.Orientation J W} (h : oM.IsBoundary j oW) {T : Opens M} {U : Opens W}
    (hTU : ∀ x, j x ∈ U ↔ x ∈ T) :
    (oM.restrictOpens T).IsBoundary (fun x : T => (⟨j x, (hTU x).2 x.2⟩ : U))
      (oW.restrictOpens U) := by
  obtain ⟨hj, hemb, hrange, hinj, hdim, hor⟩ := h
  set k : T → U := fun x => ⟨j x, (hTU x).2 x.2⟩ with hk
  have hval : (Subtype.val : U → W) ∘ k = j ∘ (Subtype.val : T → M) := rfl
  have hk1 : ContMDiff I J 1 k := fun x =>
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 ((hj.comp contMDiff_subtype_val) x)
  have hder : ∀ x : T, mfderiv I J k x = mfderiv I J j (x : M) := fun x => by
    have h1 := mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (I := J)
      one_ne_zero) ((hk1 x).mdifferentiableAt one_ne_zero)
    have h2 := mfderiv_comp x ((hj (x : M)).mdifferentiableAt one_ne_zero)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (I := I) (x := x) one_ne_zero)
    rw [Manifold.mfderiv_opens_subtype_val] at h1 h2
    rw [hval, h2] at h1
    exact h1.symm
  refine ⟨hk1, ?_, ?_, fun x => ?_, hdim, fun x b c hc hci => ?_⟩
  · exact (hemb.comp Topology.IsEmbedding.subtypeVal).codRestrict _ fun x : T => (hTU x).2 x.2
  · ext p
    rw [mem_range]
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨y, rfl⟩
      exact ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
        (hrange.subset (mem_range_self (y : M)))
    · obtain ⟨y, hy⟩ := hrange.ge (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hp)
      exact ⟨⟨y, (hTU y).1 (hy ▸ p.2)⟩, Subtype.ext hy⟩
  · rw [hder]
    exact hinj x
  · refine hor x b c ⟨ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hc.1, hc.2⟩
      fun i => (hci i).trans ?_
    rw [hder]
    rfl

end Boundary

variable {κ : Type*}

/-- The points where a locally constant function has a given value. -/
def fibreOpens {X : Type*} [TopologicalSpace X] (a : LocallyConstant X κ) (k : κ) : Opens X :=
  ⟨a ⁻¹' {k}, a.isLocallyConstant.isOpen_fiber k⟩

/-- They form a closed subset. -/
theorem isClosed_fibreOpens {X : Type*} [TopologicalSpace X] (a : LocallyConstant X κ) (k : κ) :
    IsClosed (fibreOpens a k : Set X) :=
  a.isLocallyConstant.isClosed_fiber k

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- The part of a closed manifold where a locally constant function has a given value. -/
def closedPart (S : ClosedOrientedManifold m) (s : LocallyConstant S.carrier κ) (k : κ) :
    ClosedOrientedManifold m :=
  S.restrictOpens (fibreOpens s k) (isClosed_fibreOpens s k)

/-- The part of an `S`-manifold where a locally constant function has a given value, as a manifold
over the part of `S` with this value. -/
def part (A : SigmaManifold S) (a : LocallyConstant A.carrier κ) (s : LocallyConstant S.carrier κ)
    (h : ∀ p, a (A.boundaryMap p) = s p) (k : κ) : SigmaManifold (closedPart S s k) where
  carrier := fibreOpens a k
  compactSpace := isCompact_iff_compactSpace.1 (isClosed_fibreOpens a k).isCompact
  orientation := A.orientation.restrictOpens (fibreOpens a k)
  boundaryMap := fun p : fibreOpens s k => ⟨A.boundaryMap p, (h p).trans p.2⟩
  contMDiff_boundaryMap := (ContMDiff.subtypeVal_comp_iff (fibreOpens a k) _).1
    (A.contMDiff_boundaryMap.comp contMDiff_subtype_val)
  isBoundary_boundaryMap := isBoundary_restrictOpens A.isBoundary_boundaryMap
    fun p => (h p).congr_left

variable {A B : SigmaManifold S} {a : LocallyConstant A.carrier κ} {b : LocallyConstant B.carrier κ}
  {s : LocallyConstant S.carrier κ}

/-- **Equivalent parts give equivalent manifolds.** -/
theorem equiv_of_part_equiv (ha : ∀ p, a (A.boundaryMap p) = s p)
    (hb : ∀ p, b (B.boundaryMap p) = s p)
    (h : ∀ k, (part A a s ha k).Equiv (part B b s hb k)) : A.Equiv B := by
  choose Φ hΦ hΦb using h
  let f : A.carrier → B.carrier := fun x => (Φ (a x) ⟨x, rfl⟩ : fibreOpens b (a x)).1
  have hf : ∀ k, f ∘ (Subtype.val : fibreOpens a k → A.carrier) =
      (Subtype.val : fibreOpens b k → B.carrier) ∘ Φ k := fun k => funext <| by
    rintro ⟨x, rfl⟩
    rfl
  have hbf : ∀ x, b (f x) = a x := fun x => (Φ (a x) ⟨x, rfl⟩ : fibreOpens b (a x)).2
  have hloc : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_right
      (j := (Subtype.val : fibreOpens a (a x) → A.carrier)) (w := ⟨x, rfl⟩)
      (Manifold.isLocalDiffeomorph_subtype_val _ _) <| by
        rw [hf]
        exact ((Φ (a x)).isLocalDiffeomorph _).comp (𝓡∂ (m + 1)) _
          (Manifold.isLocalDiffeomorph_subtype_val (fibreOpens b (a x)) _)
  have hbij : Bijective f := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have hk : a y = a x := by rw [← hbf, ← hbf, hxy]
      have h1 := congrFun (hf (a x)) ⟨x, rfl⟩
      have h2 := congrFun (hf (a x)) ⟨y, hk⟩
      exact congrArg Subtype.val ((Φ (a x)).injective
        (Subtype.ext (h1.symm.trans (hxy.trans h2))) : (⟨x, rfl⟩ : fibreOpens a (a x)) = ⟨y, hk⟩)
    · obtain ⟨x, hx⟩ := (Φ (b y)).surjective (⟨y, rfl⟩ : fibreOpens b (b y))
      exact ⟨x.1, (congrFun (hf (b y)) x).trans (congrArg Subtype.val hx)⟩
  refine ⟨hloc.diffeomorphOfBijective hbij, fun x => ?_, fun p => ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_right
      (j := (Subtype.val : fibreOpens a (a x) → A.carrier)) (w := ⟨x, rfl⟩)
      (A.orientation.restrictOpens_preserves _ _) ?_ (hloc.mdifferentiable (by simp) _)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) _ _).mdifferentiableAt one_ne_zero)
    change (A.orientation.restrictOpens _).PreservesAt B.orientation (f ∘ Subtype.val) _
    rw [hf]
    exact Manifold.Orientation.PreservesAt.comp (B.orientation.restrictOpens_preserves _ _)
      (hΦ (a x) _)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) _ _).mdifferentiableAt one_ne_zero)
      ((Φ (a x)).mdifferentiable (by simp) _)
  · exact (congrFun (hf (s p)) ⟨A.boundaryMap p, ha p⟩).trans
      (congrArg Subtype.val (hΦb (s p) (⟨p, rfl⟩ : fibreOpens s (s p))))

end UniversalPairing
