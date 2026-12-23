/-
The orbits through a parametrised level of a flow cut.
-/
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# The orbits through a parametrised level

If `j` parametrises the level of a flow cut, the orbit map `(t, z) ↦ φ t (j z)` is an injective
local diffeomorphism onto the orbits which cross the level.  Its sign is constant along each
orbit, so it preserves orientation if it does so on the level.

## Main definitions

* `HandleCalculus.IsLevelSection`: a parametrised level of a flow cut;
* `HandleCalculus.orbitMap`: the orbit map of a section.

## Main results

* `HandleCalculus.IsLevelSection.isLocalDiffeomorph_orbitMap`, `injective_orbitMap`,
  `range_orbitMap`, `preserves_orbitMap`.
-/

open Set Function Filter Module Manifold Canon
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]

/-- A map parametrising the level of a flow cut. -/
structure IsLevelSection (X : M → EuclideanSpace ℝ (Fin n)) (h : M → ℝ) (j : N → M) : Prop where
  /-- The function is a cut of the field. -/
  isFlowCut : IsFlowCut X h
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 m) (𝓡 n) ∞ j
  /-- It is injective. -/
  injective : Injective j
  /-- It is an immersion. -/
  injective_mfderiv : ∀ z, Injective (mfderiv (𝓡 m) (𝓡 n) j z)
  /-- It fills the level. -/
  range_eq : range j = {x | h x = 0}

/-- The orbit map of a section. -/
def orbitMap (φ : ℝ → M → M) (j : N → M) (p : ℝ × N) : M := φ p.1 (j p.2)

variable {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {h : M → ℝ} {j : N → M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] in
/-- The orbit map at a time and a point of the section. -/
theorem orbitMap_apply (t : ℝ) (z : N) : orbitMap φ j (t, z) = φ t (j z) := rfl

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] in
/-- The orbit map is equivariant. -/
theorem flow_orbitMap (hφ : IsFlowOf φ X) (t s : ℝ) (z : N) :
    φ t (orbitMap φ j (s, z)) = orbitMap φ j (t + s, z) :=
  (hφ.map_add t s (j z)).symm

namespace IsLevelSection

variable (hj : IsLevelSection (m := m) X h j) (hφ : IsFlowOf φ X)
include hj

omit [IsManifold (𝓡 n) ∞ M] in
/-- The section lies on the level. -/
theorem apply_eq (z : N) : h (j z) = 0 :=
  (hj.range_eq ▸ mem_range_self z : j z ∈ {x | h x = 0})

include hφ

/-- The orbit map is smooth. -/
theorem contMDiff_orbitMap :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ (orbitMap φ j) :=
  hφ.contMDiff.comp (contMDiff_fst.prodMk (hj.contMDiff.comp contMDiff_snd))

/-- The differential of the orbit map on the section. -/
theorem mfderiv_orbitMap (z : N) (a : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    differential (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) (orbitMap φ j) (0, z) (a, w) =
      a • X (j z) + differential (𝓡 m) (𝓡 n) j z w := by
  refine (mfderiv_prod_eq_add_apply (p := ((0 : ℝ), z)) (v := (a, w))
    ((hj.contMDiff_orbitMap hφ (0, z)).mdifferentiableAt (by simp))).trans ?_
  have h1 := (hφ.isIntegralCurve (j z) 0).mfderiv
  simp only [orbitMap_apply, h1, hφ.map_zero]
  congr 1
  exact congrArg (fun k => mfderiv (𝓡 m) (𝓡 n) k z w) (funext fun z' => hφ.map_zero (j z'))

/-- An orbit crosses the section once. -/
theorem injective_orbitMap : Injective (orbitMap φ j) := by
  rintro ⟨s, z⟩ ⟨t, w⟩ (e : φ s (j z) = φ t (j w))
  have hst : s = t := by
    refine neg_injective (hj.isFlowCut.eq_of_zero hφ (x := φ s (j z)) ?_ ?_)
    · rw [hφ.neg_apply, hj.apply_eq]
    · rw [e, hφ.neg_apply, hj.apply_eq]
  subst hst
  have := congrArg (φ (-s)) e
  rw [hφ.neg_apply, hφ.neg_apply] at this
  rw [hj.injective this]

/-- The orbits through the section are those crossing the level. -/
theorem range_orbitMap : range (orbitMap φ j) = IsFlowCut.crossed φ h := by
  ext x
  constructor
  · rintro ⟨⟨t, z⟩, rfl⟩
    exact ⟨-t, by rw [orbitMap_apply, hφ.neg_apply, hj.apply_eq]⟩
  · rintro ⟨t, ht⟩
    obtain ⟨z, hz⟩ : φ t x ∈ range j := by rw [hj.range_eq]; exact ht
    exact ⟨(-t, z), by rw [orbitMap_apply, hz, hφ.neg_apply]⟩

/-- The orbit map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_orbitMap [IsManifold (𝓡 m) ∞ N] (hnm : n = m + 1) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ (orbitMap φ j) := by
  rintro ⟨t, z⟩
  have h0 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ (orbitMap φ j) (0, z) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem (hj.contMDiff_orbitMap hφ).contMDiffOn ?_
    set D := differential (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) (orbitMap φ j) (0, z)
    have hinj : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      obtain ⟨a, w⟩ := v
      rw [hj.mfderiv_orbitMap hφ] at hv
      have hc : h ∘ j = fun _ => (0 : ℝ) := funext hj.apply_eq
      have hd : differential (𝓡 n) 𝓘(ℝ, ℝ) h (j z) (differential (𝓡 m) (𝓡 n) j z w) = 0 := by
        have h2 := mfderiv_comp z (hj.isFlowCut.contMDiff.mdifferentiableAt (by simp))
          (hj.contMDiff.mdifferentiableAt (by simp) (x := z))
        rw [hc, mfderiv_const] at h2
        exact (DFunLike.congr_fun h2.symm w :)
      have ha := congrArg (differential (𝓡 n) 𝓘(ℝ, ℝ) h (j z)) hv
      rw [map_add, map_smul, hd, add_zero, map_zero, smul_eq_zero] at ha
      obtain rfl := ha.resolve_right (hj.isFlowCut.pos _ (hj.apply_eq z)).ne'
      rw [zero_smul, zero_add] at hv
      rw [hj.injective_mfderiv z
        (show differential (𝓡 m) (𝓡 n) j z w = differential (𝓡 m) (𝓡 n) j z 0
        by rw [hv, map_zero])]
      rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp [hnm, add_comm])).1 hinj⟩
  let e : (ℝ × N) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × N) :=
    { toFun := fun z => (z.1 - t, z.2)
      invFun := fun z => (z.1 + t, z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      contMDiff_toFun := (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd }
  have h0' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ (orbitMap φ j) (e (t, z)) := by
    show IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ _ (t - t, z)
    rwa [sub_self]
  refine (((e.isLocalDiffeomorph (t, z)).comp (K := 𝓡 n) (P := M) h0').comp (K := 𝓡 n) (P := M)
    (hφ.isLocalDiffeomorph_time t _)).congr_of_eventuallyEq (.of_forall fun q => ?_)
  show φ q.1 (j q.2) = φ t (φ (q.1 - t) (j q.2))
  rw [← hφ.map_add, add_sub_cancel]

/-- The orbit map preserves orientation if it does so on the section. -/
theorem preserves_orbitMap [IsManifold (𝓡 m) ∞ N] (hnm : n = m + 1)
    {oM : Manifold.Orientation (𝓡 n) M} {o : Manifold.Orientation (𝓡 m) N}
    (h0 : ∀ z, (lineOrientation.prod o).PreservesAt oM (orbitMap φ j) (0, z)) :
    (lineOrientation.prod o).Preserves oM (orbitMap φ j) := by
  rintro ⟨t, z⟩
  have hl := hj.isLocalDiffeomorph_orbitMap hφ hnm
  set o' := lineOrientation.prod o
  by_contra hn
  have hopen : ∀ o'' : Manifold.Orientation (𝓡 n) M,
      IsOpen {s : ℝ | o'.PreservesAt o'' (orbitMap φ j) (s, z)} := fun o'' =>
    isOpen_iff_eventually.2 fun s hs => (Continuous.prodMk_left z).continuousAt.eventually
      (hs.eventually ((hl.contMDiff _).of_le (by simp)))
  have hbij : ∀ s : ℝ, Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) (orbitMap φ j) (s, z)) :=
    fun s => ((hl (s, z)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have ht := (Manifold.Orientation.preservesAt_or_neg o' oM (hbij t)).resolve_left hn
  obtain ⟨s, -, hs, hs'⟩ := isPreconnected_univ _ _ (hopen oM) (hopen (-oM))
    (fun s _ => Manifold.Orientation.preservesAt_or_neg o' oM (hbij s))
    ⟨0, trivial, h0 z⟩ ⟨t, trivial, ht⟩
  exact hs.not_neg hs'

end IsLevelSection

end HandleCalculus

end
