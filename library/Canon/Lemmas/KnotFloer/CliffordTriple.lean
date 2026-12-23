/-
Data for nearly symmetric almost complex structures on the diagram of genus one through the
angle `π`.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.TorusModel
import Mathlib.Tactic

/-!
# A triple on the standard diagram of genus one

The circles of the standard diagram of genus one of the three-sphere are, on the torus of two
angles, the meridian and the longitude through `(-1, -1)`.  They cut the torus into one region,
the source of the chart at `(1, 1)`.  With the marked point `(1, 1)`, the pairs of angles with
both cosines greater than `1/2` and the flat metric they give data for nearly symmetric almost
complex structures.

## Main results

* `HeegaardFloer.CliffordTriple.isNearlySymmetric`: the complex structure is nearly symmetric.
* `HeegaardFloer.CliffordTriple.meetsEveryRegion`: the marked point is in the one region.
* `HeegaardFloer.CliffordTriple.disjoint_closure`: the closure of the open set misses the tori.
-/

open scoped Manifold ContDiff Real

open Complex

namespace HeegaardFloer
namespace CliffordTriple

open TorusModel

/-- A point of the circle has the angle `π` exactly when it is not in the source of the angle
coordinate around `1`. -/
theorem mem_angleChart_one_source (u : Circle) :
    u ∈ (AngleTorus.angleChart 1).source ↔ u ≠ Circle.exp π := by
  have hπ : ((Circle.exp π : Circle) : ℂ) = -1 := by rw [Circle.coe_exp, exp_pi_mul_I]
  rw [AngleTorus.mem_angleChart_source, div_one, mem_slitPlane_iff]
  constructor
  · rintro h rfl
    rw [hπ] at h
    norm_num at h
  · intro hu
    by_contra hc
    rw [not_or, not_lt, not_not] at hc
    have hn : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
      rw [← normSq_apply, Circle.normSq_coe]
    refine hu (Circle.ext (Complex.ext ?_ ?_))
    · rw [hπ, neg_re, one_re]
      rw [hc.2] at hn
      nlinarith [hc.1]
    · rw [hπ, neg_im, one_im, neg_zero]
      exact hc.2

/-- The open set of the triple: the classes of the pairs of angles whose cosines are both
greater than `1/2`. -/
def nearSet : Set (SymmetricProductSpace AngleTorus 1) :=
  (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
    {p | 1 / 2 < ((p 0).1 : ℂ).re ∧ 1 / 2 < ((p 0).2 : ℂ).re}

/-- The set `nearSet` is open. -/
theorem isOpen_nearSet : IsOpen nearSet := by
  refine symmDiffeomorph.toHomeomorph.isOpenMap _ ?_
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
      (AngleTorus.continuous_fst.comp (continuous_apply 0))))).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
      (AngleTorus.continuous_snd.comp (continuous_apply 0)))))

/-- The closure of the open set misses the tori of the two circles: on it both cosines are at
least `1/2`, and on a circle one of them is `-1`. -/
theorem disjoint_closure :
    Disjoint (closure nearSet)
      (torus (meridian (Circle.exp π)) ∪ torus (longitude (Circle.exp π))) := by
  set K : Set (Fin 1 → AngleTorus) :=
    {p | 1 / 2 ≤ ((p 0).1 : ℂ).re ∧ 1 / 2 ≤ ((p 0).2 : ℂ).re} with hK
  have hc : IsClosed K :=
    (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
      (AngleTorus.continuous_fst.comp (continuous_apply 0))))).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
      (AngleTorus.continuous_snd.comp (continuous_apply 0)))))
  have hsub : closure nearSet ⊆ SymmetricProductSpace.mk '' K :=
    closure_minimal (Set.image_mono fun p hp => ⟨hp.1.le, hp.2.le⟩)
      (symmDiffeomorph.toHomeomorph.isClosedMap _ hc)
  refine Set.disjoint_left.2 fun x hx ht => ?_
  obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hsub hx
  have hπ : ((Circle.exp π : Circle) : ℂ) = -1 := by rw [Circle.coe_exp, exp_pi_mul_I]
  rcases ht with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
  · rw [← mk_injective he] at h2
    rw [show (r 0).2 = Circle.exp π from hr 0, hπ] at h2
    norm_num at h2
  · rw [← mk_injective he] at h1
    rw [show (r 0).1 = Circle.exp π from hr 0, hπ] at h1
    norm_num at h1

/-- The marked point `(1, 1)`. -/
noncomputable def markedPoint : Set AngleTorus := {AngleTorus.mk 1 1}

/-- For the standard diagram of genus one, the marked point `(1, 1)`, the set `nearSet` and the
flat metric, the complex structure of the symmetric product is nearly symmetric. -/
theorem isNearlySymmetric :
    IsNearlySymmetric (meridian (Circle.exp π)) (longitude (Circle.exp π)) markedPoint nearSet
      AngleTorus.flatMetric
      (fun _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ) := by
  have hπ : ((Circle.exp π : Circle) : ℂ) ≠ ((1 : Circle) : ℂ) := by
    rw [Circle.coe_exp, exp_pi_mul_I]
    norm_num
  have hdata : IsNearlySymmetricData
      (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1)
      markedPoint (torus.model SymmetricProductSpace.mk (meridian (Circle.exp π)) ∪
        torus.model SymmetricProductSpace.mk (longitude (Circle.exp π))) nearSet
      AngleTorus.flatMetric := by
    refine ⟨isOpen_nearSet, ?_, ?_, disjoint_closure.mono_left subset_closure,
      AngleTorus.flatMetric_mul_I⟩
    · rintro x ⟨p, hp, rfl⟩
      exact absurd (Function.injective_of_subsingleton p) hp
    · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
      rw [Subsingleton.elim k 0] at hk
      refine ⟨p, ?_, rfl⟩
      show 1 / 2 < ((p 0).1 : ℂ).re ∧ 1 / 2 < ((p 0).2 : ℂ).re
      rw [show p 0 = AngleTorus.mk 1 1 from hk]
      norm_num [AngleTorus.mk]
  refine ⟨⟨Set.finite_singleton _, ?_, hdata⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdata.2.1 _⟩
  rw [markedPoint, Set.disjoint_singleton_left, Set.mem_iUnion]
  rintro ⟨k, he | he⟩
  · exact hπ (congrArg Subtype.val he).symm
  · exact hπ (congrArg Subtype.val he).symm

/-- The one region of the standard diagram of genus one contains the marked point `(1, 1)`. -/
theorem meetsEveryRegion :
    MeetsEveryRegion (meridian (Circle.exp π)) (longitude (Circle.exp π)) markedPoint := by
  have hset : (⋃ k, meridian (Circle.exp π) k ∪ longitude (Circle.exp π) k)ᶜ =
      (AngleTorus.chart (AngleTorus.mk 1 1)).source := by
    ext q
    show _ ↔ q.1 ∈ (AngleTorus.angleChart 1).source ∧ q.2 ∈ (AngleTorus.angleChart 1).source
    rw [mem_angleChart_one_source, mem_angleChart_one_source]
    simp [and_comm]
  intro x hx
  refine ⟨AngleTorus.mk 1 1, rfl, ?_⟩
  rw [hset]
  have hconv : IsConnected (AngleTorus.chart (AngleTorus.mk 1 1)).source := by
    rw [← (AngleTorus.chart (AngleTorus.mk 1 1)).symm_image_target_eq_source]
    refine IsConnected.image ?_ _ (AngleTorus.chart _).continuousOn_symm
    exact (((convex_Ioo (-π) π).prod (convex_Ioo (-π) π)).linear_preimage
      Complex.equivRealProdCLM.toLinearMap).isConnected
      ⟨AngleTorus.chart _ (AngleTorus.mk 1 1), (AngleTorus.chart _).map_source
        ⟨AngleTorus.self_mem_angleChart_source 1, AngleTorus.self_mem_angleChart_source 1⟩⟩
  have hx' : x ∈ (AngleTorus.chart (AngleTorus.mk 1 1)).source := hset ▸ hx
  exact hconv.isPreconnected.subset_connectedComponentIn hx' subset_rfl
    ⟨AngleTorus.self_mem_angleChart_source 1, AngleTorus.self_mem_angleChart_source 1⟩

end CliffordTriple
end HeegaardFloer
