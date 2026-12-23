/-
Smooth sections with compact support over the cylinder on the three-sphere with a link.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderModuli
import Canon.Lemmas.FurtherNotions.ProductSolutions.Solutions
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm
import Canon.Lemmas.FurtherProofs.SingularForms.CylinderCobordism
import Canon.Lemmas.FurtherProofs.SingularForms.Paths

/-!
# Sections with compact support over the cylinder

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The smooth
sections with compact support over the cylinder, pairs of a function and a one-form over the
complement of the link and its arcs, are the smooth one-forms with compact support over the cylinder
on this orbifold.

## Main result

* `FurtherProofs.Orbifold.IsSphere.mem_cylinderForms_iff`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set SingularInstanton
open FurtherProofs.InstantonKnot (consForm readPair readPath_productGram)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]} {u : PairPath}
  [CompactSpace (Cover I X)]

/-- The one-form over the orbifold of a decaying section over the complement. -/
private theorem isConnection_toPath_of_mem (h : IsSphere V G A₀ R F r)
    (hu : u ∈ sections V G A₀) : F.cylinder.IsConnection (toPath V R r F u) := by
  obtain ⟨h1, h2, h0, δ, hδ, h3⟩ := hu
  refine h.isConnection_toPath (Fin.cases h1 h2)
    (fun ν t q _ => ν.cases (h0 t q).1 fun k => ((h0 t q).2.2 k).1)
    (h.isSmooth_cylinder_toSection h1 h2 (w := fun t => Real.exp (-δ * |t|))
      (fun t => (Real.exp_pos _).le) (fun K => ⟨1, fun t _ => Real.exp_le_one_iff.2 (by
        nlinarith [abs_nonneg t])⟩) fun j l => (h3 j l).imp fun C hC t => hC t (mem_univ t)).1

omit [CompactSpace (Cover I X)] in
/-- A one-form over the orbifold as a path of pairs. -/
private theorem ofPath_eq (h : IsSphere V G A₀ R F r) (w : ℝ × X → FormSpace) :
    ofPath (fun _ => V) (fun _ x => productGram (R x)) (Prod.map id r) w =
      fun t => ofSection V R r fun x => (consForm 3 ℍ[ℝ]).symm (w (t, x)) := by
  rw [← (Supplements.isCobordism_cylinder h).restrict_eq_ofPath
    (u := fun t => ofSection V R r fun x => (consForm 3 ℍ[ℝ]).symm (w (t, x))) fun p hp => by
      rw [readPath_productGram, h.readPair_ofSection _ hp, LinearIsometryEquiv.apply_symm_apply]]
  refine funext fun t => Prod.ext ?_ (funext fun k => ?_) <;>
    exact (indicator_indicator _ _ _).trans (congrArg (indicator · _) (inter_self V))

/-- **The smooth sections with compact support** over the cylinder. -/
theorem mem_cylinderForms_iff (h : IsSphere V G A₀ R F r) :
    u ∈ cylinderForms V G A₀ ↔ ∃ w, F.cylinder.IsConnection w ∧ HasCompactSupport w ∧
      u = ofPath (fun _ => V) (fun _ x => productGram (R x)) (Prod.map id r) w := by
  have h0 := Supplements.isCobordism_cylinder h
  have : CompactSpace X := ⟨by
    rw [← (isOpenQuotientMap_proj I X).surjective.range_eq]
    exact isCompact_range continuous_proj⟩
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  constructor
  · rintro ⟨hu, L, hL⟩
    refine ⟨_, h.isConnection_toPath_of_mem hu, ?_, ?_⟩
    · refine .intro (isCompact_Icc.prod isCompact_univ (s := Icc (-L) L)) fun p hp => ?_
      have hp' : L < |p.1| := by
        by_contra h1
        exact hp ⟨abs_le.1 (not_lt.1 h1), mem_univ _⟩
      rw [toPath, hL _ hp', h.toSection_eq (f := 0) MetricBundle.isSmooth_zero fun x _ => by
        simp [readPair, InstantonKnot.readForm]
        rfl]
      exact map_zero _
    · rw [← h0.restrict_eq_ofPath (u := u) fun p hp => (toPath_apply u hp).symm]
      refine funext fun t => Prod.ext ?_ (funext fun k => ?_) <;>
        refine (indicator_eq_self.2 fun q hq => ?_).symm
      · by_contra h1
        exact hq ((hu.2.2.1 t q).2.1 h1)
      · by_contra h1
        exact hq (((hu.2.2.1 t q).2.2 k).2 h1)
  · rintro ⟨w, hw, hc, rfl⟩
    have hs := h0.isSmoothSection_ofPath hw
    have hv := F.toMetricBundle.isParallel_consForm.symm.isSmooth hw.1
    obtain ⟨L, hL⟩ := (hc.isCompact.image continuous_fst).isBounded.exists_norm_le
    have hL' (t : ℝ) (ht : L < |t|) (x : X) : w (t, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h1 => (hL t ⟨_, h1, rfl⟩).not_gt ht
    refine ⟨⟨hs.1, hs.2.1, hs.2.2, 1, one_pos, fun j l => ?_⟩, L, fun t ht => ?_⟩
    · rw [h.ofPath_eq]
      refine (h.exists_pairNorm_ofSection_le (w := fun t => Real.exp (-1 * |t|)) hv
        (fun t => (Real.exp_pos _).le) (fun m => ?_) j l).imp fun C hC t _ => hC t
      obtain ⟨C, hC⟩ := hv.exists_orderSize_le_of_isCompact hc.isCompact m
      refine ⟨C * (Real.exp L).toNNReal, fun p => ?_⟩
      by_cases hp : p ∈ tsupport w
      · refine (hC p hp).trans ?_
        have h1 : 1 ≤ Real.exp L * Real.exp (-1 * |p.1|) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith [hL _ ⟨_, hp, rfl⟩, Real.norm_eq_abs p.1])
        rw [ENNReal.coe_mul, mul_assoc]
        refine le_mul_of_one_le_right' ?_
        rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.one_le_ofReal.2 h1
      · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h1 => hp ?_).trans_le
          zero_le
        exact tsupport_comp_subset (map_zero (consForm 3 ℍ[ℝ]).symm) w h1
    · rw [h.ofPath_eq]
      simp only [hL' t ht, map_zero]
      have h1 {f : X → ℍ[ℝ]} (hf : ∀ x, f x = 0) : V.indicator (Function.extend r f 0) = 0 := by
        classical
        have h2 : Function.extend r f 0 = 0 := funext fun q => by simp [Function.extend_def, hf]
        exact (congrArg V.indicator h2).trans (indicator_zero' ℍ[ℝ])
      exact Prod.ext (h1 fun _ => rfl) (funext fun k => h1 fun x => by simp)

end FurtherProofs.Orbifold.IsSphere
