/-
Infinitely many isomorphic connections over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Isomorphism.Basic
import Canon.Lemmas.FurtherProofs.SingularCobordism.GaugeMaps
import Canon.Lemmas.FurtherProofs.SingularCobordism.ManySigns

/-!
# Infinitely many isomorphic connections

Model connections over `ℝ × S³` for a surface and a sheet have bundles over the same orbifold.
Among infinitely many isomorphic connections on such bundles there are two which are gauge
equivalent over the complement of the surface and the sheet, if the isomorphisms are gauge
transformations for early and late times.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isSmoothAt_of_conj`: continuous unit quaternions with smooth
  conjugations.
* `FurtherProofs.Orbifold.IsStructureOf.exists_mem_cobordismGaugeOrbit`: **two gauge equivalent
  connections** among infinitely many isomorphic ones.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter
open Metric (sphere)
open FurtherProofs.InstantonKnot (readPath formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

namespace IsCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {M : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}
  {u : X → ℍ[ℝ]} {x : X} (h : IsCobordism W G M R F r) (hx : (r x).2 ∈ W (r x).1)
include h hx

/-- Smooth sections over the complement are continuous functions. -/
theorem continuousAt (hu : F.IsSmoothAt u x) : ContinuousAt u x := by
  rw [← proj_lift (I := I) x] at hx hu ⊢
  exact (isOpenQuotientMap_proj I X).continuousAt_comp_iff.1
    ((h.isSmoothAt_iff hx).1 (MetricBundle.isSmoothAt_proj.1 hu)).continuousAt

/-- Continuous unit quaternions over the complement are smooth if the conjugations by them are. -/
theorem isSmoothAt_of_conj (hu : ContinuousAt u x) (h1 : ∀ y, ‖u y‖ = 1)
    (hc : ∀ q, F.IsSmoothAt (fun y => u y * q * (u y)⁻¹) x) : F.IsSmoothAt u x := by
  rw [← proj_lift (I := I) x] at hx hu hc ⊢
  have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun y : Cover I X =>
      ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (u (proj y)) (u (proj y))⁻¹) (lift x) :=
    InstantonKnot.contMDiffAt_clm_of_apply fun q =>
      (h.isSmoothAt_iff hx).1 (MetricBundle.isSmoothAt_proj.1 (hc q))
  obtain ⟨v, hv, hvu⟩ := PropertyP.exists_contMDiffAt_of_conj h2 (fun y => h1 (proj y))
    (.of_forall fun y q => rfl)
  have h0 : v (lift x) ≠ 0 := fun h3 => norm_ne_zero_iff.1 ((h1 _).trans_ne one_ne_zero)
    (by simpa [h3] using hvu.self_of_nhds)
  refine MetricBundle.isSmoothAt_proj.2 ((h.isSmoothAt_iff hx).2 ?_)
  rcases eventually_eq_or_eq_neg hv.continuousAt
    (hu.comp (f := (proj : Cover I X → X)) continuous_proj.continuousAt) h0 hvu with h3 | h3
  exacts [hv.congr_of_eventuallyEq h3, hv.neg.congr_of_eventuallyEq h3]

end IsCobordism

variable {S P : Set (ℝ × ℍ[ℝ])} {G R : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **Infinitely many isomorphic connections** on bundles of model connections over a cobordism: two
of them are gauge equivalent over the complement of the surface and the sheet, if the isomorphisms
are gauge transformations for early and late times. -/
theorem IsStructureOf.exists_mem_cobordismGaugeOrbit (hD : IsStructureOf D S G) (hP : IsSheet S P)
    {ι : Type*} [Infinite ι]
    {T₀ T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {T : ι → MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F₀ : QuaternionBundle T₀} {F' : QuaternionBundle T'} {F : ∀ i, QuaternionBundle (T i)}
    {M A : ι → PairPath} {M₀ M' : PairPath}
    (h₀ : IsCobordism (sliceComplement S P) G M₀ R F₀
      fun q : ConeManifold D => (q.1, toQuaternion q.2))
    (h' : IsCobordism (sliceComplement S P) G M' R F'
      fun q : ConeManifold D => (q.1, toQuaternion q.2))
    (h : ∀ i, IsCobordism (sliceComplement S P) G (M i) R (F i)
      fun q : ConeManifold D => (q.1, toQuaternion q.2))
    {a : ι → ConeManifold D → FormSpace} {a' : ConeManifold D → FormSpace}
    (hA : ∀ i, ∀ x : ConeManifold D, toQuaternion x.2 ∈ sliceComplement S P x.1 → a i x =
      readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A i - M i) x)
    {U : ι → ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ι → ConeManifold D → FormSpace}
    {g : ι → ConeManifold D → ℍ[ℝ]}
    (hU : ∀ i, (F i).IsBundleMap F' (.refl (ConeManifold D)) (U i) (fun _ => 1) (b i))
    {m : ℝ} (hg : ∀ i, ∀ x : ConeManifold D, m < |x.1| →
      (F₀.IsSmoothAt (g i) x ∧ ‖g i x‖ = 1) ∧ ∀ q, U i x q = (g i x)⁻¹ * q * g i x)
    (e : ∀ i x, formMap 1 ((U i x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a' x) + b i x = a i x) :
    ∃ i j, i ≠ j ∧ A j ∈ cobordismGaugeOrbit (sliceComplement S P) (A i) := by
  classical
  have h1 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (hq.trans_ne one_ne_zero)
  -- the isomorphisms are conjugations by unit quaternions
  have hr (i : ι) (x : ConeManifold D) :
      ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ ∀ q, (U i x).symm q = p * q * p⁻¹ := by
    obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
      (τ := fun _ => (U i x).symm)
      (fun _ p q => (U i x).injective (by simp [(hU i).map_mul])) fun p => contDiffOn_const
    exact ⟨u 0, hu 0 (mem_univ _)⟩
  choose r hr1 hr using hr
  have hrg {i x} (hx : m < |x.1|) : r i x = g i x ∨ r i x = -g i x := by
    obtain ⟨⟨-, hgx⟩, hUg⟩ := hg i x hx
    refine InstantonKnot.eq_or_eq_neg_of_forall_conj (hr1 i x) hgx fun q => ?_
    rw [← hr, LinearIsometryEquiv.symm_apply_eq, hUg]
    simp [mul_assoc, h1 hgx]
  have hc (i) (q : ℍ[ℝ]) : ContinuousOn (fun x => r i x * q * (r i x)⁻¹)
      {x : ConeManifold D | toQuaternion x.2 ∈ sliceComplement S P x.1} := fun x hx => by
    simpa only [hr] using ((h i).continuousAt hx ((hU i).isSmoothAt_comp (mem_univ x)
      (h'.isSmoothAt_const hx q).1)).continuousWithinAt
  have hO : IsOpen {x : ConeManifold D | m < |x.1|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  -- two of them have a continuous ratio
  obtain ⟨i, j, hij, u, hu, huc⟩ := hD.exists_continuousOn_ratio hP hr1 hc (m := m) fun i j => by
    refine ⟨fun x => if m < |x.1| then g j x * (g i x)⁻¹ else r j x * (r i x)⁻¹, fun x => ?_,
      fun x hx => (ContinuousAt.congr (f := fun x => g j x * (g i x)⁻¹) ?_ ?_).continuousWithinAt⟩
    · dsimp only
      split_ifs with hx
      · rcases hrg (i := i) hx with h2 | h2 <;> rcases hrg (i := j) hx with h3 | h3 <;>
          simp [h2, h3, inv_neg]
      · exact .inl rfl
    · exact (h₀.continuousAt hx.2 (hg j x hx.1).1.1).mul
        ((h₀.continuousAt hx.2 (hg i x hx.1).1.1).inv₀ (h1 (hg i x hx.1).1.2))
    · filter_upwards [hO.mem_nhds hx.1] with y hy using (if_pos hy).symm
  have hu1 (x) : ‖u x‖ = 1 := by rcases hu x with h2 | h2 <;> simp [h2, hr1]
  have hUu (x) (q : ℍ[ℝ]) : (U j x).symm (U i x q) = u x * q * (u x)⁻¹ := by
    have h2 : U i x q = (r i x)⁻¹ * q * r i x := by
      rw [← LinearIsometryEquiv.eq_symm_apply, hr]
      simp [mul_assoc, h1 (hr1 i x)]
    rw [h2, hr]
    rcases hu x with h3 | h3 <;> simp [h3, mul_inv_rev, mul_assoc, inv_neg]
  -- the composite is the conjugation by the ratio
  have hV := (hU j).trans ((hU i).symm (hU i).isPositive)
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans, inv_one, mul_one,
    OpenPartialHomeomorph.refl_apply, id_eq] at hV
  refine ⟨j, i, hij.symm, (h j).mem_cobordismGaugeOrbit_of_isBundleMap (h i) hV (u := u)
    (fun x hx => ⟨(h j).isSmoothAt_of_conj hx (huc.continuousAt ?_) hu1 fun q => ?_, hu1 x⟩)
    (fun x hx q => ?_) (hA j) (hA i) fun x => PiLp.ext fun k => ?_⟩
  · exact mem_of_superset ((isClosed_of_isThin (S := {x : ConeManifold D |
      toQuaternion x.2 ∉ sliceComplement S P x.1}) h₀.isThin_complement).compl_mem_nhds
        (not_not.2 hx)) fun y => not_not.1
  · simpa [hUu] using hV.isSmoothAt_comp (mem_univ x) ((h i).isSmoothAt_const hx q).1
  · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_eq]
    exact (U j x).symm.injective (by simp [hUu, mul_assoc, h1 (hu1 x)])
  · simp only [← e, PiLp.add_apply, formMap_one_apply, PiLp.neg_apply,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply, map_add, map_neg, LinearIsometryEquiv.apply_symm_apply]
    abel

end FurtherProofs.Orbifold
