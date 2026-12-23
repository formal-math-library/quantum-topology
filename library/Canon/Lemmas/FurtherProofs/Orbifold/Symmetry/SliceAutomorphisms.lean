/-
Inner automorphisms, and slices of automorphisms of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Group

/-!
# Inner automorphisms and slices of automorphisms

Conjugations with gauge transformations are automorphisms of a bundle.  On a neck or an end an
automorphism gives automorphisms of the bundle over the slices.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.innerAutomorphisms_le`: conjugations.
* `FurtherProofs.Orbifold.QuaternionBundle.conj_mem_automorphisms`: isomorphic bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.slice_mem_automorphisms`: the slices of automorphisms.
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T)

/-- Conjugation with a gauge transformation. -/
theorem QuaternionBundle.exists_mem_innerAutomorphisms {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup) :
    ∃ K ∈ F.innerAutomorphisms, ∀ x q, K x q = v x * q * (v x)⁻¹ := by
  have h0 := ne_zero_of_mem_gaugeGroup hv
  let K (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    { toFun := fun q => v x * q * (v x)⁻¹
      invFun := fun q => (v x)⁻¹ * q * v x
      left_inv := fun q => by simp [mul_assoc, h0 x]
      right_inv := fun q => by simp [mul_assoc, h0 x]
      map_add' := fun p q => by simp [mul_add, add_mul]
      map_smul' := fun c q => by simp
      norm_map' := fun q => by simp [hv.2 x] }
  exact ⟨K, ⟨v, hv, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Conjugations with gauge transformations are automorphisms. -/
theorem QuaternionBundle.innerAutomorphisms_le : F.innerAutomorphisms ≤ F.automorphisms := by
  rintro K ⟨v, hv, hK⟩
  have h0 := ne_zero_of_mem_gaugeGroup hv
  refine exists_isBundleMap_one (fun x p q => by simp [hK, mul_assoc, h0 x]) fun x =>
    ⟨univ, isOpen_univ, K ∘ proj, ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
      mem_univ _, rfl, fun _ => mem_univ _, fun _ => rfl, fun _ => Iff.rfl⟩,
        InstantonKnot.MetricBundle.isCovered_of_forall fun f y _ hf => ?_, fun _ _ => rfl⟩
  have h1 : F.cover.IsSmoothAt (v ∘ proj) y := MetricBundle.isSmoothAt_proj.1 (hv.1.isSmoothAt _)
  refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
    (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
      (InstantonKnot.QuaternionBundle.isSmoothAt_inv (Q := F.onCover) h1 (h0 _)) hf)
        h1).congr_of_eventuallyEq (.of_forall fun z => (K (proj z)).injective ?_)
  refine ((K (proj z)).apply_symm_apply (f z)).trans ?_
  rw [hK]
  simp [mul_assoc, h0]

end Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] {n : ℕ}

section Carried

variable {T : MetricFrame I M n} {T' : MetricFrame J N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {R : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

omit [J.Boundaryless] in
/-- An automorphism which is carried back along an isomorphism of bundles is given near each point
over the identity of the manifold. -/
theorem exists_isCoveredLift_conj (hj : F'.toMetricBundle.IsCovered F.toMetricBundle j R)
    (hU : U ∈ F.automorphisms) {V : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ x ∈ j.source, V x = (R x).trans ((U (j x)).trans (R x).symm)) {x : N}
    (hx : x ∈ j.source) : ∃ (s : Set (Cover J N)) (hs : IsOpen s) (W : Cover J N → _),
      F'.toMetricBundle.IsCoveredLift F'.toMetricBundle (.refl N) V x (.ofSet s hs) W := by
  obtain ⟨b, hb⟩ := hU
  obtain ⟨d, V', hd⟩ := hj x hx
  obtain ⟨s, hs, W, h1⟩ := hb.exists_isCoveredLift (j x)
  obtain ⟨s, hs, h2⟩ := MetricBundle.IsCoveredLift.exists_ofSet ((hd.trans
    (MetricBundle.IsCoveredLift.trans (i := .refl M) h1 hd.symm)).congr (g := .refl N)
      (U' := V) fun y hy =>
        have h2 := j.left_inv (hd.proj_mem_source hy.1)
        ⟨mem_univ _, h2.symm, (hV _ (hd.proj_mem_source hy.1)).trans
          (LinearIsometryEquiv.ext fun q => by simp [h2])⟩) <| by
    filter_upwards [d.open_source.mem_nhds hd.lift_mem_source] with z hz using d.left_inv hz
  exact ⟨s, hs, _, h2⟩

/-- **Automorphisms are carried back** along isomorphisms of bundles. -/
theorem QuaternionBundle.conj_mem_automorphisms
    (hj : F'.toMetricBundle.IsCovered F.toMetricBundle j R) (hs : j.source = univ)
    (hR : ∀ x p q, R x (p * q) = R x p * R x q) (hU : U ∈ F.automorphisms) :
    (fun x => (R x).trans ((U (j x)).trans (R x).symm)) ∈ F'.automorphisms :=
  exists_isBundleMap_one (fun x p q => (R x).injective (by
    obtain ⟨b, hb⟩ := hU
    simp [hR, hb.map_mul])) fun x =>
    exists_isCoveredLift_conj hj hU (fun _ _ => rfl) (hs.ge (mem_univ x))

end Carried

/-- **The slices of automorphisms** on a neck or an end are automorphisms. -/
theorem QuaternionBundle.slice_mem_automorphisms {T : MetricFrame I M (n + 1)}
    {T' : MetricFrame J N n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph (ℝ × N) M}
    (hj : F'.toMetricBundle.cylinder.IsCovered F.toMetricBundle j fun _ => .refl ℝ ℍ[ℝ]) {t : ℝ}
    (ht : ∀ y, (t, y) ∈ j.source) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) :
    (fun y => U (j (t, y))) ∈ F'.automorphisms := by
  refine exists_isBundleMap_one (fun y => hU.choose_spec.map_mul _) fun y => ?_
  obtain ⟨s, hs, W, h1⟩ :=
    exists_isCoveredLift_conj (F' := F'.cylinder) hj hU (fun _ _ => rfl) (ht y)
  refine ⟨(fun z => (t, z)) ⁻¹' s, hs.preimage (by fun_prop), _, ⟨contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, h1.lift_mem_source, rfl, fun _ => mem_univ _, fun _ => rfl,
      fun _ => Iff.rfl⟩, fun k l z hz hk hl => ?_,
    fun {z} hz hz' => h1.apply_eq hz (hz'.imp (Prod.ext rfl) (And.intro (mem_univ _)))⟩
  exact (h1.isCovered k l (t, z) hz hk hl).comp z (contMDiffAt_const.prodMk contMDiffAt_id)

end FurtherProofs.Orbifold
