/-
Parts between walls which are equivalent to orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.TimeMap
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Piece

/-!
# Parts between walls and orbifolds with ends

The part of a four-orbifold between walls has infinite ends.  If another orbifold with cylindrical
ends is mapped to this part, by a map which changes the times on the ends and keeps the bundles,
then the part is equivalent to it.

## Main results

* `FurtherProofs.Orbifold.IsPiece.agreesAt_coe`: the part has the same bundle.
* `FurtherProofs.Orbifold.IsPiece.exists_isEquivalence_of_cylinders`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle
open InstantonKnot (translate)

/-- The place on an end is a smooth function of the time, which also makes sense before the end. -/
theorem contDiff_endPlace {r : ℝ} (hr : 0 ≤ r) : ContDiff ℝ ∞ (endPlace r) ∧
    ∀ t, 0 < deriv (endPlace r) t := by
  have h1 {t : ℝ} (ht : t ≤ -1) : endPlace r =ᶠ[𝓝 t] fun t => t - (r + 3) := by
    filter_upwards [Iio_mem_nhds (show t < 0 by linarith)] with s hs
    exact endPlace_of_le hr (by linarith [mem_Iio.1 hs])
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_⟩ <;>
    rcases lt_or_ge (-1) t with ht | ht
  · exact (contDiffOn_endPlace hr).contDiffAt
      ((endPlace r).open_source.mem_nhds (endPlace_source hr ▸ ht))
  · exact (contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq (h1 ht)
  · exact deriv_endPlace_pos hr ht
  · rw [(h1 ht).deriv_eq, deriv_sub_const, deriv_id'']
    exact one_pos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {r : ℝ}
  {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends N ε} (h : IsPiece w W) (hr : 0 ≤ r)
include h hr

/-- The points of the ends are those near the walls. -/
theorem IsPiece.time_pos_iff {x : O} : 0 < W.time x ↔ ∃ k, -(r + 3) < ε k * (w k).place x := by
  show x ∈ {x | 0 < W.time x} ↔ _
  rw [← W.isEndSystem.iUnion_target, mem_iUnion]
  exact exists_congr fun k => h.mem_target_iff k hr

variable [J.Boundaryless]

/-- The part between walls has the same bundle, with another metric. -/
theorem IsPiece.agreesAt_coe (x : O) :
    F₁.toMetricBundle.AgreesAt F.toMetricBundle Subtype.val x := by
  by_cases hx : ∃ k, -(r + 3) < ε k * (w k).place x
  · obtain ⟨k, hk⟩ := hx
    obtain ⟨t, ht, y, rfl⟩ := h.exists_map_eq k hr hk
    have h1 : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    have h2 : (ε k * t, y) ∈ (W.endAt k).map.source := by rwa [(W.endAt k).mem_source_map, h1]
    obtain ⟨j, hj, hjv, hjA⟩ := (N k).bundle.toMetricBundle.exists_agreesAlong_time
      (u := fun p => ε k * endPlace r (ε k * p.1)) (contMDiff_const.mul
        ((contDiff_endPlace hr).1.contMDiff.comp (contMDiff_const.mul contMDiff_fst))) fun p => by
          rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, ← mul_assoc, W.sign_mul_self,
            one_mul]
          exact (contDiff_endPlace hr).2 _
    have h3 : (N k).bundle.cylinder.AgreesAlong F₁.toMetricBundle (W.endAt k).map :=
      ⟨(W.endAt k).isIdentification.toIsIdentification.isPositive,
        (W.endAt k).isIdentification.isCovered⟩
    have h4 : (N k).bundle.cylinder.AgreesAlong (F.stretch (w k).metric).toMetricBundle
        (w k).map := ⟨(w k).isIdentification.toIsIdentification.isPositive,
      (w k).isIdentification.isCovered⟩
    refine .of_comp_eq (h3.agreesAt h2) ((hjA.trans (h4.trans (F.toMetricBundle.agreesAlong_stretch
      (w k).metric))).agreesAt ⟨hj.ge trivial, ?_, mem_univ _⟩) ?_
    · show j _ ∈ (w k).map.source
      rw [hjv, h1]
      exact (w k).sign_mul_mem_source hr (W.sign_mul_self k) ht y
    · filter_upwards [(W.endAt k).map.open_source.mem_nhds h2] with p hp
      exact (h.coe_map k p (((W.endAt k).mem_source_map p).1 hp)).trans
        (congrArg (w k).map (hjv p).symm)
  · push Not at hx
    obtain ⟨G, j, -, -, hjs, hj, hjI⟩ := h.exists_isIdentification
    have h1 : F₁.toMetricBundle.AgreesAlong (F.stretch G).toMetricBundle j :=
      ⟨hjI.toIsIdentification.isPositive, hjI.isCovered⟩
    have h2 : x ∈ j.source := hjs.ge fun k => (hx k).trans_lt (by linarith)
    refine ((h1.trans (F.toMetricBundle.agreesAlong_stretch G)).agreesAt ⟨h2, mem_univ _⟩).congr ?_
    filter_upwards [j.open_source.mem_nhds h2] with z hz using (hj z hz).symm

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*}
  [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] {R : MetricFrame I₁ M₁ 4} {G : QuaternionBundle R}

/-- **The part between walls** is equivalent to an orbifold which is mapped to it by `ψ`, with an
isomorphism `V` of the bundles.  On the ends, from the time `c` on, the map `ψ` only moves the
times. -/
theorem IsPiece.exists_isEquivalence_of_cylinders {ψ : OpenPartialHomeomorph M₁ M}
    (hψ : ψ.source = univ) (hψO : ψ.target = O) (hR : R.IsPositive T ψ)
    {V : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hm : ∀ x p q, V x (p * q) = V x p * V x q)
    (hV : G.toMetricBundle.IsCovered F.toMetricBundle ψ V)
    (hVw : ∀ x k, ψ x ∈ (w k).core → V x = .refl ℝ ℍ[ℝ]) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ k, ∃ (e : OpenPartialHomeomorph (ℝ × (N k).Slice) M₁) (b : ℝ),
      (N k).bundle.cylinder.toMetricBundle.IsIdentification G.toMetricBundle e ∧
        ∀ t y, c < ε k * t → (t + b, y) ∈ e.source ∧ ψ (e (t + b, y)) = (W.endAt k).map (t, y)) :
    ∃ (j : OpenPartialHomeomorph O M₁) (U : O → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F₁.IsEquivalence G j U {x | W.time x ≤ c} ∧ ∀ (x : O) y, j x = y ↔ ψ y = x := by
  let i : O ≃ₜ M₁ :=
    { toFun x := ψ.symm x
      invFun y := ⟨ψ y, hψO.subset (ψ.map_source (hψ ▸ mem_univ y))⟩
      left_inv x := Subtype.ext (ψ.right_inv (hψO.ge x.2))
      right_inv y := ψ.left_inv (hψ ▸ mem_univ y)
      continuous_toFun := ψ.symm.continuousOn.comp_continuous continuous_subtype_val fun x =>
        hψO.ge x.2
      continuous_invFun := (continuousOn_univ.1 (hψ ▸ ψ.continuousOn)).subtype_mk _ }
  have hi (x : O) : ψ (i x) = x := ψ.right_inv (hψO.ge x.2)
  have hi' {x : O} {y : M₁} (hy : ψ y = x) : i x = y :=
    (congrArg ψ.symm hy).symm.trans (ψ.left_inv (hψ ▸ mem_univ y))
  have key (x : O) : ∃ l : OpenPartialHomeomorph O M, x ∈ (l.trans ψ.symm).source ∧
      l.trans ψ.symm =ᶠ[𝓝 x] i ∧ l =ᶠ[𝓝 x] Subtype.val ∧
      F₁.toMetricBundle.AgreesAlong F.toMetricBundle l := by
    obtain ⟨l, h1, h2, h3⟩ := h.agreesAt_coe hr x
    refine ⟨l, ⟨h1, ?_⟩, ?_, h2, h3⟩
    · show l x ∈ ψ.target
      rw [h2.eq_of_nhds]
      exact hψO.ge x.2
    · filter_upwards [h2] with z hz using congrArg ψ.symm hz
  have hc' : {x | c < W.time x}ᶜ = {x | W.time x ≤ c} := by
    ext x
    simp
  have ho : IsOpen {x | c < W.time x} :=
    isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous
  have hp : T₁.IsPositive R i.toOpenPartialHomeomorph := .of_forall fun x _ => by
    obtain ⟨l, h1, h2, -, h3⟩ := key x
    exact ⟨_, h1, h2, h3.isPositive.trans hR.symm⟩
  have hU : F₁.toMetricBundle.IsCovered G.toMetricBundle i.toOpenPartialHomeomorph
      fun x => (V (i x)).symm := .of_forall fun x _ => by
    obtain ⟨l, h1, h2, h4, h3⟩ := key x
    refine ⟨_, ?_, _, h1, h2, h3.isCovered.trans hV.symm⟩
    filter_upwards [h2] with z hz
    rw [← hz]
    rfl
  have hI : F₁.toMetricBundle.IsIdentification G.toMetricBundle
      (i.toOpenPartialHomeomorph.restrOpen _ ho) := .of_forall_exists fun x hx => by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hc.trans_lt hx.2)
    have h1 {q : ℝ × (N k).Slice} (hq : q ∈ (W.endAt k).map.source) :
        W.time ((W.endAt k).map q) = ε k * q.1 := W.isEndSystem.apply_map k q hq
    obtain ⟨e, b, h2, h3⟩ := he k
    refine ⟨(W.endAt k).map.symm.trans ((translate _ b).trans e),
      (W.endAt k).isIdentification.symm.trans
        (((N k).bundle.toMetricBundle.isIdentification_translate b).trans h2), ?_, ?_⟩
    · refine ⟨(W.endAt k).map.map_source hp, mem_univ _, ?_⟩
      show translate _ b ((W.endAt k).map.symm ((W.endAt k).map p)) ∈ e.source
      rw [(W.endAt k).map.left_inv hp]
      exact (h3 p.1 p.2 (hx.2.trans_eq (h1 hp))).1
    · filter_upwards [ho.mem_nhds hx.2, (W.endAt k).map.open_target.mem_nhds
        ((W.endAt k).map.map_source hp)] with z hz hz'
      obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (W.endAt k).map.source, (W.endAt k).map q = z :=
        ⟨_, (W.endAt k).map.map_target hz', (W.endAt k).map.right_inv hz'⟩
      exact (hi' (h3 q.1 q.2 (hz.trans_eq (h1 hq))).2).trans
        (congrArg (fun q => e (translate _ b q)) ((W.endAt k).map.left_inv hq).symm)
  obtain ⟨U, hU⟩ := exists_isEquivalence_of_regular rfl rfl hp hU (fun x p q =>
    (V (i x)).injective (by simp [hm])) ho (hc' ▸ W.isEndSystem.isCompact_le c) hI fun x hx _ => by
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hc.trans_lt hx)
      rw [hVw _ k (hi _ ▸ h.mem_core k hr ((W.endAt k).map.map_source hp))]
      rfl
  exact ⟨i.toOpenPartialHomeomorph, U, hc' ▸ hU, fun x _ => ⟨fun hy => hy ▸ hi x, hi'⟩⟩

end FurtherProofs.Orbifold
