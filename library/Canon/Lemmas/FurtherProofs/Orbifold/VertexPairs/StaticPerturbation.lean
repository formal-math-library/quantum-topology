/-
The perturbation of a slice on a four-orbifold with a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CarriedTerm
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticTerm

/-!
# Static parts with their perturbation

A four-orbifold with ends contains the product of the line and an open part of a slice.  The
perturbation of this slice only depends on the connection on a closed set there, and it is carried
to the slices of two ends.  Then it is a perturbation on the four-orbifold, which does not depend on
the time.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.isCarried_refl`: terms which depend on a closed set.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_hasStaticPart`: **the perturbation**.
-/

open scoped Manifold
open Set
open FurtherProofs.InstantonKnot (timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- Terms which only depend on the connection on a closed set. -/
theorem SliceTerm.isCarried_refl {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame J N 3}
    {F : QuaternionBundle T} (S : SliceTerm F) {K : Set N} (hK : IsClosed K)
    (hS : DependsOn S.majorant.toFun K) : S.IsCarried S (.refl N) K where
  isClosed := hK
  subset := subset_univ K
  dependsOn := hS
  dependsOn_image := by simpa using hS
  function_eq hA hB h := S.function_congr hK hS hB hA h
  toFun_eq hA hB h x _ := congrFun (S.toFun_congr_of_dependsOn hS hB hA h) x

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **The perturbation of a slice** on a four-orbifold which contains a part of the slice for all
times. -/
theorem QuaternionBundle.Ends.exists_hasStaticPart (W : F.Ends N ε) {Y : SliceDatum J}
    {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice}
    (hj : Y.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hjO : j.source = univ ×ˢ O) (hKO : K ⊆ O) {e : Bool → κ}
    {i : ∀ b, OpenPartialHomeomorph Y.Slice (N (e b)).Slice}
    (he : ∀ b, ε (e b) = cond b 1 (-1))
    (hij : ∀ b t, ∀ y ∈ O, 0 < ε (e b) * t →
      (W.endAt (e b)).map (t, i b y) = j (t + ε (e b), y))
    (hj1 : ∀ t, ∀ y ∈ O, |t| ≤ 1 → W.time (j (t, y)) ≤ 0)
    (hN : ∀ b, Y.term.IsCarried (N (e b)).term (i b) K)
    (h0 : ∀ k ∉ range e, ∀ a, (N k).bundle.IsConnection a →
      (N k).term.function a = 0 ∧ (N k).term.toFun a = 0) :
    ∃ P : Perturbation F, W.HasStaticPart P.toFun Y j O K e (fun b => i b) ∧
      (∃ R, P.IsLocalOver fun x => max R (W.time x)) ∧
        ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun 0 := by
  have hK := (hN true).isClosed
  -- the time on the static part
  have h1 (b : Bool) {t : ℝ} (ht : 0 < ε (e b) * (t - ε (e b))) {y : Y.Slice} (hy : y ∈ O) :
      j (t, y) = (W.endAt (e b)).map (t - ε (e b), i b y) := by
    rw [hij b _ y hy ht, sub_add_cancel]
  have h2 (t : ℝ) : ∃ b, ε (e b) * (t - ε (e b)) = |t| - 1 := by
    rcases le_total 0 t with ht | ht
    · exact ⟨true, by rw [he, cond_true, abs_of_nonneg ht, one_mul]⟩
    · exact ⟨false, by rw [he, cond_false, abs_of_nonpos ht]; ring⟩
  have h3 (t : ℝ) (ht : 1 ≤ |t|) (y) (hy : y ∈ O) : W.time (j (t, y)) = |t| - 1 := by
    have h4 : Continuous fun t => W.time (j (t, y)) := W.isEndSystem.contMDiff.continuous.comp
      (j.continuousOn.comp_continuous (.prodMk_left y) fun t => hjO.ge ⟨mem_univ t, hy⟩)
    have h5 : t ∈ closure (Metric.closedBall (0 : ℝ) 1)ᶜ := by
      rw [closure_compl, interior_closedBall _ one_ne_zero]
      simpa using ht
    refine (isClosed_eq h4 (g := fun t => |t| - 1) (by fun_prop)).closure_subset_iff.2
      (fun s hs => ?_) h5
    obtain ⟨b, hb⟩ := h2 s
    have hs' : 0 < |s| - 1 := by simpa using hs
    rw [mem_ofPred, h1 b (hb ▸ hs') hy, ← hb]
    exact W.isEndSystem.apply_map (e b) _ (((W.endAt (e b)).mem_source_map _).2 (hb ▸ hs'))
  obtain ⟨P, hP, -, hPl, hPj⟩ := W.exists_staticTerm hjO hK hKO h3 hj (hN true).dependsOn
  have h : W.HasStaticPart P.toFun Y j O K e (fun b => i b) := {
    isIdentification := hj
    source_eq := hjO
    isClosed := hK
    subset := hKO
    isClosed_image := W.isClosed_image_univ_prod hjO hK hKO h3
    dependsOn := (hN true).dependsOn
    term_apply := fun {A D} hA hD hAD t y hy => by
      exact (hPj A D hA hD (fun p hp => hAD p.1 p.2 hp.2) (t, y)
        (hjO.ge ⟨mem_univ t, hy⟩)).trans (one_smul ℝ _)
    term_eq_zero := fun hA hx => P.eq_zero (hP ▸ hx)
    sign_eq := he
    endAt_map := fun b {t y} hy ht => hij b t y hy ht
    time_le := fun {t y} hy ht => hj1 t y hy ht
    function_eq := fun b {A B} hA hB hAB => (hN b).function_eq hB hA hAB
    function_eq_zero := fun {k A} hk hA => (h0 k hk A hA).1 }
  refine ⟨P, h, hPl, fun k A hA t y ht => ?_⟩
  have h4 := (W.toEnd k).isConnection_slice hA ht
  have h5 : W.time ((W.endAt k).map (t, y)) = ε k * t :=
    W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map _).2 ht)
  by_cases hx : (W.endAt k).map (t, y) ∈ j '' (univ ×ˢ K)
  · obtain ⟨⟨s, z⟩, ⟨-, hz⟩, hzx⟩ := hx
    have hs : 1 < |s| := by
      by_contra! hs
      exact (hj1 s z (hKO hz) hs).not_gt (hzx ▸ h5 ▸ ht)
    obtain ⟨b, hb⟩ := h2 s
    have hb' : 0 < ε (e b) * (s - ε (e b)) := hb ▸ sub_pos.2 hs
    have hsb := ((W.endAt (e b)).mem_source_map (s - ε (e b), i b z)).2 hb'
    have hty := ((W.endAt k).mem_source_map (t, y)).2 ht
    rw [h1 b hb' (hKO hz)] at hzx
    obtain rfl : e b = k := W.isEndSystem.disjoint.eq (not_disjoint_iff.2
      ⟨_, (W.endAt (e b)).map.map_source hsb, hzx ▸ (W.endAt k).map.map_source hty⟩)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((W.endAt (e b)).map.injOn hsb hty hzx)
    obtain ⟨D, hD, hDA⟩ := h.exists_isConnection hA
    have h6 := h.term_apply hA hD (fun t y hy => (hDA t y hy).eq_of_nhds) s z (hKO hz)
    rw [h1 b hb' (hKO hz)] at h6
    refine h6.trans (congrArg liftForm ((hN b).toFun_eq
      (hD.isConnectionPath_timeSlice.isConnection s) h4 (fun x hx => ?_) z ((hN b).subset hz)).symm)
    have h7 : D (s, x) = A ((W.endAt (e b)).map (s - ε (e b), i b x)) :=
      (hDA s x hx).eq_of_nhds.trans (congrArg A (h1 b hb' (hKO hx)))
    exact PiLp.ext fun l => congrArg (fun v : FormSpace => v l.succ) h7.symm
  · refine (h.term_eq_zero hA hx).trans ?_
    suffices (N k).term.toFun ((W.toEnd k).slice A t) y = 0 from
      ((congrArg liftForm this).trans (PiLp.ext (Fin.cases rfl fun _ => rfl))).symm
    by_cases hk : k ∈ range e
    · obtain ⟨b, rfl⟩ := hk
      refine (N (e b)).term.toFun_eq_zero_of_notMem (hN b).isClosed_image
        (hN b).dependsOn_image h4 ?_
      rintro ⟨z, hz, rfl⟩
      exact hx ⟨_, ⟨mem_univ _, hz⟩, (hij b t z (hKO hz) ht).symm⟩
    · exact congrFun (h0 k hk _ h4).2 y

end FurtherProofs.Orbifold
