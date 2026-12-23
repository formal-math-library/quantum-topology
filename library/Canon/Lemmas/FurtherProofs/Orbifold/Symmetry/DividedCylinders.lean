/-
Cylinders over closed three-orbifolds as bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.TimeSpread
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CylinderCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.TimedForms

/-!
# Cylinders over divided orbifolds

The components of a closed three-orbifold are slices.  Then the cylinder over the orbifold is a
bordism from these slices to themselves which consists of the cylinders over them.  So its numbers
of solutions modulo automorphisms are the unit matrix, up to a boundary.

## Main results

* `FurtherProofs.Orbifold.IsDivision.exists_areCylinders`: the bordism.
* `FurtherProofs.Orbifold.IsDivision.sub_mem_range_boundary`: the numbers.
-/

open scoped Manifold Quaternion ContDiff
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

section

variable {𝒮 : Type*} [SliceType 𝒮] {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {ι : Type}
  [Finite ι] {N : ι → 𝒮} [∀ j, Nonempty (datum (N j)).Slice]
  {y : ∀ j, (datum (N j)).Slice → Y} {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The fibres over the closed three-orbifold may be identified with those of the slices. -/
theorem IsDivision.exists_agreesAlong (hy : IsDivision N F y m) :
    ∃ (F₁ : QuaternionBundle T) (S : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (c : ∀ j, OpenPartialHomeomorph (datum (N j)).Slice Y),
      (∀ x p q, S x (p * q) = S x p * S x q) ∧ F₁.IsCovered F.toMetricBundle (.refl Y) S ∧
        ∀ j, (c j).source = univ ∧ (∀ x, c j x = y j x) ∧
          (datum (N j)).bundle.AgreesAlong F₁.toMetricBundle (c j) ∧
            EqOnRegular (𝓡 3) (fun x => S (y j x)) (m j) univ := by
  choose c hcs hc hcp hcm using fun j => MetricBundle.exists_isCovered_of_isCoveredAt
    (S := univ) (f := y j) isOpen_univ
    (hy.bijective.1.comp (sigma_mk_injective (i := j))).injOn fun x _ => hy.isCoveredAt j x
  obtain ⟨F₁, S, hSm, hS, h1⟩ := F.exists_withFibres (fun j => (datum (N j)).bundle) hcp
    hy.map_mul hcm fun j k hjk => disjoint_left.2 fun z hz hz' => hjk <| by
      obtain ⟨x, -, rfl⟩ := (c j).image_source_eq_target.ge hz
      obtain ⟨x', -, h1⟩ := (c k).image_source_eq_target.ge hz'
      rw [hc, hc] at h1
      exact (congrArg Sigma.fst (@hy.bijective.1 ⟨k, x'⟩ ⟨j, x⟩ h1)).symm
  refine ⟨F₁, S, c, hSm, hS, fun j => ⟨hcs j, hc j, (h1 j).1, ?_⟩⟩
  have h2 := (h1 j).2
  rw [hcs] at h2
  simpa only [hc] using h2

variable [T2Space Y] [CompactSpace Y] [Nonempty Y]

/-- **The cylinder over a closed three-orbifold** consists of the cylinders over its slices. -/
theorem IsDivision.exists_areCylinders (hy : IsDivision N F y m)
    (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) {b : ℝ} (hb : 0 ≤ b) :
    ∃ (X : Bordism N N) (τ : OpenPartialHomeomorph ℝ ℝ) (j : _) (a : _) (V : _),
      X.AreCylinders j ∧ X.IsPart F.cylinder univ (fun j p => (p.1 - b, y j p.2))
        (fun j p => (p.1 + b, y j p.2)) (fun j p => m j p.2) (fun j p => m j p.2) a V ∧
      τ.source = univ ∧ ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ τ.symm ∧ (∀ t, 0 < deriv τ t) ∧
        ∀ i p, a (j i p) = (τ p.1, y i p.2) := by
  obtain ⟨F₁, S, c, hSm, hS, h1⟩ := hy.exists_agreesAlong
  have hy₁ : IsDivision N F₁ y fun _ _ => .refl ℝ ℍ[ℝ] := ⟨fun j x => ⟨c j, (h1 j).1.ge trivial,
    .of_forall (h1 j).2.1, (h1 j).2.2.1.isPositive, (h1 j).2.2.1.isCovered⟩, fun _ _ _ _ => rfl,
    hy.bijective⟩
  obtain ⟨e, e', he, he', -, -, h⟩ :=
    (isTimed_refl F₁ b).exists_isMarkedSpace hb hY.prod hy₁ hy₁
  obtain ⟨X, a, hX⟩ := IsFragment.exists_isEmbedded (F := F₁.cylinder) h.hasIndexStep (e := e)
    (e' := e') (U := univ)
    { isOpen := isOpen_univ
      source_incoming := h.source_incoming
      source_outgoing := h.source_outgoing
      target_incoming := fun _ => subset_univ _
      target_outgoing := fun _ => subset_univ _
      isClosed_incoming := fun i => (h.isClosed_incoming i).preimage continuous_subtype_val
      isClosed_outgoing := fun k => (h.isClosed_outgoing k).preimage continuous_subtype_val
      disjoint := h.disjoint
      isCompact := fun r hr => by
        rw [← compl_eq_univ_sdiff]
        exact h.isCompact r hr
      exists_mem_target := fun V hV ⟨x, hx⟩ =>
        h.exists_mem_target V (fun x => hV x trivial) ⟨x, hx.1⟩
      agreesAlong_incoming := fun i => ⟨(h.isMark_incoming i).isPositive,
        (h.isMark_incoming i).isCovered⟩
      agreesAlong_outgoing := fun i => ⟨(h.isMark_outgoing i).isPositive,
        (h.isMark_outgoing i).isCovered⟩ } univ_nonempty
  obtain ⟨τ, hτs, hτt, hτ, hτ', hτd, h2, h3⟩ := InstantonKnot.exists_timeSpread hb
  have hX' (x : X.Space) : x ∈ a.source := hX.source_eq.ge trivial
  let j (i : ι) : OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) X.Space :=
    (τ.prod (c i)).trans a.symm
  have haj (i) (p : ℝ × (datum (N i)).Slice) : a (j i p) = (τ p.1, y i p.2) :=
    (a.right_inv (hX.target_eq.ge trivial)).trans (Prod.ext rfl ((h1 i).2.1 p.2))
  have hjs (i) : (j i).source = univ := eq_univ_of_forall fun p =>
    ⟨⟨hτs.ge trivial, (h1 i).1.ge trivial⟩, hX.target_eq.ge trivial⟩
  have hS' : F₁.cylinder.IsCovered F.cylinder.toMetricBundle (.refl (ℝ × Y)) fun p => S p.2 := by
    have h4 := hS.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id
    rwa [OpenPartialHomeomorph.refl_prod_refl] at h4
  have hreg (j) (s : Set (ℝ × (datum (N j)).Slice)) : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun p => S (y j p.2)) (fun p => m j p.2) s := fun z hz _ =>
    (h1 j).2.2.2 z.2 hz.2 trivial
  refine ⟨X, τ, j, a, _, ⟨hjs, fun i k hik => disjoint_left.2 fun z hz hz' => hik ?_,
    eq_univ_of_forall fun x => ?_, fun i => ((h1 i).2.2.1.prod hτ.contDiffOn hτ'.contDiffOn
      fun t _ => hτd t).trans hX.agreesAlong.symm, fun i => ⟨1, fun p hp => ?_⟩,
        fun i => ⟨1, fun p hp => ?_⟩⟩,
    hX.isPart (MetricBundle.AgreesAlong.refl F₁.cylinder.toMetricBundle).isPositive
      (fun p => hSm p.2) hS' (fun i => funext fun p => ?_) (fun i => funext fun p => ?_)
      (fun i => ?_) fun i => ?_, hτs, hτ, hτ', hτd, haj⟩
  · obtain ⟨p, -, rfl⟩ := (j i).image_source_eq_target.ge hz
    obtain ⟨q, -, h4⟩ := (j k).image_source_eq_target.ge hz'
    have h5 := congrArg a h4
    rw [haj, haj] at h5
    exact (congrArg Sigma.fst (@hy.bijective.1 ⟨k, q.2⟩ ⟨i, p.2⟩ (congrArg Prod.snd h5))).symm
  · obtain ⟨⟨i, x'⟩, hx⟩ := hy.bijective.2 (a x).2
    refine mem_iUnion.2 ⟨i, ?_⟩
    have h4 : j i (τ.symm (a x).1, x') = x := a.injOn (hX' _) (hX' x) <| by
      rw [haj, τ.right_inv (hτt.ge trivial)]
      exact Prod.ext rfl hx
    exact h4 ▸ (j i).map_source ((hjs i).ge trivial)
  · refine a.injOn (hX' _) (hX' _) ?_
    rw [hX.incoming i p (hp.trans (by norm_num)), haj, he, h2 _ hp]
    rfl
  · refine a.injOn (hX' _) (hX' _) ?_
    rw [hX.outgoing i p (one_pos.trans hp), haj, he', h3 _ hp]
    rfl
  · exact he i p
  · exact he' i p
  · simp only [he]
    exact hreg i _
  · simp only [he']
    exact hreg i _

end

open Bordism in
/-- **The numbers of solutions on the cylinder over a closed three-orbifold** are the unit matrix,
up to a boundary. -/
theorem IsDivision.sub_mem_range_boundary {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
    [T2Space Y] [CompactSpace Y] [Nonempty Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T}
    {ι : Type} [Fintype ι] [DecidableEq ι] {N : ι → FloerSlice} {SN : ∀ j, (N j).Symmetry}
    {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ρ : ι → ℕ}
    {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ} (hy : IsDivision N F y m)
    (hα : T.cylinder.IsOrientingForm α)
    (hαy : ∀ j p, (SN j).IsFormNear T.cylinder (Prod.map id (y j)) α p) {b : ℝ} (hb : 0 ≤ b)
    {X : Bordism N N} {a V} (hX : X.IsPart F.cylinder univ (fun j p => (p.1 - b, y j p.2))
      (fun j p => (p.1 + b, y j p.2)) (fun j p => m j p.2) (fun j p => m j p.2) a V)
    {w : X.OrientingForm SN SN} (hw : w.IsFrom T.cylinder a α) {c} (hc : X.IsOrbitCount ρ ρ w c) :
    c - (fun s t => if s = t then 1 else 0) ∈ (OrbitEntries.boundary ρ ρ).range := by
  have (j : ι) : Nonempty (datum (N j)).Slice := inferInstanceAs (Nonempty (N j).Space)
  obtain ⟨⟨j₀, -⟩, -⟩ := hy.bijective.2 (Classical.arbitrary Y)
  have : Nonempty ι := ⟨j₀⟩
  obtain ⟨X₀, τ, j, a₀, V₀, h1, h2, hτs, hτ, hτ', hτd, h3⟩ :=
    hy.exists_areCylinders hy.hasIndexStep hb
  obtain ⟨w₀, hw₀⟩ := h2.exists_orientingForm (S := SN) (S' := SN) hα (hw.isFormNear_incoming hX)
    (hw.isFormNear_outgoing hX)
  obtain ⟨c₀, hc₀⟩ := exists_isOrbitCount w₀ hc.1 hc.1
  have h4 (i) (p : ℝ × (N i).Space) : (SN i).IsFormAt X₀.frame (j i) w₀.toFun p := by
    have hp : p ∈ (j i).source := (h1.source_eq i).ge trivial
    have h5 := (h1.agreesAlong i).isPositive
    obtain ⟨b, hb, h6⟩ := (hαy i (τ p.1, p.2)).comp_time (τ := τ) hα hτ.contDiffOn hτ'.contDiffOn
      (fun t _ => hτd t) (hτs.ge trivial) ((j i).trans a₀) ⟨hp, h2.source_eq.ge trivial⟩
      (.of_forall fun q => h3 i q) (h5.trans h2.isPositive)
    exact ⟨b, hb.of_trans (hw₀ _ (h2.source_eq.ge trivial)) hp h5 h2.isPositive hα, h6⟩
  have h5 := add_mem (h2.sub_mem_range_boundary hX hα hw₀ hw hc₀ hc)
    (h1.sub_mem_range_boundary h4 hc₀)
  rwa [sub_add_sub_cancel] at h5

end FurtherProofs.Orbifold
