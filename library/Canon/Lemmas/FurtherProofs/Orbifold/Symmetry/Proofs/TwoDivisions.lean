/-
Closed three-orbifolds which consist of slices in two ways.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedInner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.DividedCylinders
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FormPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InverseTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocalAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Proofs.TimedSums

/-!
# Closed three-orbifolds which consist of slices in two ways

The same closed three-orbifold with a bundle consists of slices in two ways, with other metrics and
other perturbations.  The cylinder over it is cut at time zero into a bordism from the first slices
to the second ones and one back.  So the numbers of solutions on these two bordisms, modulo
automorphisms, are matrices whose product is one, up to a boundary.

## Main results

* `FurtherProofs.Orbifold.IsDivision.exists_mem_innerOver`: automorphisms over the slices are
  glued.
* `FurtherProofs.Orbifold.IsDivision.exists_sum_mul_sub_one_mem_range_boundary`: **the numbers.**
-/

open scoped Manifold Quaternion Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open Join (noSymmetry)
open OrbifoldSpace QuaternionBundle

variable {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3}
  {F : QuaternionBundle T} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {y' : ∀ k, (N' k).Space → Y} {m' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {O : Set Y}

/-- **Automorphisms of the bundles over the slices** are glued to one over the closed
three-orbifold. -/
theorem IsDivision.exists_mem_innerOver (hy : IsDivision N F y m)
    {u : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hu : ∀ j, u j ∈ (N j).bundle.innerOver {x | y j x ∈ O}) :
    ∃ U ∈ F.innerOver O, ∀ j x, U (y j x) = (m j x).symm.trans ((u j x).trans (m j x)) := by
  have (j : ι) : Nonempty (SliceType.datum (N j)).Slice := inferInstanceAs (Nonempty (N j).Space)
  choose c hcs hc hcp hcm using fun j => MetricBundle.exists_isCovered_of_isCoveredAt
    (S := univ) (f := y j) isOpen_univ
    (hy.bijective.1.comp (sigma_mk_injective (i := j))).injOn fun x _ => hy.isCoveredAt j x
  choose v hv using fun j => (hu j).2
  let e := Equiv.ofBijective _ hy.bijective
  have he (j x) : e.symm (y j x) = ⟨j, x⟩ := e.symm_apply_apply ⟨j, x⟩
  -- the maps of the fibres
  let A (p : Σ j, (N j).Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    (m p.1 p.2).symm.trans ((u p.1 p.2).trans (m p.1 p.2))
  have hA (j x) : A (e.symm (y j x)) = (m j x).symm.trans ((u j x).trans (m j x)) :=
    congrArg A (he j x)
  have hcy (j x) : y j x ∈ (c j).target := hc j x ▸ (c j).map_source (hcs j ▸ trivial)
  have hsymm (j x) : (c j).symm (y j x) = x := by
    rw [← hc j x]
    exact (c j).left_inv (hcs j ▸ trivial)
  have hex {j z} (hz : z ∈ (c j).target) : ∃ x, y j x = z :=
    ⟨(c j).symm z, (hc j _).symm.trans ((c j).right_inv hz)⟩
  let B (p : Σ j, (N j).Space) : ℍ[ℝ] := m p.1 p.2 (v p.1 p.2)
  have hB (j x) : B (e.symm (y j x)) = m j x (v j x) := congrArg B (he j x)
  refine ⟨fun z => A (e.symm z), ⟨mem_automorphisms_iff.2 fun z => ?_, fun z => B (e.symm z),
    fun z hz => ?_⟩, hA⟩
  · obtain ⟨⟨j, x⟩, rfl⟩ := hy.bijective.2 z
    refine ⟨fun p q => ?_, exists_isCoveredLift_conj (hcm j).symm (hu j).1 (fun z hz => ?_)
      (hcy j x)⟩
    · obtain ⟨b, hb⟩ := (hu j).1
      obtain ⟨p, rfl⟩ := (m j x).surjective p
      obtain ⟨q, rfl⟩ := (m j x).surjective q
      show A (e.symm (y j x)) _ = A (e.symm (y j x)) _ * A (e.symm (y j x)) _
      rw [hA, ← hy.map_mul]
      simp [hb.map_mul, ← hy.map_mul]
    · obtain ⟨x, rfl⟩ := hex hz
      rw [hsymm]
      exact hA j x
  · obtain ⟨⟨j, x⟩, rfl⟩ := hy.bijective.2 z
    obtain ⟨h1, h2, h3⟩ := hv j x hz
    have h0 : v j x ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
    refine ⟨((hcm j).symm.isFibreMap.isSmoothAt (s := v j) (hcy j x)
      (by rwa [hsymm])).congr_of_eventuallyEq ?_, ?_, fun q => ?_⟩
    · filter_upwards [(c j).open_target.mem_nhds (hcy j x)] with z hz
      obtain ⟨x, rfl⟩ := hex hz
      rw [hsymm]
      exact hB j x
    · exact (congrArg norm (hB j x)).trans (((m j x).norm_map _).trans h2)
    · obtain ⟨q, rfl⟩ := (m j x).surjective q
      show A (e.symm (y j x)) _ = B (e.symm (y j x)) * _ * (B (e.symm (y j x)))⁻¹
      rw [hB, hA, eq_mul_inv_iff_mul_eq₀ ((m j x).map_eq_zero_iff.not.2 h0), ← hy.map_mul]
      simp [h3, ← hy.map_mul, mul_assoc, h0]

variable [CompactSpace Y]

/-- Automorphisms which do not depend on the time. -/
private theorem comp_snd_mem_innerOver {U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.innerOver O) :
    (fun p : ℝ × Y => U p.2) ∈ F.cylinder.innerOver (univ ×ˢ O) := by
  obtain ⟨⟨b, hb⟩, v, hv⟩ := hU
  exact ⟨⟨_, (IsBundleMap.isTurn hb).cylinder.isBundleMap⟩, fun p => v p.2, fun p hp =>
    ⟨(hv p.2 hp.2).1.comp_snd, (hv p.2 hp.2).2⟩⟩

/-- **Automorphisms over the slices** are late slices of those over the first half of the cylinder,
which do not depend on the time. -/
private theorem exists_symmetry (hy' : IsDivision N' F y' m')
    {SN : ∀ e, (Sum.elim N noSlice e).Symmetry} {SN' : ∀ e, (Sum.elim noSlice N' e).Symmetry}
    (hS : ∀ j, (SN (.inl j)).group = (N j).bundle.innerOver {x | y j x ∈ O})
    (hS' : ∀ k, (SN' (.inr k)).group = (N' k).bundle.innerOver {x | y' k x ∈ O}) {b : ℝ}
    {L : Bordism (Sum.elim N noSlice) (Sum.elim noSlice N')} {a V}
    (hL : L.IsPart F.cylinder {z | z.1 < 0}
      (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun k p => (-(1 + p.1)⁻¹, y' k p.2))
      (Sum.rec (fun j p => m j p.2) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun k p => m' k p.2) a V)
    {g : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hg : ∀ k, g k ∈ (SN' (.inr k)).group) :
    ∃ U ∈ L.symmetries SN SN', ∀ k, ∃ q, ∀ t > q,
      (fun x : (N' k).Space => U (L.outgoing (.inr k) (t, x))) * (g k)⁻¹ ∈
        (N' k).bundle.innerAutomorphisms := by
  obtain ⟨U₀, hU₀, h1⟩ := hy'.exists_mem_innerOver fun k => (hS' k).le (hg k)
  have hU := conj_mem_innerOver hL.source_eq hL.isPositive hL.isCovered hL.map_mul
    (comp_snd_mem_innerOver hU₀)
  refine ⟨_, ⟨hU.1, ?_, ?_⟩, fun k => ⟨1, fun τ hτ => ?_⟩⟩
  · refine Sum.rec (fun j => ⟨1, fun s hs => (hS j).ge ?_⟩) fun k => k.elim
    refine innerOver_anti (fun x hx => ?_)
      (slice_mem_innerOver (L.agreesAlong_incoming (.inl j)) (fun x => ?_) hU)
    · exact (congrArg (· ∈ univ ×ˢ O) (hL.incoming (.inl j) (s, x) hs)).mpr ⟨trivial, hx⟩
    · exact (L.source_incoming (.inl j)).ge (hs.trans (neg_lt_zero.2 one_pos))
  · refine Sum.rec (fun k => k.elim) fun k => ⟨1, fun s hs => (hS' k).ge ?_⟩
    refine innerOver_anti (fun x hx => ?_)
      (slice_mem_innerOver (L.agreesAlong_outgoing (.inr k)) (fun x => ?_) hU)
    · exact (congrArg (· ∈ univ ×ˢ O) (hL.outgoing (.inr k) (s, x) hs)).mpr ⟨trivial, hx⟩
    · exact (L.source_outgoing (.inr k)).ge (one_pos.trans hs)
  · obtain ⟨c, hc⟩ := slice_mem_automorphisms (L.agreesAlong_outgoing (.inr k)).isCovered (t := τ)
      (fun x => (L.source_outgoing (.inr k)).ge (one_pos.trans hτ)) hU.1
    obtain ⟨c', hc'⟩ := ((hS' k).le (hg k)).1
    have h2 (x : (N' k).Space) (h3 : V (L.outgoing (.inr k) (τ, x)) = m' k x) :
        (V (L.outgoing (.inr k) (τ, x))).trans ((U₀ (a (L.outgoing (.inr k) (τ, x))).2).trans
          (V (L.outgoing (.inr k) (τ, x))).symm) = g k x := by
      have h4 : U₀ (a (L.outgoing (.inr k) (τ, x))).2 = U₀ (y' k x) :=
        congrArg (fun q : ℝ × Y => U₀ q.2) (hL.outgoing (.inr k) (τ, x) hτ)
      ext1 q
      rw [h3, h4, h1]
      simp
    have h3 := hc.ext_of_regular hc' fun w hw =>
      h2 _ (hL.eqOn_outgoing (.inr k) (τ, w) ⟨trivial, hw⟩ hτ)
    refine (congrArg (· * (g k)⁻¹ ∈ _) h3).mpr ?_
    rw [mul_inv_cancel]
    exact one_mem _

variable [T2Space Y] [Nonempty Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {SN : ∀ j, (N j).Symmetry} {SN' : ∀ k, (N' k).Symmetry} {ρ : ι → ℕ} {ρ' : κ → ℕ}
  {ω : ℝ → ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ} {Q : Set (ℝ × Y)} {ε : ℝ}

/-- **The same closed three-orbifold in slices in two ways**: there are chain maps from the chains
of the first slices to those of the second ones and back whose composite is one, up to a boundary.
The two-form `ω 0` on the cylinder is that of the first slices far out and that of the second ones
near time zero.  It is the beginning of a path to the two-form of the first slices. -/
theorem IsDivision.exists_sum_mul_sub_one_mem_range_boundary (hy : IsDivision N F y m)
    (hy' : IsDivision N' F y' m') (hO : IsOpen O)
    (hS : ∀ j, (SN j).group = (N j).bundle.innerOver {x | y j x ∈ O})
    (hS' : ∀ k, (SN' k).group = (N' k).bundle.innerOver {x | y' k x ∈ O}) (hQ : IsCompact Q)
    (hω : T.cylinder.IsFormPath Q ω) (h0 : T.cylinder.IsOrientingForm (ω 0))
    (h1 : T.cylinder.IsOrientingForm (ω 1))
    (hω₀ : ∀ j p, 1 < |p.1| → (SN j).IsFormNear T.cylinder (Prod.map id (y j)) (ω 0) p)
    (hε : 0 < ε)
    (hω₀' : ∀ k p, |p.1| < ε → (SN' k).IsFormNear T.cylinder (Prod.map id (y' k)) (ω 0) p)
    (hω₁ : ∀ j p, (SN j).IsFormNear T.cylinder (Prod.map id (y j)) (ω 1) p) (hρ : Injective ρ)
    (hρ' : Injective ρ') :
    ∃ (c : OrbitEntries SN SN') (c' : OrbitEntries SN' SN),
      c.differentialRight ρ = c.differentialLeft ρ' ∧
        c'.differentialRight ρ' = c'.differentialLeft ρ ∧
          (fun s t => ∑ x, c s x * c' x t) - (fun s t => if s = t then 1 else 0) ∈
            (OrbitEntries.boundary ρ ρ).range := by
  have (j : ι) : Nonempty (SliceType.datum (N j)).Slice := inferInstanceAs (Nonempty (N j).Space)
  have (k : κ) : Nonempty (SliceType.datum (N' k)).Slice := inferInstanceAs (Nonempty (N' k).Space)
  -- the cylinder is cut at time zero
  let n : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y) := .ofSet (Ioo (-1) 1 ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ)
  have hn : F.cylinder.AgreesAlong F.cylinder.toMetricBundle n :=
    (MetricBundle.AgreesAlong.refl F.cylinder.toMetricBundle).of_eqOn (subset_univ _) fun _ _ => rfl
  have hnt : n.target = {z | |z.1| < 1} := Set.ext fun q => by simp [n, abs_lt]
  have ht := isTimed_refl F 2
  have hY := hy.hasIndexStep.prod
  obtain ⟨X, L, R, _, _, a, a₁, a₂, U, -, hX, hL, hR⟩ := ht.exists_middleCut (by norm_num) hY hy hy'
    (c := n) rfl hnt hn fun _ _ => rfl
  replace hX := hX.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.emptySum Empty ι).symm
  replace hL := hL.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.emptySum Empty κ).symm
  replace hR := hR.reindex (Equiv.emptySum Empty κ).symm (Equiv.sumEmpty ι Empty).symm
  -- the two-forms
  have hfi (j) {c : ℝ} {p : ℝ × (N j).Space} (hp : 1 < |p.1 + c|) :
      (SN j).IsFormNear T.cylinder (fun q => (q.1 + c, y j q.2)) (ω 0) p :=
    (hω₀ j (p.1 + c, p.2) hp).translate
  have hfn (k) {c : ℝ} {p : ℝ × (N' k).Space} (hp : ε⁻¹ < |c - p.1|) :
      (SN' k).IsFormNear T.cylinder (fun q => ((c - q.1)⁻¹, y' k q.2)) (ω 0) p := by
    have h2 := (inv_pos.2 hε).trans hp
    rw [inv_lt_comm₀ hε h2, ← abs_inv] at hp
    exact (hω₀' k _ hp).comp_inv h0 (sub_ne_zero.1 (abs_pos.1 h2)).symm
  obtain ⟨w, hw⟩ := hX.exists_orientingForm (S := SN) (S' := SN) h0
    (fun j => ⟨0, fun p hp => hfi j (c := -2) (lt_abs.2 (.inr (by linarith)))⟩)
    fun j => ⟨0, fun p hp => hfi j (lt_abs.2 (.inl (by linarith)))⟩
  obtain ⟨w', hw'⟩ := hX.exists_orientingForm (S := SN) (S' := SN) h1
    (fun j => ⟨0, fun p hp => (hω₁ j (p.1 + -2, p.2)).translate⟩)
    fun j => ⟨0, fun p hp => (hω₁ j (p.1 + 2, p.2)).translate⟩
  have h2 (t : ℝ) : (-1 - t)⁻¹ = -(1 + t)⁻¹ := by rw [← inv_neg, neg_add']
  obtain ⟨w₁, hw₁⟩ := hL.exists_orientingForm (S := SN) (S' := SN') h0
    (fun j => ⟨0, fun p hp => hfi j (c := -2) (lt_abs.2 (.inr (by linarith)))⟩)
    fun k => ⟨ε⁻¹, fun p hp => (hfn k (c := -1) (lt_abs.2 (.inr (by linarith)))).congr
      (.of_forall fun q => Prod.ext (h2 q.1) rfl)⟩
  obtain ⟨w₂, hw₂⟩ := hR.exists_orientingForm (S := SN') (S' := SN) h0
    (fun k => ⟨ε⁻¹, fun p hp => hfn k (lt_abs.2 (.inl (by linarith)))⟩)
    fun j => ⟨0, fun p hp => hfi j (lt_abs.2 (.inl (by linarith)))⟩
  -- the numbers
  obtain ⟨c, hc⟩ := Bordism.exists_isOrbitCount w hρ hρ
  obtain ⟨c₁, hc₁⟩ := Bordism.exists_isOrbitCount w₁ hρ hρ'
  obtain ⟨c₂, hc₂⟩ := Bordism.exists_isOrbitCount w₂ hρ' hρ
  have h2 := ht.sum_mul_sub_mem_range_boundary (by norm_num) hY hy hy' (c := n) rfl hnt hn
    (fun _ _ => rfl) hO (O' := O) (subset_univ _) (fun j => (hS j).le)
    (fun s x hs hx => ⟨(s, x), ⟨trivial, hx⟩, rfl⟩) (fun k => (hS' k).ge)
    (fun L a V hL g hg => exists_symmetry hy' hS hS' hL hg) h0 hL hR hX hw₁ hw₂ hw hc₁ hc₂ hc
  have h3 := hy.sub_mem_range_boundary h1 hω₁ zero_le_two hX hw'
    (hc.of_isFormPath hω hQ hX.isPositive hX.source_eq (hX.target_eq ▸ subset_univ Q) hw hw')
  refine ⟨c₁, c₂, hc₁.differentialRight_eq, hc₂.differentialRight_eq, ?_⟩
  have h4 := add_mem h2 h3
  rwa [sub_add_sub_cancel] at h4

end FurtherProofs.Orbifold
