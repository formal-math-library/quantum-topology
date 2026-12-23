import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Levels
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.TwistedHalfSmash
import Canon.Lemmas.FoundationalLemmas.IsometryColimitTopology

/-!
# The spheres move continuously with compact families of isometries

For a compact set `K` of linear isometries with `kV ≤ W` for `k ∈ K`, the map of the Thom space of
`W - kV` smashed with `S^V` to `S^W`, `((k, w), v) ↦ k v + w`, is continuous: it is the extension
to one-point compactifications of a proper map.

## Main results

* `FoundationalLemmas.SphereLSpectrum.continuous_moveSphere`: the continuity.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace FoundationalLemmas.SphereLSpectrum

open SphereLSpectrum (allLevels)

open CoordinateFree.IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

attribute [local instance] LinearIsometries.t2Space_linearIsometrySpace

variable (K : Set (LinearIsometrySpace U U)) (V W : allLevels U)

/-- The pairs `(k, w)` with `k ∈ K` and `w ∈ W` orthogonal to `kV`. -/
abbrev MoveThom : Type u :=
  {p
      : LinearIsometrySpace U U × W.1 // p.1 ∈ K ∧ (p.2 : U) ∈
          (mapIsometry p.1.toLinearIsometry V).1ᗮ}

variable {K V W}

/-- `((k, w), v) ↦ k v + w`. -/
def moveFun (hW : ∀ k ∈ K, (mapIsometry k.toLinearIsometry V).1 ≤ W.1)
    (z : MoveThom K V W × ↥V.1) : ↥W.1 :=
  ⟨z.1.1.1.toLinearIsometry z.2 + z.1.1.2,
    add_mem (hW _ z.1.2.1 (Submodule.mem_map_of_mem z.2.2)) z.1.1.2.2⟩

variable (hW : ∀ k ∈ K, (mapIsometry k.toLinearIsometry V).1 ≤ W.1)

/-- The moving map is continuous. -/
theorem continuous_moveFun : Continuous (moveFun hW) := by
  have : FiniteDimensional ℝ V.1 := V.2
  refine Continuous.subtype_mk ?_ _
  have h := (continuous_linearIsometrySpace_apply_norm (U' := U) V.1).comp
    (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_snd (X := MoveThom K V W) (Y := ↥V.1)))
  exact h.add (continuous_subtype_val.comp (continuous_snd.comp
    (continuous_subtype_val.comp continuous_fst)))

/-- The norm of `k v + w` bounds those of `v` and `w`. -/
theorem norm_le_norm_moveFun (z : MoveThom K V W × ↥V.1) :
    ‖z.2‖ ≤ ‖moveFun hW z‖ ∧ ‖z.1.1.2‖ ≤ ‖moveFun hW z‖ := by
  have ho : inner ℝ (z.1.1.1.toLinearIsometry (z.2 : U)) (z.1.1.2 : U) = 0 :=
    z.1.2.2 _ (Submodule.mem_map_of_mem z.2.2)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
  rw [LinearIsometry.norm_map] at h
  simp only [Submodule.coe_norm]
  change ‖(z.2 : U)‖ ≤ ‖z.1.1.1.toLinearIsometry (z.2 : U) + (z.1.1.2 : U)‖ ∧
    ‖(z.1.1.2 : U)‖ ≤ ‖z.1.1.1.toLinearIsometry (z.2 : U) + (z.1.1.2 : U)‖
  refine ⟨?_, ?_⟩ <;> nlinarith [norm_nonneg (z.2 : U), norm_nonneg (z.1.1.2 : U),
    norm_nonneg (z.1.1.1.toLinearIsometry (z.2 : U) + (z.1.1.2 : U))]

/-- Preimages of compact sets under the moving map are compact. -/
theorem isCompact_preimage_moveFun (hK : IsCompact K) {s : Set ↥W.1} (hs : IsCompact s) :
    IsCompact (moveFun hW ⁻¹' s) := by
  have : FiniteDimensional ℝ V.1 := V.2
  have : FiniteDimensional ℝ W.1 := W.2
  obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall (0 : ↥W.1)
  have hc : IsClosed {p : LinearIsometrySpace U U × ↥W.1 | p.1 ∈ K ∧
      (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ} := by
    have heq : {p : LinearIsometrySpace U U × ↥W.1 | p.1 ∈ K ∧
        (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ} = (Prod.fst ⁻¹' K) ∩
          ⋂ v : ↥V.1,
              {p : LinearIsometrySpace U U × ↥W.1 | inner ℝ (p.1.toLinearIsometry (v : U))
                  (p.2 : U) = 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Submodule.mem_orthogonal]
      refine and_congr_right fun _ => ⟨fun h v => h _ ⟨v, v.2, rfl⟩, ?_⟩
      rintro h _ ⟨v, hv, rfl⟩
      exact h ⟨v, hv⟩
    rw [heq]
    refine (hK.isClosed.preimage continuous_fst).inter (isClosed_iInter fun v => isClosed_eq ?_
      continuous_const)
    exact Continuous.inner ((continuous_linearIsometrySpace_apply_norm (U' := U) V.1).comp
      (continuous_fst.prodMk continuous_const)) (continuous_subtype_val.comp continuous_snd)
  have he : IsClosedEmbedding fun z : MoveThom K V W × ↥V.1 => (z.1.1, z.2) :=
    hc.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
  have hbox : IsCompact ((fun z : MoveThom K V W × ↥V.1 => (z.1.1, z.2)) ⁻¹'
      ((K ×ˢ Metric.closedBall (0 : ↥W.1) r) ×ˢ Metric.closedBall (0 : ↥V.1) r)) :=
    he.isCompact_preimage ((hK.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _))
  refine hbox.of_isClosed_subset (hs.isClosed.preimage (continuous_moveFun hW)) fun z hz => ?_
  have hm : ‖moveFun hW z‖ ≤ r := mem_closedBall_zero_iff.1 (hr hz)
  exact ⟨⟨z.1.2.1, mem_closedBall_zero_iff.2 ((norm_le_norm_moveFun hW z).2.trans hm)⟩,
    mem_closedBall_zero_iff.2 ((norm_le_norm_moveFun hW z).1.trans hm)⟩

/-- `((k, w), v) ↦ k v + w` on the one-point compactifications, the base points to the base
point. -/
def moveSphere (q : OnePoint (MoveThom K V W) × OnePoint ↥V.1) : OnePoint ↥W.1 :=
  q.1.elim ∞ fun z => q.2.elim ∞ fun v => OnePoint.some (moveFun hW (z, v))

/-- The spheres move continuously. -/
theorem continuous_moveSphere (hK : IsCompact K) : Continuous (moveSphere hW) := by
  have : FiniteDimensional ℝ W.1 := W.2
  have hmap : Continuous (OnePoint.map (moveFun hW)) := by
    refine OnePoint.continuous_map (continuous_moveFun hW) ?_
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    refine (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs => ?_
    exact ⟨_, isCompact_preimage_moveFun hW hK hs, fun z hz => hz⟩
  refine ((hmap.comp SpectrumGenerators.continuous_onePointSmash)).congr fun q => ?_
  obtain ⟨z, v⟩ := q
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => induction v using OnePoint.rec <;> rfl

end FoundationalLemmas.SphereLSpectrum
