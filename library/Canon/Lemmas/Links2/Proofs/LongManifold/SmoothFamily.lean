import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.Stabilisation
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support
import Canon.Published2.LongManifold.Cuts

/-!
# Smooth families of long manifolds in one Euclidean space

The proofs have long manifolds in one Euclidean space `ℝ^(r+1)`, whose coordinate `0` is the time,
with a field of any kind. Their smooth families over an extended simplex are families in the
official sense with a continuous field. For the fields of a tangential structure they are the
official structured families that lie in `ℝ^r × ℝ`, and the levels at which the proofs ask the time
to be regular are those to which it is officially transverse.

## Main results

* `Published2.Links.LongManifold.isSmoothLongFamily_iff`: smooth families with a field of any kind.
* `Published2.Links.LongManifold.isRegularAt_iff`: regular levels.
* `Published2.Links.LongManifold.bijOn_valueGraph`: smooth families with a tangential structure.
-/

open Canon.Bordism CobordismProgram CobordismProgram.Smoothing CobordismProgram.Submanifolds
open Filter HigherBord Set Topology

namespace Published2.Links.LongManifold

open Published2.LongManifold (IsTransverseAt)

variable {d l r : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))}

/-- A family of subsets of `ℝ^(r+1)` with a field of any kind is a smooth long family for the
proofs exactly when it is a smooth family of manifolds in the official sense, proper over all
times, its field is continuous and has admissible values, and all members are regular at the given
levels. -/
theorem isSmoothLongFamily_iff {B : Set ℝ} {v : ExtSimplex l → Member D} :
    IsSmoothLongFamily D d B v ↔ CobordismProgram.IsFamily d univ (pointSet v) ∧
      Continuous (fieldValue v) ∧
      (∀ p : familyGraph v,
        D.IsAdmissible (tangentSpan (carrier (v p.1.2)) p.1.1) (fieldValue v p)) ∧
      ∀ s, IsRegularAt B (v s) := by
  let T : EuclideanSpace ℝ (Fin (r + 1)) × ExtSimplex l ≃ₜ Total r 1 l :=
    ((splitCoords r).toHomeomorph.prodCongr (.refl _)).trans (.prodAssoc _ _ _)
  have hT : T ⁻¹' pointSet v = familyGraph v := by
    ext p
    exact iff_of_eq (congrArg (fun e ↦ (e, p.2) ∈ familyGraph v)
      ((splitCoords r).symm_apply_apply p.1))
  have hloc : LocallyCompactSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).isClosedEmbedding.locallyCompactSpace
  constructor
  · rintro ⟨⟨⟨hv, hvc⟩, hB⟩, hsm⟩
    refine ⟨⟨fun _ _ ↦ trivial, fun K _ hK ↦ ?_, fun x hx ↦
      isSubmersiveOnAt_of_isSmoothFamilyOn hsm hx⟩, hv.continuous_value, hv.isAdmissible, hB⟩
    have hK₂ : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    obtain ⟨R, hR⟩ := (hK.image (f := fun q ↦ ‖q.1‖) continuous_fst.norm).bddAbove
    refine ((hvc.isCompact_inter hv hK₂ hK₂.isClosed R).image T.continuous).of_isClosed_subset
      (IsClosed.inter ?_ (hK.isClosed.preimage continuous_snd)) ?_
    · rw [← T.isClosed_preimage, hT]
      exact isClosed_of_closure_subset fun p hp ↦ hv.isClosed p hp trivial
    · rintro x ⟨hx, hxK⟩
      obtain ⟨p, rfl⟩ := T.surjective x
      refine ⟨p, ⟨hT.subset hx, ⟨_, hxK, rfl⟩, fun i hi ↦ ?_⟩, rfl⟩
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
      exact (norm_le_pi_norm (T p).2.1 0).trans (hR ⟨_, hxK, rfl⟩)
  · rintro ⟨hM, hval, hadm, hB⟩
    have hproper : IsProperMap fun x : pointSet v ↦ x.1.2 :=
      isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK ↦ Subtype.isCompact_iff.2 <| by
        convert hM.isCompact_inter K (subset_univ _) hK using 1
        exact Subtype.image_preimage_coe (pointSet v) (Prod.snd ⁻¹' K)⟩
    have hcl : IsClosed (pointSet v) := by
      simpa using (isProperMap_of_comp_of_t2 continuous_subtype_val continuous_snd
        hproper).isClosedMap.isClosed_range
    have hsub : IsFibrewiseSubmanifold d (familyGraph v) := by
      convert (isFibrewiseSubmanifold_of_submersion hM.submersion).preimage_continuousLinearEquiv
        (splitCoords r) using 1
      exact hT.symm
    refine ⟨⟨⟨⟨fun _ ↦ subset_univ _, hsub, fun p hp _ ↦ ?_, hval, hadm⟩, fun s₀ R ↦ ?_⟩, hB⟩,
      isSmoothFamilyOn_of_submersion hM.submersion⟩
    · rw [← hT] at hp ⊢
      exact (hcl.preimage T.continuous).closure_subset hp
    · obtain ⟨K, hK, hKs⟩ := exists_compact_mem_nhds s₀
      obtain ⟨C, hC⟩ := ((hM.isCompact_inter _ (subset_univ _)
        ((isCompact_closedBall (0 : Fin 1 → ℝ) |R|).prod hK)).image
          (f := fun x : Total r 1 l ↦ ‖x.1‖) continuous_fst.norm).bddAbove
      refine ⟨C, eventually_of_mem hKs fun s hs e he hR i hi ↦ ?_⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h : i = 0 ↦ by simp [h] at hi
      have h2 : ‖(T (e, s)).2.1‖ ≤ |R| := (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2
        fun _ ↦ (hR 0 Nat.one_pos).trans (le_abs_self R)
      exact (norm_le_pi_norm (T (e, s)).1 i).trans
        (hC ⟨T (e, s), ⟨hT.superset he, by simpa using h2, hs⟩, rfl⟩)

/-- The time is regular at the levels in `B` on all members of a family exactly when it is
officially transverse to each of these levels, as a constant function of the parameter. The
official notion reads the tangent vectors of the members off the graph of a structure; here `G` is
any set that records them, for fields of any kind. -/
theorem isRegularAt_iff {v : ExtSimplex l → Member D} {X F : Type} {E : X → Type}
    {G : Set (GraphInf F E 1 l)}
    (hG : Prod.fst '' G = {z | ∃ s, ∃ e ∈ carrier (v s), ∃ w ∈ tangentSpan (carrier (v s)) e,
      z = (Total.toInf ((splitCoords r e).1, (splitCoords r e).2, s),
        (extendZero r (splitCoords r w).1, (splitCoords r w).2))}) (B : Set ℝ) :
    (∀ s, IsRegularAt B (v s)) ↔ ∀ b ∈ B, IsTransverseAt G fun _ ↦ b := by
  constructor
  · rintro h b hb z hz rfl
    obtain ⟨s, e, he, w, -, hzw⟩ := hG.subset ⟨z, hz, rfl⟩
    have he0 : graphTime z = e 0 := congrFun (congrArg (fun y ↦ y.1.2.1) hzw) 0
    obtain ⟨w', hw', h0⟩ := h s e he (he0 ▸ hb)
    obtain ⟨z', hz', hzw'⟩ := hG.superset ⟨s, e, he, w', hw', rfl⟩
    exact ⟨z', hz', (congrArg Prod.fst hzw').trans (congrArg Prod.fst hzw).symm,
      (congrFun (congrArg (fun y ↦ y.2.2) hzw') 0).trans_ne h0⟩
  · intro h s e he hb
    obtain ⟨z, hz, hzw⟩ := hG.superset ⟨s, e, he, 0, zero_mem _, rfl⟩
    obtain ⟨u, hu, huz, h0⟩ := h _ hb z hz (congrFun (congrArg (fun y ↦ y.1.2.1) hzw) 0)
    obtain ⟨s', e', he', w, hw, huw⟩ := hG.subset ⟨u, hu, rfl⟩
    have h1 := (congrArg Prod.fst huw).symm.trans (huz.trans (congrArg Prod.fst hzw))
    simp only [Total.toInf, Prod.ext_iff] at h1
    obtain ⟨h1, h2, rfl⟩ := h1
    obtain rfl : e' = e := (splitCoords r).injective (Prod.ext (extendZero_injective r h1) h2)
    exact ⟨w, hw, (congrFun (congrArg (fun y ↦ y.2.2) huw) 0).symm.trans_ne h0⟩

variable {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  {v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))}

/-- The graph of a tangential structure on a family records the tangent vectors of the members. -/
theorem fst_image_valueGraph (hv : Submanifolds.IsFamily (thetaKind θ _) d univ v) :
    Prod.fst '' valueGraph v = {z | ∃ s, ∃ e ∈ carrier (v s), ∃ w ∈ tangentSpan (carrier (v s)) e,
      z = (Total.toInf ((splitCoords r e).1, (splitCoords r e).2, s),
        (extendZero r (splitCoords r w).1, (splitCoords r w).2))} := by
  have hadm {s : ExtSimplex l} {e : EuclideanSpace ℝ (Fin (r + 1))}
      {y : X × (ℕ → EuclideanSpace ℝ (Fin (r + 1)))} (hy : v s e = some y) :
      e ∈ carrier (v s) ∧ IsThetaValue θ (tangentSpan (carrier (v s)) e) y := by
    have he : (e, s) ∈ familyGraph v := Option.isSome_iff_exists.2 ⟨y, hy⟩
    have h := hv.isAdmissible ⟨(e, s), he⟩
    rw [show fieldValue v ⟨(e, s), he⟩ = y from
      Option.some_injective _ ((some_fieldValue v _).trans hy)] at h
    exact ⟨he, h⟩
  ext z
  constructor
  · rintro ⟨_, ⟨e, s, y, w, hy, rfl⟩, rfl⟩
    obtain ⟨he, h⟩ := hadm hy
    exact ⟨s, e, he, _, h.2.1 ▸ Submodule.mem_map_of_mem (TangentialFibre.vec_mem w), rfl⟩
  · rintro ⟨s, e, he, w, hw, rfl⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 he
    rw [← (hadm hy).2.2.1] at hw
    obtain ⟨w, hw, rfl⟩ := hw
    exact ⟨_, ⟨e, s, y, (⟨w, hw⟩ : ↥(θ y.1).1), hy, rfl⟩, rfl⟩

/-- The smooth families of long manifolds with a tangential structure in the proofs, with the time
regular at the levels in `B`, are the official structured families that lie in `ℝ^r × ℝ`, are
proper over all times and have their time transverse to these levels: sending a family to the graph
of its structure is a bijection. -/
theorem bijOn_valueGraph (B : Set ℝ) : BijOn valueGraph
    {v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1)))) |
      IsSmoothLongFamily (thetaKind θ _) d B v}
    {G | IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d univ G ∧
      (∀ z ∈ G, ∀ i, r ≤ i → z.1.1.1 i = 0) ∧ ∀ b ∈ B, IsTransverseAt G fun _ ↦ b} := by
  refine ⟨fun v hv ↦ ⟨isStructuredFamily_valueGraph hv, ?_, ?_⟩,
    fun v hv v' hv' h ↦ valueGraph_inj hv.1.1.1 hv'.1.1.1 h, ?_⟩
  · rintro z ⟨e, s, y, w, -, rfl⟩ i hi
    exact dif_neg (Nat.not_lt.2 hi)
  · exact (isRegularAt_iff (fst_image_valueGraph hv.1.1.1) B).1 hv.1.2
  · rintro G ⟨hG, h0, hB⟩
    obtain ⟨M, f, hM, hf, rfl⟩ := hG.exists_isFamily_of_support isOpen_univ h0
    obtain ⟨v, hv, hvG⟩ := exists_valueGraph_eq hM hf
    exact ⟨v, ⟨⟨hv.1.1, (isRegularAt_iff (fst_image_valueGraph hv.1.1.1) B).2 (hvG ▸ hB)⟩, hv.2⟩,
      hvG⟩

end Published2.Links.LongManifold
