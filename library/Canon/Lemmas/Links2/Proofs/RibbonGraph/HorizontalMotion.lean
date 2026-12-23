import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Straighten
import Canon.Lemmas.RibbonGraph.Surface.SpaceMapFamily
import Canon.Published2.AmbientIsotopy.Family

/-!
# Horizontal motions and level-preserving ambient isotopies

The proofs about ribbon diagrams over an oriented surface `M` use motions of `M × ℝ`: smooth
families of maps that start at the identity, keep the height and the orientation, are injective and
rest outside a compact set.  These are the ambient isotopies of `M × ℝ` with compact support that
preserve the levels of the height.

## Main results

* `Published2.Links.RibbonGraph.exists_stage_eq_of_injective`: a family of injective immersions with
  compact support is an ambient isotopy.
* `Published2.Links.RibbonGraph.isHorizontalMotion_iff`
-/

open Set Function RibbonGraphB
open scoped Manifold ContDiff Topology

namespace Published2.Links.RibbonGraph

/-- A smooth family of injective immersions of a manifold without boundary into itself that starts
at the identity and rests outside a compact set is the family of the stages of an ambient
isotopy. -/
theorem exists_stage_eq_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] {F : ℝ → N → N} {K : Set N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × N => F p.1 p.2) (h0 : ∀ x, F 0 x = x)
    (hK : IsCompact K) (hfix : ∀ t, ∀ x ∉ K, F t x = x) (hinj : ∀ t, Injective (F t))
    (hd : ∀ t x, Injective (mfderiv I I (F t) x)) :
    ∃ Φ : AmbientIsotopy I N, ∀ t x, Φ.stage t x = F t x := by
  let g : ℝ × N → ℝ × N := fun p => (p.1, F p.1 p.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ g := contMDiff_fst.prodMk hF
  have hgl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ g := fun p =>
    _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hg q)
      (_root_.Manifold.bijective_mfderiv_of_injective
        ((_root_.Manifold.injective_mfderiv_iff_of_fst_eq
          (hg.mdifferentiable (by simp) p) fun _ => rfl).2 (hd p.1 p.2)))
  have hFs : ∀ t, ContMDiff I I ∞ (F t) := fun t =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hl : ∀ t, IsLocalDiffeomorph I I ∞ (F t) := fun t x =>
    _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hFs t q)
      (_root_.Manifold.bijective_mfderiv_of_injective (hd t x))
  -- the times at which a point is a value form an open and closed set
  have hs : ∀ t, Surjective (F t) := by
    intro t x
    have hopen : IsOpen {s | ∃ y, F s y = x} := by
      have h : {s | ∃ y, F s y = x} = (fun s => (s, x)) ⁻¹' range g := by
        ext s
        exact ⟨fun ⟨y, hy⟩ => ⟨(s, y), Prod.ext rfl hy⟩, fun ⟨q, hq⟩ =>
          ⟨q.2, (congrArg (fun a => F a q.2) (congrArg Prod.fst hq).symm).trans
            (congrArg Prod.snd hq)⟩⟩
      rw [h]
      exact hgl.isOpen_range.preimage (by fun_prop)
    have hclosed : IsClosed {s | ∃ y, F s y = x} := by
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have h : {s | ∃ y, F s y = x} = {s | F s x = x} ∪
          Prod.fst '' {p : ℝ × K | F p.1 p.2 = x} := by
        ext s
        constructor
        · rintro ⟨y, hy⟩
          by_cases hyK : y ∈ K
          · exact .inr ⟨(s, ⟨y, hyK⟩), hy, rfl⟩
          · refine .inl ?_
            have : y = x := (hfix s y hyK).symm.trans hy
            rwa [this] at hy
        · rintro (h | ⟨p, hp, rfl⟩)
          exacts [⟨x, h⟩, ⟨p.2, hp⟩]
      rw [h]
      exact (isClosed_eq (hF.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const).union (isClosedMap_fst_of_compactSpace _ (isClosed_eq
          (hF.continuous.comp (continuous_id.prodMap continuous_subtype_val)) continuous_const))
    exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, x, h0 x⟩).superset (mem_univ t)
  obtain ⟨Φ, hΦ⟩ := AmbientIsotopy.exists_stage_eq
    (fun t => (hl t).diffeomorphOfBijective ⟨hinj t, hs t⟩) hF h0
  exact ⟨Φ, fun t x => by rw [hΦ]; rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The differential of a map of `M × ℝ` followed by the reflection of the heights. -/
theorem spaceMapDeriv_reflect (Θ : M × ℝ → M × ℝ) (q : M × ℝ) (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv (fun y => ((Θ y).1, -(Θ y).2)) q v =
      ((spaceMapDeriv Θ q v).1, (spaceMapDeriv Θ q v).2.1, -(spaceMapDeriv Θ q v).2.2) :=
  Prod.ext rfl (Prod.ext rfl (congrArg (fun L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ => L ((v.1, v.2.1), v.2.2))
    (mfderiv_neg (f := fun y => (Θ y).2) (x := q))))

/-- The determinant of the images of the basis vectors under the differential of a map of
`M × ℝ`. -/
noncomputable def spaceDet (Θ : M × ℝ → M × ℝ) (q : M × ℝ) : ℝ :=
  det3 (spaceMapDeriv Θ q (1, 0, 0)) (spaceMapDeriv Θ q (0, 1, 0)) (spaceMapDeriv Θ q (0, 0, 1))

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- Reflecting the heights changes the sign of the determinant. -/
theorem spaceDet_reflect (Θ : M × ℝ → M × ℝ) (q : M × ℝ) :
    spaceDet (fun y => ((Θ y).1, -(Θ y).2)) q = -spaceDet Θ q := by
  simp only [spaceDet, spaceMapDeriv_reflect, det3]
  ring

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The determinant of a diffeomorphism does not vanish. -/
theorem spaceDet_ne_zero
    (e : (M × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)⟯ (M × ℝ)) (q : M × ℝ) :
    spaceDet e q ≠ 0 := by
  have h : ∀ v, spaceMapCLM e.symm (e q) (spaceMapDeriv e q v) = v := fun v => by
    refine (spaceMapDeriv_comp (e.symm.mdifferentiable (by simp) _)
      (e.mdifferentiable (by simp) _) v).symm.trans ?_
    simp only [e.symm_apply_apply, spaceMapDeriv_id]
  intro h0
  have h1 := det3_map (spaceMapCLM e.symm (e q)) (spaceMapDeriv e q (1, 0, 0))
    (spaceMapDeriv e q (0, 1, 0)) (spaceMapDeriv e q (0, 0, 1))
  rw [h, h, h, show det3 (spaceMapDeriv e q (1, 0, 0)) (spaceMapDeriv e q (0, 1, 0))
    (spaceMapDeriv e q (0, 0, 1)) = 0 from h0] at h1
  simp [det3] at h1

/-- Every stage of an ambient isotopy of `M × ℝ`, for an oriented surface `M`, keeps the
orientation. -/
theorem spaceDet_stage_pos (Φ : AmbientIsotopy (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M × ℝ)) (t : ℝ)
    (x : M × ℝ) : 0 < spaceDet (Φ.stage t) x := by
  have hopen : ∀ G : ℝ → M × ℝ → M × ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) →
      IsOpen {s | 0 < spaceDet (G s) x} := fun G hG => isOpen_iff_mem_nhds.2 fun s hs =>
    (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually
      (eventually_det3_spaceMapDeriv_pos isOpen_univ hG.contMDiffOn (z₀ := (s, x)) (mem_univ _) hs)
  have hneg := hopen (fun s y => ((Φ.stage s y).1, -(Φ.stage s y).2))
    (Φ.contMDiff_stage.fst.prodMk Φ.contMDiff_stage.snd.neg)
  have h : IsClopen {s | 0 < spaceDet (Φ.stage s) x} := by
    refine ⟨⟨?_⟩, hopen _ Φ.contMDiff_stage⟩
    convert hneg using 1
    ext s
    simp only [spaceDet_reflect, mem_compl_iff, mem_ofPred_eq, not_lt, Left.neg_pos_iff]
    exact ⟨fun h => lt_of_le_of_ne h (spaceDet_ne_zero _ _), le_of_lt⟩
  refine (h.eq_univ ⟨0, ?_⟩).superset (mem_univ t)
  show 0 < spaceDet (Φ.stage 0) x
  rw [Φ.stage_zero]
  show 0 < spaceDet (fun y : M × ℝ => y) x
  simp [spaceDet, spaceMapDeriv_id, det3]

/-- **Horizontal motions.**  Let `M` be a smooth surface with an oriented atlas.  A family of maps
of `M × ℝ` is a horizontal motion supported in `K` exactly when `K` is compact and the family
consists of the stages of an ambient isotopy that preserves the levels of the height and rests
outside `K`. -/
theorem isHorizontalMotion_iff [T2Space M] {F : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)} :
    IsHorizontalMotion F K ↔ IsCompact K ∧
      ∃ Φ : AmbientIsotopy (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M × ℝ), Φ.PreservesLevels Prod.snd ∧
        (∀ t, ∀ x ∉ K, Φ.stage t x = x) ∧ ∀ t, ⇑(Φ.stage t) = F t := by
  constructor
  · intro h
    obtain ⟨Φ, hΦ⟩ := exists_stage_eq_of_injective h.contMDiff h.zero h.isCompact h.eq_self
      h.injective fun t x => (bijective_mfderiv_of_det3_pos
        ((h.contMDiff_apply t).mdifferentiable (by simp) x) (h.det3_pos t x)).1
    exact ⟨h.isCompact, Φ, fun t x => (congrArg Prod.snd (hΦ t x)).trans (h.snd_eq t x),
      fun t x hx => (hΦ t x).trans (h.eq_self t x hx), fun t => funext (hΦ t)⟩
  · rintro ⟨hK, Φ, hΦ, hfix, hF⟩
    obtain rfl : (fun t => ⇑(Φ.stage t)) = F := funext hF
    exact
      { contMDiff := Φ.contMDiff_stage
        zero := fun x => by rw [Φ.stage_zero]; rfl
        isCompact := hK
        eq_self := hfix
        snd_eq := hΦ
        injective := fun t => (Φ.stage t).injective
        det3_pos := spaceDet_stage_pos Φ }

end Published2.Links.RibbonGraph
