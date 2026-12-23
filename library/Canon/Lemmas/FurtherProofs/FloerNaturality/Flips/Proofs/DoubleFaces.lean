/-
The faces of a double.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CompleteSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemChains
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Doubles

/-!
# The faces of a double

The half of a double without the basepoint is a face: circles off a disc about the basepoint have
copies there, and surgery on the copies of a complete system gives the surface back.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsCompleteSystem.killed`: potentials of local cocycles;
* `FurtherProofs.FloerNaturality.IsDouble.isFace`: the face.
-/

noncomputable section

open Set Function Metric Topology Canon FloerAnalysis FundamentalGroup Sutured.Slides
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F D : BasedSurface} {G : Type} [Group G]

/-- Maps which are embeddings near two circles keep their transversality. -/
theorem isTransverse_image {γ δ : SimpleClosedCurve (𝓡 2) F} {γ' δ' : SimpleClosedCurve (𝓡 2) D}
    {u : F → D} (hu : ∀ x ∈ γ.range ∪ δ.range, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ u x)
    (hui : InjOn u (γ.range ∪ δ.range)) (hγ : ∀ t, γ' t = u (γ t)) (hδ : ∀ t, δ' t = u (δ t))
    (ht : γ.IsTransverse δ) : γ'.IsTransverse δ' := by
  intro s t hst
  have he : γ s = δ t := hui (.inl ⟨s, rfl⟩) (.inr ⟨t, rfl⟩) (by rw [← hγ, ← hδ, hst])
  have hv : ∀ {c : SimpleClosedCurve (𝓡 2) F} {c' : SimpleClosedCurve (𝓡 2) D},
      (∀ t, c' t = u (c t)) → ∀ t, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ u (c t) →
        c'.velocity t = mfderiv (𝓡 2) (𝓡 2) u (c t) (c.velocity t) := fun {c c'} hc t hl => by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c'.toFun t (1 : ℝ) = _
    rw [show c'.toFun = u ∘ c.toFun from funext hc, mfderiv_comp t (hl.mdifferentiableAt (by simp))
      (c.contMDiff_toFun.mdifferentiableAt (by simp))]
    rfl
  have hl := hu _ (.inl ⟨s, rfl⟩)
  rw [hv hγ s hl, hv hδ t (he ▸ hl), show δ t = γ s from he.symm]
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) u (γ s)
  change Submodule.span ℝ {L (γ.velocity s), L (δ.velocity t)} = ⊤
  rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image, ht s t he,
    Submodule.map_top]
  exact LinearMap.range_eq_top.2 (hl.mfderivToContinuousLinearEquiv (by simp)).surjective

/-- A local cocycle off the basepoint with potentials on a complete system has one on every circle
that bounds in the handlebody. -/
theorem Body.IsCompleteSystem.killed {X : Body F} {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    (ha : X.IsCompleteSystem a) {φ : F → F → G} (hφ : F.IsCocycle φ)
    (hk : ∀ i, Killed φ (a i).range) {γ : SimpleClosedCurve (𝓡 2) F} (hγ : F.point ∉ γ.range)
    (hX : X.Bounds γ) : Killed φ γ.range := by
  obtain ⟨S, _, _, _, _, _, ⟨Φ⟩⟩ := F.exists_complexStructure
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  choose c hcs hc using fun i => exists_circle_of_curve Φ (a i)
  have hpre : ∀ i, Φ.toHomeomorph ⁻¹' (a i).range = range (c i) := fun i =>
    hc i ▸ preimage_image_eq (range (c i)) Φ.injective
  have hsys := ha.isOfSystem.isSystem Φ.symm hcs fun i => by
    rw [← hc i, image_image]
    simp
  have hw : Φ.symm F.point ∉ ⋃ i, range (c i) := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hsys.disjoint_avoid i) hi rfl
  have hS := (ha.isOfType.of_homeomorph Φ.toHomeomorph.symm).nonempty_homeomorph_standard
  have h1 : IsKilledBy (fun i => range (c i)) (Φ.toHomeomorph ⁻¹' γ.range) := by
    simpa only [hpre] using (ha.isOfSystem.isKilledBy hX).preimage Φ.toHomeomorph
  have h2 := FloerTheory.BorderedSides.isKilledBy_compl_singleton hS hcs hsys.disjoint
    ⟨⟨_, hw⟩, hsys.isPreconnected_compl⟩ hw h1
  let e : ({F.point}ᶜ : Set F) ≃ₜ ({Φ.symm F.point}ᶜ : Set S) := Φ.symm.toHomeomorph.subtype
    fun x => not_congr (Φ.symm.toEquiv.apply_eq_iff_eq (x := x) (y := F.point)).symm
  have he : ∀ A : Set F, e ⁻¹' (Subtype.val ⁻¹' (Φ.toHomeomorph ⁻¹' A)) = Subtype.val ⁻¹' A :=
    fun A => Set.ext fun x => iff_of_eq (congrArg (· ∈ A) (Φ.apply_symm_apply x.1))
  have h3 := h2.preimage e G _ hφ fun i => by
    dsimp only
    rw [← hpre, he, killed_preimage_val_iff (subset_compl_singleton_iff.2 (ha.isOfSystem.2.1 i))]
    exact hk i
  rwa [he, killed_preimage_val_iff (subset_compl_singleton_iff.2 hγ)] at h3

/-- **Copies of circles that bound.** A local cocycle of the double with potentials on the copies
of a complete system has one on the copy of every circle that bounds in the handlebody. -/
theorem IsHalf.killed {q : D → F} (hq : Continuous q) {A : Set D}
    {d : EuclideanSpace ℝ (Fin 2) → F} {r s : ℝ} {u : F → D} (hu : IsHalf q A d r u)
    (hd : IsOpenEmbedding d) (hrs : r ≤ s)
    (hw : F.point ∈ d '' ball 0 s) (hw' : D.point ∉ u '' (d '' ball 0 s)ᶜ) {X : Body F} {n : ℕ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : X.IsCompleteSystem a)
    (had : ∀ i, Disjoint (a i).range (d '' ball 0 s)) {ψ : D → D → G} (hψ : D.IsCocycle ψ)
    (hk : ∀ i, Killed ψ (u '' (a i).range)) {γ : SimpleClosedCurve (𝓡 2) F}
    (hγ : Disjoint γ.range (d '' ball 0 s)) (hX : X.Bounds γ) : Killed ψ (u '' γ.range) := by
  obtain ⟨w, hw, hdw⟩ := hw
  obtain ⟨ρ, hρc, hρ, hρd⟩ := exists_radialRetraction hd hw
  have hρs : ∀ x ≠ F.point, ρ x ∉ d '' ball 0 s := fun x hx => by
    by_cases h : x ∈ d '' ball 0 s
    · obtain ⟨y, hy, hyx⟩ := hρd x h (hdw ▸ hx)
      rw [← hyx]
      rintro ⟨z, hz, hzy⟩
      rw [hd.injective hzy] at hz
      exact (mem_ball.1 hz).ne hy
    · rwa [hρ x h]
  have hsub : (d '' ball 0 s)ᶜ ⊆ (d '' ball 0 r)ᶜ :=
    compl_subset_compl.2 (image_mono (ball_subset_ball hrs))
  have huρ : ContinuousOn (u ∘ ρ) {F.point}ᶜ :=
    (hu.continuousOn.mono hsub).comp (hdw ▸ hρc) hρs
  have hφ : F.IsCocycle fun x y => ψ (u (ρ x)) (u (ρ y)) := isLocalCocycle_comap hψ
    (g := fun x : ({F.point}ᶜ : Set F) => (⟨u (ρ x), fun h => hw' ⟨_, hρs _ x.2, h⟩⟩ :
      ({D.point}ᶜ : Set D))) (huρ.domRestrict.subtype_mk _)
  have hpt : ∀ {S : Set F}, Disjoint S (d '' ball 0 s) → F.point ∉ S := fun hS h =>
    disjoint_left.1 hS h ⟨w, hw, hdw⟩
  have hkφ : ∀ i, Killed (fun x y => ψ (u (ρ x)) (u (ρ y))) (a i).range := fun i => by
    obtain ⟨m, hm⟩ := hk i
    have hx' : ∀ x ∈ (a i).range, ρ x = x := fun x hx => hρ x (disjoint_left.1 (had i) hx)
    refine ⟨m ∘ u, fun x hx => ?_⟩
    have h1 := ((hu.continuousOn x (hsub (disjoint_left.1 (had i) hx))).mono (fun y hy =>
      hsub (disjoint_left.1 (had i) hy))).tendsto_nhdsWithin (mapsTo_image u (a i).range)
    filter_upwards [h1.eventually (hm _ ⟨x, hx, rfl⟩), self_mem_nhdsWithin] with y h2 hy
    rwa [hx' x hx, hx' y hy]
  obtain ⟨m, hm⟩ := ha.killed hφ hkφ (hpt hγ) hX
  refine ⟨m ∘ q, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ∀ x ∈ γ.range, q (u x) = x ∧ ρ x = x := fun x hx =>
    ⟨hu.apply_eq x (hsub (disjoint_left.1 hγ hx)), hρ x (disjoint_left.1 hγ hx)⟩
  have h1 : Filter.Tendsto q (𝓝[u '' γ.range] u x) (𝓝[γ.range] x) := by
    have := hq.continuousWithinAt.tendsto_nhdsWithin (s := u '' γ.range) (x := u x)
      (t := γ.range) (by
        rintro _ ⟨y, hy, rfl⟩
        rwa [(hx' y hy).1])
    rwa [(hx' x hx).1] at this
  filter_upwards [h1.eventually (hm x hx), self_mem_nhdsWithin] with _ h2 ⟨y, hy, hyu⟩
  subst hyu
  rw [(hx' y hy).1, (hx' y hy).2, (hx' x hx).2] at h2
  rwa [comp_apply, comp_apply, (hx' x hx).1, (hx' y hy).1]


/-- **The first face of a double.** -/
theorem IsDouble.isFace {p q : C(D, F)} {A B : Set D} {d : EuclideanSpace ℝ (Fin 2) → F} {r s t : ℝ}
    {u v : F → D} (h : IsDouble p q A B d r s u v) (hst : s ≤ t) (hw : F.point ∈ d '' ball 0 t)
    {O : Set F} (hO : O ⊆ (d '' ball 0 t)ᶜ) {U : Body D} (hU : U ≤ (mapOfEq q h.map_point.2).ker)
    (hdual : ∀ {S : Set F}, IsCompact S → S ⊆ O → IsConnected Sᶜ →
      ∀ {γ : SimpleClosedCurve (𝓡 2) F}, γ.range ⊆ S → ∀ {γ' : SimpleClosedCurve (𝓡 2) D},
        (∀ t, γ' t = u (γ t)) → ∀ {s : ℝ}, γ s ∉ closure (S \ γ.range) →
          ∃ δ : SimpleClosedCurve (𝓡 2) D, D.point ∉ δ.range ∧ U.Bounds δ ∧ γ'.IsTransverse δ ∧
            δ.range ∩ u '' S = {γ' s}) :
    IsFace O u (mapOfEq p h.map_point.1) (mapOfEq q h.map_point.2) U := by
  have hOs : O ⊆ (d '' ball 0 s)ᶜ :=
    hO.trans (compl_subset_compl.2 (image_mono (ball_subset_ball hst)))
  have hl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ u x := fun x hx =>
    h.left.isLocalDiffeomorphAt x (h.notMem_ball (hOs hx)).1
  have hcopy : ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ O →
      ∃ γ' : SimpleClosedCurve (𝓡 2) D, ∀ t, γ' t = u (γ t) := fun γ hγ =>
    exists_curve_image (fun x hx => hl x (hγ hx)) (h.injOn.mono (hγ.trans hOs))
  have hpt : ∀ x ∈ O, u x ≠ D.point := fun x hx =>
    h.apply_point ▸ h.ne (hOs hx) (h.notMem_ball h.point_notMem_ball).2
  refine ⟨h.injOn.mono hOs, fun ⟨x, hx, hxw⟩ => hpt x hx hxw, hcopy,
    fun hγ hδ hγ' hδ' ht => isTransverse_image (fun x hx => hl x (union_subset hγ hδ hx))
      (h.injOn.mono ((union_subset hγ hδ).trans hOs)) hγ' hδ' ht, fun hS hSO hc =>
        h.isConnected_compl h.isOpenEmbedding h.pos h.left hS.isClosed
          (disjoint_left.2 fun x hx => (h.notMem_ball (hOs (hSO hx))).1) hc, hU, hdual, ?_, ?_⟩
  · intro X n a ha haO G _ ψ hψ hk γ hγ hX
    have hOt : ∀ {S : Set F}, S ⊆ O → Disjoint S (d '' ball 0 t) := fun hS =>
      disjoint_left.2 fun x hx => hO (hS hx)
    refine h.left.killed h.continuous h.isOpenEmbedding (h.lt.le.trans hst) hw ?_ ha
      (fun i => hOt (haO i)) hψ hk (hOt hγ) hX
    rintro ⟨x, hx, hxw⟩
    refine h.ne (fun h' => hx (image_mono (ball_subset_ball hst) h'))
      (h.notMem_ball h.point_notMem_ball).2 (hxw.trans h.apply_point.symm)
  · intro X _ n a ha haO
    refine h.exists_tower ha (fun i => (haO i).trans hOs) ?_
    rintro K ⟨i, hi⟩
    obtain ⟨γ, hγ⟩ := hcopy (a i) (haO i)
    have hγr : γ.range = K.curve.range :=
      ((congrArg range (funext hγ)).trans (range_comp u (a i).toFun)).trans hi
    have hcl : IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin n)), (a j).range) :=
      (toFinite _).isClosed_biUnion fun j _ => (a j).isCompact_range.isClosed
    have hi0 : a i 0 ∉ closure ((⋃ j, (a j).range) \ (a i).range) := fun h' => by
      obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 (closure_minimal (fun x hx => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx.1
        exact mem_iUnion₂.2 ⟨j, fun h => hx.2 (h ▸ hj), hj⟩) hcl h')
      exact disjoint_left.1 (ha.isOfSystem.1 hj) hj' ⟨0, rfl⟩
    obtain ⟨δ, hδ, hδU, hδt, hδS⟩ := hdual (isCompact_iUnion fun j => (a j).isCompact_range)
      (iUnion_subset haO) ha.isOfSystem.2.2.1 (subset_iUnion (fun j => (a j).range) i) hγ hi0
    have hsub : ∀ {j x}, x ∈ δ.range → x ∈ u '' (a j).range → x = γ 0 := fun {j x} hx hx' =>
      hδS.le ⟨hx, image_mono (subset_iUnion (fun j => (a j).range) j) hx'⟩
    refine ⟨⟨δ, hδ, hδt.of_range_eq hγr.symm rfl, γ 0, ?_⟩, fun j hj => ?_, hδU.mono hU⟩
    · rw [← hγr]
      refine Subset.antisymm (fun x hx => hsub hx.2 (j := i) ?_) (singleton_subset_iff.2
        ⟨⟨0, rfl⟩, (hδS.ge rfl).1⟩)
      exact hi.ge (hγr.le hx.1)
    · refine disjoint_left.2 fun x hx hx' => hj ?_
      obtain rfl := hsub hx hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      rw [hγ] at hyx
      have h1 := h.injOn (hOs (haO j hy)) (hOs (haO i ⟨0, rfl⟩)) hyx
      obtain rfl : j = i := by_contra fun hji =>
        disjoint_left.1 (ha.isOfSystem.1 hji) hy ⟨0, h1.symm⟩
      exact hi

end FurtherProofs.FloerNaturality

end
