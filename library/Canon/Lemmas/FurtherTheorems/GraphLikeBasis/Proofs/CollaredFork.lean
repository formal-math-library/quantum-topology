/-
The edges of a fork along the collar, with the fork disc at their vertex.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CollaredGraph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkRim

/-!
# The collared graph of a fork disc

* `FurtherTheorems.GraphLikeBasis.exists_shadow_zero_eq`: the rim of the surface lies in the boundary
  surface.
* `FurtherTheorems.GraphLikeBasis.IsForkDisc.exists_isCollaredGraph`: the edges of a fork can be put
  along the collar, with the pushed fork disc as the disc of their vertex.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {S E : ExtendedSurface} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {G : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool}
  {κ : H.toBordismB.carrier → F × ℝ} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {ρ : F → ℝ} {c : ℝ → F} {B : Set F} {i₁ i₂ : Fin P.count}

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] in
/-- The rim of the surface is that of the boundary surface. -/
theorem exists_shadow_zero_eq [IsEmpty E.surface.carrier] (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) {x : F}
    (hx : ρ x = 0) : ∃ y ∈ levelZero H κ, shadow H κ 0 y = x := by
  obtain ⟨z, hz⟩ := hr.superset (show ((x, 0) : F × ℝ).2 ^ 2 ≤ ρ ((x, 0) : F × ℝ).1 by simp [hx])
  have h1 : z ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := by
    refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun h1 => ?_
    have h2 := (hint z).1 h1
    simp [hz, hx] at h2
  rw [H.toBordismB.boundary_eq] at h1
  rcases h1 with ⟨q, -, -⟩ | ⟨q, hq, rfl⟩
  · exact isEmptyElim q.2
  · have h2 : (Manifold.halfLineMk 0, q.2) = q :=
      Prod.ext (Manifold.halfLine_ext ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans
        hq.symm)) rfl
    exact ⟨q.2, by rw [levelZero, mem_ofPred_eq, h2, hz], by rw [shadow, h2, hz]⟩

variable [T2Space F]

/-- **The edges of a fork can be put along the collar**, with the fork disc, pushed off the rim, as
the disc of their vertex. -/
theorem IsForkDisc.exists_isCollaredGraph [IsEmpty E.surface.carrier]
    (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
    (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε δ β f G', ε < ε₀ ∧ IsRimPush H κ ρ ε δ β f ∧
      IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ (f '' B) G' ∧
      IsFlatPresentation G' o point P H κ := by
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  obtain ⟨δ₀, hδ₀, hG⟩ := hκ.exists_collaredGraph hf hr hint hi₁ hi₂
  obtain ⟨ε₁, hε₁, hpush⟩ := hB.exists_isRimPush hf hκ hρ hr h0 hd hlev
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (lt_min hε₀ hε₁) (lt_min hd hδ₀))
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hε'
  obtain ⟨⟨hεε₀, hεε₁⟩, hεd, hεδ₀⟩ := hε'
  have hδ := half_pos hε
  have hδε := half_lt_self hε
  obtain ⟨β, f, hp, hhom, hoff, hrim⟩ := hpush ε (ε / 2) hδ hδε hεε₁
  have hcol := H.toBordismB.isCollarMap_outCollar
  -- the points of small depth over the rim
  have hz : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε,
      (κ (H.toBordismB.outCollar (Manifold.halfLineMk r, y))).2 = 0 := fun y hy r hr' =>
    (hlev (Manifold.halfLineMk r, y) (by
      rw [Manifold.halfLineCoord_mk_of_nonneg hr'.1]; exact hr'.2.trans hεd)).2 hy
  have hend : ∀ {h : Fin nE × Bool} {i : Fin P.count},
      (G.halfEdges (G.ends h.1 !h.2)).card = 1 →
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
        (G.strip h.1 (if !h.2 then 1 else 0, 0), 0) → ∀ t ∈ Icc (-1 : ℝ) 1,
      P.interval i t ∈ levelZero H κ ∧ shadow H κ 0 (P.interval i t) ∈ stripEnd G (h.1, !h.2) :=
    fun {h i} hh hi t ht => by
      obtain ⟨s, hs, h1⟩ := hκ.exists_sign (h := (h.1, !h.2))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩) hi
      exact ⟨congrArg Prod.snd (h1 t ht), _, sign_mul_mem hs ht, (congrArg Prod.fst (h1 t ht)).symm⟩
  have hi : ∀ i, i = i₁ ∨ i = i₂ → ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ levelZero H κ ∧
      shadow H κ 0 (P.interval i t) ∈ c '' Icc (-1) 1 := by
    obtain ⟨a, b, ha, hab, hb, he₁, he₂⟩ := hB.ends
    rintro _ (rfl | rfl) t ht
    · exact (hend hf.left hi₁ t ht).imp_right fun h => image_mono (Icc_subset_Icc_right
        (hab.trans hb).le) (he₁ ▸ h)
    · exact (hend hf.right hi₂ t ht).imp_right fun h => image_mono (Icc_subset_Icc_left
        (ha.trans hab).le) (he₂ ▸ h)
  have hh₃ : ∀ x ∈ f '' B, x ∈ offFork G h₁ h₂ h₃ → x ∈ stripEnd G h₃ := fun x hx hx' =>
    hoff.subset ⟨hx, hx'⟩
  have he₃ : h₃.1 ≠ h₁.1 ∧ h₃.1 ≠ h₂.1 := ⟨hf.fst_ne.2.1.symm, hf.symm.fst_ne.2.1.symm⟩
  have hsub : stripEnd G h₃ ⊆ edgeStrip G h₃.1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, end_mem h₃.2 ht, rfl⟩
  refine ⟨ε, ε / 2, β, f, (hG (ε / 2) hδ (hδε.trans hεδ₀) (f '' B) hhom ?_ (fun i hi' => ?_) ?_
    (fun e h1 h2 h3 => disjoint_left.2 fun x hx hx' => ?_)
    fun v hv hv' => disjoint_left.2 fun x hx hx' => ?_).imp fun G' hG' => ⟨hεε₀, hp, hG'⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ≠ x
    · rw [hp.apply_eq_self x (hB.nonneg x hx) h]
      refine (hB.nonneg x hx).lt_of_ne fun h1 => ?_
      obtain ⟨y, hy, h2⟩ := exists_shadow_zero_eq hr hint h1.symm
      exact h y hy 0 ⟨le_rfl, hε⟩ h2
    · push Not at h
      obtain ⟨y, hy, r, hr', rfl⟩ := h
      have h1 := hp.depth_mem hr'
      have h2 := (hint (H.toBordismB.outCollar (Manifold.halfLineMk (β r), y))).1
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h2 => by
          have h3 := (hcol.mem_boundary_iff _).1 h2
          rw [Manifold.halfLineCoord_mk_of_nonneg (hδ.le.trans h1.1)] at h3
          exact (hδ.trans_le h1.1).ne' h3)
      rw [hz y hy _ ⟨hδ.le.trans h1.1, h1.2⟩, zero_pow two_ne_zero] at h2
      rwa [hp.apply_shadow y hy r hr']
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, hxq⟩, q, hq, rfl⟩
      have h1 := hp.le_depth x (hB.nonneg x hx) _ (hi i hi' q.2 hq.2).1 (ε / 2 * q.1)
        (mul_nonneg hδ.le hq.1.1) hxq.symm
      have h2 : q.1 = 1 := le_antisymm hq.1.2 (le_of_mul_le_mul_left (by rwa [mul_one]) hδ)
      exact ⟨q.2, hq.2, by rw [← h2]⟩
    · rintro _ ⟨t, ht, rfl⟩
      have h1 := (hrim _ (hi i hi' t ht).1).2 (hi i hi' t ht).2
      exact ⟨by simpa [collarStrip, productEnd] using h1, (1, t), ⟨by simp, ht⟩, rfl⟩
  · refine Subset.antisymm (fun x hx => hh₃ x hx.1 (Or.inr (mem_iUnion₂.2 ⟨h₃.1, he₃, hx.2⟩)))
      fun x hx => ⟨(hoff.superset hx).1, hsub hx⟩
  · exact disjoint_left.1 (disjoint_strip_strip G h3) hx'
      (hsub (hh₃ x hx (Or.inr (mem_iUnion₂.2 ⟨e, ⟨h1, h2⟩, hx'⟩))))
  · obtain ⟨t, ht, rfl⟩ := hh₃ x hx (Or.inl (mem_iUnion₂.2 ⟨v, ⟨hv, hv'⟩, hx'⟩))
    exact disjoint_left.1 (G.disjoint_disc _ _ hv') hx' (G.strip_end_mem_disc h₃.1 h₃.2 ht)

end FurtherTheorems.GraphLikeBasis
