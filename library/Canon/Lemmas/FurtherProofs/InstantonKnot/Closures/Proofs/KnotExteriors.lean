/-
Two exteriors of one knot with meridional sutures are diffeomorphic.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TubeExterior
import Canon.Sutured.KnotExterior

/-!
# The exteriors of a knot

The exterior of a knot with two meridional sutures is unique: tubes are unique up to twists, which
keep the meridians, and the sutures with their collars are matched by an isotopy of the boundary
torus, which extends to the manifold.

## Main results

* `InstantonKnot.exists_isSuturedDiffeo`: two exteriors of one knot are diffeomorphic as sutured
  manifolds, by a diffeomorphism of the manifold that fixes the knot and is homotopic to the
  identity off it.
* `InstantonKnot.exists_isSuturedDiffeo_of_range_eq`: for exteriors with one image it also fixes
  what is farther from the knot.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {K : Knot.Link (𝓡 3) Z 1} {γ : Sutured.SuturedManifold o} {γ' : Sutured.SuturedManifold o'}
  {j : M → Z} {j' : M' → Z}

/-- **The exterior of a tube with two meridional sutures is unique**, up to a diffeomorphism of the
manifold that fixes the knot and, for a given `r` above one, the exterior of the tube of radius
`r`. -/
theorem IsTubeExterior.exists_isSuturedDiffeo {T : Knot.Tube K} (hT : IsTubeExterior γ T j oZ)
    (hT' : IsTubeExterior γ' T j' oZ) {r : ℝ} (hr : 1 < r) :
    ∃ (μ : M ≃ₜ M') (e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli) (Ξ : Z ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z),
      IsSuturedDiffeo γ γ' μ e ∧ (∀ o : Manifold.Orientation (𝓡 3) Z, o.Preserves o Ξ) ∧
        (∀ t, Ξ (K 0 t) = K 0 t) ∧ (∀ x, j' (μ x) = Ξ (j x)) ∧
          ∀ x, (∀ t w, ‖w‖ < r → x ≠ T 0 (t, w)) → Ξ x = x := by
  obtain ⟨c, a, hc, hcj⟩ := hT.exists_isMeridianPair
  obtain ⟨c', a', hc', hcj'⟩ := hT'.exists_isMeridianPair
  obtain ⟨g, hg, hgP, hgQ, e, σ, hσ, hge⟩ := hc.exists_match hc'
  obtain ⟨Ξ, hoΞ, hΞ, hex, hK, hΞr⟩ := exists_diffeomorph_of_torus T hg hr
  have hr : range (Ξ ∘ j) = range j' := by
    rw [hT'.range_eq, range_comp, hT.range_eq]
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hex x).2 hx
    · exact ⟨Ξ.symm x, (hex _).1 (by rwa [Ξ.apply_symm_apply]), Ξ.apply_symm_apply x⟩
  let μ : M ≃ₜ M' := (Ξ.toHomeomorph.isEmbedding.comp hT.isEmbedding).toHomeomorph.trans
    ((Homeomorph.setCongr hr).trans hT'.isEmbedding.toHomeomorph.symm)
  have hμ (x : M) : j' (μ x) = Ξ (j x) :=
    congrArg Subtype.val (hT'.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hj' := hT'.isEmbedding.injective
  -- smoothness and orientation
  have hsm : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ := Manifold.contMDiff_of_comp_immersion hT'.contMDiff
    (fun x => (bijective_mfderiv_of_preserves hT'.preserves x).1) μ.continuous
    ((show j' ∘ μ = Ξ ∘ j from funext hμ) ▸ Ξ.contMDiff.comp hT.contMDiff)
  have hsm' : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ.symm := Manifold.contMDiff_of_comp_immersion hT.contMDiff
    (fun x => (bijective_mfderiv_of_preserves hT.preserves x).1) μ.symm.continuous
    ((show j ∘ μ.symm = Ξ.symm ∘ j' from funext fun x => by
      rw [← μ.apply_symm_apply x, comp_apply, μ.symm_apply_apply]
      exact (Ξ.symm_apply_apply _).symm.trans (congrArg Ξ.symm (hμ _).symm)) ▸
        Ξ.symm.contMDiff.comp hT'.contMDiff)
  have hpres : o.Preserves o' μ := fun x => Manifold.Orientation.PreservesAt.of_comp_left
    (hT'.preserves (μ x)) (by
      rw [show j' ∘ μ = Ξ ∘ j from funext hμ]
      exact (hoΞ oZ (j x)).comp (hT.preserves x) (Ξ.contMDiff.mdifferentiable (by simp) _)
        (hT.contMDiff.mdifferentiable (by simp) x)) (hT'.contMDiff.mdifferentiable (by simp) _)
    (hsm.mdifferentiable (by simp) x)
  -- the collars
  set e₀ := finCongr hT.numAnnuli.symm
  set e₀' := finCongr hT'.numAnnuli.symm
  have hcol (i : Fin 2) (q : ℝ × ℝ) (hq : |q.2| ≤ 1) : μ (γ.collar (e₀ i) (cylinderCover q)) =
      γ'.collar (e₀' (e i)) (cylinderCover (σ i * q.1, q.2)) := hj' (by
    rw [hμ, ← hcj', ← hge i q hq]
    exact (congrArg Ξ (hcj i q).symm).trans (hΞ _))
  have hσ1 (i : Fin 2) : σ i = 1 := (hσ i).resolve_right fun hi =>
    not_apply_collar_neg hsm hpres (i := e₀ i) (i' := e₀' (e i)) fun s t ht => by
      have h1 := hcol i (s / (2 * Real.pi), t) ht
      rwa [hi, cylinderCover, cylinderCover, neg_one_mul, mul_neg,
        mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
  let E : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli := e₀.symm.trans (e.trans e₀')
  have hcol' (i) (z : Circle) (t : ℝ) (ht : |t| ≤ 1) :
      μ (γ.collar i (z, t)) = γ'.collar (E i) (z, t) := by
    have h1 := hcol (e₀.symm i) (Complex.arg z / (2 * Real.pi), t) ht
    rwa [hσ1, one_mul, cylinderCover, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg,
      e₀.apply_symm_apply] at h1
  have hside {S : Set M} {S' : Set M'} (hS : S ⊆ (𝓡∂ 3).boundary M) (hS' : S' ⊆ (𝓡∂ 3).boundary M')
      (hgS : g '' (torusMap T ⁻¹' (j '' S)) = torusMap T ⁻¹' (j' '' S')) :
      μ '' S = S' := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq⟩ := (hT.mem_boundary_iff x).1 (hS hx)
      obtain ⟨y, hy, h1⟩ : torusMap T (g q) ∈ j' '' S' := hgS.subset ⟨q, ⟨x, hx, hq.symm⟩, rfl⟩
      rwa [← hj' (h1.trans ((hΞ q).symm.trans ((congrArg Ξ hq).trans (hμ x).symm)))]
    · obtain ⟨q', hq'⟩ := (hT'.mem_boundary_iff y).1 (hS' hy)
      obtain ⟨q, ⟨x, hx, hq⟩, rfl⟩ := hgS.superset ⟨y, hy, hq'.symm⟩
      exact ⟨x, hx, hj' ((hμ x).trans ((congrArg Ξ hq).trans ((hΞ q).trans hq')))⟩
  have hann (J : Set ℝ) (hJ : ∀ t ∈ J, |t| ≤ 1) :
      μ '' (⋃ i, γ.collar i '' (univ ×ˢ J)) = ⋃ i, γ'.collar i '' (univ ×ˢ J) := by
    rw [image_iUnion, ← E.surjective.iUnion_comp]
    refine iUnion_congr fun i => ?_
    rw [image_image]
    exact image_congr fun p hp => hcol' i p.1 p.2 (hJ _ hp.2)
  refine ⟨μ, E, Ξ, ⟨hsm, hsm', hpres, hcol', ?_, ?_⟩, hoΞ, hK, hμ, hΞr⟩
  · rw [rPlus_eq, rPlus_eq, image_sdiff μ.injective,
      hann _ fun t ht => abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩,
      hside (fun x hx => (mem_boundary_iff_sutures hT.tori).2 (Or.inl hx))
        (fun x hx => (mem_boundary_iff_sutures hT'.tori).2 (Or.inl hx)) hgP]
  · rw [rMinus_eq, rMinus_eq, image_sdiff μ.injective,
      hann _ fun t ht => abs_le.2 ⟨ht.1.le, by linarith [ht.2]⟩,
      hside (fun x hx => (mem_boundary_iff_sutures hT.tori).2 (Or.inr (Or.inl hx)))
        (fun x hx => (mem_boundary_iff_sutures hT'.tori).2 (Or.inr (Or.inl hx))) hgQ]

/-- **The exterior of a knot with two meridional sutures is unique**, up to a diffeomorphism of the
manifold that fixes the knot and is homotopic to the identity on its complement. -/
theorem exists_isSuturedDiffeo (h : γ.IsKnotExterior K j oZ) (h' : γ'.IsKnotExterior K j' oZ) :
    ∃ (μ : M ≃ₜ M') (e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli) (Ξ : Z ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z),
      IsSuturedDiffeo γ γ' μ e ∧ oZ.Preserves oZ Ξ ∧ (∀ t, Ξ (K 0 t) = K 0 t) ∧
        (∀ x, j' (μ x) = Ξ (j x)) ∧
          ∃ f : C(K.complement, K.complement), (∀ x, (f x : Z) = Ξ x) ∧ f.Homotopic (.id _) := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨T', h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  have hT : IsTubeExterior γ T j oZ := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨Ξ₁, ho₁, hK₁, hΞ₁, -, f₁, hf₁, hh₁⟩ := hT.exists_changeTube T'
  obtain ⟨μ, e, Ξ₂, hμ, ho₂, hK₂, hΞ₂, hs₂⟩ :=
    hΞ₁.exists_isSuturedDiffeo ⟨h1', h2', h3', h4', h5', h6', h7'⟩ one_lt_two
  have hs : ∀ x ∈ (T'.scale 2 two_ne_zero).exterior, Ξ₂ x = x := fun x hx =>
    hs₂ x fun t w hw hxw => hx <| mem_iUnion.2 ⟨0, (t, w / (2 : ℝ)), ⟨trivial, by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_two]
      linarith⟩, by
        rw [Knot.Tube.scale_apply, hxw, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 two_ne_zero)]⟩
  obtain ⟨f₂, hf₂, hh₂⟩ := (T'.scale 2 two_ne_zero).exists_homotopic_id_of_eqOn_exterior
    Ξ₂.continuous (fun x hx => (K.mem_complement _).2 fun i t h =>
      (K.mem_complement _).1 hx i t <| by
        rw [Subsingleton.elim i 0] at h ⊢
        exact Ξ₂.injective ((hK₂ t).trans h)) hs
  exact ⟨μ, e, Ξ₁.trans Ξ₂, hμ, (ho₁ oZ).diffeomorph_trans (ho₂ oZ),
    fun t => (congrArg Ξ₂ (hK₁ t)).trans (hK₂ t), hΞ₂, f₂.comp f₁,
    fun x => (hf₂ _).trans (congrArg Ξ₂ (hf₁ x)), hh₂.comp hh₁⟩

/-- **A given exterior of a knot with two meridional sutures is unique**: for exteriors with one
image the diffeomorphism of the manifold only moves points of a given neighbourhood of the rest. -/
theorem exists_isSuturedDiffeo_of_range_eq (h : γ.IsKnotExterior K j oZ)
    (h' : γ'.IsKnotExterior K j' oZ) (hE : range j = range j') {U : Set Z} (hU : IsOpen U)
    (hjU : closure (range j)ᶜ ⊆ U) :
    ∃ (μ : M ≃ₜ M') (e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli) (Ξ : Z ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z),
      IsSuturedDiffeo γ γ' μ e ∧ (∀ o : Manifold.Orientation (𝓡 3) Z, o.Preserves o Ξ) ∧
        (∀ t, Ξ (K 0 t) = K 0 t) ∧ (∀ x, j' (μ x) = Ξ (j x)) ∧ ∀ x ∉ U, Ξ x = x := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨T', h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  have hT : IsTubeExterior γ T j oZ := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hTU : T.closedTube ⊆ U := by
    rwa [h4, Knot.Tube.exterior, compl_compl, T.closure_openTube] at hjU
  have hTU' : T'.closedTube ⊆ U := by
    rwa [hE, h4', Knot.Tube.exterior, compl_compl, T'.closure_openTube] at hjU
  -- both tubes are thinned
  obtain ⟨S, hS, hSm, hSU⟩ := T.exists_thin hU hTU
  obtain ⟨S', hS', hSm', hSU'⟩ := T'.exists_thin hU hTU'
  obtain ⟨r, hr, hrU⟩ := T'.exists_one_lt_forall_mem_of_closedTube_subset hU hTU'
  obtain ⟨Ξ₁, ho₁, hK₁, hΞ₁, hs₁, -⟩ := (hT.congr hS (hSm 0)).exists_changeTube S'
  obtain ⟨μ, e, Ξ₂, hμ, ho₂, hK₂, hΞ₂, hs₂⟩ :=
    (hΞ₁.congr hS'.symm fun t => (hSm' 0 t).symm).exists_isSuturedDiffeo
      ⟨h1', h2', h3', h4', h5', h6', h7'⟩ hr
  exact ⟨μ, e, Ξ₁.trans Ξ₂, hμ, fun o => (ho₁ o).diffeomorph_trans (ho₂ o),
    fun t => (congrArg Ξ₂ (hK₁ t)).trans (hK₂ t), hΞ₂, fun x hx => (congrArg Ξ₂ (hs₁ x
      (fun p hp => hx (hp ▸ hSU 0 p)) fun p hp => hx (hp ▸ hSU' 0 p))).trans
        (hs₂ x fun t w hw hxw => hx (hxw ▸ hrU 0 t w hw.le))⟩

end FurtherProofs.InstantonKnot
