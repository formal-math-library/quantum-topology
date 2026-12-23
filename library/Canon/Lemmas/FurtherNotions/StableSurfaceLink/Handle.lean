/-
A handle added to a closed oriented surface.
-/
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Annulus
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Discs
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Lift

/-!
# Handles

Two disjoint smooth discs off the projection of a link in a thickened closed oriented surface are
the caps of a destabilisation: the discs are removed and an annulus is glued in.

## Main results

* `exists_handle_surface`: the surface with the handle.
* `exists_handle_of_discs`: the destabilisation with two given caps.
* `exists_handle`: the destabilisation with two given points in its caps.
-/

open scoped Manifold ContDiff
open Set Function Module Metric TopologicalSpace Virtual

noncomputable section

namespace FurtherNotions.StableSurfaceLink

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **A handle.**  The complement `U` of two disjoint smooth discs in a closed oriented surface is
an open subset of a closed oriented surface, the complement of a circle.  Every clopen subset of
the new surface contains the points of a clopen subset of the old one outside of the discs. -/
theorem exists_handle_surface [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (hE : finrank ℝ E = 2) {D₁ D₂ : Set M} (h₁ : IsSmoothDisc I D₁) (h₂ : IsSmoothDisc I D₂)
    (hd : Disjoint D₁ D₂) {U : Opens M} (hU : (U : Set M) = (D₁ ∪ D₂)ᶜ)
    (o : Manifold.Orientation I M) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace Plane W) (_ : IsManifold (𝓡 2) ∞ W)
      (_ : T2Space W) (_ : CompactSpace W) (oW : Manifold.Orientation (𝓡 2) W) (j : U → W)
      (c : Knot.Link (𝓡 2) W 1), Injective j ∧ IsLocalDiffeomorph I (𝓡 2) ∞ j ∧
      (o.restrictOpens U).Preserves oW j ∧ c.carrier = (range j)ᶜ ∧
      ∀ C : Set W, IsClopen C → C.Nonempty →
        ∃ B : Set M, IsClopen B ∧ B.Nonempty ∧ ∀ x : U, (x : M) ∈ B → j x ∈ C := by
  obtain ⟨e₁, l₁, i₁, o₁, rfl⟩ := exists_disc_preserves hE h₁ o
  obtain ⟨e₂, l₂, i₂, o₂, rfl⟩ := exists_disc_preserves hE h₂ (-o)
  obtain ⟨ρ, hρ, hdρ⟩ := exists_disjoint_closedBall l₁.contMDiff.continuous
    l₂.contMDiff.continuous hd
  have hρ0 : 0 < ρ := one_pos.trans hρ
  obtain ⟨r, hr, hrρ⟩ := exists_between hρ
  obtain ⟨W, _, _, _, _, oW, j, K, hj, lj, hoW, lK, hK, hjK, hjK', hK1⟩ :=
    exists_annulus_gluing hE l₁ l₂ i₁ i₂ o₁ o₂ hρ hdρ hU
  have hcK : ContinuousOn K (annulus ρ) := fun u hu =>
    (lK u hu).contMDiffAt.continuousAt.continuousWithinAt
  have hs := sphere_subset_annulus hρ
  obtain ⟨c, hc⟩ := exists_link_carrier_eq (fun u hu => lK u (hs hu)) (hK.mono hs)
  -- the collars belong to the annulus
  have hcol : ∀ (s : ℝ) (_ : s ≤ ρ) (_ : 0 < s) (x : U), (x : M) ∈ e₁ '' ball 0 s ∪ e₂ '' ball 0 s →
      ∃ u ∈ annulus s, K u = j x := by
    intro s hs hs0 x hx
    obtain ⟨u, hu, h1, hux⟩ := exists_neck_eq (hU.subset x.2) hx
    exact ⟨u, hu, hjK' u ⟨((inv_le_inv₀ hρ0 hs0).2 hs).trans_lt hu.1, hu.2.trans_le hs⟩ x hux h1⟩
  -- the points off the complement of the discs form the core circle
  have hcar : K '' sphere 0 1 = (range j)ᶜ := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hK1 u (by simpa using hu)
    · intro hw
      obtain ⟨u, hu, rfl⟩ := (eq_univ_iff_forall.1 hjK w).resolve_left hw
      refine ⟨u, ?_, rfl⟩
      by_contra h
      have h1 : ‖u‖ ≠ 1 := fun h' => h (by simpa using h')
      exact hw ⟨⟨_, hU.superset (neck_notMem i₁ i₂ hdρ hρ hu h1)⟩, (hjK' u hu _ rfl h1).symm⟩
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩, oW, j, c, hj, lj,
    hoW, hc.trans hcar, fun C hC hC' => ?_⟩
  · -- the new surface is compact
    have hA : IsCompact {u : Plane | r⁻¹ ≤ ‖u‖ ∧ ‖u‖ ≤ r} :=
      (isCompact_closedBall 0 r).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun u hu => by simpa using hu.2
    have hB : IsCompact (Subtype.val ⁻¹' (e₁ '' ball 0 r ∪ e₂ '' ball 0 r)ᶜ : Set U) := by
      refine (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff ?_).2
        ((l₁.isOpenMap _ isOpen_ball).union (l₂.isOpenMap _ isOpen_ball)).isClosed_compl.isCompact
      rw [Subtype.range_coe]
      exact fun x hx => hU.superset fun h => hx (union_subset_union
        (image_mono (closedBall_subset_ball hr)) (image_mono (closedBall_subset_ball hr)) h)
    refine ((hB.image lj.contMDiff.continuous).union (hA.image_of_continuousOn
      (hcK.mono fun u hu => ⟨((inv_lt_inv₀ hρ0 (one_pos.trans hr)).2 hrρ).trans_le hu.1,
        hu.2.trans_lt hrρ⟩))).of_isClosed_subset isClosed_univ fun w _ => ?_
    by_cases hw : w ∈ range j
    · obtain ⟨a, rfl⟩ := hw
      by_cases ha : (a : M) ∈ e₁ '' ball 0 r ∪ e₂ '' ball 0 r
      · obtain ⟨u, hu, h⟩ := hcol r hrρ.le (one_pos.trans hr) a ha
        exact Or.inr ⟨u, ⟨hu.1.le, hu.2.le⟩, h⟩
      · exact Or.inl ⟨a, ha, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := hcar.superset hw
      have hu' := sphere_subset_annulus hr hu
      exact Or.inr ⟨u, ⟨hu'.1.le, hu'.2.le⟩, rfl⟩
  · have : PreconnectedSpace (annulus ρ) := Subtype.preconnectedSpace (isPreconnected_annulus hρ0)
    refine exists_isClopen_of_cover (k := (annulus ρ).domRestrict K)
      ((l₁.isOpenMap _ isOpen_ball).union (l₂.isOpenMap (ball 0 ρ) isOpen_ball))
      ⟨e₁ 0, Or.inl ⟨0, mem_ball_self hρ0, rfl⟩⟩ (fun x hx => ?_) lj.contMDiff.continuous
      (continuousOn_iff_continuous_domRestrict.1 hcK) (by rwa [range_domRestrict])
      (fun x hx => ?_) hC hC'
    · by_contra h
      exact hx (hU.superset fun h' => h (union_subset_union
        (image_mono (closedBall_subset_ball hρ)) (image_mono (closedBall_subset_ball hρ)) h'))
    · rw [range_domRestrict]
      exact hcol ρ le_rfl hρ0 x hx

/-- **A handle on two discs.**  Two disjoint smooth discs off the projection of a link are the caps
of a destabilisation onto it. -/
theorem exists_handle_of_discs (Q : SurfaceLink) {D₁ D₂ : Set Q.S} (h₁ : IsSmoothDisc Q.model D₁)
    (h₂ : IsSmoothDisc Q.model D₂) (hd : Disjoint D₁ D₂)
    (hL : ∀ i t, (Q.link i t).1 ∉ D₁ ∪ D₂) :
    ∃ (P : SurfaceLink) (c : Knot.Link P.model P.S 1)
      (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞) (h : P.n = Q.n),
      SurfaceLink.IsCutAlong P Q c g ∧ g.target = (D₁ ∪ D₂)ᶜ ∧
        (∀ i t, (P.link i t).1 ∉ c.carrier) ∧
        ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2) := by
  have hcl : ∀ {D : Set Q.S}, IsSmoothDisc Q.model D → IsClosed D := by
    rintro _ ⟨d, hd, -, -, rfl⟩
    exact ((isCompact_closedBall _ _).image hd.continuous).isClosed
  let U : Opens Q.S := ⟨(D₁ ∪ D₂)ᶜ, ((hcl h₁).union (hcl h₂)).isOpen_compl⟩
  obtain ⟨W, _, _, _, _, _, oW, j, c, hj, lj, hoW, hc, hW⟩ :=
    exists_handle_surface Q.finrank_eq h₁ h₂ hd (U := U) rfl Q.orientation
  have hU : Nonempty U := by
    obtain ⟨d, -, -, -, rfl⟩ := h₁
    obtain ⟨i, t, -⟩ := Q.meets (d 0, 0)
    exact ⟨⟨_, hL i t⟩⟩
  obtain ⟨f, hf, hf', hfj⟩ := exists_partialDiffeomorph_opens U lj hj
  have hp : ∀ i t, Q.proj i t ∈ f.source := fun i t => hf.superset (hL i t)
  let P : SurfaceLink := lift Q oW f hp fun C hC hC' => by
    obtain ⟨B, hB, hB', hBC⟩ := hW C hC hC'
    obtain ⟨i, t, h⟩ := exists_proj_mem Q hB hB'
    exact ⟨i, t, (hfj ⟨_, hL i t⟩).symm ▸ hBC ⟨_, hL i t⟩ h⟩
  have ht : f.target = c.carrierᶜ := by rw [hf', hc, compl_compl]
  refine ⟨P, c, f.symm, rfl, isCutAlong_symm (P := P) f c ht h₁ h₂ hd hf ?_, hf, fun i t => ?_,
    fun i t => ?_⟩
  · intro x hx
    have hxU : x ∈ U := hf.subset hx
    exact (Q.orientation.restrictOpens_preserves U ⟨x, hxU⟩).of_comp_right
      ((hoW ⟨x, hxU⟩).congr_of_eventuallyEq (.of_forall fun y => (hfj y).symm))
      (f.mdifferentiableAt (by simp) hx)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U _).mdifferentiableAt (by simp))
  · exact ht.subset (f.map_source (hp i t))
  · exact Prod.ext (f.left_inv (hp i t)).symm rfl

/-- **A handle at two points.**  Two points off a closed set which contains the projection of a
link lie in the caps of a destabilisation onto it, whose caps avoid the closed set. -/
theorem exists_handle (Q : SurfaceLink) {K : Set Q.S} (hK : IsClosed K)
    (hL : ∀ i t, (Q.link i t).1 ∈ K) {x y : Q.S} (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y) :
    ∃ (P : SurfaceLink) (c : Knot.Link P.model P.S 1)
      (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞) (h : P.n = Q.n),
      SurfaceLink.IsCutAlong P Q c g ∧ (∀ i t, (P.link i t).1 ∉ c.carrier) ∧
        (∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2)) ∧
        K ⊆ g.target ∧ x ∉ g.target ∧ y ∉ g.target := by
  obtain ⟨D₁, D₂, h₁, h₂, hd, hDK, hx₁, hy₂⟩ := exists_isSmoothDisc_pair Q hK hx hy hxy
  obtain ⟨P, c, g, h, hcut, hg, hc, hl⟩ := exists_handle_of_discs Q h₁ h₂ hd fun i t h' =>
    disjoint_left.1 hDK h' (hL i t)
  exact ⟨P, c, g, h, hcut, hc, hl, fun z hz => hg.superset fun h' => disjoint_left.1 hDK h' hz,
    fun h' => hg.subset h' (Or.inl hx₁), fun h' => hg.subset h' (Or.inr hy₂)⟩

end FurtherNotions.StableSurfaceLink
