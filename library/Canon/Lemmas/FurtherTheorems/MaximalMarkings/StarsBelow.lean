/-
Any two stars in the lower half of a disc with holes correspond by an isotopy.
-/
import Canon.Lemmas.BordismPresentation.Markings.DiscSupport
import Canon.Lemmas.Braid.SphereMotion.Follow
import Canon.Lemmas.MarkedSurface.DiskTangle.StarSchoenflies
import Canon.Lemmas.MarkedSurface.GeneralPosition.Fan
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LowerCell

/-!
# Stars in the lower half

A star in the lower half of a standard disc with holes joins a point to the lowest points of all
circles.  The lower half is a cell, so the Schoenflies theorem for stars carries any two of them
onto each other, leg by leg, by an isotopy which fixes the points outside the disc with holes.

## Main definition

* `FurtherTheorems.MaximalMarkings.IsLowerStar`: stars in the lower half.

## Main result

* `FurtherTheorems.MaximalMarkings.IsLowerStar.exists_isotopicThrough`: they correspond.
-/

open Metric Set Jordan Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The arcs `A v` join the point `p` to the lowest points `v` of the circles of a disc with holes.
They run in the open disc with holes, not above the real axis, and meet only in `p`. -/
structure IsLowerStar (R : ℝ) (a : Finset ℂ) (A : ℂ → Set ℂ) (p : ℂ) : Prop where
  isArc : ∀ v ∈ vertices R a, IsArc (A v) p v
  subset : ∀ v ∈ vertices R a, A v \ {v} ⊆ openHoledDisc R a ∩ {z | z.im ≤ 0}
  inter_eq : ∀ v ∈ vertices R a, ∀ w ∈ vertices R a, v ≠ w → A v ∩ A w = {p}

variable {R : ℝ} {a : Finset ℂ} {A B : ℂ → Set ℂ} {p q : ℂ}

/-- A homeomorphism of a disc which moves only inner points carries the radii to a star below. -/
theorem IsLowerStar.exists_homeomorph (hA : IsLowerStar R a A p) {T : ℂ ≃ₜ ℂ}
    (hT : openHoledDisc R a ∩ {z | z.im ≤ 0} ⊆ T '' ball 0 1)
    (hv : vertices R a ⊆ T '' sphere 0 1) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z ∉ ball 0 1, G z = z) ∧ ∀ v ∈ vertices R a,
      G '' ((fun t : ℝ => (t : ℂ) * T.symm v) '' Icc 0 1) = T.symm '' A v := by
  have hfin : (vertices R a).Finite := (a.finite_toSet.image _).insert _
  let e := hfin.toFinset.equivFin
  have he : ∀ i, (e.symm i : ℂ) ∈ vertices R a := fun i => hfin.mem_toFinset.1 (e.symm i).2
  have hball : ∀ v ∈ vertices R a, ∀ z ∈ A v, z ≠ v → T.symm z ∈ ball 0 1 := fun v h z hz hzv => by
    obtain ⟨w, hw, rfl⟩ := hT (hA.subset v h ⟨hz, hzv⟩)
    rwa [T.symm_apply_apply]
  have hsphere : ∀ v ∈ vertices R a, T.symm v ∈ sphere (0 : ℂ) 1 := fun v hva => by
    obtain ⟨w, hw, rfl⟩ := hv hva
    rwa [T.symm_apply_apply]
  have h0 : -R * Complex.I ∈ vertices R a := mem_insert _ _
  have hmem : ∀ v ∈ vertices R a, T.symm '' A v ⊆ ball 0 1 ∪ {T.symm v} := fun v hva => by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzv : z = v
    exacts [Or.inr (congrArg _ hzv), Or.inl (hball v hva z hz hzv)]
  have h1 : ∀ i, T.symm '' A (e.symm i) ∩ sphere 0 1 = {T.symm (e.symm i)} := fun i => by
    refine Subset.antisymm (fun z hz => (hmem _ (he i) hz.1).resolve_left fun h => ?_)
      (singleton_subset_iff.2 ⟨mem_image_of_mem _ (hA.isArc _ (he i)).right_mem, hsphere _ (he i)⟩)
    exact (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 hz.2)
  have h2 : ∀ i, T.symm '' A (e.symm i) ⊆ closedBall 0 1 := fun i => (hmem _ (he i)).trans
    (union_subset ball_subset_closedBall (singleton_subset_iff.2
      (sphere_subset_closedBall (hsphere _ (he i)))))
  have h3 : ∀ i j, i ≠ j → T.symm '' A (e.symm i) ∩ T.symm '' A (e.symm j) = {T.symm p} :=
    fun i j hij => by
      rw [← image_inter T.symm.injective, hA.inter_eq _ (he i) _ (he j) fun h =>
        hij (e.symm.injective (Subtype.ext h)), image_singleton]
  obtain ⟨H, hc, hi, him, hid, -, hH⟩ := MarkedSurface.exists_homeomorph_closedBall_radial
    (hball _ h0 p (hA.isArc _ h0).left_mem (hA.isArc _ h0).ne)
    (fun i => (hA.isArc _ (he i)).image T.symm.continuous.continuousOn T.symm.injective.injOn)
    h1 h2 h3
  have hcell : cell (sphere (0 : ℂ) 1) = closedBall 0 1 := by
    rw [cell, inside_sphere one_pos, ball_union_sphere]
  obtain ⟨G, hG, hG'⟩ := (isJordanCurve_sphere one_pos).exists_homeomorph_of_cell (hcell ▸ hc)
    (hcell ▸ hi) (hcell ▸ him) hid
  refine ⟨G, fun z hz => hG' z (inside_sphere one_pos ▸ hz), fun v hva => ?_⟩
  have hev : (e.symm (e ⟨v, hfin.mem_toFinset.2 hva⟩) : ℂ) = v := by rw [e.symm_apply_apply]
  have := hH (e ⟨v, hfin.mem_toFinset.2 hva⟩)
  rw [hev] at this
  rw [← this]
  refine image_congr fun z hz => hG (hcell ▸ ?_)
  obtain ⟨t, ht, rfl⟩ := hz
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1,
    mem_sphere_zero_iff_norm.1 (hsphere v hva), mul_one]
  exact ht.2

/-- The Alexander trick in a disc of the plane. -/
theorem isotopicThrough_of_ball {T u : ℂ ≃ₜ ℂ} {O : Set ℂ} (hT : T '' ball 0 1 ⊆ O)
    (hu : ∀ z ∉ T '' ball 0 1, u z = z) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing Oᶜ) u 1 := by
  refine (BordismPresentation.Markings.isotopicThrough_of_planarChart (r := 1)
    T.symm.toOpenPartialHomeomorph (subset_univ _) hu).mono_group fun f hf z hz => ?_
  have hcl : IsClosed {z | f z = z} := isClosed_eq f.continuous continuous_id
  refine hcl.closure_subset_iff.2 (fun z hz => hf z hz) (?_ : z ∈ closure (T '' closedBall 0 1)ᶜ)
  rw [closure_compl, ← T.image_interior, interior_closedBall _ one_ne_zero]
  exact fun h => hz (hT h)

/-- **Any two stars in the lower half correspond** by an isotopy in the disc with holes. -/
theorem IsLowerStar.exists_isotopicThrough (h : IsRowDisc R a) (hA : IsLowerStar R a A p)
    (hB : IsLowerStar R a B q) :
    ∃ u : ℂ ≃ₜ ℂ, Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) u 1 ∧
      ∀ v ∈ vertices R a, u '' A v = B v := by
  obtain ⟨T, hTU, hT, hv⟩ := exists_lowerCell h
  obtain ⟨G, hG, hGA⟩ := hA.exists_homeomorph hT hv
  obtain ⟨K, hK, hKB⟩ := hB.exists_homeomorph hT hv
  refine ⟨T.symm.trans (G.symm.trans (K.trans T)), ?_, fun v hva => ?_⟩
  · refine isotopicThrough_of_ball hTU fun z hz => ?_
    have hz' : T.symm z ∉ ball 0 1 := fun h => hz ⟨_, h, T.apply_symm_apply z⟩
    have hGz : G.symm (T.symm z) = T.symm z :=
      G.injective (by rw [G.apply_symm_apply, hG _ hz'])
    show T (K (G.symm (T.symm z))) = z
    rw [hGz, hK _ hz', T.apply_symm_apply]
  · have himg : ∀ C : Set ℂ, T.symm.trans (G.symm.trans (K.trans T)) '' C =
        T '' (K '' (G.symm '' (T.symm '' C))) := fun C => by simp only [image_image]; rfl
    rw [himg, ← hGA v hva, ← image_comp G.symm G, G.symm_comp_self, image_id, hKB v hva,
      ← image_comp, T.self_comp_symm, image_id]

end FurtherTheorems.MaximalMarkings
