/-
The cobordism of space that a cobordism of the product of the 3-sphere and the segment is.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ReadingExists
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabExists
import Canon.FurtherTheorems.LinksInSpheres.Extension

/-!
# Cobordisms of space read in the product of the 3-sphere and the segment

A link cobordism of space, put in the product of the 3-sphere and the segment by inverse
stereographic projection, is read there as itself.

## Main results

* `FurtherTheorems.LinksInSpheres.OrientedCobordism.IsEuclidean.exists_isReadIn`: this reading.
-/

open BordismB FoamCat Set Manifold Function Metric FloerLinks FloerLinks.Ball
open Lasagna.GlTwo (R3)
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- **A cobordism of space, put in the product of the 3-sphere and the segment, is read there as
itself.** -/
theorem OrientedCobordism.IsEuclidean.exists_isReadIn {K K' : Lasagna.SphereLink}
    {C : OrientedCobordism (ofSphereLink K) (ofSphereLink K')} {n n' : ℕ} {L : Knot.Link (𝓡 3) R3 n}
    {L' : Knot.Link (𝓡 3) R3 n'} {S : Knot.LinkCobordism L L'} (h : C.IsEuclidean S) :
    ∃ Θ : S₃ × ℝ → C.space.carrier,
      IsSlabChart C.space id id Θ ∧ IsReadIn C.surface Θ Knot.stereoInv S ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Θ (Knot.spherePole, t) ∉ C.surface.carrier := by
  obtain ⟨e, hin, hout, hmem, hor⟩ := h
  let Θ : S₃ × ℝ → C.space.carrier := fun q => e.symm (projIcc 0 1 zero_le_one q.2, q.1)
  let Φ : C.space.carrier → S₃ × ℝ := fun w => (foot e w, height e w)
  have heΘ : ∀ q, e (Θ q) = (projIcc 0 1 zero_le_one q.2, q.1) := fun q => e.apply_symm_apply _
  have hfoot : ∀ q, foot e (Θ q) = q.1 := fun q => congrArg Prod.snd (heΘ q)
  have hheight : ∀ q : S₃ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → height e (Θ q) = q.2 := fun q hq =>
    (congrArg (fun z : Icc (0 : ℝ) 1 × S₃ => (z.1 : ℝ)) (heΘ q)).trans
      (congrArg Subtype.val (projIcc_of_mem zero_le_one hq))
  have hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1) :=
    e.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_projIcc.comp contMDiff_snd.contMDiffOn
      fun q hq => hq.2).prodMk contMDiff_fst.contMDiffOn)
  have hΦ : IsSlabInverse Θ Φ :=
    ⟨(contMDiff_foot e).prodMk (contMDiff_height e),
      fun q hq => Prod.ext (hfoot q) (hheight q hq.2)⟩
  have hsurj : SurjOn Θ (univ ×ˢ Icc 0 1) univ := fun w _ => by
    have h : (projIcc 0 1 zero_le_one (height e w), foot e w) = e w :=
      Prod.ext (projIcc_val zero_le_one _) rfl
    exact ⟨Φ w, ⟨mem_univ _, (e w).1.2⟩, (congrArg e.symm h).trans (e.symm_apply_apply w)⟩
  have hread : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ((x, t) ∈ S.carrier ↔ Θ (Knot.stereoInv x, t) ∈ C.surface.carrier) := fun x t ht => by
    rw [hmem, hfoot, hheight _ ht]
    exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨x', hx', h⟩ => Knot.stereoInv_injective hx' ▸ h⟩
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, Θ (Knot.spherePole, t) ∉ C.surface.carrier := fun t _ h => by
    obtain ⟨x, hx, -⟩ := (hmem _).1 h
    exact Knot.range_stereoInv_eq_compl_pole.le ⟨x, rfl⟩ (hx.trans (hfoot _))
  have hslab : IsSlabChart C.space id id Θ := isSlabChart_of_inverse hΘ hsurj hΦ
    (fun p => e.injective ((heΘ _).trans ((congrArg (fun t : Icc (0 : ℝ) 1 => (t, p))
      (projIcc_left zero_le_one)).trans (hin p).symm)))
    fun p => e.injective ((heΘ _).trans ((congrArg (fun t : Icc (0 : ℝ) 1 => (t, p))
      (projIcc_right zero_le_one)).trans (hout p).symm))
  refine ⟨Θ, hslab, ⟨hread, fun U φ hφ v hv ht => ?_⟩, hoff⟩
  have hJi := injective_toShell hslab hΦ
  obtain ⟨F, B, P, -, hF, -, -, hP, hpar⟩ := exists_readSurface C.surface (contMDiff_toShell hΦ) hJi
    (injective_mfderiv_toShell hslab hΦ)
  set M := slabPolar isSphereChart_stereoInv
  have hMΘ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, M (x, t) = toShell Φ (Θ (Knot.stereoInv x, t)) :=
    fun x t ht => (toShell_apply hΦ _ ht).symm
  have hmemF : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (M (x, t) ∈ F ↔ (x, t) ∈ S.carrier) := fun x t ht => by
    rw [hMΘ x t ht, hF, hread x t ht]
    exact hJi.mem_set_image
  have ht' := Ioo_subset_Icc_self ht
  have hd := mfderiv_toShell_read hΘ hΦ isSphereChart_stereoInv (hφ.differentiableAt hv) ht
  suffices h : (M (φ v), fderiv ℝ M (φ v) (fderiv ℝ φ v (0, 1)),
      fderiv ℝ M (φ v) (fderiv ℝ φ v (1, 0))) ∈ P from (hP _ _ _).2 (mem_of_eq_of_mem
        (Prod.ext (hMΘ _ _ ht').symm (Prod.ext (hd (0, 1)) (hd (1, 0)))) h)
  obtain ⟨D, e', q, hq, h0, he, hpar', htan⟩ :=
    LinkedBall.exists_plane_tangent (M := M) hpar ((hmemF _ _ ht').2 (hφ.mapsTo hv))
  have hO : IsOpen (U ∩ φ ⁻¹' {z | z.2 ∈ Ioo (0 : ℝ) 1}) :=
    hφ.2.1.continuousOn.isOpen_inter_preimage hφ.1 (isOpen_Ioo.preimage continuous_snd)
  have hMd : Differentiable ℝ M := differentiable_slabPolar _
  have hrange : ∀ u, fderiv ℝ M (φ v) (fderiv ℝ φ v u) ∈ range (fderiv ℝ e' q) := fun u => by
    have hl : HasDerivAt (fun r : ℝ => v + r • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
    have hγ := HasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hMd _).hasFDerivAt.comp v (hφ.differentiableAt hv).hasFDerivAt) hl (by simp)
    refine htan hγ.hasDerivWithinAt uniqueDiffWithinAt_univ (by simp) ?_
    rw [nhdsWithin_univ]
    filter_upwards [hl.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa using ⟨hv, ht⟩))]
      with r hr
    exact (hmemF _ _ (Ioo_subset_Icc_self hr.2)).2 (hφ.mapsTo hr.1)
  refine LinkedBall.mem_pairs_of_wedge_pos hpar' hq h0 he
    (bijective_fderiv_slabPolar isSphereChart_stereoInv (by linarith [ht.1])) (fun u w huw => ?_)
    (hrange _) (hrange _) (hφ.wedge_pos hv)
  set G : R3 × ℝ → C.space.carrier := fun z => Θ (Knot.stereoInv z.1, z.2)
  have hG : MDifferentiableAt 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) G (φ v) :=
    mdifferentiableAt_slab hΘ isSphereChart_stereoInv ht
  have hid : ∀ u : R3 × ℝ, (mfderiv (𝓡∂ 4) (𝓡 4) (toShell Φ) (G (φ v))
      (mfderiv 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) G (φ v) u) : E₄) = fderiv ℝ M (φ v) u := fun u => by
    have h := mfderiv_toShell_read hΘ hΦ isSphereChart_stereoInv (φ := id) (v := φ v)
      differentiableAt_id ht u
    rwa [fderiv_id] at h
  have hfr := (hP (G (φ v)) (mfderiv 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) G (φ v) w)
    (mfderiv 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) G (φ v) u)).2 (mem_of_eq_of_mem
      (Prod.ext (hMΘ _ _ ht').symm (Prod.ext (hid w) (hid u))) huw)
  have hft : ∀ u : R3 × ℝ, tangentMap (𝓡∂ 4) (𝓡 3) (foot e)
      ⟨G (φ v), mfderiv 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) G (φ v) u⟩ =
        tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(φ v).1, u.1⟩ := fun u => by
    have h1 := tangentMap_comp_at (I := 𝓘(ℝ, R3 × ℝ)) (⟨φ v, u⟩ : TangentBundle _ (R3 × ℝ))
      ((contMDiff_foot e _).mdifferentiableAt (by simp)) hG
    have h2 := tangentMap_comp_at (I := 𝓘(ℝ, R3 × ℝ)) (⟨φ v, u⟩ : TangentBundle _ (R3 × ℝ))
      (g := Knot.stereoInv) (f := Prod.fst) ((Knot.contMDiff_stereoInv _).mdifferentiableAt
        (by simp)) differentiableAt_fst.mdifferentiableAt
    rw [show foot e ∘ G = Knot.stereoInv ∘ Prod.fst from funext fun z => hfoot _] at h1
    refine h1.symm.trans (h2.trans (congrArg _ ?_))
    rw [tangentMap, mfderiv_eq_fderiv, fderiv_fst]
    rfl
  have hht : ∀ u : R3 × ℝ, mvfderiv (𝓡∂ 4) (height e) (G (φ v))
      (mfderiv 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) G (φ v) u) = u.2 := fun u => by
    have hev : height e ∘ G =ᶠ[𝓝 (φ v)] Prod.snd := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show φ v ∈ Prod.snd ⁻¹' Ioo 0 1 from ht)] with z hz
      exact hheight _ (Ioo_subset_Icc_self hz)
    have h := hev.mfderiv_eq (I := 𝓘(ℝ, R3 × ℝ)) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_eq_fderiv (f := Prod.snd), fderiv_snd] at h
    exact (mvfderiv_comp_vec ((contMDiff_height e _).mdifferentiableAt (by simp)) hG u).symm.trans
      (DFunLike.congr_fun h u)
  have h := hor _ hfr ⟨(φ v).1, w.1⟩ ⟨(φ v).1, u.1⟩ (hft w) (hft u)
  rw [hht, hht, hheight _ ht'] at h
  exact h

end FurtherTheorems.LinksInSpheres

end
