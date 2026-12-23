/-
Disc faces against a surgery sphere and official faces of Scharlemann cycles.
-/
import Canon.Lemmas.Links2.Proofs.ScharlemannCycle.ThickFace
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.CycleTorsion

/-!
# Faces of Scharlemann cycles in a level sphere

The proof of Property R looks at a sphere in zero surgery on a knot and at a sphere in `S³` that
meets the knot in finitely many points. A Scharlemann cycle of their intersection graph gives a disc
in the second sphere, `Canon.PropertyR.SurgerySphere.CycleDisc`. An official face
`Published2.ScharlemannCycle.IsFace` with more than one edge that lies in the second sphere is such
a disc. The proofs also allow the inside of the disc to meet the first sphere in circles.

## Main definitions and results

* `Published2.Links.ScharlemannCycle.IsLevel`: the position of the disc in the second sphere.
* `Published2.Links.ScharlemannCycle.exists_cycleDisc`: official faces in this position are disc
  faces in the sense of the proofs.
* `Published2.Links.ScharlemannCycle.not_isFace`: so zero surgery has no official face in this
  position.
-/

open Set Metric Topology Filter Canon Canon.PropertyR

namespace Published2.Links.ScharlemannCycle

open Published2.ScharlemannCycle

variable {K : Knot} (S : SurgerySphere K)

/-- The new solid torus of the surgery, with its meridian discs of half the radius. -/
noncomputable def halfTube (q : Circle × ℂ) : S.surgered.carrier :=
  S.newTube (q.1, ((1 / 2 : ℝ) : ℂ) * q.2)

/-- The disc `disc` in the middle sphere of the collared sphere `c` in `S³` has its corners at the
points `z k` of the knot, between the angles `lo` and `hi`. -/
structure IsLevel (c : TwoSphere × ℝ → SphereThree) (lo hi : ℝ) {p : ℕ} (z : Fin p → Circle)
    (disc : ℂ → TwoSphere) : Prop where
  /-- The disc misses the knot. -/
  notMem_core (x : ℂ) : ‖x‖ ≤ 1 → c (disc x, 0) ∉ coreCircle S.tube
  /-- The sphere meets the tube about the knot only over finitely many points of the knot. -/
  finite_level : {u | ∃ w : ℂ, ‖w‖ < 1 ∧ S.tube (u, w) ∈ range fun x => c (x, 0)}.Finite
  /-- At the corners it contains the discs of the tube. -/
  tube_mem (k : Fin p) (w : ℂ) : ‖w‖ ≤ 1 → S.tube (z k, w) ∈ range fun x => c (x, 0)
  /-- The inside of the disc meets the tube in sectors of these discs. -/
  tube_mem_iff (u : Circle) (w : ℂ) : ‖w‖ < 1 →
    (S.tube (u, w) ∈ (fun x => c (disc x, 0)) '' ball 0 1 ↔
      u ∈ range z ∧ w ∈ sector lo hi ∧ 1 / 2 < ‖w‖)
  /-- The knot crosses the sphere in the same direction at all corners. -/
  side : (∀ k, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, c q = S.tube (z k * Circle.exp t, 0) →
      (0 ≤ q.2 ↔ 0 ≤ t)) ∨
    ∀ k, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, c q = S.tube (z k * Circle.exp t, 0) →
      (q.2 ≤ 0 ↔ 0 ≤ t)

variable {S} {c : TwoSphere × ℝ → SphereThree} {lo hi : ℝ} {p : ℕ} {z : Fin p → Circle}
  {disc : ℂ → TwoSphere}

/-- **An official face in a level sphere is a disc face of the proofs.** The disc `disc` lies in the
middle sphere of the collared sphere `c` in `S³`. In the surgered manifold it is the official face
of a Scharlemann cycle with `p > 1` edges for the surgery sphere and the part of the new solid torus
between the angles `lo` and `hi`. Then the same disc, with the same angles and with its corners at
the same points of the knot, is a disc face in the sense of the proofs. -/
theorem exists_cycleDisc (hc : IsOpenEmbedding c) (hp : 1 < p) (hlh : lo < hi)
    (h : IsLevel S c lo hi z disc)
    (hD : IsFace S.carrier (handle (halfTube S) lo hi) z fun x => S.map (c (disc x, 0))) :
    ∃ C : S.CycleDisc c, C.disc = disc ∧ C.lo = lo ∧ C.hi = hi ∧
      (C.corners : Set Circle) = range z := by
  classical
  have hz := injective_corners hD
  have hcard : (Finset.univ.image z).card = p := by
    rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
  have hpi := Real.pi_pos
  have hp0 : (0 : ℝ) < p := by positivity
  have hlh' := sub_pos.2 hlh
  have hU : IsOpenEmbedding ((coreCircle S.tube)ᶜ.domRestrict S.map) := by
    obtain ⟨U, hU, h⟩ : ∃ U, U = (coreCircle S.tube)ᶜ ∧ IsOpenEmbedding (U.domRestrict S.map) :=
      ⟨(⋃ _ : Unit, coreCircle S.tube)ᶜ, by rw [iUnion_const],
        S.gluing.isOpenPush.isOpenEmbedding⟩
    exact hU ▸ h
  have hinj : InjOn S.map (coreCircle S.tube)ᶜ := injOn_iff_injective.2 hU.injective
  -- the points of the corners, read in the tube about the knot
  have hread : ∀ x : ℂ, ‖x‖ ≤ 1 → ∀ k θ, S.map (c (disc x, 0)) = halfTube S (Circle.exp θ, z k) →
      c (disc x, 0) = S.tube (z k, ((1 / 2 : ℝ) : ℂ) * Circle.exp θ) := fun x hx k θ e => by
    refine hinj (h.notMem_core x hx) ?_ (e.trans (S.map_tube _ _ one_half_pos).symm)
    rintro ⟨u, hu⟩
    have := congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective hu)
    exact mul_ne_zero (by norm_num) (Circle.coe_ne_zero _) this.symm
  have hmark : ∀ (t : unitInterval), t = 0 ∨ t = 1 ↔
      Circle.exp (lo + t * (hi - lo)) ∈ S.marks := fun t =>
    (hD.handle_mem_iff 0 t).symm.trans (S.newTube_mem_iff _ _)
  have hedge : ∀ k : Fin p, ∀ t ∈ Icc (Real.pi * (2 * k + 1) / p) (Real.pi * (2 * k + 1 + 1) / p),
      c (disc (Circle.exp t : ℂ), 0) ∈ S.planar := fun k t ht => by
    refine ⟨h.notMem_core _ (Circle.norm_coe _).le, ?_⟩
    have h1 := (div_le_iff₀ hp0).1 ht.1
    have h2 := (le_div_iff₀ hp0).1 ht.2
    have := edge_mem hD k (t := t * p / Real.pi - (2 * k + 1))
      ⟨by rw [sub_nonneg, le_div_iff₀ hpi]; linarith,
        by rw [sub_le_iff_le_add, div_le_iff₀ hpi]; linarith⟩
    rwa [add_sub_cancel, mul_div_cancel₀ _ hpi.ne', mul_div_cancel_right₀ _ hp0.ne'] at this
  refine ⟨{
    lo := lo
    hi := hi
    lo_lt_hi := hlh
    hi_lt := by
      by_contra! hc
      have ht : 2 * Real.pi / (hi - lo) ≤ 1 := (div_le_one hlh').2 (by linarith)
      have := hD.isEmbedding_handle.injective
        (a₁ := (0, ⟨2 * Real.pi / (hi - lo), by positivity, ht⟩)) (a₂ := (0, 0)) (by
          simp only [handle]
          rw [div_mul_cancel₀ _ hlh'.ne', Circle.periodic_exp]
          simp)
      have := congrArg (fun q => (q.2 : ℝ)) this
      exact (div_pos Real.two_pi_pos hlh').ne' this
    lo_mem := by simpa using (hmark 0).1 (Or.inl rfl)
    hi_mem := by simpa using (hmark 1).1 (Or.inr rfl)
    gap := fun θ hθ hm => by
      obtain ⟨t, ht, h0, h1⟩ := exists_handle_eq (σ := halfTube S) hlh (Ioo_subset_Icc_self hθ)
      rcases (hD.handle_mem_iff 0 t).1 (ht 0 ▸ (S.newTube_mem_iff _ _).2 hm) with e | e
      exacts [hθ.1.ne' (h0.1 e), hθ.2.ne (h1.1 e)]
    corners := Finset.univ.image z
    one_lt_card := hcard.symm ▸ hp
    level := h.finite_level.toFinset
    tube_mem_level := fun u w hw hm => h.finite_level.mem_toFinset.2 ⟨w, hw, hm⟩
    tube_mem := by
      intro u hu w hw
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      exact h.tube_mem k w hw
    disc := disc
    continuousOn_disc := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun x : closedBall (0 : ℂ) 1 => (⟨c (disc x, 0), h.notMem_core x
          (mem_closedBall_zero_iff.1 x.2)⟩ : ((coreCircle S.tube)ᶜ : Set SphereThree)) :=
        hU.isInducing.continuous_iff.2 hD.isEmbedding_disc.continuous
      exact (hc.isInducing.continuous_iff.2 (continuous_subtype_val.comp h1)).fst
    injOn_disc := fun x hx y hy e => congrArg Subtype.val
      (hD.isEmbedding_disc.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (by simp only [e]))
    disc_tube := fun x hx u w hw e => by
      obtain ⟨⟨k, rfl⟩, h⟩ := (h.tube_mem_iff u w hw).1 ⟨x, hx, e⟩
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), h⟩
    tube_disc := fun u hu w hw h1 h2 => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      exact (h.tube_mem_iff _ w h2).2 ⟨⟨k, rfl⟩, hw, h1⟩
    disc_rim := fun x hx => by
      obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = x := ⟨⟨x, hx⟩, rfl⟩
      rcases exists_corner_or_edge hD.pos u with ⟨k, t, rfl⟩ | ⟨k, t, ht, rfl⟩
      · exact Or.inr ⟨z k, Finset.mem_image_of_mem _ (Finset.mem_univ k), _,
          (norm_ofReal_mul_exp one_half_pos.le).trans_lt one_half_lt_one,
          hread _ (Circle.norm_coe _).le k _ (hD.corner k t)⟩
      · exact Or.inl (hedge k _ ⟨(div_le_div_iff_of_pos_right hp0).2 (by nlinarith [ht.1]),
          (div_le_div_iff_of_pos_right hp0).2 (by nlinarith [ht.2])⟩)
    disc_circles := fun x _ hx => by
      rw [show ball (0 : ℂ) 1 ∩ (fun y => c (disc y, 0)) ⁻¹' S.planar = ∅ from ?_,
        closure_empty] at hx
      · exact hx
      · refine eq_empty_of_forall_notMem fun y hy => ?_
        have hy' := mem_ball_zero_iff.1 hy.1
        exact hD.notMem_of_norm_lt ⟨y, mem_closedBall_zero_iff.2 hy'.le⟩ hy' (Or.inl hy.2.2)
    side := h.side.imp (fun H u hu => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
        exact H k) fun H u hu => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
        exact H k
    next := Function.extend z (z ∘ finRotate p) id
    next_mem := by
      intro u hu
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      rw [hz.extend_apply]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    next_ne := by
      intro u hu
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      rw [hz.extend_apply]
      exact hz.ne (Equiv.Perm.mem_support.1
        ((support_finRotate_of_le hp).ge (Finset.mem_univ k)))
    edge := by
      intro u hu
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      rw [hz.extend_apply]
      refine ⟨Real.pi * (2 * k + 1) / p, Real.pi * (2 * k + 1 + 1) / p, ?_, ?_, ?_⟩
      · have := hD.corner k 1
        rw [Icc.coe_one] at this
        exact hread _ (Circle.norm_coe _).le k hi (this.trans (by simp [handle, rim]))
      · have := hD.corner (finRotate p k) 0
        rw [Icc.coe_zero, exp_finRotate, add_zero] at this
        exact hread _ (Circle.norm_coe _).le _ lo (this.trans (by simp [handle, rim]))
      · rw [uIcc_of_le (by gcongr; linarith)]
        exact hedge k }, rfl, rfl, rfl, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, image_univ]

/-- Zero surgery on a knot has no official face of a Scharlemann cycle in a level sphere: the proofs
show that there are no disc faces. -/
theorem not_isFace (hc : IsOpenEmbedding c) (hp : 1 < p) (hlh : lo < hi)
    (h : IsLevel S c lo hi z disc) :
    ¬ IsFace S.carrier (handle (halfTube S) lo hi) z fun x => S.map (c (disc x, 0)) := fun hD =>
  (exists_cycleDisc hc hp hlh h hD).elim fun C _ => (S.isEmpty_cycleDisc hc).false C

end Published2.Links.ScharlemannCycle
