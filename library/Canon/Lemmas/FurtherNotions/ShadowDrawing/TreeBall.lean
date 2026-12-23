/-
The balls of a drawn graph with the tubes along a maximal tree form a ball.
-/
import Canon.Lemmas.Checks.ShadowLink.Layout
import Canon.Lemmas.FurtherNotions.ShadowDrawing.BlockBall
import Canon.Lemmas.FurtherNotions.ShadowDrawing.TreePart
import Canon.Lemmas.TopManifold.SubmanifoldBicollar
import Canon.Lemmas.Topology.FundamentalShadowLink.BlockDouble
import Canon.Lemmas.Topology.FundamentalShadowLink.TreeFilling

/-!
# The ball around a tree

* `FurtherNotions.ShadowDrawing.exists_treePart_eq`: the balls of an embedded graph with the tubes along
  a maximal tree form a ball.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

variable {g : ℕ} {D : FundamentalShadowLink g}

/-- The balls of a graph and the tubes along some edges. -/
def parts (G : Checks.ShadowLinkGraph D) (T : Set (Fin g × Fin 4)) :
    C((Fin g × Block) ⊕ ({e : D.ShadowEdge // e.1 ∈ T} × closedBall (0 : ℂ) 1 × I),
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun := Sum.elim G.ball fun x => G.tube (x.1.1, x.2)
  continuous_toFun := by
    refine G.ball.continuous.sumElim (G.tube.continuous.comp ?_)
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

theorem range_parts (G : Checks.ShadowLinkGraph D) : range (parts G G.tree) = G.treePart := by
  refine (Sum.elim_range _ _).trans (congrArg (range G.ball ∪ ·) (Set.ext fun s => ⟨?_, ?_⟩))
  · rintro ⟨x, rfl⟩
    exact ⟨_, x.1.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(⟨x.1, hx⟩, x.2), rfl⟩

/-- They meet as the corners at the ends of the edges say. -/
theorem parts_eq_of_eq {G G' : Checks.ShadowLinkGraph D} {T : Set (Fin g × Fin 4)}
    (hd : G'.disc = G.disc) (h0 : ∀ e : D.ShadowEdge, e.1 ∈ T → G'.start e = G.start e)
    (h1 : ∀ e : D.ShadowEdge, e.1 ∈ T → G'.stop e = G.stop e)
    {y z : (Fin g × Block) ⊕ ({e : D.ShadowEdge // e.1 ∈ T} × closedBall (0 : ℂ) 1 × I)}
    (h : parts G T y = parts G T z) : parts G' T y = parts G' T z := by
  have key : ∀ (e : {e : D.ShadowEdge // e.1 ∈ T}) z t x,
      G.tube (e.1, z, t) = G.ball x → G'.tube (e.1, z, t) = G'.ball x := by
    intro e z t x h
    obtain ⟨w, rfl⟩ := G.disc.surjective z
    rw [G.tube_eq_ball_iff, ← h0 _ e.2, ← h1 _ e.2] at h
    rw [← hd]
    exact (G'.tube_eq_ball_iff _ _ _ _).2 h
  rcases y with x | ⟨e, z', t⟩ <;> rcases z with x' | ⟨e', z'', t'⟩
  · exact congrArg _ (congrArg _ (G.injective_ball h))
  · exact (key _ _ _ _ h.symm).symm
  · exact key _ _ _ _ h
  · obtain ⟨h2, h3⟩ := Prod.mk.inj (G.injective_tube h)
    exact congrArg _ (congrArg _ (Prod.ext (Subtype.ext h2) h3))

/-- The balls with the tubes along the tree, if the gluing is the one along these tubes. -/
theorem exists_treePart_eq_of_gluing (G : Checks.ShadowLinkGraph D)
    (hG : ∀ e : D.ShadowEdge, e.1 ∈ G.tree → G.stop e = D.gluing e.1 * G.start e) :
    ∃ h : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Function.Injective h ∧
      range h = G.treePart ∧ ∀ p, h p ∈ G.treeBoundary ↔ ∃ k, p.1 k = 0 ∨ p.1 k = 2 / 3 := by
  obtain ⟨F, hF⟩ := exists_treeFilling_eq G.partner_mem G.ncard_tree G.connected
  obtain ⟨U⟩ := F.nonempty_tubes
  obtain ⟨up, down, hup, hdown, -, hR⟩ := exists_double
  let G' := Checks.ShadowLinkGraph.ofHalves U G.disc G.start_zero hR G.norm_disc_eq_one_iff hup
    hdown
  have hd : G'.disc = G.disc := rfl
  have h0 : ∀ e : D.ShadowEdge, e.1 ∈ G.tree → G'.start e = G.start e := fun e he =>
    dif_pos (hF ▸ he)
  have h1 : ∀ e : D.ShadowEdge, e.1 ∈ G.tree → G'.stop e = G.stop e := fun e he =>
    (dif_pos (hF ▸ he)).trans (hG e he).symm
  have hT : range (parts G' G.tree) = range down := hF ▸ (range_parts G').trans
    (Checks.ShadowLinkGraph.treePart_ofHalves U G.disc G.start_zero hR G.norm_disc_eq_one_iff hup
      hdown)
  -- the places of the balls and the tubes in one ball
  choose r hr using fun y => hT.subset (mem_range_self y)
  have hr' : Continuous r := (down.continuous.isClosedEmbedding hdown).isInducing.continuous_iff.2
    ((parts G' G.tree).continuous.congr fun y => (hr y).symm)
  have hr2 : Function.Surjective r := fun p => by
    obtain ⟨y, hy⟩ := hT.superset (mem_range_self p)
    exact ⟨y, hdown ((hr y).trans hy)⟩
  have hq : IsQuotientMap (⟨r, hr'⟩ : C(_, Block)) := IsQuotientMap.of_surjective_continuous hr2 hr'
  have hq' : Function.FactorsThrough (parts G G.tree) (⟨r, hr'⟩ : C(_, Block)) := fun y z hyz =>
    parts_eq_of_eq (G := G') (G' := G) hd.symm (fun e he => (h0 e he).symm)
      (fun e he => (h1 e he).symm) (by rw [← hr, ← hr, show r y = r z from hyz])
  obtain ⟨h, hh⟩ : ∃ h : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ∀ y, h (r y) = parts G G.tree y :=
    ⟨hq.lift _ hq', fun y => DFunLike.congr_fun (hq.lift_comp _ hq') y⟩
  have h2 : ∀ y, parts G' G.tree y ∈ G'.treeBoundary ↔ parts G G.tree y ∈ G.treeBoundary := by
    rintro (x | ⟨e, z, t⟩)
    · refine (ball_mem_treeBoundary_iff G').trans (Iff.trans ?_ (ball_mem_treeBoundary_iff G).symm)
      rw [show G'.tree = G.tree from hF]
    · exact (tube_mem_treeBoundary_iff G' (hF.superset e.2)).trans
        (tube_mem_treeBoundary_iff G e.2).symm
  refine ⟨h, fun p q hpq => ?_, ?_, fun p => ?_⟩
  · obtain ⟨y, rfl⟩ := hr2 p
    obtain ⟨z, rfl⟩ := hr2 q
    rw [hh, hh] at hpq
    exact hdown ((hr y).trans ((parts_eq_of_eq hd h0 h1 hpq).trans (hr z).symm))
  · rw [← range_parts, ← hr2.range_comp]
    exact congrArg range (funext hh)
  · obtain ⟨y, rfl⟩ := hr2 p
    rw [hh, ← h2, ← hr]
    exact Checks.ShadowLinkGraph.down_mem_treeBoundary_iff U G.disc G.start_zero hR
      G.norm_disc_eq_one_iff hup hdown _

/-- **The balls with the tubes along the tree form a ball.** -/
theorem exists_treePart_eq (G : Checks.ShadowLinkGraph D) :
    ∃ h : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Function.Injective h ∧
      range h = G.treePart ∧ ∀ p, h p ∈ G.treeBoundary ↔ ∃ k, p.1 k = 0 ∨ p.1 k = 2 / 3 := by
  -- the gluing along the tubes
  have hp : ∀ e, ¬toLex e < toLex (D.partner e) →
      toLex (D.partner e) < toLex (D.partner (D.partner e)) := fun e h => by
    rw [D.partner_partner]
    exact lt_of_le_of_ne (not_lt.1 h) fun h => D.partner_ne e (toLex.injective h)
  let D' : FundamentalShadowLink g := { D with
    gluing := fun e => if h : toLex e < toLex (D.partner e) then G.stop ⟨e, h⟩ * (G.start ⟨e, h⟩)⁻¹
      else G.start ⟨D.partner e, hp e h⟩ * (G.stop ⟨D.partner e, hp e h⟩)⁻¹
    gluing_apply := fun e => by
      split_ifs with h
      · rw [Equiv.Perm.mul_apply, ← G.stop_zero ⟨e, h⟩]
        exact congrArg _ ((Equiv.Perm.inv_eq_iff_eq).2 (G.start_zero ⟨e, h⟩).symm)
      · rw [Equiv.Perm.mul_apply, ← G.start_zero ⟨D.partner e, hp e h⟩]
        refine congrArg _ (Equiv.Perm.inv_eq_iff_eq.2
          ((G.stop_zero ⟨D.partner e, hp e h⟩).trans ?_).symm)
        rw [D.partner_partner]
    gluing_partner := fun e => by
      by_cases h : toLex e < toLex (D.partner e)
      · have h1 : ¬toLex (D.partner e) < toLex (D.partner (D.partner e)) := by
          rw [D.partner_partner]
          exact h.not_gt
        rw [dif_pos h, dif_neg h1]
        simp only [D.partner_partner]
        rw [mul_inv_rev, inv_inv]
      · rw [dif_neg h, dif_pos (hp e h), mul_inv_rev, inv_inv] }
  exact exists_treePart_eq_of_gluing (D := D') { G with } fun e _ => by
    rw [show D'.gluing e.1 = _ from dif_pos e.2]
    exact (inv_mul_cancel_right _ _).symm

/-- **So its boundary is a bicollared sphere if it is locally flat.** -/
theorem exists_bicollar_of_isSubmanifold (G : Checks.ShadowLinkGraph D)
    (h : TopManifold.IsSubmanifold 3 3 G.treePart) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsOpenEmbedding c ∧ (range fun s => c (s, 0)) = G.treeBoundary := by
  obtain ⟨f, hf, hf1, hf2⟩ := exists_treePart_eq G
  obtain ⟨b, hb⟩ := exists_homeomorph_ball
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨c, hc, hc0, -⟩ := h.exists_bicollar_boundary
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
    (hf1 ▸ (isCompact_range f.continuous).isClosed)
  -- the ball, with its boundary
  let E : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ G.treePart := b.symm.trans
    ((f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hf1))
  have hE : ∀ p, (E (b p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = f p := fun p =>
    congrArg f (b.symm_apply_apply p)
  have hE1 : ∀ x, E x ∈ TopManifold.boundary 3 G.treePart ↔
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun x => by
    rw [← mem_preimage, TopManifold.preimage_boundary, TopManifold.boundary_closedBall]
    rfl
  let j : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → TopManifold.boundary 3 G.treePart := fun s =>
    ⟨E ⟨s, sphere_subset_closedBall s.2⟩, (hE1 _).2 (norm_eq_of_mem_sphere s)⟩
  have hj : IsHomeomorph j := isHomeomorph_iff_continuous_bijective.2
    ⟨(E.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _,
      fun s t h => Subtype.ext (Subtype.mk.inj (E.injective (congrArg Subtype.val h))),
      fun y => ⟨⟨E.symm y, mem_sphere_zero_iff_norm.2 ((hE1 _).1 (by
        rw [E.apply_symm_apply]
        exact y.2))⟩, Subtype.ext (E.apply_symm_apply y)⟩⟩
  refine ⟨c ∘ Prod.map j id, hc.comp (hj.isOpenEmbedding.prodMap .id), Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl⟩
    change c (j s, 0) ∈ _
    rw [hc0]
    obtain ⟨p, hp⟩ := b.surjective ⟨s, sphere_subset_closedBall s.2⟩
    change (E ⟨s, _⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ _
    rw [← hp, hE, hf2, ← hb, hp]
    exact norm_eq_of_mem_sphere s
  · intro hy
    obtain ⟨p, rfl⟩ : y ∈ range f := hf1 ▸ union_subset_union (image_subset_range _ _)
      (image_mono fun _ h => h.1) hy
    exact ⟨⟨b p, mem_sphere_zero_iff_norm.2 ((hb p).2 ((hf2 p).1 hy))⟩, (hc0 _).trans (hE p)⟩

end FurtherNotions.ShadowDrawing
