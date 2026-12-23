/-
Drawn graphs with thin tubes.
-/
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Funnel
import Canon.Lemmas.FurtherNotions.ShadowDrawing.TreePart

/-!
# Thin tubes

A graph in the 3-sphere is thickened to balls and tubes, and the balls with the tubes along a
maximal tree are locally flat.  If the other tubes are made thinner away from their ends, the whole
thickened graph is locally flat.

## Main definitions and results

* `FurtherNotions.ShadowDrawing.thin`: the graph with thinner tubes.
* `FurtherNotions.ShadowDrawing.isSubmanifold_thin`: it is locally flat.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

variable {g : ℕ} {D : FundamentalShadowLink g} (G : Checks.ShadowLinkGraph D)

open Classical in
/-- The width of the tubes. -/
def width (e : D.ShadowEdge) (t : I) : ℝ :=
  if e.1 ∈ G.tree then 1 else max (t : ℝ) (1 - t)

theorem continuous_width (e : D.ShadowEdge) : Continuous (width G e) := by
  unfold width
  split_ifs <;> fun_prop

theorem width_pos (e : D.ShadowEdge) (t : I) : 0 < width G e t := by
  unfold width
  split_ifs
  · exact one_pos
  · rcases le_total (t : ℝ) (1 / 2) with h | h
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left (by linarith)

theorem width_le (e : D.ShadowEdge) (t : I) : width G e t ≤ 1 := by
  unfold width
  split_ifs
  · exact le_rfl
  · exact max_le t.2.2 (by linarith [t.2.1])

theorem width_end (e : D.ShadowEdge) {t : I} (ht : t = 0 ∨ t = 1) : width G e t = 1 := by
  unfold width
  rcases ht with rfl | rfl <;> simp

/-- The width times a point of the disc lies in the disc. -/
theorem width_mem (e : D.ShadowEdge) (z : closedBall (0 : ℂ) 1) (t : I) :
    (width G e t : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (width_pos G e t).le]
  exact mul_le_one₀ (width_le G e t) (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)

/-- The map that makes the tubes thinner. -/
def narrow :
    C(D.ShadowEdge × closedBall (0 : ℂ) 1 × I, D.ShadowEdge × closedBall (0 : ℂ) 1 × I) where
  toFun x := (x.1, ⟨_, width_mem G x.1 x.2.1 x.2.2⟩, x.2.2)
  continuous_toFun := continuous_prod_of_discrete_left.2 fun e =>
    continuous_const.prodMk (((Complex.continuous_ofReal.comp ((continuous_width G e).comp
      continuous_snd)).mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _ |>.prodMk
        continuous_snd)

theorem injective_narrow : Function.Injective (narrow G) := by
  rintro ⟨e, z, t⟩ ⟨e', z', t'⟩ h
  obtain ⟨h0, h1⟩ := Prod.mk.inj h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h1
  obtain rfl : e = e' := h0
  obtain rfl : t = t' := h2
  have h2 : (z : ℂ) = z' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (width_pos G e t).ne')
    (congrArg Subtype.val h1)
  rw [Subtype.ext h2]

theorem narrow_eq {e : D.ShadowEdge} {t : I} (h : width G e t = 1) (z : closedBall (0 : ℂ) 1) :
    narrow G (e, z, t) = (e, z, t) :=
  congrArg (fun z => (e, z, t)) (Subtype.ext (by
    change (width G e t : ℂ) * z = z
    rw [h, Complex.ofReal_one, one_mul]))

theorem mem_range_narrow_iff {e : D.ShadowEdge} {z : closedBall (0 : ℂ) 1} {t : I} :
    (e, z, t) ∈ range (narrow G) ↔ ‖(z : ℂ)‖ ≤ width G e t := by
  have h0 := width_pos G e t
  constructor
  · rintro ⟨⟨e', z', t'⟩, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    obtain rfl : e' = e := h1
    obtain rfl : t' = t := h4
    have h5 : (width G e' t' : ℂ) * z' = z := congrArg Subtype.val h3
    rw [← h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact mul_le_of_le_one_right h0.le (mem_closedBall_zero_iff.1 z'.2)
  · intro h
    refine ⟨(e, ⟨(z : ℂ) / width G e t, ?_⟩, t), congrArg (fun z => (e, z, t)) (Subtype.ext ?_)⟩
    · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
      exact (div_le_one h0).2 h
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')

/-- **The graph with thinner tubes** off the tree. -/
def thin : Checks.ShadowLinkGraph D where
  __ := G
  tube := G.tube.comp (narrow G)
  injective_tube := G.injective_tube.comp (injective_narrow G)
  tube_zero e w :=
    (congrArg G.tube (narrow_eq G (width_end G e (Or.inl rfl)) _)).trans (G.tube_zero e w)
  tube_one e w :=
    (congrArg G.tube (narrow_eq G (width_end G e (Or.inr rfl)) _)).trans (G.tube_one e w)
  eq_of_tube_eq_ball e _ t x := G.eq_of_tube_eq_ball e _ t x

/-- The points of the thinner tubes. -/
theorem tube_mem_range_thin_iff {e : D.ShadowEdge} {z : closedBall (0 : ℂ) 1} {t : I} :
    G.tube (e, z, t) ∈ range (thin G).tube ↔ ‖(z : ℂ)‖ ≤ width G e t := by
  rw [← mem_range_narrow_iff G]
  exact (range_comp G.tube (narrow G)).symm ▸ G.injective_tube.mem_set_image

/-- The tubes along the tree are not changed. -/
theorem treePart_thin : (thin G).treePart = G.treePart := by
  refine congrArg (range G.ball ∪ ·) (image_congr ?_)
  rintro ⟨e, z, t⟩ he
  exact congrArg G.tube (narrow_eq G (if_pos he) z)

/-- The whole graph. -/
theorem treePart_union : range G.ball ∪ range (thin G).tube =
    G.treePart ∪ (thin G).tube '' {x | x.1.1 ∉ G.tree} := by
  rw [← treePart_thin, Checks.ShadowLinkGraph.treePart, union_assoc, ← image_union]
  refine congrArg (range G.ball ∪ ·) ?_
  rw [← image_univ]
  exact congrArg _ (eq_univ_of_forall fun x => em _).symm

/-- The points of the other tubes in the balls and the tubes along the tree. -/
theorem tube_mem_treePart {e : D.ShadowEdge} (he : e.1 ∉ G.tree) {z : closedBall (0 : ℂ) 1} {t : I}
    (h : G.tube (e, z, t) ∈ G.treePart) : t = 0 ∨ t = 1 := by
  rcases h with ⟨x, hx⟩ | ⟨x, hx, hx'⟩
  · exact G.eq_of_tube_eq_ball _ _ _ _ hx.symm
  · rw [G.injective_tube hx'] at hx
    exact (he hx).elim

/-- The whole graph is locally flat at the ends of the thinner tubes. -/
theorem isFlatSideAt_rim {e : D.ShadowEdge} (he : e.1 ∉ G.tree) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) {t : I} (ht : t = 0 ∨ t = 1)
    (h : TopManifold.IsFlatSideAt 2 G.treePart (G.tube (e, z, t))) :
    TopManifold.IsFlatSideAt 2 (range G.ball ∪ range (thin G).tube) (G.tube (e, z, t)) := by
  obtain ⟨w, rfl⟩ := G.disc.surjective z
  have key : ∀ (v : Fin g) (π : Equiv.Perm (Fin 4)) (f : I ≃ₜ I), f 0 = t →
      (∀ k, f k = 0 ∨ f k = 1 → k = 0 ∨ k = 1) → (∀ k, width G e (f k) = max (k : ℝ) (1 - k)) →
      (∀ w, G.tube (e, G.disc w, f 0) = G.ball (v, permBlock π (slab 1 w))) →
      TopManifold.IsFlatSideAt 2 (range G.ball ∪ range (thin G).tube)
        (G.tube (e, G.disc w, t)) := by
    intro v π f hf hf' hfw h0
    subst hf
    let τ : C(stdSimplex ℝ (Fin 3) × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (tubeAt G e).comp ⟨fun x => (x.1, f x.2), by fun_prop⟩
    have hτ : Function.Injective τ := (injective_tubeAt G e).comp fun x y h =>
      Prod.ext (Prod.mk.inj h).1 (f.injective (Prod.mk.inj h).2)
    have hK : IsClosed ((thin G).tube '' {x | x.1 ≠ e} ∪ τ '' {x | 1 / 2 ≤ (x.2 : ℝ)}) :=
      (((isClosed_discrete {e' | e' ≠ e}).preimage continuous_fst).isCompact.image
        (thin G).tube.continuous).isClosed.union ((isClosed_le continuous_const
          (continuous_subtype_val.comp continuous_snd)).isCompact.image τ.continuous).isClosed
    refine isFlatSideAt_end (injective_ballAt G v) hτ h0 (P := G.treePart)
      (h := fun w => 1 - ‖(G.disc w : ℂ)‖) ?_ (fun w k h => hf' k (tube_mem_treePart G he h))
      (by fun_prop) (fun w => sub_nonneg.2 (mem_closedBall_zero_iff.1 (G.disc w).2))
      (fun w hw => by rw [(G.norm_disc_eq_one_iff w).2 hw, sub_self])
      ((G.norm_disc_eq_one_iff w).1 hz) h hK.isOpen_compl ?_ fun y hy => ⟨?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact Or.inl ⟨(v, p), rfl⟩
    · rintro (⟨⟨e', z', t'⟩, h1, h2⟩ | ⟨x, hx, h1⟩)
      · exact h1 (congrArg Prod.fst (G.injective_tube h2))
      · rw [hτ h1] at hx
        norm_num at hx
    · rintro (hy' | ⟨⟨e', z', t'⟩, rfl⟩)
      · exact Or.inl (Or.inl hy')
      · obtain rfl : e' = e := by_contra fun h => hy (Or.inl ⟨_, h, rfl⟩)
        obtain ⟨k, rfl⟩ := f.surjective t'
        obtain ⟨w', hw'⟩ := G.disc.surjective (narrow G (e', z', f k)).2.1
        have h1 : τ (w', k) = (thin G).tube (e', z', f k) :=
          congrArg (fun z => G.tube (e', z, f k)) hw'
        have h2 : (k : ℝ) < 1 / 2 := not_le.1 fun h => hy (Or.inr ⟨_, h, h1⟩)
        have h3 : ‖(G.disc w' : ℂ)‖ ≤ width G e' (f k) :=
          (tube_mem_range_thin_iff G).1 ⟨_, h1.symm⟩
        rw [hfw, max_eq_right (by linarith)] at h3
        exact Or.inr ⟨w', k, by linarith, h1⟩
    · rintro (hy' | ⟨w', k, hk, rfl⟩)
      · rw [treePart_union]
        exact Or.inl hy'
      · exact Or.inr ((tube_mem_range_thin_iff G).2
          ((le_max_of_le_right (le_sub_comm.1 hk)).trans (hfw k).ge))
  have hw : ∀ t : I, width G e t = max (t : ℝ) (1 - t) := fun t => if_neg he
  rcases ht with rfl | rfl
  · exact key e.1.1 (G.start e) (.refl I) rfl (fun _ => id) hw (G.tube_zero e)
  · refine key (D.partner e.1).1 (G.stop e) unitInterval.symmHomeomorph unitInterval.symm_zero
      (fun k h => (h.imp unitInterval.symm_eq_zero.1 unitInterval.symm_eq_one.1).symm)
      (fun k => (hw _).trans ?_) fun w =>
        (congrArg (fun t => G.tube (e, G.disc w, t)) unitInterval.symm_zero).trans (G.tube_one e w)
    change max (1 - (k : ℝ)) (1 - (1 - k)) = _
    rw [sub_sub_cancel, max_comm]

/-- Open sets of points inside a tube are open in the 3-sphere. -/
theorem isOpen_image_tube (e : D.ShadowEdge) {V : Set (ℂ × ℝ)} (hV : IsOpen V)
    (hV' : V ⊆ closedBall 0 1 ×ˢ I) :
    IsOpen (G.tube '' {x | x.1 = e ∧ ((x.2.1 : ℂ), (x.2.2 : ℝ)) ∈ V}) := by
  let c : closedBall (0 : ℂ) 1 × I → ℂ × ℝ := Prod.map Subtype.val Subtype.val
  have hc : Continuous c := continuous_subtype_val.prodMap continuous_subtype_val
  have hc' : Function.Injective c := Subtype.val_injective.prodMap Subtype.val_injective
  have hr : V ⊆ range c := fun x hx => ⟨(⟨x.1, (hV' hx).1⟩, ⟨x.2, (hV' hx).2⟩), rfl⟩
  have ht : Function.Injective fun x => G.tube (e, x) :=
    G.injective_tube.comp (Prod.mk_right_injective e)
  have h := isOpen_image (by simp [Complex.finrank_real_complex]) hV
    ((continuousOn_extend hc hc' (f := fun x => G.tube (e, x)) (by fun_prop)
      fun _ => G.tube (e, 0, 0)).mono hr) ((injOn_extend hc' ht _).mono hr)
  convert h using 1
  ext y
  constructor
  · rintro ⟨⟨e', x⟩, ⟨rfl, hx⟩, rfl⟩
    exact ⟨c x, hx, hc'.extend_apply _ _ _⟩
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨x, rfl⟩ := hr hx
    exact ⟨(e, x), ⟨rfl, hx⟩, (hc'.extend_apply (fun x => G.tube (e, x)) _ _).symm⟩

/-- The whole graph is locally flat at the walls of the thinner tubes. -/
theorem isFlatSideAt_wall {e : D.ShadowEdge} (he : e.1 ∉ G.tree) {z : closedBall (0 : ℂ) 1} {t : I}
    (hz : ‖(z : ℂ)‖ = width G e t) (ht : t ≠ 0) (ht' : t ≠ 1) :
    TopManifold.IsFlatSideAt 2 (range G.ball ∪ range (thin G).tube) (G.tube (e, z, t)) := by
  have hz0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (hz ▸ (width_pos G e t).ne')
  let f : D.ShadowEdge × closedBall (0 : ℂ) 1 × I → EuclideanSpace ℝ (Fin 2) × ℝ := fun x =>
    (WithLp.toLp 2 ![((x.2.1 : ℂ) / z).im, x.2.2], width G e x.2.2 - ‖(x.2.1 : ℂ)‖)
  have hf : Continuous f := by
    have h1 : Continuous fun x : D.ShadowEdge × closedBall (0 : ℂ) 1 × I => (x.2.1 : ℂ) := by
      fun_prop
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)).prodMk
      (((continuous_width G e).comp (by fun_prop)).sub h1.norm)
    fin_cases k
    · exact Complex.continuous_im.comp (h1.div_const _)
    · exact continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  let V : Set (ℂ × ℝ) := {x | (‖x.1‖ < 1 ∧ 0 < x.2 ∧ x.2 < 1) ∧ 0 < (x.1 / z).re}
  have hV : IsOpen V :=
    ((isOpen_lt continuous_fst.norm continuous_const).inter ((isOpen_lt continuous_const
      continuous_snd).inter (isOpen_lt continuous_snd continuous_const))).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_fst.div_const _)))
  have hV' : V ⊆ closedBall 0 1 ×ˢ I := fun x hx =>
    ⟨mem_closedBall_zero_iff.2 hx.1.1.le, hx.1.2.1.le, hx.1.2.2.le⟩
  have hF : ∀ x, Function.extend G.tube f 0 (G.tube x) = f x := G.injective_tube.extend_apply _ _
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht' (Subtype.ext h)
  have hz1 : ‖(z : ℂ)‖ < 1 := by
    rw [hz, width, if_neg he]
    exact max_lt ht1 (by linarith)
  refine .of_injOn (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩)
    (isOpen_image_tube G e hV hV')
    ((continuousOn_extend G.tube.continuous G.injective_tube hf 0).mono (image_subset_range _ _))
    ?_ ?_ ⟨_, ⟨rfl, ⟨hz1, ht0, ht1⟩, ?_⟩, rfl⟩ ?_
  · rintro _ ⟨⟨e', y, s⟩, ⟨rfl, -, hy⟩, rfl⟩ _ ⟨⟨e'', y', s'⟩, ⟨rfl, -, hy'⟩, rfl⟩ h
    rw [hF, hF] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : s = s' := Subtype.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1)
    have h3 : ((y : ℂ) / z).im = ((y' : ℂ) / z).im :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have h4 : ‖(y : ℂ)‖ = ‖(y' : ℂ)‖ := sub_right_injective h2
    have h5 : ((y : ℂ) / z).re ^ 2 = ((y' : ℂ) / z).re ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_im, ← Complex.sq_norm_sub_sq_im, h3, norm_div, norm_div, h4]
    exact congrArg (fun y => G.tube (e'', y, s)) (Subtype.ext ((div_left_inj' hz0).1
      (Complex.ext ((sq_eq_sq₀ hy.le hy'.le).1 h5) h3)))
  · rintro _ ⟨⟨e', y, s⟩, ⟨rfl, ⟨-, h1, h2⟩, -⟩, rfl⟩
    rw [hF]
    change _ ∨ _ ↔ 0 ≤ width G e' s - ‖(y : ℂ)‖
    rw [tube_mem_range_thin_iff, sub_nonneg]
    refine or_iff_right ?_
    rintro ⟨x, hx⟩
    rcases G.eq_of_tube_eq_ball _ _ _ _ hx.symm with rfl | rfl
    exacts [h1.ne rfl, h2.ne rfl]
  · change 0 < ((z : ℂ) / z).re
    rw [div_self hz0, Complex.one_re]
    exact one_pos
  · rw [hF]
    exact sub_eq_zero.2 hz.symm

/-- **The whole graph is locally flat** if the balls with the tubes along the tree are and the other
tubes are thin. -/
theorem isSubmanifold_thin (h : TopManifold.IsSubmanifold 3 3 G.treePart) :
    TopManifold.IsSubmanifold 3 3 (range (thin G).ball ∪ range (thin G).tube) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have h0 := TopManifold.boundary_eq_empty_of_chartedSpace (n := 3)
    (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hS : ∀ (G : Checks.ShadowLinkGraph D) (S : Set D.ShadowEdge),
      IsClosed (G.tube '' {x | x.1 ∈ S}) := fun G S =>
    (((isClosed_discrete S).preimage continuous_fst).isCompact.image G.tube.continuous).isClosed
  have hP : IsClosed G.treePart :=
    (isCompact_range G.ball.continuous).isClosed.union (hS G {e | e.1 ∈ G.tree})
  have hK : IsClosed ((thin G).tube '' {x | x.1.1 ∉ G.tree}) := hS _ {e | e.1 ∉ G.tree}
  refine TopManifold.isSubmanifold_of_flatSide (n := 2) h.1 h0 fun x hx => ?_
  have hx' : x ∈ range G.ball ∪ range (thin G).tube := by
    have := (hP.union hK).frontier_subset
    rw [← treePart_union] at this
    exact this hx
  have hflat : x ∈ G.treePart → TopManifold.IsFlatSideAt 2 G.treePart x := fun h1 =>
    h.isFlatSideAt h0 hP x ⟨subset_closure h1, fun h2 => hx.2 (interior_mono (by
      change _ ⊆ range G.ball ∪ range (thin G).tube
      rw [treePart_union]
      exact subset_union_left) h2)⟩
  by_cases hxK : x ∈ (thin G).tube '' {x | x.1.1 ∉ G.tree}
  · obtain ⟨⟨e, z, t⟩, he, rfl⟩ := hxK
    have hz : ‖(z : ℂ)‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hz => hx.2 ?_)
      obtain ⟨W, hW, h1, h2⟩ := exists_isOpen_tube (thin G) e hz t
      exact mem_interior.2 ⟨W, h2.trans (union_subset_union (image_subset_range _ _)
        (image_subset_range _ _)), hW, h1⟩
    by_cases ht : t = 0 ∨ t = 1
    · have h1 : (thin G).tube (e, z, t) = G.tube (e, z, t) :=
        congrArg G.tube (narrow_eq G (width_end G e ht) z)
      rw [h1] at hflat ⊢
      refine isFlatSideAt_rim G he hz ht (hflat (Or.inl ?_))
      obtain ⟨w, rfl⟩ := G.disc.surjective z
      rcases ht with rfl | rfl
      exacts [⟨_, (G.tube_zero e w).symm⟩, ⟨_, (G.tube_one e w).symm⟩]
    · refine isFlatSideAt_wall G he ?_ (fun h => ht (Or.inl h)) fun h => ht (Or.inr h)
      change ‖(width G e t : ℂ) * z‖ = width G e t
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (width_pos G e t).le]
  · refine (hflat ?_).of_eq_near hK.isOpen_compl hxK fun y hy => ?_
    · rw [treePart_union] at hx'
      exact hx'.resolve_right hxK
    · change _ ↔ y ∈ range G.ball ∪ range (thin G).tube
      rw [treePart_union]
      exact (or_iff_left hy).symm

end FurtherNotions.ShadowDrawing
