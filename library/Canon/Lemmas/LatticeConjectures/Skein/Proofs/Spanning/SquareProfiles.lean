/-
States whose coupons are rectangles of given profiles.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateShape
import Canon.Lemmas.LatticeConjectures.Skein.UnitInterval

/-!
# States with other rectangles as coupons

The squares of the coupons of a state may be replaced by other rectangles in the planes of the
vertices that reach the top bases at the height `3 / 4` and contain the three legs. The data so
obtained are loose and isotopic in the core, as the profiles of two rectangles may be
interpolated linearly.

## Main definitions

* `LatticeConjectures.Skein.IsSquareProfiles`: the two profiles of a rectangle at each vertex.
* `LatticeConjectures.Skein.ThickGraph.squareShape`: the state with these rectangles.

## Main results

* `LatticeConjectures.Skein.ThickGraph.squareShape_isLoose`: it is loose.
* `LatticeConjectures.Skein.ThickGraph.isLooseIsotopic_squareShape`: any two are isotopic in the
  core.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Topology Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

/-- Profiles of a rectangle at every vertex: increasing on the unit interval, with values in the
core of the chart, wider than the legs and with top at the height `3 / 4`. -/
structure IsSquareProfiles {V : Type*} (A B : V → ℝ → ℝ) : Prop where
  contDiff_fst : ∀ v, ContDiff ℝ ∞ (A v)
  contDiff_snd : ∀ v, ContDiff ℝ ∞ (B v)
  deriv_fst_pos : ∀ v, ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (A v) x
  deriv_snd_pos : ∀ v, ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (B v) x
  fst_mem : ∀ v x, A v x ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)
  snd_mem : ∀ v x, B v x ∈ Ioo (-(1 / 2) : ℝ) (5 / 4)
  fst_zero : ∀ v, A v 0 < -1
  fst_one : ∀ v, 1 < A v 1
  snd_one : ∀ v, B v 1 = 3 / 4

/-- Linear interpolations of profiles are profiles. -/
theorem IsSquareProfiles.mix {V : Type*} {A B A' B' : V → ℝ → ℝ} (h : IsSquareProfiles A B)
    (h' : IsSquareProfiles A' B') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSquareProfiles (fun v x => (1 - t) * A v x + t * A' v x)
      fun v x => (1 - t) * B v x + t * B' v x := by
  have hd : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ x,
      0 < deriv f x → 0 < deriv g x → 0 < deriv (fun x => (1 - t) * f x + t * g x) x :=
    fun {f g} hf hg x h1 h2 => by
      rw [(((hf.differentiable (by simp) x).hasDerivAt.const_mul (1 - t)).fun_add
        ((hg.differentiable (by simp) x).hasDerivAt.const_mul t)).deriv]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using h1
      · nlinarith [mul_pos ht0 h2, mul_nonneg (sub_nonneg.2 ht.2) h1.le]
  have hmix : ∀ {lo hi a b : ℝ}, a ∈ Ioo lo hi → b ∈ Ioo lo hi →
      (1 - t) * a + t * b ∈ Ioo lo hi := fun {lo hi a b} ha hb => by
    have := convex_Ioo lo hi ha hb (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simpa using this
  exact ⟨fun v => (contDiff_const.mul (h.contDiff_fst v)).add
      (contDiff_const.mul (h'.contDiff_fst v)),
    fun v => (contDiff_const.mul (h.contDiff_snd v)).add
      (contDiff_const.mul (h'.contDiff_snd v)),
    fun v x hx => hd (h.contDiff_fst v) (h'.contDiff_fst v) x (h.deriv_fst_pos v x hx)
      (h'.deriv_fst_pos v x hx),
    fun v x hx => hd (h.contDiff_snd v) (h'.contDiff_snd v) x (h.deriv_snd_pos v x hx)
      (h'.deriv_snd_pos v x hx),
    fun v x => hmix (h.fst_mem v x) (h'.fst_mem v x),
    fun v x => hmix (h.snd_mem v x) (h'.snd_mem v x),
    fun v => (hmix (lo := -(3 / 2)) (hi := -1) ⟨(h.fst_mem v 0).1, h.fst_zero v⟩
      ⟨(h'.fst_mem v 0).1, h'.fst_zero v⟩).2,
    fun v => (hmix (lo := 1) (hi := 3 / 2) ⟨h.fst_one v, (h.fst_mem v 1).2⟩
      ⟨h'.fst_one v, (h'.fst_mem v 1).2⟩).1,
    fun v => by rw [h.snd_one, h'.snd_one]; ring⟩

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable (G : ThickGraph Γ) [Fintype V] [Fintype E]
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C)
  (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)

/-- The state whose coupons are the rectangles of the given profiles. -/
abbrev squareShape (A B : V → ℝ → ℝ) : Shape C :=
  Shape.mk (G.stateGraph hΓ up) (G.stateShape hΓ up col φ).colouring
    (G.stateShape hΓ up col φ).strand (G.stateShape hΓ up col φ).framing
    fun c q => G.vertexMap ((Fintype.equivFin V).symm c)
      (A ((Fintype.equivFin V).symm c) q.1, B ((Fintype.equivFin V).symm c) q.2, 0)

omit [Fintype V] [Fintype E] in
/-- The coupons of a state have the profiles of `couponSquare`. -/
theorem isSquareProfiles_couponSquare :
    IsSquareProfiles (fun (_ : V) x => 29 / 25 * bend (2 * x - 1))
      fun _ y => 1 / 2 + 1 / 4 * bend (2 * y - 1) := by
  have hb : ContDiff ℝ ∞ fun x : ℝ => bend (2 * x - 1) :=
    contDiff_bend.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun _ => contDiff_const.mul hb, fun _ => contDiff_const.add (contDiff_const.mul hb),
    fun _ x hx => ?_, fun _ x hx => ?_, fun _ x => ?_, fun _ x => ?_, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_bend_affine hx
    rw [(hd.const_mul _).deriv]
    positivity
  · obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_bend_affine hx
    rw [((hd.const_mul _).const_add _).deriv]
    positivity
  · obtain ⟨h1, h2⟩ := bend_mem (2 * x - 1)
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := bend_mem (2 * x - 1)
    constructor <;> linarith
  all_goals intro; norm_num [bend]

variable {A B : V → ℝ → ℝ} (hAB : IsSquareProfiles A B)

omit [Fintype V] in
include hAB in
/-- A rectangle lies in the core of the chart of its vertex. -/
theorem squareProfile_mem (v : V) (q : ℝ × ℝ) :
    ((A v q.1, B v q.2, 0) : ℝ × ℝ × ℝ) ∈ vertexCoreDom :=
  ⟨hAB.fst_mem v q.1, hAB.snd_mem v q.2, by norm_num⟩

omit [Fintype V] [Fintype E] in
/-- A point of a middle line between the two coupons lies in the core. -/
theorem corePoint_mem_core (e : E) {t : ℝ} (ht : t ∈ Icc (-(1 / 16) : ℝ) (17 / 16)) :
    G.corePoint e t ∈ G.core := by
  have hleg : ∀ d, ∀ y ∈ Ioo (-(1 / 2) : ℝ) (5 / 4),
      ((legPosition Γ G.base d, y, 0) : ℝ × ℝ × ℝ) ∈ vertexCoreDom := fun d y hy => by
    obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base d
    exact ⟨⟨by linarith, by linarith⟩, hy, by norm_num⟩
  rcases G.corePoint_cases e t with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;>
    refine (?_ : G.corePoint e t ∈ G.core) <;> rw [he]
  · exact G.vertexMap_mem_core (hleg _ _ ⟨by linarith [ht.1], by linarith⟩)
  · exact G.bandMap_mem_core ⟨h, by norm_num, by norm_num⟩
  · exact G.vertexMap_mem_core (hleg _ _ ⟨by linarith [ht.2], by linarith⟩)

include hAB in
/-- A state with rectangles lies in the core. -/
theorem shapePoints_squareShape_subset :
    shapePoints (G.squareShape hΓ up col φ A B) ⊆ G.core := by
  rintro p (hp | hp) <;> simp only [mem_iUnion, mem_image] at hp
  · obtain ⟨r, s, hs, rfl⟩ := hp
    refine G.corePoint_mem_core _ ⟨?_, ?_⟩
    · rw [← edgeParam_zero_one.1]
      exact strictMonoOn_edgeParam.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
    · rw [← edgeParam_zero_one.2]
      exact strictMonoOn_edgeParam.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  · obtain ⟨c, q, -, rfl⟩ := hp
    exact G.vertexMap_mem_core (squareProfile_mem hAB _ q)

omit [Fintype V] [Fintype E] in
include hAB in
/-- The rectangle of a vertex has the derivative of its two profiles. -/
theorem fderiv_squareProfile (v : V) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => G.vertexMap v (A v q.1, B v q.2, 0)) q =
      (fderiv ℝ (G.vertexMap v) (A v q.1, B v q.2, 0)).comp
        (((deriv (A v) q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((deriv (B v) q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) :=
  ((((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
    (vertexCoreDom_subset (squareProfile_mem hAB v q)))).differentiableAt
      (by simp)).hasFDerivAt.comp q
    ((((hAB.contDiff_fst v).differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt
      (f := Prod.fst) q hasFDerivAt_fst).prodMk
      ((((hAB.contDiff_snd v).differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt
        (f := Prod.snd) q hasFDerivAt_snd).prodMk (hasFDerivAt_const _ q)))).fderiv

omit [Fintype V] [Fintype E] in
include hAB in
/-- A middle line meets a rectangle at one of its two ends only, on the top of the rectangle. -/
theorem exists_level_of_corePoint_eq_squareProfile {e : E} {v : V} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1)
    (h : G.corePoint e (edgeParam s) = G.vertexMap v (A v q.1, B v q.2, 0)) :
    ∃ b, edgeParam s = edgeParam (level b) ∧ B v q.2 = 3 / 4 ∧ Γ.vert (G.endDart e b) = v := by
  have hy := (strictMonoOn_of_deriv_pos_Icc (hAB.contDiff_snd v)
    (hAB.deriv_snd_pos v)).monotoneOn hq (right_mem_Icc.2 zero_le_one) hq.2
  rw [hAB.snd_one v] at hy
  obtain ⟨hlo, hhi⟩ := edgeParam_zero_one
  have hm0 := strictMonoOn_edgeParam.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  have hm1 := strictMonoOn_edgeParam.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  have hdom := vertexCoreDom_subset (squareProfile_mem hAB v q)
  rcases G.corePoint_cases e (edgeParam s) with ⟨ht, he⟩ | ⟨ht, he⟩ | ⟨ht, he⟩ <;> rw [he] at h
  · obtain ⟨hv, hp⟩ := G.vertexMap_inj (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩)
      hdom h
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hp
    simp only at this
    exact ⟨false, by simp only [level]; norm_num; linarith, by linarith, hv⟩
  · exact absurd h (G.bandMap_ne_vertexMap _ (midLine_mem_bandDom ht) _ hdom
      (by change B v q.2 ≤ 1; linarith))
  · obtain ⟨hv, hp⟩ := G.vertexMap_inj (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩)
      hdom h
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hp
    simp only at this
    exact ⟨true, by simp only [level]; norm_num; linarith, by linarith, hv⟩

include hAB in
/-- The ribbon of a dart at a vertex has a leg at the top of the rectangle of the vertex, where
the rectangle passes the place of the dart. -/
theorem isLegAt_squareShape (c : Fin (G.squareShape hΓ up col φ A B).graph.coupons) {d : D}
    {x : ℝ} (hd : Γ.vert d = (Fintype.equivFin V).symm c) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hpos : A ((Fintype.equivFin V).symm c) x = legPosition Γ G.base d) :
    IsLegAt ((G.squareShape hΓ up col φ A B).strand (Fintype.equivFin E (Γ.edge d)))
      ((G.squareShape hΓ up col φ A B).framing (Fintype.equivFin E (Γ.edge d)))
      ((G.squareShape hΓ up col φ A B).plaque c) (G.isHead d) true x := by
  set v := (Fintype.equivFin V).symm c with hv
  obtain ⟨δ, hδ, h1, h2, h3⟩ := G.core_end (Γ.edge d) (G.isHead d)
  rw [G.endDart_isHead, hd] at h1 h2 h3
  have hy := hAB.deriv_snd_pos v 1 (right_mem_Icc.2 zero_le_one)
  have hx' := hAB.deriv_fst_pos v x (Ioo_subset_Icc_self hx)
  have hfd := G.fderiv_squareProfile hAB v (x, level true)
  have hq : ((A v x, B v (level true), 0) : ℝ × ℝ × ℝ) =
      (legPosition Γ G.base d, 3 / 4, 0) := by
    simp [level, hpos, hAB.snd_one]
  rw [hq] at hfd
  have hdet := (G.vertexMap_positive v).det_pos _ (hq ▸
    vertexCoreDom_subset (squareProfile_mem hAB v (x, level true)))
  change IsLegAt
    (fun s => G.corePoint ((Fintype.equivFin E).symm (Fintype.equivFin E (Γ.edge d)))
      (edgeParam s))
    (fun s => G.coreFraming ((Fintype.equivFin E).symm (Fintype.equivFin E (Γ.edge d)))
      (edgeParam s))
    (fun q : ℝ × ℝ => G.vertexMap v (A v q.1, B v q.2, 0)) _ _ _
  rw [Equiv.symm_apply_apply]
  refine ⟨h1.trans (congrArg (G.vertexMap v) hq).symm,
    ⟨0, δ / deriv (B v) 1, by positivity, ?_⟩, ?_⟩
  · rw [h3, hfd, zero_smul, zero_add]
    simp only [ContinuousLinearMap.comp_apply, ← map_smul]
    congr 1
    simp [outward, level, mul_div_cancel₀ _ hy.ne']
  · simp only [h2, hfd, ContinuousLinearMap.comp_apply]
    rw [det3_map]
    refine mul_pos hdet ?_
    simp only [det3, level, ↓reduceIte, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, ContinuousLinearMap.coe_snd', mul_zero,
      zero_apply, sub_zero, sub_self, add_zero]
    positivity

include hAB in
/-- **A state with rectangles is loose data.** -/
theorem squareShape_isLoose : (G.squareShape hΓ up col φ A B).IsLoose where
  closed := (G.stateShape_isLoose hΓ up col φ).closed
  strand_contDiff := (G.stateShape_isLoose hΓ up col φ).strand_contDiff
  framing_contDiff := (G.stateShape_isLoose hΓ up col φ).framing_contDiff
  framing_independent := (G.stateShape_isLoose hΓ up col φ).framing_independent
  annular_periodic := (G.stateShape_isLoose hΓ up col φ).annular_periodic
  strand_injective := (G.stateShape_isLoose hΓ up col φ).strand_injective
  plaque_contDiff c := contDiff_iff_contDiffAt.2 fun q => by
    change ContDiffAt ℝ ∞ (G.vertexMap _ ∘ fun q : ℝ × ℝ =>
      ((A ((Fintype.equivFin V).symm c) q.1, B ((Fintype.equivFin V).symm c) q.2, 0) :
        ℝ × ℝ × ℝ)) q
    exact ((G.vertexMap_positive _).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (vertexCoreDom_subset (squareProfile_mem hAB _ q)))).comp q
      (((hAB.contDiff_fst _).comp contDiff_fst).prodMk
        (((hAB.contDiff_snd _).comp contDiff_snd).prodMk contDiff_const)).contDiffAt
  plaque_immersion c q hq := by
    change Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => G.vertexMap _ (_, _, 0)) q)
    rw [G.fderiv_squareProfile hAB]
    refine (injective_of_det3_pos _ ((G.vertexMap_positive _).det_pos _
      (vertexCoreDom_subset (squareProfile_mem hAB _ q)))).comp fun a b hab => ?_
    simpa [(hAB.deriv_fst_pos _ q.1 hq.1).ne', (hAB.deriv_snd_pos _ q.2 hq.2).ne', Prod.ext_iff]
      using hab
  plaque_injective c c' q hq q' hq' h := by
    obtain ⟨hv, hp⟩ := G.vertexMap_inj (vertexCoreDom_subset (squareProfile_mem hAB _ q))
      (vertexCoreDom_subset (squareProfile_mem hAB _ q')) h
    obtain rfl := (Fintype.equivFin V).symm.injective hv
    simp only [Prod.mk.injEq] at hp
    exact ⟨rfl, Prod.ext
      ((strictMonoOn_of_deriv_pos_Icc (hAB.contDiff_fst _) (hAB.deriv_fst_pos _)).injOn
        hq.1 hq'.1 hp.1)
      ((strictMonoOn_of_deriv_pos_Icc (hAB.contDiff_snd _) (hAB.deriv_snd_pos _)).injOn
        hq.2 hq'.2 hp.2.1)⟩
  strand_plaque r c s hs q hq h := by
    change G.corePoint _ _ = G.vertexMap _ _ at h
    obtain ⟨b, hsb, hq2, hv⟩ := G.exists_level_of_corePoint_eq_squareProfile hAB hs hq.2 h
    refine ⟨b, true, ?_, strictMonoOn_edgeParam.injOn hs (by cases b <;> simp [level]) hsb,
      (strictMonoOn_of_deriv_pos_Icc (hAB.contDiff_snd _) (hAB.deriv_snd_pos _)).injOn hq.2
        (right_mem_Icc.2 zero_le_one) (hq2.trans (hAB.snd_one _).symm)⟩
    simp only [squareShape, stateGraph, cond_true]
    refine List.mem_map.2 ⟨G.endDart ((Fintype.equivFin E).symm r) b, ?_,
      by rw [edge_endDart, isHead_endDart]; simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hv.trans (G.vert_base _).symm) with e | e | e <;> tauto
  legs_attached c top := by
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    set v := (Fintype.equivFin V).symm c with hv
    have hmono := strictMonoOn_of_deriv_pos_Icc (hAB.contDiff_fst v) (hAB.deriv_fst_pos v)
    have hat : ∀ p ∈ Icc (-1 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) 1, A v x = p := fun p hp =>
      intermediate_value_Ioo zero_le_one (hAB.contDiff_fst v).continuous.continuousOn
        ⟨(hAB.fst_zero v).trans_le hp.1, hp.2.trans_lt (hAB.fst_one v)⟩
    obtain ⟨x₀, hx₀, e₀⟩ := hat (-1) (by norm_num)
    obtain ⟨x₁, hx₁, e₁⟩ := hat 0 (by norm_num)
    obtain ⟨x₂, hx₂, e₂⟩ := hat 1 (by norm_num)
    have h01 : x₀ < x₁ := (hmono.lt_iff_lt (Ioo_subset_Icc_self hx₀)
      (Ioo_subset_Icc_self hx₁)).1 (by rw [e₀, e₁]; norm_num)
    have h12 : x₁ < x₂ := (hmono.lt_iff_lt (Ioo_subset_Icc_self hx₁)
      (Ioo_subset_Icc_self hx₂)).1 (by rw [e₁, e₂]; norm_num)
    refine ⟨[x₀, x₁, x₂], ?_, ?_, ?_⟩
    · simp [List.sortedLT_iff_pairwise, h01, h12, h01.trans h12]
    · simp [hx₀.1, hx₀.2, hx₁.1, hx₁.2, hx₂.1, hx₂.2]
    have key := fun d x => G.isLegAt_squareShape hΓ up col φ hAB c (d := d) (x := x)
    obtain ⟨hp1, hp0, hp2⟩ := G.legPosition_values hΓ v
    refine List.Forall₂.cons (key _ _ ?_ hx₀ ?_) (List.Forall₂.cons (key _ _ ?_ hx₁ ?_)
      (List.Forall₂.cons (key _ _ ?_ hx₂ ?_) List.Forall₂.nil))
    all_goals simp [Γ.vert_rot_apply, G.vert_base, ← hv, hp0, hp1, hp2, e₀, e₁, e₂]

variable (A B) in
/-- The rectangles between two pairs of profiles, along a smooth parameter of time. -/
def mixPlaque (A' B' : V → ℝ → ℝ) (v : V) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  G.vertexMap v
    ((1 - Real.smoothTransition p.1) * A v p.2.1 + Real.smoothTransition p.1 * A' v p.2.1,
    (1 - Real.smoothTransition p.1) * B v p.2.2 + Real.smoothTransition p.1 * B' v p.2.2, 0)

omit [Fintype V] [Fintype E] in
include hAB in
/-- The rectangles between two pairs of profiles vary smoothly. -/
theorem contDiff_mixPlaque {A' B' : V → ℝ → ℝ} (hAB' : IsSquareProfiles A' B') (v : V) :
    ContDiff ℝ ∞ (G.mixPlaque A B A' B' v) := by
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hm := hAB.mix hAB' (t := Real.smoothTransition p.1)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  exact ((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
    (vertexCoreDom_subset (squareProfile_mem hm v p.2)))).comp p
    ((((contDiff_const.sub hS).mul ((hAB.contDiff_fst v).comp hx)).add
      (hS.mul ((hAB'.contDiff_fst v).comp hx))).prodMk
      ((((contDiff_const.sub hS).mul ((hAB.contDiff_snd v).comp hy)).add
        (hS.mul ((hAB'.contDiff_snd v).comp hy))).prodMk contDiff_const)).contDiffAt

include hAB in
/-- **Any two rectangles give isotopic states in the core.** -/
theorem isLooseIsotopic_squareShape {A' B' : V → ℝ → ℝ} (hAB' : IsSquareProfiles A' B')
    {T T' : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)}
    {N : Set (ℝ × ℝ × ℝ)}
    (hψ : IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) id N)
    (hN : G.core ⊆ N)
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (shapeFigure (G.squareShape hΓ up col φ A B)))
    (hT' : T'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (shapeFigure (G.squareShape hΓ up col φ A' B'))) :
    IsLooseIsotopic G.core T T' := by
  have hmix := fun t => hAB.mix hAB' (t := Real.smoothTransition t)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hS := G.stateShape_isLoose hΓ up col φ
  let F : LooseFamily C :=
    { graph := G.stateGraph hΓ up
      colouring := (G.stateShape hΓ up col φ).colouring
      strand := fun r p => (G.stateShape hΓ up col φ).strand r p.2
      framing := fun r p => (G.stateShape hΓ up col φ).framing r p.2
      plaque := fun c => G.mixPlaque A B A' B' ((Fintype.equivFin V).symm c)
      strand_contDiff := fun r => (hS.strand_contDiff r).comp contDiff_snd
      framing_contDiff := fun r => (hS.framing_contDiff r).comp contDiff_snd
      plaque_contDiff := fun c => G.contDiff_mixPlaque hAB hAB' _
      isLoose := fun t _ => G.squareShape_isLoose hΓ up col φ (hmix t) }
  have e : ∀ t, F.shapeAt t = G.squareShape hΓ up col φ
      (fun v x => (1 - Real.smoothTransition t) * A v x + Real.smoothTransition t * A' v x)
      fun v x => (1 - Real.smoothTransition t) * B v x + Real.smoothTransition t * B' v x :=
    fun t => rfl
  refine .rel _ _ ⟨id, N, F, hψ, fun t _ => ?_, ?_, ?_⟩
  · have h := G.shapePoints_squareShape_subset hΓ up col φ (hmix t)
    rw [e, image_id]
    exact ⟨h.trans hN, h⟩
  · rw [e]
    simpa only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero] using hT
  · rw [e]
    simpa only [Real.smoothTransition.one, sub_self, one_mul, zero_mul, zero_add] using hT'

end ThickGraph

end LatticeConjectures.Skein
