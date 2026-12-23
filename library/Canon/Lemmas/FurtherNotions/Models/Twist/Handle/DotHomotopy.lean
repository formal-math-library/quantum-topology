/-
Dots on diagrams whose framings are homotopic.
-/
import Canon.Models.StatementNotions.DotSlide.Cut
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.Twist.Handle.SmoothField

/-!
# Dots do not see homotopies of the framing

Two diagrams with the same balls, points and positive bases whose framings are homotopic rel
boundary are dotted with equal values at the centres of one connected part of the surface.  A
third framing which is that of the one near a small dot and that of the other near a second dot
joins them, as a homotopy which is still along a dot gives isotopic dotted diagrams.

## Main results

* `Lasagna.Ball.exists_pushedField`: the field `e₂` carried by a ball.
* `Lasagna.Diagram.IsDottedOn.isIsotopicRel`: homotopies still along the dot.
* `Lasagna.Theory.of_evaluate_eq_of_dotted_homotopy`: homotopic framings give equal values.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter Metric

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {E E' : Diagram L T}
  {F F' : Diagram (fun b : Option ι => b.elim roundUnknot L) T}

/-- The framing of a dotted diagram as a field. -/
theorem Diagram.IsDottedOn.normal_eq (h : E.IsDottedOn F) {n : E4 → E4}
    (hn : E.surface.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' E.surface.carrier) :
    F.surface.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' F.surface.carrier := by
  rw [h.normal, h.carrier, hn]
  ext v
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hv⟩
    exact ⟨x, ⟨hx, hv⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxb⟩

/-- The boundary of a dotted diagram is old or in the dot ball. -/
theorem Diagram.IsDottedOn.mem_boundary (h : E.IsDottedOn F) {x : E4}
    (hx : x ∈ F.surface.boundary) :
    x ∈ E.surface.boundary ∨ x ∈ (F.ball none).toFun '' closedBall 0 1 := by
  rw [F.boundary_eq'] at hx
  rcases hx with hx | hx
  · exact Or.inl (E.boundary_eq' ▸ Or.inl hx)
  · obtain ⟨_ | i, p, hp, rfl⟩ := mem_iUnion.1 hx
    · exact Or.inr (mem_image_of_mem _ (sphere_subset_closedBall p.2))
    · exact Or.inl (E.boundary_eq' ▸ Or.inr (mem_iUnion.2
        ⟨i, p, hp, (h.ball_eq i (sphere_subset_closedBall p.2)).symm⟩))

/-- **Homotopies still along the dot.**  Diagrams dotted with the same ball on diagrams whose
framings are joined by a homotopy which is still on the boundary and along the ball are
isotopic rel boundary. -/
theorem Diagram.IsDottedOn.isIsotopicRel (h : E.IsDottedOn F) (h' : E'.IsDottedOn F')
    (hdot : EqOn (F.ball none).toFun (F'.ball none).toFun (closedBall 0 1))
    (hball : ∀ i, EqOn (E.ball i).toFun (E'.ball i).toFun (closedBall 0 1))
    (hc : E.surface.carrier = E'.surface.carrier) (hf : E.surface.frames = E'.surface.frames)
    {H : ℝ → E4 → E4}
    (hHc : ContinuousOn (fun p : ℝ × E4 => H p.1 p.2) (Icc 0 1 ×ˢ E.surface.carrier))
    (hHt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ E.surface.frames,
      H t q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    (hHb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ E.surface.boundary, H t x = H 0 x)
    (hHd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ E.surface.carrier,
      x ∈ (F.ball none).toFun '' closedBall 0 1 → H t x = H 0 x)
    (h0 : E.surface.normal = (fun x => (⟨x, H 0 x⟩ : TangentBundle (𝓡 4) E4)) '' E.surface.carrier)
    (h1 : E'.surface.normal =
      (fun x => (⟨x, H 1 x⟩ : TangentBundle (𝓡 4) E4)) '' E.surface.carrier) :
    F.IsIsotopicRel F' := by
  have himg : (F.ball none).toFun '' Metric.ball 0 1 = (F'.ball none).toFun '' Metric.ball 0 1 :=
    image_congr fun x hx => hdot (ball_subset_closedBall hx)
  have hFc : F.surface.carrier = F'.surface.carrier := by rw [h.carrier, h'.carrier, hc, himg]
  have hFf : F.surface.frames = F'.surface.frames := by rw [h.frames, h'.frames, hf, himg]
  have hsub : F.surface.carrier ⊆ E.surface.carrier := fun x hx => (h.carrier.subset hx).1
  refine F.isIsotopicRel_of_homotopy F' ?_ hFc hFf H
    (hHc.mono (prod_mono Subset.rfl hsub)) (fun t ht q hq => hHt t ht q (h.frames.subset hq).1)
    (fun t ht x hx => ?_) (h.normal_eq h0) ?_
  · rintro (_ | i) p hp
    · exact hdot hp
    · rw [h.ball_eq i hp, h'.ball_eq i hp, hball i hp]
  · rcases h.mem_boundary hx with hb | hd
    · exact hHb t ht x hb
    · refine hHd t ht x (hsub ?_) hd
      obtain ⟨X, _, _, _, _, _, oX, j, ν, -, -, -, -, -, -, hcX, hbX, -⟩ :=
        F.surface.exists_parametrization'
      rw [hbX] at hx
      exact hcX ▸ image_subset_range _ _ hx
  · rw [hFc]
    exact h'.normal_eq (h1.trans (congrArg _ hc))

/-- The field `e₂` pushed by a ball is smooth near the ball. -/
theorem Ball.exists_pushedField (b : Ball (Manifold.Orientation.euclidean 4)) :
    ∃ (V : Set E4) (g : E4 → E4), IsOpen V ∧ b.image ⊆ V ∧ ContDiffOn ℝ ∞ g V ∧
      ∀ x ∈ closedBall (0 : E4) 1,
        g (b.toFun x) = fderiv ℝ b.toFun x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := by
  obtain ⟨U, V, f, hU, hcU, hV, rfl, hf, hfinj, hfb, -⟩ := b.exists_inverse
  obtain ⟨U', hU', hcU', hb', -⟩ := b.exists_open'
  refine ⟨b.toFun '' U ∩ f ⁻¹' U', fun y => fderiv ℝ b.toFun (f y)
      (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)),
    hf.continuousOn.isOpen_inter_preimage hV hU', ?_, ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem _ (hcU hx), show f (b.toFun x) ∈ U' by rw [hfb x (hcU hx)]; exact hcU' hx⟩
  · exact (((contMDiffOn_iff_contDiffOn.1 hb').fderiv_of_isOpen hU' (m := ∞) (by simp)).comp
      ((contMDiffOn_iff_contDiffOn.1 hf).mono inter_subset_left) fun y hy => hy.2).clm_apply
      contDiffOn_const
  · show fderiv ℝ b.toFun (f (b.toFun x)) _ = _
    rw [hfb x (hcU hx)]

variable [Fintype ι] [LinearOrder (Option ι)]

open DotSlide in
/-- **Dots do not see homotopies of the framing.**  If the framings of two diagrams with the same
balls, points and positive bases are homotopic rel boundary, their dots with centres in one
connected part of the interior with at least two points have equal values. -/
theorem Theory.of_evaluate_eq_of_dotted_homotopy {R : Type w} [CommRing R] {N : ℕ}
    (A : Theory.{v} R N) (hball : ∀ i, EqOn (E.ball i).toFun (E'.ball i).toFun (closedBall 0 1))
    (hc : E.surface.carrier = E'.surface.carrier) (hf : E.surface.frames = E'.surface.frames)
    {H : ℝ → E4 → E4}
    (hHc : ContinuousOn (fun p : ℝ × E4 => H p.1 p.2) (Icc 0 1 ×ˢ E.surface.carrier))
    (hHt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ E.surface.frames,
      H t q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    (hHb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ E.surface.boundary, H t x = H 0 x)
    (h0 : E.surface.normal = (fun x => (⟨x, H 0 x⟩ : TangentBundle (𝓡 4) E4)) '' E.surface.carrier)
    (h1 : E'.surface.normal =
      (fun x => (⟨x, H 1 x⟩ : TangentBundle (𝓡 4) E4)) '' E.surface.carrier)
    {O : Set E4} (hO : IsOpen O) (hbO : E.surface.boundary ⊆ O) {u : E4 → E4}
    (hu : ContDiffOn ℝ ∞ u O) (hub : ∀ x ∈ E.surface.boundary, u x = H 0 x)
    (h : E.IsDottedOn F) (h' : E'.IsDottedOn F') {Z : Set E4} (hZ : IsPreconnected Z)
    (hZS : Z ⊆ E.surface.carrier \ E.surface.boundary) (hF : (F.ball none).toFun 0 ∈ Z)
    (hF' : (F'.ball none).toFun 0 ∈ Z) (hZn : Z.Nontrivial)
    (d : Option ι → ℤ × ℤ) (lab : ∀ b, A.space (b.elim roundUnknot L) (d b)) :
    DirectSum.of (fun p => A.space T p) (F'.surface.degree N d) (A.evaluate F' d lab) =
      DirectSum.of (fun p => A.space T p) (F.surface.degree N d) (A.evaluate F d lab) := by
  classical
  have hbd : E'.surface.boundary = E.surface.boundary := by
    rw [E.boundary_eq', E'.boundary_eq']
    exact congrArg _ (iUnion_congr fun i => image_congr fun p _ =>
      (hball i (sphere_subset_closedBall p.2)).symm)
  have hZS' : Z ⊆ E'.surface.carrier \ E'.surface.boundary := by rwa [← hc, hbd]
  obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, -, -, -, -, -, hcar, hbdr, -⟩ :=
    E.surface.exists_parametrization'
  have hbcl : IsClosed E.surface.boundary := by
    rw [hbdr]
    exact ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := X) (n := ∞)
      (by simp)).isCompact.image hj.continuous).isClosed
  -- two points and small balls about them
  obtain ⟨p, hp, q, hq, hpq⟩ := hZn
  obtain ⟨ε, hε, hεO⟩ : ∃ ε, 0 < ε ∧ ∀ x ∈ ({p, q} : Set E4),
      Disjoint (closedBall x ε) E.surface.boundary := by
    obtain ⟨a, ha, hpa⟩ :=
      nhds_basis_closedBall.mem_iff.1 (hbcl.isOpen_compl.mem_nhds (hZS hp).2)
    obtain ⟨b, hb, hqb⟩ :=
      nhds_basis_closedBall.mem_iff.1 (hbcl.isOpen_compl.mem_nhds (hZS hq).2)
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro x (rfl | rfl)
    · exact subset_compl_iff_disjoint_right.1
        ((closedBall_subset_closedBall (min_le_left _ _)).trans hpa)
    · exact subset_compl_iff_disjoint_right.1
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hqb)
  set r := min ε (dist p q / 3)
  have hr : 0 < r := lt_min hε (by linarith [dist_pos.2 hpq])
  have hrpq : 3 * r ≤ dist p q := by linarith [min_le_right ε (dist p q / 3)]
  obtain ⟨Fp, hFp, hFpO, hFp0, hFpn⟩ :=
    E.exists_isDottedOn (hZS hp).1 (hZS hp).2 isOpen_ball (mem_ball_self hr)
  obtain ⟨Fq, hFq, hFqO, hFq0, hFqn⟩ :=
    E'.exists_isDottedOn (hZS' hq).1 (hZS' hq).2 isOpen_ball (mem_ball_self hr)
  -- the framing of the one near the first point and of the other near the second
  let μ : E4 → ℝ := fun x => min 1 (max 0 ((dist x p - r) / r))
  have hμ : Continuous μ := by fun_prop
  have hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hμp : ∀ x ∈ closedBall p r, μ x = 0 := fun x hx => by
    simp only [μ, max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (mem_closedBall.1 hx)) hr.le)]
    exact min_eq_right zero_le_one
  have hμq : ∀ x ∈ closedBall q r, μ x = 1 := fun x hx => by
    have : r ≤ dist x p - r := by
      linarith [dist_triangle p x q, mem_closedBall.1 hx, dist_comm x p]
    simp only [μ, max_eq_right (div_nonneg (hr.le.trans this) hr.le)]
    exact min_eq_left ((one_le_div hr).2 this)
  let G : ℝ → E4 → E4 := fun t x => H (t * μ x) x
  have hG0 : G 0 = H 0 := funext fun x => by simp [G]
  have hGc : ContinuousOn (fun z : ℝ × E4 => G z.1 z.2) (Icc 0 1 ×ˢ E.surface.carrier) :=
    hHc.comp (f := fun z : ℝ × E4 => (z.1 * μ z.2, z.2))
      ((continuous_fst.mul (hμ.comp continuous_snd)).prodMk continuous_snd).continuousOn
      fun z hz => ⟨⟨mul_nonneg hz.1.1 (hμI _).1,
        mul_le_one₀ hz.1.2 (hμI _).1 (hμI _).2⟩, hz.2⟩
  have hGI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, t * μ x ∈ Icc (0 : ℝ) 1 := fun t ht x =>
    ⟨mul_nonneg ht.1 (hμI _).1, mul_le_one₀ ht.2 (hμI _).1 (hμI _).2⟩
  have hGt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ E.surface.frames,
      G t z.1.proj ∉ Submodule.span ℝ ({z.1.snd, z.2.snd} : Set E4) := fun t ht z hz =>
    hHt _ (hGI t ht _) z hz
  have hG1c : ContinuousOn (G 1) E.surface.carrier :=
    hGc.comp (f := fun x : E4 => ((1 : ℝ), x)) (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩
  obtain ⟨m, hms, hm⟩ :=
    E.surface.exists_partner hG1c (hGt 1 ⟨zero_le_one, le_rfl⟩)
  -- its values on the boundary and on the two discs
  obtain ⟨Vp, gp, hVp, hVps, hgp, hgpe⟩ := (Fp.ball none).exists_pushedField
  obtain ⟨Vq, gq, hVq, hVqs, hgq, hgqe⟩ := (Fq.ball none).exists_pushedField
  set Ap := (Fp.ball none).toFun '' flatDisc
  set Aq := (Fq.ball none).toFun '' flatDisc
  have hApb : Ap ⊆ Metric.ball p r := fun y hy =>
    hFpO (image_mono (fun x hx => mem_closedBall_zero_iff.2 hx.1) hy)
  have hAqb : Aq ⊆ Metric.ball q r := fun y hy =>
    hFqO (image_mono (fun x hx => mem_closedBall_zero_iff.2 hx.1) hy)
  let W : E4 → E4 := fun x =>
    if x ∈ Metric.ball p r then gp x else if x ∈ Metric.ball q r then gq x else u x
  have hdis : ∀ x ∈ Metric.ball q r, x ∉ Metric.ball p r := fun x hx hx' => by
    linarith [dist_triangle p x q, mem_ball.1 hx, mem_ball.1 hx', dist_comm x p]
  have hout : ∀ x ∈ E.surface.boundary, x ∉ closedBall p r ∧ x ∉ closedBall q r := fun x hx =>
    ⟨fun h => disjoint_left.1 (hεO p (Or.inl rfl))
        (closedBall_subset_closedBall (min_le_left _ _) h) hx,
      fun h => disjoint_left.1 (hεO q (Or.inr rfl))
        (closedBall_subset_closedBall (min_le_left _ _) h) hx⟩
  set Op := Metric.ball p r ∩ Vp
  set Oq := Metric.ball q r ∩ Vq
  set Ob := O ∩ (closedBall p r ∪ closedBall q r)ᶜ
  have hOp : IsOpen Op := isOpen_ball.inter hVp
  have hOq : IsOpen Oq := isOpen_ball.inter hVq
  have hOb : IsOpen Ob := hO.inter (isClosed_closedBall.union isClosed_closedBall).isOpen_compl
  have hW : ContDiffOn ℝ ∞ W (Op ∪ Oq ∪ Ob) := by
    refine fun x hx => ContDiffAt.contDiffWithinAt ?_
    rcases hx with (hx | hx) | hx
    · refine (hgp.contDiffAt (hVp.mem_nhds hx.2)).congr_of_eventuallyEq ?_
      filter_upwards [hOp.mem_nhds hx] with y hy using if_pos hy.1
    · refine (hgq.contDiffAt (hVq.mem_nhds hx.2)).congr_of_eventuallyEq ?_
      filter_upwards [hOq.mem_nhds hx] with y hy
      simp only [W, if_neg (hdis y hy.1), if_pos hy.1]
    · refine (hu.contDiffAt (hO.mem_nhds hx.1)).congr_of_eventuallyEq ?_
      filter_upwards [hOb.mem_nhds hx] with y hy
      simp only [W, if_neg fun h => hy.2 (Or.inl (ball_subset_closedBall h)),
        if_neg fun h => hy.2 (Or.inr (ball_subset_closedBall h))]
  have hdisc : ∀ {D : Diagram L T} {G' : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
      {n : E4 → E4},
      D.surface.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' E.surface.carrier →
      (∀ x ∈ flatDisc, (⟨(G'.ball none).toFun x, fderiv ℝ (G'.ball none).toFun x
        (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))⟩ : TangentBundle (𝓡 4) E4) ∈
          D.surface.normal) →
      ∀ x ∈ flatDisc, fderiv ℝ (G'.ball none).toFun x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) =
        n ((G'.ball none).toFun x) := by
    intro D G' n hn hmem x hx
    have hm' := hmem x hx
    rw [hn] at hm'
    obtain ⟨z, -, hz⟩ := hm'
    obtain ⟨e1, e2⟩ := Bundle.TotalSpace.mk.inj hz
    subst e1
    exact (eq_of_heq e2).symm
  have hWA : ∀ x ∈ E.surface.boundary ∪ (Ap ∪ Aq), W x = G 1 x := by
    rintro x (hx | hx | hx)
    · simp only [W, if_neg fun h => (hout x hx).1 (ball_subset_closedBall h),
        if_neg fun h => (hout x hx).2 (ball_subset_closedBall h)]
      rw [hub x hx]
      exact (hHb _ (by simpa using hμI x) x hx).symm
    · obtain ⟨z, hz, rfl⟩ := hx
      have hb := hApb (mem_image_of_mem _ hz)
      simp only [W, if_pos hb, G, one_mul, hμp _ (ball_subset_closedBall hb)]
      rw [hgpe z (mem_closedBall_zero_iff.2 hz.1)]
      exact hdisc h0 hFpn z hz
    · obtain ⟨z, hz, rfl⟩ := hx
      have hb := hAqb (mem_image_of_mem _ hz)
      simp only [W, if_neg (hdis _ hb), if_pos hb, G, one_mul, hμq _ (ball_subset_closedBall hb)]
      rw [hgqe z (mem_closedBall_zero_iff.2 hz.1)]
      exact hdisc h1 hFqn z hz
  have hflat : IsCompact flatDisc := by
    refine (isCompact_closedBall (0 : E4) 1).of_isClosed_subset ?_ fun x hx =>
      mem_closedBall_zero_iff.2 hx.1
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq (EuclideanSpace.proj (2 : Fin 4)).continuous continuous_const).inter
        (isClosed_eq (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const))
  have hcont : ∀ b : Ball (Manifold.Orientation.euclidean 4),
      ContinuousOn b.toFun (closedBall 0 1) := fun b => by
    obtain ⟨U, -, hcU, hb, -⟩ := b.exists_open'
    exact hb.continuousOn.mono hcU
  have hAcl : IsClosed (E.surface.boundary ∪ (Ap ∪ Aq)) := by
    refine hbcl.union (IsClosed.union ?_ ?_) <;>
      exact (hflat.image_of_continuousOn ((hcont _).mono
        fun x hx => mem_closedBall_zero_iff.2 hx.1)).isClosed
  have hAO : E.surface.boundary ∪ (Ap ∪ Aq) ⊆ Op ∪ Oq ∪ Ob := by
    rintro x (hx | hx | hx)
    · exact Or.inr ⟨hbO hx, fun h => h.elim (hout x hx).1 (hout x hx).2⟩
    · exact Or.inl (Or.inl ⟨hApb hx,
        hVps (image_mono (fun x hx => mem_closedBall_zero_iff.2 hx.1) hx)⟩)
    · exact Or.inl (Or.inr ⟨hAqb hx,
        hVqs (image_mono (fun x hx => mem_closedBall_zero_iff.2 hx.1) hx)⟩)
  obtain ⟨N₁, EC, hN₁, hN₁A, hECb, hECc, hECbd, hECf, hECn, hseg, -⟩ := E.exists_smoothed hGc hGt
    (fun t ht x hx => (hHb _ (hGI t ht x) x hx).trans (by rw [hG0]))
    (hG0.symm ▸ h0) hm hms.continuous.continuousOn hAcl ((hOp.union hOq).union hOb) hAO hW
    (fun z hz hzA => by rw [hWA _ hzA]; exact hm z hz) fun x hx => ⟨Or.inl hx, by
      rw [hWA x (Or.inl hx)]
      exact (hHb _ (by simpa using hμI x) x hx).trans (by rw [hG0])⟩
  have hN₁G : ∀ x ∈ E.surface.boundary ∪ (Ap ∪ Aq), N₁ x = G 1 x := fun x hx =>
    (hN₁A hx).trans (hWA x hx)
  -- it is dotted at both points
  have hdotted : ∀ (D : Diagram L T) (D₁ : Diagram (fun b : Option ι => b.elim roundUnknot L) T)
      (n : E4 → E4), (∀ i, EqOn (D.ball i).toFun (E.ball i).toFun (closedBall 0 1)) →
      D.surface.carrier = E.surface.carrier → D.surface.frames = E.surface.frames →
      D.surface.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' E.surface.carrier →
      D.IsDottedOn D₁ → (∀ x ∈ (D₁.ball none).toFun '' flatDisc, N₁ x = n x) →
      ∃ C, EC.IsDottedOn C ∧ C.ball none = D₁.ball none := by
    intro D D₁ n hDb hDc hDf hDn hD hnd
    set b := D₁.ball none
    obtain ⟨hX1, hX2, hX3⟩ := D₁.crosses' none
    have hlow : ∀ x : sphere (0 : E4) 1, b.sphereMap x ∉ b.toFun '' Metric.ball 0 1 :=
      b.sphereMap_notMem_image_ball
    have hfree : b.image ⊆ freeRegion EC := by
      refine (dot_image_subset_freeRegion hD.ball_eq).trans fun y hy => ⟨hy.1, fun hm => hy.2 ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [hECb] at hi
      exact (image_congr (hDb i) : (D.ball i).image = (E.ball i).image).symm.subset hi
    have hinter : b.image ∩ EC.surface.carrier = b.toFun '' flatDisc := by
      rw [hECc, ← hDc]
      exact hD.inter
    have hcross : EC.surface.Crosses b roundUnknot := by
      refine ⟨?_, fun v hv => ?_, ?_⟩
      · refine Eq.trans ?_ hX1
        rw [hECc, ← hDc, hD.carrier]
        ext y
        exact ⟨fun hy => ⟨⟨hy.1, by obtain ⟨x, rfl⟩ := hy.2; exact hlow x⟩, hy.2⟩,
          fun hy => ⟨hy.1.1, hy.2⟩⟩
      · obtain ⟨a, ha, hfr⟩ := hX2 v hv
        exact ⟨a, ha, hECf ▸ hDf ▸ (hD.frames.subset hfr).1⟩
      · rintro _ ⟨v, hv, rfl⟩
        have hm' := hX3 (mem_image_of_mem _ hv)
        rw [hD.normal_eq (n := n) (hDn.trans (congrArg _ hDc.symm))] at hm'
        obtain ⟨y, hy, e⟩ := hm'
        rw [hECn, ← e]
        have hyd : y ∈ b.toFun '' flatDisc := hD.inter.subset ⟨by
          rw [show y = b.sphereMap v.proj from congrArg Bundle.TotalSpace.proj e]
          exact mem_image_of_mem _ (sphere_subset_closedBall v.proj.2), (hD.carrier.subset hy).1⟩
        exact ⟨y, hDc ▸ (hD.carrier.subset hy).1,
          congrArg (fun w : E4 => (⟨y, w⟩ : TangentBundle (𝓡 4) E4)) (hnd y hyd)⟩
    obtain ⟨C, hC, hCb, -⟩ :=
      Diagram.exists_isDottedOn_of_crosses (E₀ := EC) b hfree hinter hcross
    exact ⟨C, hC, hCb⟩
  obtain ⟨Cp, hCp, hCpb⟩ := hdotted E Fp (H 0) (fun _ _ _ => rfl) rfl rfl h0 hFp fun x hx => by
    rw [hN₁G x (Or.inr (Or.inl hx))]
    simp only [G, one_mul, hμp x (ball_subset_closedBall (hApb hx))]
  obtain ⟨Cq, hCq, hCqb⟩ := hdotted E' Fq (H 1) (fun i x hx => (hball i hx).symm) hc.symm hf.symm
    h1 hFq fun x hx => by
      rw [hN₁G x (Or.inr (Or.inr hx))]
      simp only [G, one_mul, hμq x (ball_subset_closedBall (hAqb hx))]
  -- the homotopies still along the two dots
  let σ : ℝ → ℝ := fun t => max (2 * t - 1) 0
  have hσ : Continuous fun z : ℝ × E4 => σ z.1 :=
    ((continuous_const.mul continuous_fst).sub continuous_const).max continuous_const
  have hσ' : Continuous fun z : ℝ × E4 => σ (1 - z.1) :=
    ((continuous_const.mul (continuous_const.sub continuous_fst)).sub continuous_const).max
      continuous_const
  have hN₁c : ContinuousOn (fun z : ℝ × E4 => N₁ z.2) (Icc 0 1 ×ˢ E.surface.carrier) :=
    (hN₁.continuous.comp continuous_snd).continuousOn
  let K₀ : ℝ → E4 → E4 := fun t x => (1 - σ t) • G (min (2 * t) 1) x + σ t • N₁ x
  let K₁ : ℝ → E4 → E4 := fun t x =>
    (1 - σ (1 - t)) • H ((1 - σ t) * μ x + σ t) x + σ (1 - t) • N₁ x
  have hIσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
  have hImin : ∀ t ∈ Icc (0 : ℝ) 1, min (2 * t) 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
  have hIμ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (1 - σ t) * μ x + σ t ∈ Icc (0 : ℝ) 1 := fun t ht x => by
    obtain ⟨a, b⟩ := hIσ t ht
    obtain ⟨c, e⟩ := hμI x
    constructor <;> nlinarith
  have hK₀c : ContinuousOn (fun z : ℝ × E4 => K₀ z.1 z.2) (Icc 0 1 ×ˢ E.surface.carrier) :=
    ((continuousOn_const.sub hσ.continuousOn).smul
      (hGc.comp (f := fun z : ℝ × E4 => (min (2 * z.1) 1, z.2))
        (((continuous_const.mul continuous_fst).min continuous_const).prodMk
          continuous_snd).continuousOn fun z hz => ⟨hImin _ hz.1, hz.2⟩)).add
      (hσ.continuousOn.smul hN₁c)
  have hK₁c : ContinuousOn (fun z : ℝ × E4 => K₁ z.1 z.2) (Icc 0 1 ×ˢ E.surface.carrier) :=
    ((continuousOn_const.sub hσ'.continuousOn).smul
      (hHc.comp (f := fun z : ℝ × E4 => ((1 - σ z.1) * μ z.2 + σ z.1, z.2))
        ((((continuous_const.sub hσ).mul (hμ.comp continuous_snd)).add hσ).prodMk
          continuous_snd).continuousOn fun z hz => ⟨hIμ _ hz.1 _, hz.2⟩)).add
      (hσ'.continuousOn.smul hN₁c)
  have hK₀t : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ E.surface.frames,
      K₀ t z.1.proj ∉ Submodule.span ℝ ({z.1.snd, z.2.snd} : Set E4) := fun t ht z hz => by
    rcases le_or_gt (2 * t) 1 with h' | h'
    · simp only [K₀, σ, max_eq_right (by linarith : 2 * t - 1 ≤ 0), sub_zero, one_smul, zero_smul,
        add_zero]
      exact hGt _ (hImin t ht) z hz
    · simp only [K₀, min_eq_right h'.le]
      exact hseg _ (hIσ t ht) z hz
  have hK₁t : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ E.surface.frames,
      K₁ t z.1.proj ∉ Submodule.span ℝ ({z.1.snd, z.2.snd} : Set E4) := fun t ht z hz => by
    rcases le_or_gt (2 * t) 1 with h' | h'
    · simp only [K₁, σ, max_eq_right (by linarith : 2 * t - 1 ≤ 0), sub_zero, one_mul, add_zero]
      have := hseg (σ (1 - t)) (hIσ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) z hz
      simp only [G, σ, one_mul] at this
      exact this
    · simp only [K₁, σ, max_eq_right (by linarith : 2 * (1 - t) - 1 ≤ 0), sub_zero, one_smul,
        zero_smul, add_zero]
      exact hHt _ (hIμ t ht _) z hz
  have hfix₀ : ∀ x, N₁ x = H 0 x → (∀ t ∈ Icc (0 : ℝ) 1, G t x = H 0 x) →
      ∀ t ∈ Icc (0 : ℝ) 1, K₀ t x = H 0 x := fun x hn hg t ht => by
    simp only [K₀, hn, hg _ (hImin t ht)]
    module
  have hfix₁ : ∀ x ∈ E.surface.carrier, N₁ x = G 1 x →
      (∀ t ∈ Icc (0 : ℝ) 1, H ((1 - σ t) * μ x + σ t) x = H (μ x) x) →
      ∀ t ∈ Icc (0 : ℝ) 1, K₁ t x = G 1 x := fun x _ hn hh t ht => by
    simp only [K₁, hn, hh t ht, G, one_mul]
    module
  have hGb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ E.surface.boundary, G t x = H 0 x := fun t ht x hx =>
    hHb _ (hGI t ht x) x hx
  have hK0 : K₀ 0 = H 0 := funext fun x => by simp [K₀, σ, G]
  have hiso₀ : Fp.IsIsotopicRel Cp := by
    refine hFp.isIsotopicRel hCp (fun x _ => by rw [hCpb]) (fun i x _ => by rw [hECb]) hECc.symm
      hECf.symm hK₀c hK₀t (fun t ht x hx => ?_) (fun t ht x hxc hxd => ?_) (hK0 ▸ h0) ?_
    · rw [hK0]
      exact hfix₀ x ((hN₁G x (Or.inl hx)).trans (hGb 1 ⟨zero_le_one, le_rfl⟩ x hx))
        (fun s hs => hGb s hs x hx) t ht
    · have hxA := hFp.inter.subset ⟨hxd, hxc⟩
      have hg : ∀ s ∈ Icc (0 : ℝ) 1, G s x = H 0 x := fun s _ => by
        simp only [G, hμp x (ball_subset_closedBall (hApb hxA)), mul_zero]
      rw [hK0]
      exact hfix₀ x ((hN₁G x (Or.inr (Or.inl hxA))).trans (hg 1 ⟨zero_le_one, le_rfl⟩)) hg t ht
    · rw [hECn]
      exact image_congr fun x _ => by norm_num [K₀, σ]
  have hiso₁ : Cq.IsIsotopicRel Fq := by
    refine hCq.isIsotopicRel hFq (fun x _ => by rw [hCqb])
      (fun i x hx => by rw [hECb]; exact hball i hx) (hECc.trans hc) (hECf.trans hf)
      (hECc ▸ hK₁c) (hECf ▸ hK₁t) (fun t ht x hx => ?_) (fun t ht x hxc hxd => ?_) ?_ ?_
    · rw [hECbd] at hx
      have hxc : x ∈ E.surface.carrier := by
        rw [hcar]
        rw [hbdr] at hx
        exact image_subset_range _ _ hx
      have hh : ∀ s ∈ Icc (0 : ℝ) 1, H ((1 - σ s) * μ x + σ s) x = H (μ x) x := fun s hs => by
        rw [hHb _ (hIμ s hs x) x hx, hHb _ (hμI x) x hx]
      rw [hfix₁ x hxc (hN₁G x (Or.inl hx)) hh t ht,
        hfix₁ x hxc (hN₁G x (Or.inl hx)) hh 0 ⟨le_rfl, zero_le_one⟩]
    · rw [hECc] at hxc
      rw [hCqb] at hxd
      have hxA := hFq.inter.subset ⟨hxd, hc ▸ hxc⟩
      have hh : ∀ s ∈ Icc (0 : ℝ) 1, H ((1 - σ s) * μ x + σ s) x = H (μ x) x := fun s _ => by
        rw [hμq x (ball_subset_closedBall (hAqb hxA)), mul_one, sub_add_cancel]
      rw [hfix₁ x hxc (hN₁G x (Or.inr (Or.inr hxA))) hh t ht,
        hfix₁ x hxc (hN₁G x (Or.inr (Or.inr hxA))) hh 0 ⟨le_rfl, zero_le_one⟩]
    · rw [hECn, hECc]
      exact image_congr fun x _ => by norm_num [K₁, σ]
    · rw [hECc]
      exact h1.trans (image_congr fun x _ => by norm_num [K₁, σ])
  -- the values agree along the way
  have hZC : Z ⊆ EC.surface.carrier \ EC.surface.boundary := by rwa [hECc, hECbd]
  have e₁ := A.of_evaluate_eq_of_slide h hFp hZ hZS hF (by rwa [hFp0]) d lab
  have e₂ := A.evaluate_isotopic' Fp Cp hiso₀ d lab
  have e₃ := A.of_evaluate_eq_of_slide hCp hCq hZ hZC (by rwa [hCpb, hFp0])
    (by rwa [hCqb, hFq0]) d lab
  have e₄ := A.evaluate_isotopic' Cq Fq hiso₁ d lab
  have e₅ := A.of_evaluate_eq_of_slide hFq h' hZ hZS' (by rwa [hFq0]) hF' d lab
  rw [e₅, e₄, e₃, e₂, e₁]

end Lasagna

end
