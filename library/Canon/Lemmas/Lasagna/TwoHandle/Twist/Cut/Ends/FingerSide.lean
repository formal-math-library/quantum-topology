/-
The finger with its two balls as the strands with one ball beside a cap.
-/
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.FingerBall
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.StrandCut

/-!
# The side of the finger

Cut along the ball around the finger the sphere with its ball is a cap, so it is one for
`N - 1` dots and zero for fewer, and what is outside are the strands with the other ball.

## Main results

* `Lasagna.Diagram.exists_forgetEmpty`: a diagram less a ball with the empty link.
* `Lasagna.TwistModel.exists_fingerSide`: **the finger side of the cut**.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- A diagram less a ball with the empty link. -/
theorem Diagram.exists_forgetEmpty {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Diagram (fun i : Option ι => i.elim emptySphereLink L) T) :
    ∃ P : Diagram L T, (∀ i, P.ball i = D.ball (some i)) ∧ P.surface = D.surface := by
  refine ⟨{
    ball := fun i => D.ball (some i)
    surface := D.surface
    disjoint' := fun i j h => D.disjoint' fun e => h (Option.some_injective _ e)
    inter_image' := fun i => D.inter_image' (some i)
    crosses' := fun i => D.crosses' (some i)
    image_subset' := fun i => D.image_subset' (some i)
    carrier_subset' := D.carrier_subset'
    crosses_standard' := D.crosses_standard'
    boundary_eq' := ?_ }, fun _ => rfl, rfl⟩
  rw [D.boundary_eq', iUnion_option]
  simp [OrientedFramedLink.carrier_empty]

namespace TwistModel

open LevelSheet

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L} {a : Strand k} {Φ : ℂ → ℂ} {p₀ q₀ : ℤ}
  {b : Bool → Ball (Manifold.Orientation.euclidean 4)}

/-- The ball of the finger's sphere meets it in its disc. -/
theorem IsCutBalls.inter_sphere (hΦ : IsPairChart a Φ) (hb : IsCutBalls T a Φ b) :
    (b true).image ∩ (endPiece a Φ p₀ q₀ ballFn).points T = (b true).toFun '' flatDisc := by
  rw [← (hb true).2]
  ext y
  refine and_congr_right fun hy => ?_
  obtain ⟨p, ⟨h1, h2, hbump, -, hre, -⟩, rfl⟩ := (hb true).1 hy
  have hp : p ∈ radialDomain := ⟨fun h0 => by
    rw [show p.1 = 0 from h0, norm_zero] at h1; linarith, show ‖p.1‖ < 2 by linarith⟩
  constructor
  · rintro ⟨-, ⟨q, hq, rfl⟩, e⟩
    obtain rfl : lift q = p := injOn_sheetMap a.direction_eq hΦ.injective
      (lift_mem_radialDomain hq) hp e
    refine mem_image_of_mem _ (mem_image_of_mem lift ⟨hbump, ?_⟩)
    have h0 : q.2 * (q.2 - 1) + fall (5 / 8) (1 / 40) (bump q.1) = 0 := hq.1
    have hb5 : 5 / 8 ≤ bump q.1 := by
      have : 3 / 4 < bump q.1 := hbump
      linarith
    rw [fall_eq_zero (by norm_num) hb5, add_zero, mul_eq_zero] at h0
    have hre' : q.2 < 1 := hre
    show q.2 = 0
    rcases h0 with h | h
    · exact h
    · linarith
  · rintro ⟨-, ⟨q, ⟨hq, hx⟩, rfl⟩, e⟩
    obtain ⟨u1, u2⟩ := mem_band_of_bump_ne_zero (show bump q.1 ≠ 0 by linarith)
    rw [← e]
    refine mem_image_of_mem _ (mem_image_of_mem lift ⟨?_, windowFun_nonneg_iff.2 ⟨?_, ?_⟩⟩)
    · show q.2 * (q.2 - 1) + fall (5 / 8) (1 / 40) (bump q.1) = 0
      rw [fall_eq_zero (by norm_num) (by linarith), show q.2 = 0 from hx]
      ring
    all_goals nlinarith [norm_nonneg q.1]

/-- The ball of the finger and the half ball last. -/
private def fingerIndex : Unit ⊕ Option Unit ≃ Bool ⊕ Unit where
  toFun s := s.elim (fun _ => .inl true) fun o => o.elim (.inl false) fun _ => .inr ()
  invFun s := s.elim (fun β => cond β (.inl ()) (.inr none)) fun _ => .inr (some ())
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

/-- Only the two balls on the tube change places. -/
private theorem fingerIndex_swaps (i j : Unit ⊕ Option Unit)
    (h : letI := optionOrder Unit; (sumOrder Unit (Option Unit)).lt i j)
    (h' : (sumOrder Bool Unit).lt (fingerIndex j) (fingerIndex i)) :
    i = .inl () ∧ j = .inr none := by
  let _ := optionOrder Unit
  have h1 : Sum.Lex (· < ·) (optionOrder Unit).lt i j := h
  have h2 : Sum.Lex (· < ·) (· < ·) (fingerIndex j) (fingerIndex i) := h'
  rcases i with u | (_ | u) <;> rcases j with u' | (_ | u') <;>
    first
      | exact ⟨rfl, rfl⟩
      | (simp [fingerIndex] at h2; done)
      | (simp at h1; done)
      | (simp at h1; exact absurd h1 (not_lt_bot (α := WithBot Unit)))

/-- The labels with a new first one. -/
private def consLabel {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {L : Option Unit → SphereLink} {K : SphereLink} {d : Option Unit → ℤ × ℤ} {p : ℤ × ℤ}
    (x : A.space K p) (v : ∀ o, A.space (L o) (d o)) :
    ∀ i : Option (Option Unit), A.space (i.elim K L) (i.elim p d)
  | none => x
  | some o => v o

/-- The value as a linear function of the class of the first label. -/
private theorem exists_linearValue {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {L : Option Unit → SphereLink} {K : SphereLink} {k' : (Fin m → ℕ) × (Fin m → ℕ)}
    (D : Diagram (fun i : Option (Option Unit) => i.elim K L) (cable T k'))
    (d : Option Unit → ℤ × ℤ) (v : ∀ o, A.space (L o) (d o)) :
    ∃ Ψ : (⨁ p : ℤ × ℤ, A.space K p) →ₗ[R] ⨁ α : Fin m → ℤ, CabledHomology A T α,
      letI := optionOrder Unit
      letI := optionOrder (Option Unit)
      ∀ (p : ℤ × ℤ) (x : A.space K p),
        Ψ (DirectSum.of (fun p => A.space K p) p x) =
          cabledValue A D (fun i : Option (Option Unit) => i.elim p d) (consLabel A x v) := by
  classical
  let _ := optionOrder Unit
  let _ := optionOrder (Option Unit)
  have hupd : ∀ (p : ℤ × ℤ) (x y : A.space K p),
      consLabel A x v = Function.update (consLabel A y v) none x := fun p x y => funext fun i => by
    rcases i with _ | o
    · exact (Function.update_self (f := consLabel A y v) none x).symm
    · exact (Function.update_of_ne (f := consLabel A y v) (Option.some_ne_none o) x).symm
  let f : ∀ p : ℤ × ℤ, A.space K p →ₗ[R] ⨁ α : Fin m → ℤ, CabledHomology A T α := fun p =>
    (cableClass A T k').comp ((DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k') q) _).comp
      ((A.evaluate D fun i : Option (Option Unit) => i.elim p d).toLinearMap
        (consLabel A (0 : A.space K p) v) none))
  refine ⟨DirectSum.toModule R _ _ f, fun p x => ?_⟩
  rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, cabledValue_eq, hupd p x 0,
    ← DirectSum.lof_eq_of R]
  rfl

/-- **The finger side of the cut**: with `N - 1` dots on its sphere the finger has the value of
the strands with one ball, with fewer dots the value zero. -/
theorem exists_fingerSide {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (hA : A.IsNeckCutting) (hΦ : IsPairChart a Φ) (hb : IsCutBalls T a Φ b)
    {G : Diagram (Sum.elim (fun _ : Bool => roundUnknot) fun _ : Unit => cable T k) (cable T k)}
    (hG : IsCutDiagram T a Φ fingerFn p₀ q₀ b G) :
    ∃ P, IsStrandCut T a Φ p₀ q₀ (b false) P ∧
      ∀ (d : Bool ⊕ Unit → ℤ × ℤ)
        (v : ∀ j, A.space (Sum.elim (fun _ : Bool => roundUnknot) (fun _ : Unit => cable T k) j)
          (d j)),
        (d (.inl true)).1 = 0 →
        letI := sumOrder Bool Unit
        letI := optionOrder Unit
        ((d (.inl true)).2 < (N : ℤ) - 1 → cabledValue A G d v = 0) ∧
        ∀ e : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot e →
          d (.inl true) = (0, (N : ℤ) - 1) → HEq (v (.inl true)) e →
          cabledValue A G d v = cabledValue A P (strandDeg d) (strandLabel A v) := by
  classical
  obtain ⟨hGh, hGb, hGc, hGf, hGn⟩ := hG
  rw [fingerFn_eq_mul] at hGc hGf hGn
  obtain ⟨eP, eF, eN⟩ := iUnion_cutPieces (T := T) (a := a) (Φ := Φ) (p₀ := p₀) (q₀ := q₀)
    (contDiff_ballFn.differentiable (by simp)) (fun q => ballFn_pos_of_axis)
    (fun q => neg_one_lt_of_ballFn)
  obtain ⟨sP, sN, sF⟩ := strandPoints (T := T) (p₀ := p₀) (q₀ := q₀) hΦ
  rw [eP, sP] at hGc
  rw [eF] at hGf
  rw [eN, sN] at hGn
  set cyl := strandCylinders T fun (c : Strand k) _ => c.point
  set sph := (endPiece a Φ p₀ q₀ ballFn).points T
  set X₀ := (b false).toFun '' Metric.ball 0 1
  set X₁ := (b true).toFun '' Metric.ball 0 1
  have hU : (⋃ β, (b β).toFun '' Metric.ball 0 1) = X₀ ∪ X₁ := by
    ext y; simp [X₀, X₁, mem_iUnion]
  rw [hU] at hGc hGf hGn
  obtain ⟨B, hBs, hBK, hB2⟩ := exists_fingerBall (T := T) (p₀ := p₀) (q₀ := q₀) hΦ
    (b true).isCompact_image fun y hy => by
      obtain ⟨p, ⟨-, -, hbump, -, -, hside⟩, rfl⟩ := (hb true).1 hy
      rw [if_pos rfl] at hside
      exact mem_image_of_mem _ ⟨by linarith, hside⟩
  -- the region of the ball is off the rest
  have hdom : ∀ p ∈ fingerRegion, p ∈ radialDomain ∧ 1 < ‖p.1‖ ∧ ‖p.1‖ < 3 / 2 := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_band_of_bump_ne_zero (show bump p.1 ≠ 0 by linarith [hp.1])
    have := norm_nonneg p.1
    have hl : 1 < ‖p.1‖ := by nlinarith
    exact ⟨⟨fun h0 => by rw [show p.1 = 0 from h0, norm_zero] at hl; linarith,
      show ‖p.1‖ < 2 by nlinarith⟩, hl, by nlinarith⟩
  have hnorm : ∀ y ∈ B.image, 1 / 2 < ‖y‖ ∧ ‖y‖ < 1 := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hBs hy
    obtain ⟨-, h1, h2⟩ := hdom p hp
    rw [norm_sheetMap a.direction_eq (by linarith)]
    constructor <;> linarith
  have hBcyl : Disjoint B.image cyl := disjoint_left.2 fun y hy hy' => by
    obtain ⟨p, hp, e⟩ := hBs hy
    obtain ⟨c, t, ρ, hρ, rfl⟩ := hy'
    rw [← apply_shellArg c.1 (show ρ < 2 by linarith [hρ.2]) t c.point] at e
    obtain ⟨hc, e'⟩ := (radialTube_eq_iff T c.1 (shellArg_mem_radialDomain (by linarith [hρ.1])
      (by linarith [hρ.2]) t c.point) (spin_mem_radialDomain a.direction_eq (hdom p hp).1 _)).1
      e.symm
    have hpt : c.point = Φ p.2 := congrArg Prod.snd e'
    by_cases hca : c = a
    · rw [hca, ← hΦ.apply_neg_one] at hpt
      have := hp.2
      rw [← hΦ.injective hpt] at this
      norm_num at this
    · exact hΦ.ne_point p.2 c hc hca hpt.symm
  have hBfalse : Disjoint B.image (b false).image := disjoint_left.2 fun y hy hy' => by
    obtain ⟨p, hp, e⟩ := hBs hy
    obtain ⟨p', ⟨h1, h2, -, -, -, hside⟩, e'⟩ := (hb false).1 hy'
    rw [if_neg (by simp)] at hside
    have := injOn_sheetMap a.direction_eq hΦ.injective (hdom p hp).1
      (show p' ∈ radialDomain from ⟨fun h0 => by
        rw [show p'.1 = 0 from h0, norm_zero] at h1; linarith,
        show ‖p'.1‖ < 2 by linarith⟩) (e.trans e'.symm)
    have hre := hp.2
    rw [this] at hre
    linarith
  have hX₁B : X₁ ⊆ B.toFun '' Metric.ball 0 1 :=
    (image_mono ball_subset_closedBall).trans (subset_union_left.trans hBK)
  have hsphB : sph ⊆ B.toFun '' Metric.ball 0 1 := subset_union_right.trans hBK
  have hBi : B.toFun '' Metric.ball 0 1 ⊆ B.image := image_mono ball_subset_closedBall
  -- renamed
  let _ := sumOrder Bool Unit
  let _ := optionOrder Unit
  let _ := sumOrder Unit (Option Unit)
  let _ := optionOrder (Option Unit)
  obtain ⟨G', hG'b, hG'S, hv₁⟩ := A.exists_renamed
    (L' := Sum.elim (fun _ : Unit => roundUnknot)
      fun o : Option Unit => o.elim roundUnknot fun _ => cable T k) G fingerIndex
    (by rintro (_ | (_ | _)) <;> rfl)
  have hcross : G'.surface.Crosses B emptySphereLink := by
    refine ⟨?_, fun u hu => hu.elim, by simp [OrientedFramedLink.empty]⟩
    rw [OrientedFramedLink.carrier_empty, image_empty, hG'S, hGc]
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨hy | hy, -⟩, p, rfl⟩
    · exact disjoint_left.1 hBcyl (mem_image_of_mem _ (sphere_subset_closedBall p.2)) hy
    · exact B.sphereMap_notMem_image_ball p (hsphB hy)
  have hin : ∀ i, (G'.ball (.inl i)).image ⊆ B.toFun '' Metric.ball 0 1 := fun i => by
    rw [hG'b]
    show (G.ball (.inl true)).image ⊆ _
    rw [hGb]
    exact subset_union_left.trans hBK
  have hout : ∀ o, Disjoint (G'.ball (.inr o)).image B.image := fun o => by
    rw [hG'b]
    rcases o with _ | ⟨⟩
    · show Disjoint (G.ball (.inl false)).image _
      rw [hGb]
      exact hBfalse.symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ hy
      have h := (hnorm _ hy).1
      rw [show (G.ball (fingerIndex (.inr (some ())))).toFun p = (1 / 2 : ℝ) • p from hGh p hp,
        norm_smul, Real.norm_of_nonneg (by norm_num)] at h
      linarith [mem_closedBall_zero_iff.1 hp]
  have hBball : B.image ⊆ Metric.ball 0 1 := fun y hy => mem_ball_zero_iff.2 (hnorm y hy).2
  obtain ⟨D₁, D₂, hins, hD₂n, hD₂s, hD₂c, hD₂f, hD₂v, hD₁c, -, -⟩ :=
    G'.exists_insertion_of_crosses B emptySphereLink hBball hin hout hcross
  -- the cap
  have hbimg : ∀ S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      B.toFun '' ((D₁.ball ()).toFun '' S) = (b true).toFun '' S := fun S hS => by
    rw [image_image]
    refine image_congr fun p hp => ?_
    have := hins.1 () p (hS hp)
    rw [hD₂n, hG'b] at this
    rw [← this]
    show (G.ball (.inl true)).toFun p = _
    rw [hGb]
  have hind : ∀ S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D₁.ball ()).toFun '' S ⊆ closedBall 0 1 := fun S hS =>
    (image_mono hS).trans ((D₁.image_subset' ()).trans ball_subset_closedBall)
  have hround : {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 / 2 ∧ x 3 = 0} ⊆ closedBall 0 1 :=
    fun z hz => by rw [mem_closedBall_zero_iff, hz.1]; norm_num
  have hflat : flatDisc ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.1
  have hinjB : InjOn B.toFun (closedBall 0 1) := by
    obtain ⟨U, -, hcU, -, hinj, -⟩ := B.exists_open'
    exact hinj.mono hcU
  have hcap : D₁.IsCap := by
    refine ⟨(hinjB.image_eq_image_iff (inter_subset_left.trans (hind _ subset_rfl))
      (hind _ hflat)).1 ?_, (hinjB.image_eq_image_iff D₁.carrier_subset'
        (sdiff_subset.trans hround)).1 ?_⟩
    · rw [hinjB.image_inter (hind _ subset_rfl) hround, hB2, hbimg _ subset_rfl,
        hbimg _ hflat]
      exact hb.inter_sphere hΦ
    · rw [hD₁c, hG'S, hGc]
      ext y
      constructor
      · rintro ⟨⟨hy | hy, hn⟩, hyB⟩
        · exact absurd hy (disjoint_left.1 hBcyl hyB)
        · obtain ⟨z, hz, rfl⟩ := hB2.superset hy
          exact ⟨z, ⟨hz, fun h => hn (Or.inr ((hbimg _ ball_subset_closedBall).subset
            (mem_image_of_mem _ h)))⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
        refine ⟨⟨Or.inr (hB2.subset (mem_image_of_mem _ hz)), ?_⟩,
          mem_image_of_mem _ (hround hz)⟩
        rintro (h | h)
        · exact disjoint_left.1 hBfalse (mem_image_of_mem _ (hround hz))
            (image_mono ball_subset_closedBall h)
        · obtain ⟨z', hz', e⟩ := (hbimg _ ball_subset_closedBall).superset h
          exact hn (hinjB (hind _ ball_subset_closedBall hz') (hround hz) e ▸ hz')
  -- outside
  obtain ⟨P, hPb, hPS⟩ := D₂.exists_forgetEmpty
  have hPball : ∀ o, P.ball o = G.ball (fingerIndex (.inr o)) := fun o => by
    rw [hPb, hD₂s, hG'b]
  have hcylB : ∀ y ∈ cyl, y ∉ B.toFun '' Metric.ball 0 1 := fun y hy h =>
    disjoint_left.1 hBcyl (hBi h) hy
  have hPc : P.surface.carrier = cyl \ X₀ := by
    rw [hPS, hD₂c, hG'S, hGc]
    ext y
    constructor
    · rintro ⟨⟨hy | hy, hn⟩, hyB⟩
      · exact ⟨hy, fun h => hn (Or.inl h)⟩
      · exact absurd (hsphB hy) hyB
    · rintro ⟨hy, hn⟩
      exact ⟨⟨Or.inl hy, fun h => h.elim hn fun h => hcylB y hy (hX₁B h)⟩, hcylB y hy⟩
  have hPcut : IsStrandCut T a Φ p₀ q₀ (b false) P := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, hPc, ?_, fun c t ρ hρ hn => ⟨ρ, by linarith [hρ.1], ?_⟩⟩
    · rw [hPball]
      exact hGh p hp
    · rw [hPball]
      show (G.ball (.inl false)).toFun p = _
      rw [hGb]
    · rw [hPS, hD₂v, hG'S, hGn]
      ext u
      constructor
      · rintro ⟨⟨hu | hu, hn⟩, huB⟩
        · exact ⟨fun h => hn (Or.inl h), hu⟩
        · obtain ⟨q, hq, rfl⟩ := hu
          exact absurd (hsphB (mem_image_of_mem _ (mem_image_of_mem lift hq))) huB
      · rintro ⟨hn, c, t, ρ, hρ, rfl⟩
        have hy : (radialField ρ (T.parallelField c.point (endVec a Φ p₀ q₀ c ρ t) c.1 t)).proj ∈
            cyl := ⟨c, t, ρ, hρ, rfl⟩
        exact ⟨⟨Or.inl ⟨c, t, ρ, hρ, rfl⟩,
          fun h => h.elim hn fun h => hcylB _ hy (hX₁B h)⟩, hcylB _ hy⟩
    · rw [hPS, hD₂f, hG'S, hGf]
      have hm := sF c t 1 one_pos ρ hρ
      rw [one_mul] at hm
      exact ⟨⟨Or.inl hm, fun h => h.elim hn fun h => hcylB _ ⟨c, t, ρ, hρ, rfl⟩ (hX₁B h)⟩,
        hcylB _ ⟨c, t, ρ, hρ, rfl⟩⟩
  refine ⟨P, hPcut, fun d v hd => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := exists_linearValue A D₂ (strandDeg d) (strandLabel A v)
  have hval : cabledValue A G d v = Ψ (DirectSum.of (fun p => A.space emptySphereLink p)
      (D₁.surface.degree N fun _ => d (.inl true))
      (A.evaluate D₁ (fun _ => d (.inl true)) fun _ => v (.inl true))) := by
    rw [hΨ]
    refine Eq.trans ?_ ((cabledValue_comp D₁ D₂ G' hins (fun _ => d (.inl true)) (strandDeg d)
      (fun _ => v (.inl true)) (strandLabel A v)).trans
        (congrArg (cabledValue A D₂ _) (funext fun i => by rcases i with _ | o <;> rfl)))
    rw [cabledValue_eq, cabledValue_eq]
    refine congrArg (cableClass A T _) (hv₁ d v _ _ ?_ ?_ ?_).symm
    · rintro (_ | (_ | ⟨⟩)) <;> rfl
    · rintro (_ | (_ | ⟨⟩)) <;> rfl
    · intro i j hlt hgt
      obtain ⟨rfl, rfl⟩ := fingerIndex_swaps i j hlt hgt
      simp [hd]
  refine ⟨fun hlt => ?_, fun e he hde hve => ?_⟩
  · rw [hval]
    exact (congrArg Ψ ((congrArg _ (hA.evaluate_cap_eq_zero hcap hlt (v (.inl true)))).trans
      (map_zero _))).trans (map_zero Ψ)
  -- the diagram outside, cut along the same ball
  have hPB : Disjoint P.surface.carrier B.image := by
    rw [hPc]
    exact hBcyl.symm.mono_left sdiff_subset
  have hPcross : P.surface.Crosses B emptySphereLink := by
    refine ⟨?_, fun u hu => hu.elim, by simp [OrientedFramedLink.empty]⟩
    rw [OrientedFramedLink.carrier_empty, image_empty]
    exact (hPB.mono_right (range_subset_iff.2 fun p =>
      mem_image_of_mem B.toFun (sphere_subset_closedBall p.2))).inter_eq
  obtain ⟨Z, D₃, hins₃, hD₃n, hD₃s, hD₃c, hD₃f, hD₃v, hZc, -, -⟩ :=
    P.exists_insertion_of_crosses_outer B emptySphereLink hBball
      (fun o => by rw [hPball, ← hG'b]; exact hout o) hPcross
  have hZ : Z.surface.carrier = ∅ := by
    rw [hPB.inter_eq] at hZc
    exact image_eq_empty.1 hZc
  have hnot : ∀ y ∈ P.surface.carrier, y ∉ B.toFun '' Metric.ball 0 1 := fun y hy h =>
    disjoint_left.1 hPB hy (hBi h)
  have hkey : ∀ (q : ℤ × ℤ) (y : A.space roundUnknot q), q = (0, (N : ℤ) - 1) → HEq y e →
      DirectSum.of (fun p => A.space emptySphereLink p) (D₁.surface.degree N fun _ => q)
          (A.evaluate D₁ (fun _ => q) fun _ => y) =
        DirectSum.of (fun p => A.space emptySphereLink p)
          (Z.surface.degree N fun e : Empty => e.elim)
          (A.evaluate Z (fun e : Empty => e.elim) fun e => e.elim) := by
    rintro q y rfl h
    obtain rfl := eq_of_heq h
    exact he D₁ hcap Z hZ
  refine (hval.trans ((congrArg Ψ (hkey _ (v (.inl true)) hde hve)).trans (hΨ _ _))).trans ?_
  rw [cabledValue_eq, cabledValue_eq]
  refine congrArg (cableClass A T _) ?_
  refine Eq.trans ?_ (A.of_evaluate_eq_of_insertion_outer Z D₃ P hins₃ _ _).symm
  refine ((congrArg (fun l => DirectSum.of (fun p => A.space (cable T k) p) _ (A.evaluate D₂ _ l))
    (funext fun i => by rcases i with _ | o <;> rfl)).trans
      (A.of_evaluate_eq_of_eqOn D₃ D₂ ?_ ?_ ?_ ?_ _ _))
  · rintro (_ | o) p hp
    · rw [hD₂n, hD₃n]
    · rw [hD₃s, hPb]
  · rw [hD₃c, ← hPS]
    exact Set.ext fun y => ⟨fun hy => hy.1, fun hy => ⟨hy, hnot y hy⟩⟩
  · rw [hD₃f, ← hPS]
    exact Set.ext fun q => ⟨fun hq => hq.1, fun hq =>
      ⟨hq, hnot _ (P.surface.proj_mem_carrier_of_mem_frames hq).1⟩⟩
  · rw [hD₃v, ← hPS]
    exact Set.ext fun u => ⟨fun hu => hu.1, fun hu =>
      ⟨hu, hnot _ (P.surface.proj_mem_carrier_of_mem_normal hu)⟩⟩

end TwistModel

end Lasagna

end
