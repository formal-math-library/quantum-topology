/-
Two components of a link joined through the neck of a three-manifold.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckCoordinates
import Canon.FurtherNotions.KnotFloer.Knotification

/-!
# Links through a neck

Two components of a link in a three-manifold are joined through a one-handle.  Near the handle the
new manifold is a neck between two balls in which the link is a diameter.

## Main definitions

* `FurtherNotions.KnotFloer.IsLinkNeck i G b a L L'`: the link `L'` in the manifold completed by the
  neck `G` between the balls `b true` and `b false` is `L` with the components `a true` and
  `a false` joined.

## Main results

* `FurtherNotions.KnotFloer.exists_polar`: the neck of a one-handle.
* `FurtherNotions.KnotFloer.JoinsComponents.exists_isLinkNeck`: two joined components have a neck.
* `FurtherNotions.KnotFloer.IsLinkNeck.mem_carrier_iff`, `.neck_mem_carrier_iff`: the points of the new
  link.
* `FurtherNotions.KnotFloer.IsLinkNeck.scale`: smaller balls do as well.
-/

open Set Metric Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {l : ℕ}

/-- The link `L'` in the manifold `N`, which is `M` completed by the neck `G` between the balls
`b true` and `b false`, is `L` with the components `a true` and `a false` joined: `L` is the first
axis in both balls, in its direction in the first and against it in the second. -/
structure IsLinkNeck (i : N → M) (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N)
    (b : Bool → EuclideanSpace ℝ (Fin 3) → M) (a : Bool → Fin (l + 1))
    (L : Knot.Link (𝓡 3) M (l + 1)) (L' : Knot.Link (𝓡 3) N l) : Prop extends IsNeck i G b where
  injective_component : Injective a
  ball_mem_link : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
    b j y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0
  centre : ∀ j, ∃ s, L (a j) s = b j 0 ∧ ∀ᶠ t in 𝓝[>] s,
    ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, L (a j) t = b j y ∧ 0 < (bif j then y 0 else -y 0)
  carrier_eq : L'.carrier = closure (i ⁻¹' L.carrier \ G '' ({0} ×ˢ univ))
  direction : ∀ c s, L' c s ∉ G '' ({0} ×ˢ univ) → ∃ (c' : Fin (l + 1)) (φ : ℝ → ℝ),
    0 < deriv φ s ∧ ∀ᶠ t in 𝓝 s, i (L' c t) = L c' (φ t)

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The derivative of a neck in other coordinates is bijective. -/
private theorem bijective_mfderiv_comp {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (D : (ℝ × sphere (0 : E3) 1) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), J⟯ X) {g : X → N} {U : Set X}
    (hU : IsOpen U) (hg : ContMDiffOn J (𝓡 3) ∞ g U)
    (hd : ∀ q ∈ U, Bijective (mfderiv J (𝓡 3) g q)) {q : ℝ × sphere (0 : E3) 1} (hq : D q ∈ U) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) (g ∘ D) q) := by
  rw [mfderiv_comp q ((hg.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
    (D.contMDiff.mdifferentiableAt (by simp))]
  exact (hd _ hq).comp (D.mfderivToContinuousLinearEquiv (by simp) q).bijective

/-- A curve through the centre of a ball stays in the ball for a while. -/
private theorem eventually_mem_image {b : E3 → M} (hb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b 0)
    {c : ℝ → M} (hc : Continuous c) {s : ℝ} (h : c s = b 0) {W : Set E3} (hW : W ∈ 𝓝 0) :
    ∀ᶠ t in 𝓝[>] s, c t ∈ b '' W := by
  have := hc.tendsto s
  rw [h, ← hb.map_nhds_eq'] at this
  exact mem_nhdsWithin_of_mem_nhds (this (image_mem_map hW))

variable {i : N → M} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M (l + 1)} {L' : Knot.Link (𝓡 3) N l}

/-- The map of a neck is a local diffeomorphism off the middle sphere. -/
theorem _root_.FurtherProofs.RibbonDiagrams.IsNeck.map_nhds (h : IsNeck i G b) {y : N}
    (hy : y ∉ G '' ({0} ×ˢ univ)) : map i (𝓝 y) = 𝓝 (i y) :=
  (h.isLocalDiffeomorphOn ⟨y, hy⟩).map_nhds_eq'

/-- A neck meets the balls at all times but zero. -/
theorem _root_.FurtherProofs.RibbonDiagrams.IsNeck.exists_apply (h : IsNeck i G b) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (ht0 : t ≠ 0) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ j, |t| • (v : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      i (G (t, v)) = b j (|t| • (v : EuclideanSpace ℝ (Fin 3))) := by
  have h1 : |t| • (v : E3) ∈ ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_abs]
    exact abs_lt.2 ht
  rcases ht0.lt_or_gt with h0 | h0
  · refine ⟨false, h1, ?_⟩
    rw [abs_of_neg h0, ← (h.apply_neck (-t) ⟨by linarith, by linarith [ht.1]⟩ v).2, neg_neg]
  · exact ⟨true, h1, by rw [abs_of_pos h0, (h.apply_neck t ⟨h0, ht.2⟩ v).1]⟩

/-- **Off the middle sphere** the link is the same. -/
theorem IsLinkNeck.mem_carrier_iff [T2Space M] (h : IsLinkNeck i G b a L L') {y : N}
    (hy : y ∉ G '' ({0} ×ˢ univ)) : y ∈ L'.carrier ↔ i y ∈ L.carrier := by
  rw [h.carrier_eq]
  refine ⟨fun h1 => L.isClosed_carrier.closure_subset ?_, fun h1 => subset_closure ⟨h1, hy⟩⟩
  exact ContinuousWithinAt.mem_closure (tendsto_map.mono_left nhdsWithin_le_nhds |>.mono_right
    (h.map_nhds hy).le) h1 fun x hx => hx.1

/-- **In the neck** the link is the first axis. -/
theorem IsLinkNeck.neck_mem_carrier_iff [T2Space M] [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (h : IsLinkNeck i G b a L L') {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    G (t, v) ∈ L'.carrier ↔ v.1 1 = 0 ∧ v.1 2 = 0 := by
  have hne : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → ∀ v : sphere (0 : E3) 1,
      G (t, v) ∈ L'.carrier ↔ v.1 1 = 0 ∧ v.1 2 = 0 := fun t ht ht0 v => by
    obtain ⟨j, hb, hj⟩ := h.exists_apply ht ht0 v
    rw [h.mem_carrier_iff (h.notMem_middle ht ht0 v), hj, h.ball_mem_link j _ hb]
    simp [ht0]
  rcases ne_or_eq t 0 with ht0 | rfl
  · exact hne t ht ht0 v
  constructor
  · intro h1
    rw [h.carrier_eq, mem_closure_iff_frequently, ← (h.isLocalDiffeomorphAt ht v).map_nhds_eq',
      frequently_map] at h1
    have h2 : IsClosed {q : ℝ × sphere (0 : E3) 1 | q.2.1 1 = 0 ∧ q.2.1 2 = 0} :=
      (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine h2.closure_subset (mem_closure_iff_frequently.2 ((h1.and_eventually
      (prod_mem_nhds (isOpen_Ioo.mem_nhds ht) univ_mem)).mono fun q hq => ?_))
    have hq0 : q.1 ≠ 0 := fun h0 => hq.1.2 ⟨q, ⟨h0, mem_univ _⟩, rfl⟩
    exact (hne q.1 hq.2.1 hq0 q.2).1 ((h.mem_carrier_iff hq.1.2).2 hq.1.1)
  · intro h1
    have h2 : Tendsto (fun t => G (t, v)) (𝓝[>] 0) (𝓝 (G (0, v))) :=
      ((h.contMDiffAt ht v).continuousAt.comp (f := fun t => (t, v)) (by fun_prop)).mono_left
        nhdsWithin_le_nhds
    refine L'.isClosed_carrier.mem_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact (hne t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne' v).2 h1

variable [IsManifold (𝓡 3) ∞ M]

/-- The balls of a neck are local diffeomorphisms. -/
theorem _root_.FurtherProofs.RibbonDiagrams.IsNeck.isLocalDiffeomorphAt_ball (h : IsNeck i G b)
    (j : Bool) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b j) y :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (isOpen_ball.mem_nhds hy) fun _ hz =>
      (h.contMDiffOn_ball j).contMDiffAt (isOpen_ball.mem_nhds hz))
    (h.bijective_mfderiv_ball j y hy)

/-- Smaller balls do as well. -/
theorem IsLinkNeck.scale (h : IsLinkNeck i G b a L L') {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsLinkNeck i (fun p => G (r * p.1, p.2)) (fun j y => b j (r • y)) a L L' := by
  have hr0 : 0 < r := hr.1
  have hball : ∀ {y : E3}, y ∈ ball (0 : E3) 1 → r • y ∈ ball (0 : E3) 1 := fun {y} hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg y, hr.2]
  let A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r hr0.ne')).toDiffeomorph
  let D : (ℝ × sphere (0 : E3) 1) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × sphere (0 : E3) 1) :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r hr0.ne')).toDiffeomorph.prodCongr
      (Diffeomorph.refl _ _ _)
  have hD : MapsTo D (Ioo (-1) 1 ×ˢ univ) (Ioo (-1) 1 ×ˢ univ) := fun p hp =>
    ⟨⟨by change -1 < r * p.1; nlinarith [hp.1.1, hr.2],
      by change r * p.1 < 1; nlinarith [hp.1.2, hr.2]⟩, mem_univ _⟩
  have hB : (G ∘ D) '' ({0} ×ˢ univ) = G '' ({0} ×ˢ univ) := by
    rw [image_comp]
    congr 1
    ext ⟨s, v⟩
    constructor
    · rintro ⟨⟨s, w⟩, ⟨rfl, -⟩, h⟩
      exact ⟨(congrArg Prod.fst h).symm.trans (mul_zero r), mem_univ _⟩
    · rintro ⟨rfl, -⟩
      exact ⟨(0, v), ⟨rfl, mem_univ _⟩, Prod.ext (mul_zero r) rfl⟩
  have himg (j : Bool) : (fun y => b j (r • y)) '' ball 0 1 ⊆ b j '' ball 0 1 :=
    image_subset_iff.2 fun _ hy => mem_image_of_mem (b j) (hball hy)
  refine
    { contMDiffOn_neck := h.contMDiffOn_neck.comp D.contMDiff.contMDiffOn hD
      bijective_mfderiv_neck := fun q hq => bijective_mfderiv_comp D (isOpen_Ioo.prod isOpen_univ)
        h.contMDiffOn_neck h.bijective_mfderiv_neck (hD hq)
      injOn_neck := h.injOn_neck.comp D.injective.injOn hD
      contMDiffOn_ball := fun j =>
        (h.contMDiffOn_ball j).comp A.contMDiff.contMDiffOn fun _ => hball
      bijective_mfderiv_ball := fun j y hy => ?_
      injOn_ball := fun j => (h.injOn_ball j).comp A.injective.injOn fun _ => hball
      disjoint_ball := h.disjoint_ball.mono (himg true) (himg false)
      isLocalDiffeomorphOn := hB ▸ h.isLocalDiffeomorphOn
      injOn_compl := hB ▸ h.injOn_compl
      image_compl := ?_
      apply_neck := fun s hs v => ?_
      injective_component := h.injective_component
      ball_mem_link := fun j y hy => ?_
      centre := fun j => ?_
      carrier_eq := hB ▸ h.carrier_eq
      direction := hB ▸ h.direction }
  · exact ((IsLocalDiffeomorphAt.comp (𝓡 3) M (A.isLocalDiffeomorph y)
      (h.isLocalDiffeomorphAt_ball j (hball hy))).mfderivToContinuousLinearEquiv
        (by simp)).bijective
  · simp only [smul_zero]
    exact hB ▸ h.image_compl
  · have := h.apply_neck (r * s) ⟨mul_pos hr0 hs.1, by nlinarith [hs.1, hs.2, hr.2]⟩ v
    simpa only [smul_smul, mul_neg] using this
  · simpa [hr0.ne'] using h.ball_mem_link j (r • y) (hball hy)
  · obtain ⟨s, hs, hL⟩ := h.centre j
    refine ⟨s, by simpa using hs, ?_⟩
    filter_upwards [hL, eventually_mem_image (h.isLocalDiffeomorphAt_ball j (mem_ball_self one_pos))
      (L.contMDiff' _).continuous hs (ball_mem_nhds _ hr0)] with t ⟨y, hy, hLy, hpos⟩ ⟨z, hz, hLz⟩
    obtain rfl : z = y := h.injOn_ball j (ball_subset_ball hr.2 hz) hy (hLz.trans hLy)
    refine ⟨r⁻¹ • z, ?_, ?_, ?_⟩
    · rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0, mul_one]
      exact hz
    · rw [smul_inv_smul₀ hr0.ne', hLy]
    · have := mul_pos (inv_pos.2 hr0) hpos
      cases j <;> simpa using this

/-- The two points of the zero-sphere. -/
noncomputable def pole (j : Bool) : sphere (0 : E1) 1 :=
  ⟨EuclideanSpace.single 0 (bif j then 1 else -1), by cases j <;> simp⟩

theorem pole_bijective : Bijective pole := by
  refine ⟨fun j k h => ?_, fun x => ?_⟩
  · have h := congrArg (fun x : sphere (0 : E1) 1 => x.1 0) h
    cases j <;> cases k <;> simp [pole] at h ⊢ <;> norm_num at h
  · have hext : ∀ j, (pole j).1 0 = x.1 0 → pole j = x := fun j h =>
      Subtype.ext (PiLp.ext fun k => by rwa [Subsingleton.elim k 0])
    rcases coe_sphere_zero_apply_eq_one_or x with h | h
    exacts [⟨true, hext true (by simp [pole, h])⟩, ⟨false, hext false (by simp [pole, h])⟩]

/-- The line as the first factor of the handle. -/
private noncomputable def rod : (ℝ × sphere (0 : E3) 1) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯
    (E1 × sphere (0 : E3) 1) :=
  (LinearMap.linearEquivOfInjective (LinearMap.toSpanSingleton ℝ E1 (pole true))
    (smul_left_injective ℝ (ne_zero_of_mem_unit_sphere (pole true)))
    (by simp)).toContinuousLinearEquiv.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)

private theorem rod_apply (p : ℝ × sphere (0 : E3) 1) : rod p = (p.1 • (pole true : E1), p.2) :=
  rfl

private theorem mapsTo_rod : MapsTo rod (Ioo (-1) 1 ×ˢ univ) (ball 0 1 ×ˢ univ) := fun p hp => by
  rw [rod_apply]
  refine ⟨?_, mem_univ _⟩
  rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
  exact abs_lt.2 hp.1

private theorem image_rod : rod '' ({0} ×ˢ univ) = {0} ×ˢ univ := by
  ext ⟨x, v⟩
  constructor
  · rintro ⟨⟨s, w⟩, ⟨rfl, -⟩, h⟩
    exact ⟨(congrArg Prod.fst h).symm.trans (zero_smul ℝ _), mem_univ _⟩
  · rintro ⟨rfl, -⟩
    exact ⟨(0, v), ⟨rfl, mem_univ _⟩, Prod.ext (zero_smul ℝ _) rfl⟩

/-- Each disc of a framed zero-sphere is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_disc {u : sphere (0 : E1) 1} {F : sphere (0 : E1) 1 × E3 → M}
    (hF : ContMDiff ((𝓡 0).prod (𝓡 3)) (𝓡 3) ∞ F) {y : E3}
    (h : Bijective (mfderiv ((𝓡 0).prod (𝓡 3)) (𝓡 3) F (u, y))) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => F (u, y)) y := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z =>
      (hF.comp (contMDiff_const.prodMk contMDiff_id)) z) ?_
  have hc : mfderiv (𝓡 3) (𝓡 3) (fun y => F (u, y)) y =
      (mfderiv ((𝓡 0).prod (𝓡 3)) (𝓡 3) F (u, y)).comp
        (mfderiv (𝓡 3) ((𝓡 0).prod (𝓡 3)) (fun y => (u, y)) y) :=
    mfderiv_comp y (hF.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [hc, mfderiv_prod_right]
  refine h.comp ⟨fun v w h => congrArg Prod.snd h, fun v => ⟨v.2, Prod.ext ?_ rfl⟩⟩
  exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- **The neck of a one-handle** that is glued along a framed zero-sphere, in polar coordinates of
the two balls of this sphere. -/
theorem exists_polar [T2Space M] [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M}
    (S : Manifold.FramedSphere.Embedding o 0 3) {B : Set N} (h : S.IsBeltSphere i B) :
    ∃ (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N)
      (b : Bool → EuclideanSpace ℝ (Fin 3) → M), B = G '' ({0} ×ˢ univ) ∧
      (∀ q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, q.1 ∈ Ioo (-1 : ℝ) 1 →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ G q) ∧
      InjOn G (Ioo (-1) 1 ×ˢ univ) ∧
      (∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b j) y ∧
          (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o) (b j) y) ∧
      (∀ j (w : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), b j w = S.toFun (pole j, w)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        i (G (s, v)) = b true (s • (v : EuclideanSpace ℝ (Fin 3))) ∧
          i (G (-s, v)) = b false (s • (v : EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨g, hgi, hgs, hgd, rfl, hg⟩ := h
  obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
  have hgr := hgs.comp rod.contMDiff.contMDiffOn mapsTo_rod
  have hI : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : E3) 1))) :=
    isOpen_Ioo.prod isOpen_univ
  refine ⟨g ∘ rod, fun j y => F (pole j, y), by rw [image_comp, image_rod], fun q hq =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hI.mem_nhds ⟨hq, mem_univ _⟩)
        fun _ hz => hgr.contMDiffAt (hI.mem_nhds hz))
      (bijective_mfderiv_comp rod (isOpen_ball.prod isOpen_univ) hgs hgd
        (mapsTo_rod ⟨hq, mem_univ _⟩)),
    (hgi.mono (prod_mono_left ball_subset_closedBall)).comp rod.injective.injOn mapsTo_rod,
    fun j y hy => ?_, fun j w => hFS (pole j, w), fun s hs v => ?_⟩
  · let p : sphere (0 : E1) 1 × closedBall (0 : E3) 1 := (pole j, ⟨y, ball_subset_closedBall hy⟩)
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => F (pole j, y)) y := by
      obtain ⟨A, hA, -⟩ := hFo p
      exact isLocalDiffeomorphAt_disc hF (funext hA ▸ A.bijective)
    have : Finite (sphere (0 : E1) 1) := .of_surjective pole pole_bijective.2
    have hd := hl.contMDiffAt.mdifferentiableAt (by simp)
    have hF' : F =ᶠ[𝓝 (pole j, y)] (fun y => F (pole j, y)) ∘ Prod.snd := by
      filter_upwards [continuousAt_fst.eventually_mem
        ((isOpen_discrete {pole j}).mem_nhds rfl)] with q hq
      exact congrArg F (Prod.ext hq rfl)
    have ho := (hFo p).congr_of_eventuallyEq hF'
    refine ⟨hl, ?_⟩
    cases j
    · refine Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.snd)
        (Manifold.Orientation.preservesAt_snd_of_unique (-Manifold.sphereOrientation 0) _
          (pole false, y) (Manifold.neg_sphereOrientation_zero_toFun_of_neg _ (by simp [pole])))
        ?_ hd mdifferentiableAt_snd
      rw [Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.preservesAt_neg_left_iff.2 ho
    · exact Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.snd)
        (Manifold.Orientation.preservesAt_snd_of_unique _ _ (pole true, y)
          (Manifold.sphereOrientation_zero_toFun_of_pos _ (by simp [pole]))) ho hd
        mdifferentiableAt_snd
  · have hsv : s • (v : E3) ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hs.1.le]
      exact hs.2.le
    have key (j : Bool) : i (g (s • (pole j : E1), v)) = F (pole j, s • (v : E3)) :=
      (hg (pole j) v ⟨_, hsv⟩ s ⟨hs.1, hs.2.le⟩ rfl).trans (hFS (pole j, ⟨_, hsv⟩)).symm
    refine ⟨key true, ?_⟩
    have hneg : (-s) • (pole true : E1) = s • (pole false : E1) := by
      ext k
      simp [pole, Subsingleton.elim k 0]
    refine Eq.trans ?_ (key false)
    rw [comp_apply, rod_apply, hneg]

/-- Two joined components have a neck, the first ball of which is in a negative and the second in a
positive parametrisation. -/
theorem JoinsComponents.exists_isLinkNeck_preservesAt [T2Space M] [T2Space N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    (h : JoinsComponents o L o' L') :
    ∃ i G b a, IsLinkNeck i G b a L L' ∧ (∀ x ∉ G '' ({0} ×ˢ univ), o'.PreservesAt o i x) ∧
      ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o) (b j) y := by
  obtain ⟨S, i, B, ⟨a, ha, hS⟩, hB, hil, hii, hio, hic, hcar, hdir⟩ := h
  obtain ⟨G, b, rfl, hG, hGi, hbl, hbS, hGb⟩ := exists_polar S hB
  have hball : ball (0 : E3) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hb (j : Bool) (y : E3) (hy : y ∈ ball (0 : E3) 1) :
      b j y = S.toFun (pole j, ⟨y, hball hy⟩) := hbS j ⟨y, hball hy⟩
  have hinj (j k : Bool) (y z : E3) (hy : y ∈ ball (0 : E3) 1) (hz : z ∈ ball (0 : E3) 1)
      (h : b j y = b k z) : j = k ∧ y = z := by
    rw [hb j y hy, hb k z hz] at h
    have h := S.injective' h
    exact ⟨pole_bijective.1 (congrArg Prod.fst h), congrArg (fun x => x.2.1) h⟩
  refine ⟨i, G, b, a ∘ pole, ?_, hio, fun j y hy => (hbl j y hy).2⟩
  refine
    { contMDiffOn_neck := fun q hq => (hG q hq.1).contMDiffAt.contMDiffWithinAt
      bijective_mfderiv_neck := fun q hq =>
        ((hG q hq.1).mfderivToContinuousLinearEquiv (by simp)).bijective
      injOn_neck := hGi
      contMDiffOn_ball := fun j y hy => (hbl j y hy).1.contMDiffAt.contMDiffWithinAt
      bijective_mfderiv_ball := fun j y hy =>
        ((hbl j y hy).1.mfderivToContinuousLinearEquiv (by simp)).bijective
      injOn_ball := fun j y hy z hz h => (hinj j j y z hy hz h).2
      disjoint_ball := ?_
      isLocalDiffeomorphOn := hil
      injOn_compl := hii
      image_compl := ?_
      apply_neck := hGb
      injective_component := ha.comp pole_bijective.1
      ball_mem_link := fun j y hy => ?_
      centre := fun j => ?_
      carrier_eq := hcar
      direction := hdir }
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
    exact Bool.false_ne_true (hinj _ _ z y hz hy h).1
  · rw [hic, FramedSphere.Embedding.core, ← pole_bijective.2.range_comp]
    exact congrArg (fun f => (range f)ᶜ) (funext fun j => (hb j 0 (mem_ball_self one_pos)).symm)
  · rw [hb j y hy]
    exact (hS (pole j)).1 ⟨y, hball hy⟩
  · obtain ⟨-, s, hs, hL⟩ := hS (pole j)
    have hs' : L (a (pole j)) s = b j 0 := hs.symm.trans (hb j 0 (mem_ball_self one_pos)).symm
    refine ⟨s, hs', ?_⟩
    filter_upwards [hL, eventually_mem_image (hbl j 0 (mem_ball_self one_pos)).1
      (L.contMDiff' _).continuous hs' (ball_mem_nhds _ one_pos)] with t ⟨w, hw, hpos⟩ ⟨z, hz, hLz⟩
    have h : (⟨z, hball hz⟩ : closedBall (0 : E3) 1) = w :=
      congrArg Prod.snd (S.injective' (((hb j z hz).symm.trans hLz).trans hw.symm))
    refine ⟨z, hz, hLz.symm, ?_⟩
    rw [← h] at hpos
    cases j <;> simpa [pole] using hpos

/-- Two joined components have a neck. -/
theorem JoinsComponents.exists_isLinkNeck [T2Space M] [T2Space N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    (h : JoinsComponents o L o' L') :
    ∃ i G b a, IsLinkNeck i G b a L L' ∧ ∀ x ∉ G '' ({0} ×ˢ univ), o'.PreservesAt o i x := by
  obtain ⟨i, G, b, a, hn, hi, -⟩ := h.exists_isLinkNeck_preservesAt
  exact ⟨i, G, b, a, hn, hi⟩

end FurtherNotions.KnotFloer
