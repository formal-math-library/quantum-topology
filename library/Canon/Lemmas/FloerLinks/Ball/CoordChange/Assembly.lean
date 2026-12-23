/-
The map in coordinates depends on none of the choices.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Induction
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Collars
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Shrink
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ChartChange
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ChartReading
import Canon.Lemmas.FloerLinks.BallCoordinates.BottomBoundary

/-!
# Independence of the coordinates

One reading of a morphism is made a frame, in which a second reading is that of a map of the shell.
After a cone map this map is joined to one moving only a small open set of the outer sphere, far
out in the chart and off the surface, and such a map reads as the identity.

## Main results

* `FloerLinks.Ball.exists_shellReadings`: two readings of one morphism in one frame.
* `FloerLinks.Ball.ShellFrame.agree_id`: every reading agrees with that of the identity.
* `FloerLinks.Ball.isCoordinateFree`: readings of one morphism agree.
-/

open FoamCat Set Function Metric Filter Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- Two readings of one morphism are, up to isotopy, readings in one frame, the first of the
identity in the chart of the frame. -/
theorem exists_shellReadings {X Y : BallLink} {f : BallCobordism X Y} {c d : LinkChart X}
    {c' d' : LinkChart Y} {S : Knot.LinkCobordism c.link c'.link}
    {T : Knot.LinkCobordism d.link d'.link} (hS : IsReading f c c' S) (hT : IsReading f d d' T) :
    ∃ R : ShellFrame X Y, R.upper = c' ∧
      ∃ (S₁ : Knot.LinkCobordism c.link c'.link) (D : E₄ → E₄) (q : S₃) (τ : R3 → S₃)
        (T₁ : Knot.LinkCobordism d.link d'.link), S.IsotopicB S₁ ∧
          R.IsShellReading id R.omitted R.chart S₁ ∧ T.IsotopicB T₁ ∧
          R.IsShellReading D q τ T₁ := by
  obtain ⟨Θ, τ, q, hτ, hq, hcp, hc, hcp', hc', hΘS⟩ := hS
  obtain ⟨Θ', τ', q', hτ', hq', hdp, hd, hdp', hd', hΘT⟩ := hT
  have hΘ := hΘS.1
  obtain ⟨j, hjs, hje, hjb⟩ := exists_isBoundary_bottom hΘ
  let R : ShellFrame X Y :=
    { omitted := q
      chart := τ
      isSphereChart' := hτ
      bottom := j
      contMDiff_bottom' := hjs
      isBoundary_bottom' := hjb
      top := fun p => Θ (p, 1)
      contMDiff_top' := hΘ.1.comp_contMDiff (contMDiff_id.prodMk contMDiff_const)
        fun p => ⟨mem_univ p, zero_le_one, le_rfl⟩
      isBoundary_top' := hΘ.2.2.2.2.1
      lower := c
      upper := c'
      lower_point' := f.injective_embedding' (hcp.trans (hje q).symm)
      lower_toFun' := fun x => f.injective_embedding' ((hc x).trans (hje _).symm)
      upper_point' := hcp'
      upper_toFun' := hc'
      cobordism := S }
  have hbot : ∀ p, f.embedding (R.bottom p) = Θ (p, 0) := hje
  have hid : ∀ (p : S₃), ∀ t ∈ Icc (0 : ℝ) 1,
      Θ (p, t) = Θ (LinkedBall.radialDir (id (shellAt p t)), shellLevel (id (shellAt p t))) :=
    fun p t ht => by
      rw [id, radialDir_shellAt p (by linarith [ht.1]), shellLevel_shellAt p (by linarith [ht.1])]
  obtain ⟨S₁, hS₁, hSS₁⟩ := isotopicB_of_chartChange (R := R) hbot (fun _ => rfl) hΘS
    IsShellMap.refl hid hτ hq hcp hc hcp' hc' hΘS
  obtain ⟨D, hD, hDΘ⟩ := exists_shellMap_of_charts hΘ hΘT.1
  obtain ⟨T₁, hT₁, hTT₁⟩ := isotopicB_of_chartChange (R := R) hbot (fun _ => rfl) hΘS
    hD hDΘ hτ' hq' hdp hd hdp' hd' hΘT
  exact ⟨R, rfl, S₁, D, q', τ', T₁, hSS₁, hS₁, hTT₁, hT₁⟩

namespace ShellFrame

variable {X Y : BallLink} {R : ShellFrame X Y}

/-- Far out in the chart at the outer sphere an open set misses surface and omitted segment. -/
theorem exists_far_open (R : ShellFrame X Y) :
    ∃ (r : ℝ) (p : S₃) (U : Set E₄), 0 < r ∧ (∀ x ∈ R.upper.link.carrier, ‖x‖ < r) ∧
      IsOpen U ∧ (p : E₄) ∈ U ∧ Disjoint (closure U) R.cone ∧ (∀ y ∈ U, 1 / 2 < ‖y‖) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, shellAt R.omitted t ∉ closure U) ∧
      ∀ x, ‖x‖ < r → shellAt (R.chart x) 1 ∉ U := by
  obtain ⟨C, hC⟩ :=
    (Knot.Link.isCompact_carrier R.upper.link).isBounded.exists_norm_le
  set r : ℝ := max C 0 + 1
  have hr : 0 < r := by positivity
  have hlink : ∀ x ∈ R.upper.link.carrier, ‖x‖ < r := fun x hx =>
    ((hC x hx).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq R3 (show (0 : ℝ) ≤ r + 1 by positivity)
  set p : S₃ := R.chart x₀
  set K : Set E₄ := (fun t => shellAt R.omitted t) '' Icc (0 : ℝ) 1 ∪
    (fun x => shellAt (R.chart x) 1) '' closedBall (0 : R3) r
  have hK : IsClosed K :=
    ((isCompact_Icc.image (continuous_shellAt.comp
      (continuous_const.prodMk continuous_id))).union
      ((isCompact_closedBall 0 r).image (continuous_shellAt.comp
        (R.isSphereChart'.1.continuous.prodMk continuous_const)))).isClosed
  set O : Set E₄ := ({0}ᶜ \ R.cone) ∩ {y | 1 / 2 < ‖y‖} ∩ Kᶜ
  have hO : IsOpen O :=
    ((isOpen_compl_surfaceCone _ R.isSphereChart').inter
      (isOpen_lt continuous_const continuous_norm)).inter hK.isOpen_compl
  have hp : (p : E₄) = shellAt p 1 := by
    have h : ‖shellAt p 1‖ = 1 := by rw [norm_shellAt p (by norm_num)]; norm_num
    rw [shellAt]
    norm_num
  have hpO : (p : E₄) ∈ O := by
    rw [hp]
    refine ⟨⟨⟨shellAt_ne_zero p (by norm_num), fun h => ?_⟩, ?_⟩, ?_⟩
    · have h2 : polarChart R.chart (polarPoint R.chart (1, x₀)) ∈
          (LevelFamily.ofCobordism (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩)
            R.cobordism).carrier := h.2
      rw [polarChart_polarPoint R.isSphereChart' (by norm_num)] at h2
      have := hlink x₀ ((Set.ext_iff.1 (R.isLevelLink_ends.2).1 x₀).2 h2)
      linarith
    · show 1 / 2 < ‖shellAt p 1‖
      rw [norm_shellAt p (by norm_num)]
      norm_num
    · rintro (⟨t, ht, e⟩ | ⟨x, hx, e⟩)
      · have e' := congrArg LinkedBall.radialDir e
        rw [radialDir_shellAt _ (by linarith [ht.1]), radialDir_shellAt _ (by norm_num)] at e'
        exact (R.isSphereChart'.2.2.1.le (mem_range_self x₀) : p ∈ ({R.omitted}ᶜ : Set S₃)) e'.symm
      · have e' := congrArg LinkedBall.radialDir e
        rw [radialDir_shellAt _ (by norm_num), radialDir_shellAt _ (by norm_num)] at e'
        rw [R.isSphereChart'.2.1 e', mem_closedBall_zero_iff] at hx
        linarith
  obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hpO)
  have hcl : closure (ball (p : E₄) ρ) ⊆ O := closure_ball_subset_closedBall.trans hsub
  exact ⟨r, p, ball p ρ, hr, hlink, isOpen_ball, mem_ball_self hρ,
    Set.disjoint_left.2 fun y hy h => (hcl hy).1.1.2 h,
    fun y hy => (hcl (subset_closure hy)).1.2,
    fun t ht h => (hcl h).2 (Or.inl ⟨t, ht, rfl⟩),
    fun x hx h => (hcl (subset_closure h)).2
      (Or.inr ⟨x, mem_closedBall_zero_iff.2 hx.le, rfl⟩)⟩

variable {N : ℕ} {k : Type} [Field k]
variable (hN : 2 ≤ N) (hM : HasLinkMaps N k) (hP : HasChartPaths) (hind : IsPathIndependent N k)
  (hSB : ∀ n, Lasagna.SphereBlind (linkFunctor hM n))
  (hFT : ∀ n, Lasagna.ForgetsTurns (linkFunctor hM n))
include hN hM hP hind hSB hFT

/-- **Every reading agrees with that of the identity.** -/
theorem agree_id {D : E₄ → E₄} {q : S₃} {τ : R3 → S₃}
    {a a' : LinkChart X} {b b' : LinkChart Y} {T : Knot.LinkCobordism a.link b.link}
    {T' : Knot.LinkCobordism a'.link b'.link} (hb : R.upper = b)
    (hT : R.IsShellReading id R.omitted R.chart T) (hT' : R.IsShellReading D q τ T') :
    Agree N k T T' := by
  obtain ⟨r, p, U, hr, hlink, hU, hpU, hUoff, hUin, hqU, hfar⟩ := exists_far_open R
  obtain ⟨φ, E, hφ, hDE, hE, hin, hfix⟩ := exists_shellJoined_collars hT'.1 (-p)
  obtain ⟨E', hE', hEE', hfix'⟩ := exists_shellJoined_supported hE hin
    (norm_eq_of_mem_sphere (-p)) hfix hU (show -((-p : S₃) : E₄) ∈ U by simpa using hpU)
  have hq₀ : R.SegmentOff E' R.omitted := fun t ht => by
    rw [hfix' _ ⟨shellAt_mem_roundShell _ ht, fun h => hqU t ht (subset_closure h)⟩]
    exact segmentOff_id_omitted t ht
  obtain ⟨a₂, b₂, T₂, hT₂⟩ := exists_isShellReading (R := R) hE' R.isSphereChart' hq₀
  exact Agree.trans hM hP hind
    (agree_of_fixed_outside hM hP hind hfix' hUoff hUin hqU hT hT₂ hr (hb ▸ hlink) hfar)
    (Agree.symm hM hP hind (agree_of_shellJoined hN hM hP hind hSB hFT
      (hDE.trans hEE') (hT'.comp_coneMap φ hφ (isShellMap_coneMap φ hφ)) hT₂))

end ShellFrame

/-- **The map in coordinates depends on none of the choices.** -/
theorem isCoordinateFree {N : ℕ} {k : Type} [Field k] (hN : 2 ≤ N) (hM : HasLinkMaps N k)
    (hP : HasChartPaths) (hind : IsPathIndependent N k)
    (hSB : ∀ n, Lasagna.SphereBlind (linkFunctor hM n))
    (hFT : ∀ n, Lasagna.ForgetsTurns (linkFunctor hM n)) : IsCoordinateFree N k := by
  intro X Y f c d c' d' S T hS hT
  obtain ⟨R, hup, S₁, D, q, τ, T₁, hSS, hS₁, hTT, hT₁⟩ := exists_shellReadings hS hT
  exact Agree.trans hM hP hind (agree_of_isotopicB hM hP hind hSS)
    (Agree.trans hM hP hind (ShellFrame.agree_id hN hM hP hind hSB hFT hup hS₁ hT₁)
      (Agree.symm hM hP hind (agree_of_isotopicB hM hP hind hTT)))

end FloerLinks.Ball

end
