/-
Lemmas only: a transversal sheet straightened at its crossings with lines is placed.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.LineTubes
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Straightened
import Canon.Lemmas.Manifold.GermExtension

/-!
# Placed sheets from transversal ones

The straightened extensions of a transversal sheet glue to a map of the open region.  On a small
rounding the family of straightenings appends a path of sheets: where it moves, the sheet is
transversal along a line out of the overlap, hence to the rounding, and no suture is there.  So
the straightened map is placed.

## Main results

* `FloerLinks.Lattice.IsTransversalSheet.isPlacedSheet_glued`
* `FloerLinks.Lattice.IsTransversalSheet.exists_placed`
-/

noncomputable section

open Set Function Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree toSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : Vertex → Octant → Space → ℂ} {F : Vertex → Octant → ℝ → Space → ℂ} {K : Set Space}
  {ν ε : ℝ} {y : Space}

/-- The straightenings glued on the open region, at the times of a smooth step. -/
def gluedStraightening (N : ℕ) (F : Vertex → Octant → ℝ → Space → ℂ) (u : ℝ) (z : Space) : ℂ :=
  F (vertexNear N z) (octantOf N z) (Real.smoothTransition u) z

/-- A point of the open region has a region cube and a neighbourhood in the closure of its
sector. -/
theorem mem_openRegion_nhds (hac : ∀ u, IsAcuteAt L.sheets u)
    (hy : y ∈ openRegion N L.sheets c₀) :
    SameRegion L.sheets c₀ (octantCube (vertexNear N y) (octantOf N y)) ∧
      ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets (vertexNear N y) (octantOf N y) ∩
        openRegion N L.sheets c₀ := by
  obtain ⟨hc, hs⟩ := hy _ _ (mem_octantBox_octantOf y)
  refine ⟨hc, ?_⟩
  filter_upwards [((contDiff_latticeCoords N).continuous.tendsto y).eventually
      ((eventually_cubesAt_subset _).and (eventually_isNear (isNear_nearestVertex _))),
    (isOpen_openRegion hac).mem_nhds hy] with z ⟨hsub, hnear⟩ hz
  obtain ⟨a, ha⟩ := exists_octantCube_mem hnear
  exact ⟨mem_biUnion (hs a (mem_octantBox_iff.2 (hsub ha))) (mem_octantBox_iff.2 ha), hz⟩

/-- The glued map is that of every sector at its closure in the open region. -/
theorem IsLineStraightening.glued_eq (hs : IsLineStraightening N L c₀ G F K ν ε)
    {v : Vertex} {o : Octant} (hc : SameRegion L.sheets c₀ (octantCube v o))
    (hy : y ∈ sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀) (u : ℝ) :
    gluedStraightening N F u y = F v o (Real.smoothTransition u) y := by
  obtain ⟨hbox, hreg⟩ := hy
  obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 hbox
  obtain ⟨b, hb'⟩ := exists_octant_of_isNear (isNear_nearestVertex (latticeCoords N y))
    (mem_octantBox_iff.1 hb)
  have hob : y ∈ octantBox N (vertexNear N y) b := mem_octantBox_iff.2 (by
    rw [show octantCube (vertexNear N y) b = _ from hb']; exact mem_octantBox_iff.1 hb)
  exact (hs.compat v o a (vertexNear N y) (octantOf N y) b hc ha
    ((hreg _ _ (mem_octantBox_octantOf y)).2 b hob) hb'.symm _
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ y hb).symm

/-- **The glued straightening of a transversal sheet is placed.** -/
theorem IsTransversalSheet.isPlacedSheet_glued (hN : 0 < N) (hreg : L.IsRegular)
    (hfill : P.filled = ∅) (h : IsTransversalSheet N κ L c₀ P φ e g)
    (hG : IsSectorMaps N L c₀ g G) (hs : IsLineStraightening N L c₀ G F K ν ε) :
    IsPlacedSheet N κ L c₀ P φ e (gluedStraightening N F 1) := by
  classical
  have hac := hreg.acute
  set gu := gluedStraightening N F
  set st := Real.smoothTransition
  have hst : ∀ u, st u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hbox : ∀ y : Space, ∀ o, octantOf N y = o →
      y ∈ sectorBox N L.sheets (vertexNear N y) o := fun y o e =>
    mem_biUnion (x := o) .refl (e ▸ mem_octantBox_octantOf y)
  have hGg : ∀ y ∈ openRegion N L.sheets c₀, G (vertexNear N y) (octantOf N y) y = g y :=
    fun y hy => hG.eqOn _ _ (mem_openRegion_nhds hac hy).1 ⟨hbox y _ rfl, hy⟩
  have hgu0 : ∀ y ∈ openRegion N L.sheets c₀, gu 0 y = g y := fun y hy => by
    show F _ _ (st 0) y = g y
    rw [show st 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl, hs.zero, hGg y hy]
  have hgK : ∀ u, ∀ y ∈ openRegion N L.sheets c₀, y ∉ K → gu u y = g y := fun u y hy hyK => by
    show F _ _ (st u) y = g y
    rw [hs.eq_of_notMem _ _ _ y hyK, hGg y hy]
  have hlocal : ∀ y ∈ openRegion N L.sheets c₀, ∀ᶠ z in 𝓝 y, ∀ u,
      gu u z = F (vertexNear N y) (octantOf N y) (st u) z ∧
        g z = G (vertexNear N y) (octantOf N y) z := fun y hy => by
    obtain ⟨hc, hev⟩ := mem_openRegion_nhds hac hy
    exact hev.mono fun z hz u => ⟨hs.glued_eq hc hz u, (hG.eqOn _ _ hc hz).symm⟩
  have hgus : ContDiffOn ℝ ∞ (fun x : ℝ × Space => gu x.1 x.2)
      (univ ×ˢ openRegion N L.sheets c₀) := fun x hx => by
    refine (((hs.contDiff _ _ (mem_openRegion_nhds hac hx.2).1).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    exact (continuousAt_snd.eventually (hlocal x.2 hx.2)).mono fun z hz => (hz z.1).1
  -- at a value one
  have hnear : ∀ u, ∀ y ∈ openRegion N L.sheets c₀, gu u y = 1 →
      (∀ᶠ z in 𝓝 y, gu u z = g z) ∨
      ∃ r, fderiv ℝ (fun z => (gu u z).im) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
        (∀ n : ℤ, ν / 4 ≤ |y (axisIndex r) * N - n|) ∧
        ∃ b, ∀ κ ∈ Ioc 0 ν, IsPureAt N κ L y b := by
    intro u y hy h1
    obtain ⟨hc, hev⟩ := mem_openRegion_nhds hac hy
    have hloc := hlocal y hy
    rcases hs.near _ _ hc (st u) (hst u) y (hbox y _ rfl) ((hloc.self_of_nhds u).1 ▸ h1) with
      he | ⟨r, hd, hn, he | hp⟩
    · left
      filter_upwards [he, hloc] with z hz hz'
      rw [(hz' u).1, hz, (hz' u).2]
    · left
      filter_upwards [he, hev, hloc] with z hz hzs hz'
      rw [(hz' u).1, hz hzs.1, (hz' u).2]
    · refine .inr ⟨r, ?_, hn, hp rfl rfl⟩
      rwa [Filter.EventuallyEq.fderiv_eq (hloc.mono fun z hz =>
        congrArg Complex.im (hz u).1)]
  obtain ⟨r₀, γ, hγ, hfar⟩ := h.bounded
  obtain ⟨RK, hRK⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Space)
  refine ⟨h.model, fun y hy => ?_, fun y hy => ?_, fun y hy h1 => ?_,
    ⟨max r₀ RK, γ, hγ, fun y hy hr => ?_⟩, ?_, fun v o hc => ⟨F v o 1, ?_, fun y hy => ?_,
      hs.norm_eq_one v o hc 1 ⟨zero_le_one, le_rfl⟩, ?_, fun o' p hs' he => hs.face v o o' p
          hc hs' he,
      fun o' p r hs' he hrp => hs.line v o o' p r hc hs' he hrp⟩⟩
  · exact (hgus.comp ((contDiffOn_const (c := (1 : ℝ))).prodMk contDiffOn_id)
      fun z hz => ⟨mem_univ _, hz⟩) y hy
  · exact hs.norm_eq_one _ _ (mem_openRegion_nhds hac hy).1 _ (hst 1) y (hbox y _ rfl)
  · rcases hnear 1 y hy h1 with he | ⟨r, hd, -⟩
    · rw [Filter.EventuallyEq.fderiv_eq (he.mono fun z hz => congrArg Complex.im hz)]
      exact h.regular y hy (he.self_of_nhds ▸ h1)
    · exact fun h0 => hd (by rw [h0]; rfl)
  · rw [hgK 1 y hy fun hyK => ?_]
    · exact hfar y hy ((le_max_left _ _).trans_lt hr)
    · have := hRK hyK
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_right r₀ RK]
  rotate_left
  · exact (hs.contDiff v o hc).comp (contDiff_const.prodMk contDiff_id)
  · rw [show gu 1 y = F v o (st 1) y from hs.glued_eq hc hy 1, hst1]
  · rintro ⟨o', p, hs', he⟩
    rw [hs.vertex]
    exact hG.vertex v o o' p hc hs' he
  -- on the small roundings
  obtain ⟨ν₀, hν₀, hsmall⟩ := h.small
  refine ⟨min ν ν₀, lt_min hs.pos hν₀, fun κ' hκ' => ?_⟩
  obtain ⟨e', Φ, hm, hΦ, hΦ0, hΦne, hgΦ⟩ := hsmall κ' ⟨hκ'.1, hκ'.2.trans (min_le_right _ _)⟩
  have hκν : κ' ∈ Ioc 0 ν := ⟨hκ'.1, hκ'.2.trans (min_le_left _ _)⟩
  set π : Space → SphereThree := fun z => e'.symm (toSphereThree z)
  set H := readHeight P e'
  have hπ : ContMDiff 𝓘(ℝ, Space) (𝓡 3) ∞ π :=
    e'.symm.contMDiff.comp Canon.contMDiff_toSphereThree
  have hinj : Injective toSphereThree := Canon.isOpenEmbedding_toSphereThree.injective
  have hRreg : ∀ z, 0 ≤ H z → z ∈ openRegion N L.sheets c₀ := fun z hz => by
    refine roundedPart_subset_openRegion hac hm.pos hm.le_one
      ((toSphereThree_mem_roundedSide_iff hac hm.pos hm.le_one).1 ?_)
    rw [← hm.side]
    exact ⟨π z, hz, e'.apply_symm_apply _⟩
  have hgz : ∀ z, 0 ≤ H z → g z = Φ 1 (π z) := fun z hz =>
    hgΦ _ hz z (e'.apply_symm_apply _).symm
  -- the correction, cut off inside the open region
  have hKR : IsCompact (K ∩ {z | 0 ≤ H z}) := hs.isCompact.inter_right
    (isClosed_le continuous_const contDiff_readHeight.continuous)
  obtain ⟨ρ, hρ, -, hρ1, C, hC, hCreg, hρ0⟩ := Manifold.exists_contDiff_eq_one_near hKR
    (isOpen_openRegion hac) fun z hz => hRreg z hz.2
  set Δ : ℝ × Space → ℂ := fun x =>
    if x.2 ∈ openRegion N L.sheets c₀ then ρ x.2 • (gu x.1 x.2 - g x.2) else 0 with hΔdef
  have hΔ0 : ∀ u z, z ∉ C → Δ (u, z) = 0 := fun u z hz => by simp [hΔdef, hρ0 z hz]
  have hopen := (isOpen_univ (X := ℝ)).prod (isOpen_openRegion (N := N) (c₀ := c₀) hac)
  have hΔ : ContDiff ℝ ∞ Δ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x.2 ∈ openRegion N L.sheets c₀
    · have hx' : x ∈ univ ×ˢ openRegion N L.sheets c₀ := ⟨mem_univ _, hx⟩
      refine ((hρ.contDiffAt.comp x contDiffAt_snd).smul
        ((hgus.contDiffAt (hopen.mem_nhds hx')).sub ((h.contDiffOn.contDiffAt
          ((isOpen_openRegion hac).mem_nhds hx)).comp x contDiffAt_snd))).congr_of_eventuallyEq ?_
      exact (hopen.eventually_mem hx').mono fun q hq => if_pos hq.2
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hC.isClosed.isOpen_compl.eventually_mem fun hxC => hx (hCreg hxC))] with q hq
      exact hΔ0 q.1 q.2 hq
  set Ψ : ℝ → SphereThree → ℂ := fun u x =>
    Φ 1 x + extend toSphereThree (fun z => Δ (u, z)) 0 (e' x) with hΨdef
  have hΦ1 : P.IsSheet (Φ 1) := hΦ.isSheet 1 ⟨zero_le_one, le_rfl⟩
  have hΨs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × SphereThree => Ψ p.1 p.2 :=
    (hΦ1.contMDiff.comp contMDiff_snd).add (contMDiff_extend_toSphereThree hΔ hC hΔ0 e')
  have hΨu : ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (Ψ u) := fun u =>
    hΨs.comp (contMDiff_const.prodMk contMDiff_id)
  have hΨπ : ∀ u z, Ψ u (π z) = Φ 1 (π z) + Δ (u, z) := fun u z => by
    simp only [hΨdef, π, e'.apply_symm_apply, hinj.extend_apply]
  have hΨR : ∀ u z, 0 ≤ H z → Ψ u (π z) = gu u z := fun u z hz => by
    rw [hΨπ, hΔdef]
    simp only [if_pos (hRreg z hz)]
    by_cases hzK : z ∈ K
    · rw [hρ1.self_of_nhdsSet z ⟨hzK, hz⟩, one_smul, hgz z hz, add_sub_cancel]
    · rw [hgK u z (hRreg z hz) hzK, sub_self, smul_zero, add_zero, hgz z hz]
  have hsame : ∀ u z, (∀ᶠ w in 𝓝 z, Δ (u, w) = 0) → Ψ u =ᶠ[𝓝 (π z)] Φ 1 := fun u z hz => by
    have hemb : IsOpenEmbedding π :=
      e'.symm.toHomeomorph.isOpenEmbedding.comp Canon.isOpenEmbedding_toSphereThree
    rw [← hemb.map_nhds_eq z]
    exact hz.mono fun w hw => by simp [hΨπ, hw]
  have hoff : ∀ u x, x ∉ π '' K → Ψ u x = Φ 1 x := fun u x hx => by
    by_cases hr : ∃ z, toSphereThree z = e' x
    · obtain ⟨z, hz⟩ := hr
      have hxz : π z = x := by simp [π, hz]
      have hzK : z ∉ K := fun hzK => hx ⟨z, hzK, hxz⟩
      rw [← hxz, hΨπ, hΔdef]
      dsimp only
      split_ifs with hzr
      · simp [hgK u z hzr hzK]
      · rw [add_zero]
    · simp [hΨdef, extend_apply' _ _ _ hr]
  -- at a value one the path is constant or transversal along a line
  have hcase : ∀ u x, 0 ≤ P.height x → Ψ u x = 1 → Ψ u =ᶠ[𝓝 x] Φ 1 ∨
      ∃ z r, x = π z ∧
        fderiv ℝ (fun w => (Ψ u (π w)).im) z (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
        (H z = 0 → fderiv ℝ H z (EuclideanSpace.single (axisIndex r) 1) = 0 ∧
          readSign P e' z ≠ 0) := by
    intro u x hx h1
    by_cases hxK : x ∈ π '' K
    swap
    · exact .inl ((hs.isCompact.image hπ.continuous).isClosed.isOpen_compl.eventually_mem hxK
        |>.mono fun w hw => hoff u w hw)
    obtain ⟨z, hzK, rfl⟩ := hxK
    have hzr := hRreg z hx
    rw [hΨR u z hx] at h1
    rcases hnear u z hzr h1 with he | ⟨r, hd, hn, b, hb⟩
    · refine .inl (hsame u z (he.mono fun w hw => ?_))
      simp [hΔdef, hw]
    refine .inr ⟨z, r, rfl, ?_, fun hH => ?_⟩
    · set k : Space → ℝ := fun w => (Φ 1 (π w)).im - (g w).im with hkdef
      have hΦc : ContDiff ℝ ∞ fun w => Φ 1 (π w) :=
        (Detection.comp_toSphereThree (hΦ1.contMDiff.comp e'.symm.contMDiff)).1
      have hgd : DifferentiableAt ℝ (fun w => (g w).im) z :=
        (Complex.imCLM.differentiableAt).comp z ((h.contDiffOn.contDiffAt
          ((isOpen_openRegion hac).mem_nhds hzr)).differentiableAt (by simp))
      have hkd : DifferentiableAt ℝ k z :=
        ((Complex.imCLM.contDiff.comp hΦc).differentiable (by simp) z).sub hgd
      have hk0 : fderiv ℝ k z = 0 := by
        rcases (show 0 ≤ H z from hx).lt_or_eq with hpos | hzero
        · have e0 : k =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
            (contDiff_readHeight.continuous.continuousAt.eventually (lt_mem_nhds hpos)).mono
              fun w hw => by simp [hkdef, hgz w hw.le]
          rw [e0.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
        · exact fderiv_eq_zero_of_eventually_nonneg (contDiff_readHeight.differentiable (by simp) z)
            hkd (fderiv_readHeight_ne_zero hzero.symm) hzero.symm
            (Eventually.of_forall fun w hw => by simp [hkdef, hgz w hw])
      have hgud : DifferentiableAt ℝ (fun w => (gu u w).im) z :=
        (Complex.imCLM.differentiableAt).comp z (((hgus.comp
          ((contDiffOn_const (c := u)).prodMk contDiffOn_id) fun w hw => ⟨mem_univ _,
              hw⟩).contDiffAt
            ((isOpen_openRegion hac).mem_nhds hzr)).differentiableAt (by simp))
      have heq : (fun w => (Ψ u (π w)).im) =ᶠ[𝓝 z] fun w => (gu u w).im + k w := by
        filter_upwards [(eventually_nhdsSet_iff_forall.1 hρ1) z ⟨hzK, hx⟩,
          (isOpen_openRegion hac).eventually_mem hzr] with w hw hwr
        simp [hΨπ, hΔdef, hwr, hw, hkdef]
        ring
      rwa [heq.fderiv_eq, fderiv_fun_add hgud hkd, hk0, add_zero]
    · refine ⟨hm.fderiv_readHeight_apply_eq_zero hN hac hH
        (fderiv_sectorValue_eq_zero_of_not_isInOverlap (hac _) (p := r) ?_ fun q hq => ?_),
        hm.readSign_ne_zero hH (hb κ' hκν)⟩
      · rw [isInOverlap_iff_exists hm.pos hm.le_one]
        rintro ⟨n, hn'⟩
        linarith [hn n, hκν.2]
      · simp [axisIndex_injective.ne hq]
  have hΨim : ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (Ψ u x).im := fun u =>
    Complex.imCLM.contDiff.contMDiff.comp (hΨu u)
  have him : ∀ u x, Ψ u =ᶠ[𝓝 x] Φ 1 →
      (fun w => (Ψ u w).im) =ᶠ[𝓝 x] fun w => (Φ 1 w).im := fun u x he =>
    he.mono fun w hw => congrArg Complex.im hw
  have hsheet : ∀ u, P.IsSheet (Ψ u) := fun u => by
    refine ⟨hΨu u, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hσ h1 => ?_,
      fun x hxf => by simp [hfill] at hxf⟩
    · by_cases hxK : x ∈ π '' K
      · obtain ⟨z, -, rfl⟩ := hxK
        rw [hΨR u z hx]
        exact hs.norm_eq_one _ _ (mem_openRegion_nhds hac (hRreg z hx)).1 _ (hst u) z (hbox z _ rfl)
      · rw [hoff u x hxK]; exact hΦ1.norm_eq_one x hx
    · rcases hcase u x hx h1 with he | ⟨z, r, rfl, hd, -⟩
      · rw [(him u x he).mfderiv_eq]
        exact hΦ1.regular x hx (he.self_of_nhds ▸ h1)
      · intro h0
        obtain ⟨v, hv⟩ := surjective_mfderiv_of_read (e := e') (y := z) (hΨim u)
          (fun a => ⟨(a / fderiv ℝ (fun w => (Ψ u (π w)).im) z _) • _, by
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hd]⟩) (1 : ℝ)
        exact (zero_ne_one (α := ℝ)) ((congrArg (fun T => T v) h0).symm.trans hv)
    · rcases hcase u x hx.ge h1 with he | ⟨z, r, rfl, hd, hH⟩
      · rw [((EventuallyEq.refl _ P.height).prodMk (him u x he)).mfderiv_eq]
        exact hΦ1.transverse x hx (he.self_of_nhds ▸ h1)
      · refine surjective_mfderiv_of_read
          (P.isCompactSide.contMDiff.prodMk_space (hΨim u)) ?_
        obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (fderiv_readHeight_ne_zero (P := P) (e := e') hx)
        replace hv : fderiv ℝ H z v ≠ 0 := hv
        set f := fun w => (Ψ u (π w)).im
        have hf : DifferentiableAt ℝ f z := ((Complex.imCLM.contDiff.comp
          (Detection.comp_toSphereThree ((hΨu u).comp e'.symm.contMDiff)).1).differentiable
            (by simp)) z
        rw [show (fun w => (P.height (e'.symm (toSphereThree w)),
          (Ψ u (e'.symm (toSphereThree w))).im)) = fun w => (H w, f w) from rfl,
          (contDiff_readHeight.differentiable (by simp) z).fderiv_prodMk hf]
        rintro ⟨a, b⟩
        set ev : Space := EuclideanSpace.single (axisIndex r) 1
        refine ⟨(a / fderiv ℝ H z v) • v +
          ((b - a / fderiv ℝ H z v * fderiv ℝ f z v) / fderiv ℝ f z ev) • ev, ?_⟩
        have h₀ : fderiv ℝ (readHeight P e') z ev = 0 := (hH hx).1
        replace hv : fderiv ℝ (readHeight P e') z v ≠ 0 := hv
        simp [H, h₀, div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hd]
    · rcases hcase u x hx.ge h1 with he | ⟨z, r, rfl, hd, hH⟩
      · rw [((EventuallyEq.refl _ P.height).prodMk
          ((EventuallyEq.refl _ P.sign).prodMk (him u x he))).mfderiv_eq]
        exact hΦ1.transverse_sutures x hx hσ (he.self_of_nhds ▸ h1)
      · exact absurd hσ (hH hx).2
  have hΨ0 : Φ 1 = Ψ 0 := funext fun x => by
    by_cases hr : ∃ z, toSphereThree z = e' x
    · obtain ⟨z, hz⟩ := hr
      rw [show x = π z by simp [π, hz], hΨπ, hΔdef]
      dsimp only
      split_ifs with hzr
      · simp [hgu0 z hzr]
      · rw [add_zero]
    · simp [hΨdef, extend_apply' _ _ _ hr]
  obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘval⟩ := exists_joinedPath hΦ
    (⟨hΨs, fun u _ => hsheet u⟩ : P.IsSheetPath Ψ) hΨ0
  refine ⟨e', Θ, hm, hΘ, hΘ0.trans hΦ0, fun hne u hu x hx h1 => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨v, hv, hu | hu⟩ := hΘval u hu <;> rw [hu] at h1
    · exact hΦne hne v hv x hx h1
    by_cases hxK : x ∈ π '' K
    · obtain ⟨z, -, rfl⟩ := hxK
      have hzr := hRreg z hx
      rw [hΨR v z hx] at h1
      have hval := (hlocal z hzr).self_of_nhds v
      by_cases hchg : F (vertexNear N z) (octantOf N z) (st v) z =
          G (vertexNear N z) (octantOf N z) z
      · rw [hval.1, hchg, ← hval.2, hgz z hx] at h1
        exact hΦne hne 1 ⟨zero_le_one, le_rfl⟩ _ hx h1
      · have := hs.re_pos _ _ (mem_openRegion_nhds hac hzr).1 _ (hst v) z (hbox z _ rfl) hchg
        rw [← hval.1, h1] at this
        norm_num at this
    · rw [hoff v x hxK] at h1
      exact hΦne hne 1 ⟨zero_le_one, le_rfl⟩ x hx h1
  · obtain rfl : x = π y := by simp [π, hy]
    rw [hΘ1, hΨR 1 y hx]

/-- **A transversal sheet gives a placed one.** -/
theorem IsTransversalSheet.exists_placed (hN : 0 < N) (hreg : L.IsRegular)
    (hfill : P.filled = ∅) (h : IsTransversalSheet N κ L c₀ P φ e g) :
    ∃ g', IsPlacedSheet N κ L c₀ P φ e g' := by
  obtain ⟨G, hG⟩ := h.exists_isSectorMaps
  obtain ⟨F, K, ν, hs⟩ := hG.exists_lineStraightening hN hreg.acute h.straight one_pos
  exact ⟨_, h.isPlacedSheet_glued hN hreg hfill hG hs⟩

end FloerLinks.Lattice

end
