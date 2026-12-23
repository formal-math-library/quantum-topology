/-
Deformations of ribbon diagrams in which the ribbons keep their places on the coupons are
isotopies.
-/
import Canon.Lemmas.FurtherNotions.StraightLegs.LocalInverse
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.RibbonGraph.TailExists.DescentSquares
import Canon.RibbonGraph.Family

/-!
# Rigid deformations of ribbon diagrams

A smooth deformation of ribbon diagrams in the cube may move and bend everything, and the ribbons
may slide along the bases of the coupons. If they do not slide, and if near a coupon the ribbons
run in its plane, the deformation is carried by one motion of space, so its two ends are isotopic.

The motion exists near each point of the first diagram: near a coupon the tubes round its squares
give it, elsewhere the planes spanned by the framings. A partition of unity glues the local maps;
on the diagram they agree, and so do their differentials on the ribbons.

## Main definitions

* `FurtherNotions.StraightLegs.IsRigid`: the ribbons keep their places on the coupons.

## Main statements

* `FurtherNotions.StraightLegs.IsRigid.isotopicB`: then the first and the last diagram are isotopic.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherNotions.StraightLegs

open RibbonGraphB RibbonGraphB.TailExists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A smooth family of ribbon diagrams is rigid when the ribbons keep their places on the coupons
and at the faces of the cube: near a free end a ribbon does not move, and near an attached end it
runs over the same points of the plane of the square at all times, in the square or in its
extension, and its framing is a positive multiple of the normal of the square up to multiples of
the velocity. -/
structure IsRigid (F : Diagram.Family A B univ) : Prop where
  free : ∀ b : Fin F.graph.ribbons × Bool, F.graph.IsFree b →
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), ∀ t, F.strand b.1 (t, s) = F.strand b.1 (0, s) ∧
      F.framing b.1 (t, s) = F.framing b.1 (0, s)
  attached : ∀ c top, ∀ b ∈ F.graph.legs c top, ∃ ψ : ℝ → ℝ × ℝ,
    ContinuousWithinAt ψ (Icc 0 1) (level b.2) ∧ ψ (level b.2) ∈ unitSquare ∧
      ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), ∀ t, F.strand b.1 (t, s) = F.plaque c (t, ψ s) ∧
        ∃ a > (0 : ℝ), ∃ w : ℝ, F.framing b.1 (t, s) =
          a • -horNormal (fun q => F.plaque c (t, q)) (ψ s) +
            w • deriv (fun u => F.strand b.1 (t, u)) s

/-- The maps `G t` follow the family `F` of ribbon diagrams on the open set `O`: they carry the
points of the first diagram in `O`, and the framing vectors there up to positive multiples and
multiples of the velocity, to those of the diagram at the time `t`. -/
structure FollowsOn (F : Diagram.Family A B univ) (O : Set (ℝ × ℝ × ℝ))
    (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (univ ×ˢ O)
  start : ∀ p ∈ O, G 0 p = p
  strand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, F.strand r (0, s) ∈ O → ∀ t,
    G t (F.strand r (0, s)) = F.strand r (t, s)
  framing : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, F.strand r (0, s) ∈ O → ∀ t, ∃ a > (0 : ℝ), ∃ w : ℝ,
    fderiv ℝ (G t) (F.strand r (0, s)) (F.framing r (0, s)) =
      a • F.framing r (t, s) + w • deriv (fun u => F.strand r (t, u)) s
  plaque : ∀ c, ∀ q ∈ unitSquare, F.plaque c (0, q) ∈ O → ∀ t,
    G t (F.plaque c (0, q)) = F.plaque c (t, q)

/-! ### From maps that follow a family to an isotopy -/

section Global

variable {F : Diagram.Family A B univ} {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The diagram of a family at a time. -/
abbrev at' (F : Diagram.Family A B univ) (t : ℝ) : Diagram A B :=
  F.diagram t (mem_univ t)

/-- Maps that follow a family are differentiable. -/
theorem FollowsOn.differentiableAt {O : Set (ℝ × ℝ × ℝ)} (h : FollowsOn F O G) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ O) (t : ℝ) : DifferentiableAt ℝ (G t) p := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (t, p) :=
    h.contDiffOn.contDiffAt ((isOpen_univ.prod h.isOpen).mem_nhds ⟨mem_univ _, hp⟩)
  exact (h1.comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

/-- Maps that follow a family carry velocities to velocities. -/
theorem FollowsOn.velocity {O : Set (ℝ × ℝ × ℝ)} (h : FollowsOn F O G)
    (r : Fin F.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsO : F.strand r (0, s) ∈ O)
    (t : ℝ) : fderiv ℝ (G t) (F.strand r (0, s)) (deriv (fun u => F.strand r (0, u)) s) =
      deriv (fun u => F.strand r (t, u)) s := by
  have hd : ∀ t, ContDiff ℝ ∞ (fun u => F.strand r (t, u)) := fun t =>
    (at' F t).strand_contDiff r
  refine fderiv_apply_deriv_of_eqOn (γ := fun u => F.strand r (0, u)) hs
    (h.differentiableAt hsO t) ((hd 0).differentiable (by simp) s)
    ((hd t).differentiable (by simp) s) ?_
  have hO : ∀ᶠ u in 𝓝 s, F.strand r (0, u) ∈ O :=
    (hd 0).continuous.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hsO)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO] with u hu huO
  exact h.strand r u hu huO t

/-- Maps that follow a family everywhere carry the figure of the first diagram to the figures of
all others. -/
theorem FollowsOn.figure_eq (h : FollowsOn F univ G) (t : ℝ) :
    (at' F t).figure = (at' F 0).figure.map (G t) := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨x, hx, w, hw⟩ := h.framing r s hs (mem_univ _) t
      refine ⟨_, ⟨r, s, hs, a, ha, b / x, div_pos hb hx, c - b / x * w, rfl⟩, ?_⟩
      refine Prod.ext (h.strand r s hs (mem_univ _) t) (Prod.ext ?_ (Prod.ext ?_ rfl))
      · refine (map_smul _ _ _).trans ?_
        exact congrArg _ (h.velocity r hs (mem_univ _) t)
      · refine (map_add _ _ _).trans ?_
        rw [map_smul, map_smul]
        refine (congrArg₂ (fun p q => (b / x) • p + (c - b / x * w) • q) hw
          (h.velocity r hs (mem_univ _) t)).trans ?_
        show (b / x) • (x • F.framing r (t, s) + w • deriv (fun u => F.strand r (t, u)) s) +
          (c - b / x * w) • deriv (fun u => F.strand r (t, u)) s =
            b • F.framing r (t, s) + c • deriv (fun u => F.strand r (t, u)) s
        rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hx.ne', add_assoc, ← add_smul]
        congr 2
        ring
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      obtain ⟨x, hx, w, hw⟩ := h.framing r s hs (mem_univ _) t
      refine ⟨r, s, hs, a, ha, b * x, mul_pos hb hx, b * w + c, ?_⟩
      refine Prod.ext (h.strand r s hs (mem_univ _) t) (Prod.ext ?_ (Prod.ext ?_ rfl))
      · refine (map_smul _ _ _).trans ?_
        exact congrArg _ (h.velocity r hs (mem_univ _) t)
      · refine (map_add _ _ _).trans ?_
        rw [map_smul, map_smul]
        refine (congrArg₂ (fun p q => b • p + c • q) hw
          (h.velocity r hs (mem_univ _) t)).trans ?_
        show b • (x • F.framing r (t, s) + w • deriv (fun u => F.strand r (t, u)) s) +
          c • deriv (fun u => F.strand r (t, u)) s =
            (b * x) • F.framing r (t, s) + (b * w + c) • deriv (fun u => F.strand r (t, u)) s
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  · show range _ = _ '' range _
    rw [← range_comp]
    refine congrArg range (funext fun c => Prod.ext (funext fun q => ?_) rfl)
    exact (h.plaque c q q.2 (mem_univ _) t).symm

/-- Maps that follow a rigid family everywhere are injective on the first diagram. -/
theorem FollowsOn.injOn (hF : IsRigid F) (h : FollowsOn F univ G) (t : ℝ) :
    InjOn (G t) (at' F 0).support := by
  -- a ribbon and a coupon that meet at one time meet at the same place at all times
  have key : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, F.strand r (t, s) = F.plaque c (t, q) →
      F.strand r (0, s) = F.plaque c (0, q) := by
    intro r c s hs q hq e
    obtain ⟨b, top, hb, rfl, -⟩ := (at' F t).strand_plaque r c s q hs hq e
    obtain ⟨ψ, -, hψ, hev⟩ := hF.attached c top (r, b) hb
    have hm : level b ∈ Icc (0 : ℝ) 1 := hs
    have h0 := hev.self_of_nhdsWithin hm
    have e1 : F.plaque c (t, ψ (level b)) = F.plaque c (t, q) := (h0 t).1.symm.trans e
    rw [(h0 0).1, ((at' F t).plaque_injective c c _ _ hψ hq e1).2]
  rintro p hp p' hp' e
  rcases hp with hp | hp <;> rcases hp' with hp' | hp' <;>
    obtain ⟨r, x, hx, rfl⟩ := mem_iUnion.1 hp <;> obtain ⟨r', x', hx', rfl⟩ := mem_iUnion.1 hp'
  · have e' : F.strand r (t, x) = F.strand r' (t, x') :=
      (h.strand r x hx (mem_univ _) t).symm.trans (e.trans (h.strand r' x' hx' (mem_univ _) t))
    obtain ⟨rfl, rfl | ⟨ha, hd⟩⟩ := (at' F t).strand_injective r r' x x' hx hx' e'
    · rfl
    · have hp := ((at' F 0).annular_periodic r ha).1
      rcases (abs_eq zero_le_one).1 hd with hd | hd
      · rw [show x = x' + 1 by linarith]
        exact hp x'
      · rw [show x' = x + 1 by linarith]
        exact (hp x).symm
  · exact key r r' x hx x' hx' ((h.strand r x hx (mem_univ _) t).symm.trans
      (e.trans (h.plaque r' x' hx' (mem_univ _) t)))
  · exact (key r' r x' hx' x hx ((h.strand r' x' hx' (mem_univ _) t).symm.trans
      (e.symm.trans (h.plaque r x hx (mem_univ _) t)))).symm
  · have e' : F.plaque r (t, x) = F.plaque r' (t, x') :=
      (h.plaque r x hx (mem_univ _) t).symm.trans (e.trans (h.plaque r' x' hx' (mem_univ _) t))
    obtain ⟨rfl, rfl⟩ := (at' F t).plaque_injective r r' x x' hx hx' e'
    rfl

end Global

/-! ### Maps that follow a rigid family near a point -/

section Local

variable {F : Diagram.Family A B univ}

/-- The curves of a family are smooth in time and parameter. -/
theorem contDiff_strand (F : Diagram.Family A B univ) (r : Fin F.graph.ribbons) :
    ContDiff ℝ ∞ (F.strand r) :=
  contDiffOn_univ.1 ((F.strand_contDiffOn r).mono fun _ _ => ⟨mem_univ _, mem_univ _⟩)

/-- The framings of a family are smooth in time and parameter. -/
theorem contDiff_framing (F : Diagram.Family A B univ) (r : Fin F.graph.ribbons) :
    ContDiff ℝ ∞ (F.framing r) :=
  contDiffOn_univ.1 ((F.framing_contDiffOn r).mono fun _ _ => ⟨mem_univ _, mem_univ _⟩)

/-- The squares of a family are smooth in time and parameters. -/
theorem contDiff_plaque (F : Diagram.Family A B univ) (c : Fin F.graph.coupons) :
    ContDiff ℝ ∞ (F.plaque c) :=
  contDiffOn_univ.1 ((F.plaque_contDiffOn c).mono fun _ _ => ⟨mem_univ _, mem_univ _⟩)

/-- The front tubes of a smooth family of surfaces form a smooth family. -/
theorem contDiff_frontTube_family {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Pushdown.frontTube (fun q => K (z.1, q)) z.2 := by
  have hd : ∀ (t : ℝ) (q w : ℝ × ℝ), fderiv ℝ (fun q => K (t, q)) q w =
      fderiv ℝ K (t, q) (0, w) := fun t q w => by
    have h : HasFDerivAt (fun q : ℝ × ℝ => K (t, q)) _ q :=
      (hK.differentiable (by simp) (t, q)).hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)
    rw [h.fderiv]
    rfl
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => fderiv ℝ K (z.1, z.2.2) :=
    (hK.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.prodMk contDiff_snd.snd)
  have h2 : ∀ w : ℝ × ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ =>
      (fderiv ℝ K (z.1, z.2.2) (0, w)).2.2 := fun w =>
    (h1.clm_apply contDiff_const).snd.snd
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ =>
      fderiv ℝ K (z.1, z.2.2) (0, (fderiv ℝ K (z.1, z.2.2) (0, ((0 : ℝ), (1 : ℝ)))).2.2,
        -(fderiv ℝ K (z.1, z.2.2) (0, ((1 : ℝ), (0 : ℝ)))).2.2) :=
    h1.clm_apply (contDiff_const.prodMk ((h2 (0, 1)).prodMk (h2 (1, 0)).neg))
  have e : (fun z : ℝ × ℝ × ℝ × ℝ => Pushdown.frontTube (fun q => K (z.1, q)) z.2) =
      fun z => K (z.1, z.2.2) + (-z.2.1) •
        ((-(fderiv ℝ K (z.1, z.2.2) (0, (fderiv ℝ K (z.1, z.2.2) (0, ((0 : ℝ), (1 : ℝ)))).2.2,
            -(fderiv ℝ K (z.1, z.2.2) (0, ((1 : ℝ), (0 : ℝ)))).2.2)).2.1,
          (fderiv ℝ K (z.1, z.2.2) (0, (fderiv ℝ K (z.1, z.2.2) (0, ((0 : ℝ), (1 : ℝ)))).2.2,
            -(fderiv ℝ K (z.1, z.2.2) (0, ((1 : ℝ), (0 : ℝ)))).2.2)).1, (0 : ℝ)) : ℝ × ℝ × ℝ) := by
    funext z
    simp only [Pushdown.frontTube, sheetTube, horNormal, horRuling, hd]
  rw [e]
  exact (hK.comp (contDiff_fst.prodMk contDiff_snd.snd)).add
    (contDiff_snd.fst.neg.smul (h3.snd.fst.neg.prodMk (h3.fst.prodMk contDiff_const)))

/-- A left inverse of a map near a point carries the differentials back. -/
theorem fderiv_inverse_apply {Φ inv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ Φ v) (hinv : DifferentiableAt ℝ inv (Φ v))
    (h : ∀ᶠ u in 𝓝 v, inv (Φ u) = u) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ inv (Φ v) (fderiv ℝ Φ v w) = w := by
  have h1 : HasFDerivAt (fun u => inv (Φ u)) ((fderiv ℝ inv (Φ v)).comp (fderiv ℝ Φ v)) v :=
    hinv.hasFDerivAt.comp v hΦ.hasFDerivAt
  have h2 : HasFDerivAt (fun u => inv (Φ u)) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) v :=
    (hasFDerivAt_id v).congr_of_eventuallyEq h
  exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L w) (h1.unique h2)

/-- **Near a point of a coupon** some maps follow a rigid family. -/
theorem IsRigid.exists_followsOn_plaque (hF : IsRigid F) (c : Fin F.graph.coupons) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ unitSquare) : ∃ O G, F.plaque c (0, q₀) ∈ O ∧ FollowsOn F O G := by
  set κ : ℝ → ℝ × ℝ → ℝ × ℝ × ℝ := fun t q => F.plaque c (t, q) with hκ
  set Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t => Pushdown.frontTube (κ t) with hΦdef
  have hκs : ∀ t, ContDiff ℝ ∞ (κ t) := fun t => (at' F t).plaque_contDiff c
  have hΦs : ∀ t, ContDiff ℝ ∞ (Φ t) := fun t => Pushdown.contDiff_frontTube (hκs t)
  have hΦj : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Φ z.1 z.2 :=
    contDiff_frontTube_family (contDiff_plaque F c)
  obtain ⟨O, inv, hO, hpO, hinv, hinvp, hright, hleft⟩ := exists_two_sided_inverse (hΦs 0)
    (Pushdown.det3_fderiv_frontTube_pos (hκs 0) ((at' F 0).plaque_immersion c q₀ hq₀)
      ((at' F 0).plaque_upward c q₀ hq₀).ne')
  rw [hΦdef] at hpO
  simp only [Pushdown.frontTube_zero] at hpO
  set V := interior {v | ∀ᶠ u in 𝓝 v, inv (Φ 0 u) = u} with hV
  have hVo : IsOpen V := isOpen_interior
  have hVm : ((0 : ℝ), q₀) ∈ V := mem_interior_iff_mem_nhds.2 hleft.eventually_nhds
  have hVe : ∀ v ∈ V, ∀ᶠ u in 𝓝 v, inv (Φ 0 u) = u := fun v hv =>
    interior_subset (s := {v | ∀ᶠ u in 𝓝 v, inv (Φ 0 u) = u}) hv
  -- what the points of the ribbons near the given point are like
  let P : Fin F.graph.ribbons → ℝ → Prop := fun r s => ∃ q : ℝ × ℝ, ((0 : ℝ), q) ∈ V ∧
    ∀ t, F.strand r (t, s) = κ t q ∧ ∃ a > (0 : ℝ), ∃ w : ℝ, F.framing r (t, s) =
      a • -horNormal (κ t) q + w • deriv (fun u => F.strand r (t, u)) s
  have h1 : ∀ r, ∀ᶠ y in 𝓝 (F.plaque c (0, q₀)), ∀ s ∈ Icc (0 : ℝ) 1, F.strand r (0, s) = y →
      s ∈ interior {s | s ∈ Icc (0 : ℝ) 1 → P r s} := fun r =>
    eventually_mem_of_isCompact (f := fun s => F.strand r (0, s))
      ((at' F 0).strand_contDiff r).continuous isCompact_Icc isOpen_interior fun s hs e => by
      obtain ⟨b, top, hb, rfl, -⟩ := (at' F 0).strand_plaque r c s q₀ hs hq₀ e
      obtain ⟨ψ, hψc, hψ, hev⟩ := hF.attached c top (r, b) hb
      have hψ0 : ψ (level b) = q₀ := ((at' F 0).plaque_injective c c _ _ hψ hq₀
        (((hev.self_of_nhdsWithin hs) 0).1.symm.trans e)).2
      have hψV : ∀ᶠ s in 𝓝[Icc 0 1] (level b), ((0 : ℝ), ψ s) ∈ V := by
        have : ContinuousWithinAt (fun s => ((0 : ℝ), ψ s)) (Icc 0 1) (level b) :=
          continuousWithinAt_const.prodMk hψc
        exact this.eventually (by
          show V ∈ 𝓝 ((0 : ℝ), ψ (level b))
          rw [hψ0]
          exact hVo.mem_nhds hVm)
      refine mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 ?_)
      filter_upwards [hev, hψV] with s hs hs'
      exact ⟨ψ s, hs', hs⟩
  have h2 : ∀ c', ∀ᶠ y in 𝓝 (F.plaque c (0, q₀)), ∀ q ∈ unitSquare, F.plaque c' (0, q) = y →
      q ∈ {q : ℝ × ℝ | c' = c ∧ ((0 : ℝ), q) ∈ V} := fun c' =>
    eventually_mem_of_isCompact (f := fun q => F.plaque c' (0, q))
      ((at' F 0).plaque_contDiff c').continuous (isCompact_Icc.prod isCompact_Icc) (by
        by_cases h : c' = c
        · simp only [h, true_and]
          exact hVo.preimage (continuous_const.prodMk continuous_id)
        · simp [h]) fun q hq e => by
      obtain ⟨rfl, rfl⟩ := (at' F 0).plaque_injective c' c q q₀ hq hq₀ e
      exact ⟨rfl, hVm⟩
  obtain ⟨O₁, hO₁, hO₁o, hpO₁⟩ := mem_nhds_iff.1
    ((eventually_all.2 h1).and (eventually_all.2 h2))
  set O' := O ∩ O₁ with hO'
  have hO'o : IsOpen O' := hO.inter hO₁o
  have hPs : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, F.strand r (0, s) ∈ O' → P r s := fun r s hs hm =>
    (interior_subset ((hO₁ hm.2).1 r s hs rfl) : s ∈ Icc (0 : ℝ) 1 → P r s) hs
  have hGs : ∀ t, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, F.strand r (0, s) ∈ O' →
      Φ t (inv (F.strand r (0, s))) = F.strand r (t, s) := by
    intro t r s hs hm
    obtain ⟨q, hq, h⟩ := hPs r s hs hm
    rw [(h 0).1, ← Pushdown.frontTube_zero (κ 0) q, (hVe _ hq).self_of_nhds, (h t).1]
    exact Pushdown.frontTube_zero (κ t) q
  have hinvd : ∀ p ∈ O', DifferentiableAt ℝ inv p := fun p hp =>
    (hinv.contDiffAt (hO.mem_nhds hp.1)).differentiableAt (by simp)
  have hGd : ∀ t, ∀ p ∈ O', DifferentiableAt ℝ (fun p => Φ t (inv p)) p := fun t p hp =>
    ((hΦs t).differentiable (by simp) _).comp p (hinvd p hp)
  refine ⟨O', fun t p => Φ t (inv p), ⟨hpO, hpO₁⟩, ⟨hO'o, ?_, fun p hp => hright p hp.1,
    fun r s hs hm t => hGs t r s hs hm, fun r s hs hm t => ?_, fun c' q hq hm t => ?_⟩⟩
  · exact hΦj.comp_contDiffOn (contDiffOn_fst.prodMk ((hinv.mono inter_subset_left).comp
      contDiffOn_snd fun z hz => hz.2))
  · obtain ⟨q, hq, h⟩ := hPs r s hs hm
    obtain ⟨a₀, ha₀, w₀, h₀⟩ := (h 0).2
    obtain ⟨a, ha, w, hat⟩ := (h t).2
    -- the normal is carried to the normal
    have hn : fderiv ℝ (fun p => Φ t (inv p)) (F.strand r (0, s)) (-horNormal (κ 0) q) =
        -horNormal (κ t) q := by
      have e0 : F.strand r (0, s) = Φ 0 (0, q) :=
        (h 0).1.trans (Pushdown.frontTube_zero (κ 0) q).symm
      have hd : ∀ t, fderiv ℝ (Φ t) (0, q) (1, 0) = -horNormal (κ t) q := fun t => by
        rw [hΦdef, Pushdown.fderiv_frontTube_zero (hκs t)]
        simp
      have hcomp : HasFDerivAt (fun p => Φ t (inv p)) _ (F.strand r (0, s)) :=
        ((hΦs t).differentiable (by simp) _).hasFDerivAt.comp _ (hinvd _ hm).hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← hd 0]
      have hi := fderiv_inverse_apply (Φ := Φ 0) (inv := inv) (v := (0, q))
        ((hΦs 0).differentiable (by simp) _) (e0 ▸ hinvd _ hm) (hVe _ hq) (1, 0)
      rw [e0, hi, (hVe _ hq).self_of_nhds, hd t]
    have hv : fderiv ℝ (fun p => Φ t (inv p)) (F.strand r (0, s))
        (deriv (fun u => F.strand r (0, u)) s) = deriv (fun u => F.strand r (t, u)) s := by
      have hs' : ∀ t, ContDiff ℝ ∞ (fun u => F.strand r (t, u)) := fun t =>
        (at' F t).strand_contDiff r
      refine fderiv_apply_deriv_of_eqOn (γ := fun u => F.strand r (0, u)) hs (hGd t _ hm)
        ((hs' 0).differentiable (by simp) s) ((hs' t).differentiable (by simp) s) ?_
      have hO' : ∀ᶠ u in 𝓝 s, F.strand r (0, u) ∈ O' :=
        (hs' 0).continuous.continuousAt.preimage_mem_nhds (hO'o.mem_nhds hm)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO'] with u hu huO
      exact hGs t r u hu huO
    refine ⟨a₀ / a, div_pos ha₀ ha, w₀ - a₀ / a * w, ?_⟩
    rw [h₀, map_add, map_smul, map_smul, hn, hv, hat, smul_add, smul_smul, smul_smul,
      div_mul_cancel₀ _ ha.ne', add_assoc, ← add_smul]
    congr 2
    ring
  · obtain ⟨rfl, hqV⟩ := (hO₁ hm.2).2 c' q hq rfl
    show Φ t (inv (κ 0 q)) = κ t q
    rw [← Pushdown.frontTube_zero (κ 0) q, (hVe _ hqV).self_of_nhds]
    exact Pushdown.frontTube_zero (κ t) q

/-- Two independent vectors of space have a third on their positive side. -/
theorem exists_det3_pos {u v : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![u, v]) :
    ∃ w, 0 < det3 u v w := by
  refine ⟨(u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1), ?_⟩
  have e : det3 u v (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2,
      u.1 * v.2.1 - u.2.1 * v.1) = (u.2.1 * v.2.2 - u.2.2 * v.2.1) ^ 2 +
        (u.2.2 * v.1 - u.1 * v.2.2) ^ 2 + (u.1 * v.2.1 - u.2.1 * v.1) ^ 2 := by
    simp only [det3]
    ring
  rw [e]
  by_contra hcon
  have h1 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0 := by
    nlinarith [sq_nonneg (u.2.1 * v.2.2 - u.2.2 * v.2.1), sq_nonneg (u.2.2 * v.1 - u.1 * v.2.2),
      sq_nonneg (u.1 * v.2.1 - u.2.1 * v.1)]
  have h2 : u.2.2 * v.1 - u.1 * v.2.2 = 0 := by
    nlinarith [sq_nonneg (u.2.1 * v.2.2 - u.2.2 * v.2.1), sq_nonneg (u.2.2 * v.1 - u.1 * v.2.2),
      sq_nonneg (u.1 * v.2.1 - u.2.1 * v.1)]
  have h3 : u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
    nlinarith [sq_nonneg (u.2.1 * v.2.2 - u.2.2 * v.2.1), sq_nonneg (u.2.2 * v.1 - u.1 * v.2.2),
      sq_nonneg (u.1 * v.2.1 - u.2.1 * v.1)]
  rw [LinearIndependent.pair_iff] at h
  have hu : u = 0 := by
    have k1 := (h v.1 (-u.1) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith)).1
    have k2 := (h v.2.1 (-u.2.1) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith)).1
    have k3 := (h v.2.2 (-u.2.2) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith)).1
    have k1' := (h v.1 (-u.1) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith)).2
    have k2' := (h v.2.1 (-u.2.1) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith)).2
    have k3' := (h v.2.2 (-u.2.2) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> linarith)).2
    exact Prod.ext (by simpa using k1') (Prod.ext (by simpa using k2') (by simpa using k3'))
  exact one_ne_zero (h 1 0 (by simp [hu])).1

/-- **Near a point of a ribbon that lies on no coupon** some maps follow a family. -/
theorem exists_followsOn_strand (F : Diagram.Family A B univ) (r : Fin F.graph.ribbons) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hc : ∀ c, ∀ q ∈ unitSquare, F.plaque c (0, q) ≠ F.strand r (0, s₀)) :
    ∃ O G, F.strand r (0, s₀) ∈ O ∧ FollowsOn F O G := by
  obtain ⟨w₀, hw₀⟩ : ∃ w, 0 < det3 (deriv (fun u => F.strand r (0, u)) s₀)
      (F.framing r (0, s₀)) w := exists_det3_pos ((at' F 0).framing_independent r s₀ hs₀)
  set Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t v =>
    F.strand r (t, v.1) + v.2.1 • F.framing r (t, v.1) + v.2.2 • w₀ with hΦdef
  have hΦj : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Φ z.1 z.2 :=
    (((contDiff_strand F r).comp (contDiff_fst.prodMk contDiff_snd.fst)).add
      (contDiff_snd.snd.fst.smul ((contDiff_framing F r).comp
        (contDiff_fst.prodMk contDiff_snd.fst)))).add (contDiff_snd.snd.snd.smul contDiff_const)
  have hΦs : ∀ t, ContDiff ℝ ∞ (Φ t) := fun t => hΦj.comp (contDiff_const.prodMk contDiff_id)
  have hΦ0 : ∀ t s, Φ t (s, 0, 0) = F.strand r (t, s) := fun t s => by simp [hΦdef]
  have hΦd : ∀ t s v, fderiv ℝ (Φ t) (s, 0, 0) v =
      v.1 • deriv (fun u => F.strand r (t, u)) s + v.2.1 • F.framing r (t, s) + v.2.2 • w₀ := by
    intro t s v
    have hγ : HasDerivAt (fun u => F.strand r (t, u)) (deriv (fun u => F.strand r (t, u)) s) s :=
      (((at' F t).strand_contDiff r).differentiable (by simp) s).hasDerivAt
    have hν : HasDerivAt (fun u => F.framing r (t, u)) (deriv (fun u => F.framing r (t, u)) s) s :=
      (((at' F t).framing_contDiff r).differentiable (by simp) s).hasDerivAt
    have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
        (s, (0 : ℝ), (0 : ℝ)) := hasFDerivAt_fst
    have h0 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        (s, (0 : ℝ), (0 : ℝ)) := hasFDerivAt_snd
    have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1) _ (s, (0 : ℝ), (0 : ℝ)) := h0.fst
    have h3 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2) _ (s, (0 : ℝ), (0 : ℝ)) := h0.snd
    have h4 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => F.strand r (t, v.1)) _ (s, (0 : ℝ), (0 : ℝ)) :=
      HasFDerivAt.comp (g := fun u => F.strand r (t, u)) (s, (0 : ℝ), (0 : ℝ)) hγ.hasFDerivAt h1
    have h5 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => F.framing r (t, v.1)) _ (s, (0 : ℝ), (0 : ℝ)) :=
      HasFDerivAt.comp (g := fun u => F.framing r (t, u)) (s, (0 : ℝ), (0 : ℝ)) hν.hasFDerivAt h1
    have h' : HasFDerivAt (Φ t) _ (s, (0 : ℝ), (0 : ℝ)) :=
      (h4.add (h2.smul h5)).add (h3.smul_const w₀)
    rw [h'.fderiv]
    simp
  obtain ⟨O, inv, hO, hpO, hinv, hinvp, hright, hleft⟩ := exists_two_sided_inverse (hΦs 0)
    (p := (s₀, 0, 0)) (by
      rw [hΦd, hΦd, hΦd]
      simpa using hw₀)
  rw [hΦ0] at hpO
  set V := interior {v | ∀ᶠ u in 𝓝 v, inv (Φ 0 u) = u} with hV
  have hVo : IsOpen V := isOpen_interior
  have hVm : (s₀, (0 : ℝ), (0 : ℝ)) ∈ V := mem_interior_iff_mem_nhds.2 hleft.eventually_nhds
  have hVe : ∀ v ∈ V, ∀ᶠ u in 𝓝 v, inv (Φ 0 u) = u := fun v hv =>
    interior_subset (s := {v | ∀ᶠ u in 𝓝 v, inv (Φ 0 u) = u}) hv
  -- what the points of the ribbons near the given point are like
  let P : Fin F.graph.ribbons → ℝ → Prop := fun r' s => ∃ s', (s', (0 : ℝ), (0 : ℝ)) ∈ V ∧
    ∀ t, F.strand r' (t, s) = F.strand r (t, s') ∧ F.framing r' (t, s) = F.framing r (t, s')
  have h1 : ∀ r', ∀ᶠ y in 𝓝 (F.strand r (0, s₀)), ∀ s ∈ Icc (0 : ℝ) 1, F.strand r' (0, s) = y →
      s ∈ interior {s | P r' s} := fun r' =>
    eventually_mem_of_isCompact (f := fun s => F.strand r' (0, s))
      ((at' F 0).strand_contDiff r').continuous isCompact_Icc isOpen_interior fun s hs e => by
      refine mem_interior_iff_mem_nhds.2 ?_
      have hshift : ∀ d : ℝ, s + d = s₀ → ∀ᶠ u in 𝓝 s, (u + d, (0 : ℝ), (0 : ℝ)) ∈ V := by
        intro d hd
        have hcont : Continuous fun u : ℝ => (u + d, (0 : ℝ), (0 : ℝ)) := by fun_prop
        exact hcont.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by rw [hd]; exact hVm))
      obtain ⟨rfl, rfl | ⟨ha, hd⟩⟩ := (at' F 0).strand_injective r' r s s₀ hs hs₀ e
      · filter_upwards [hshift 0 (add_zero _)] with u hu
        rw [add_zero] at hu
        exact ⟨u, hu, fun t => ⟨rfl, rfl⟩⟩
      · have hp : ∀ t, Function.Periodic (fun u => F.strand r' (t, u)) 1 ∧
            Function.Periodic (fun u => F.framing r' (t, u)) 1 := fun t =>
          (at' F t).annular_periodic r' ha
        rcases (abs_eq zero_le_one).1 hd with hd | hd
        · filter_upwards [hshift (-1) (by linarith)] with u hu
          refine ⟨u + -1, hu, fun t => ?_⟩
          rw [← sub_eq_add_neg]
          exact ⟨((hp t).1.sub_eq u).symm, ((hp t).2.sub_eq u).symm⟩
        · filter_upwards [hshift 1 (by linarith)] with u hu
          exact ⟨u + 1, hu, fun t => ⟨((hp t).1 u).symm, ((hp t).2 u).symm⟩⟩
  have h2 : ∀ c, ∀ᶠ y in 𝓝 (F.strand r (0, s₀)), ∀ q ∈ unitSquare, F.plaque c (0, q) = y →
      q ∈ (∅ : Set (ℝ × ℝ)) := fun c =>
    eventually_mem_of_isCompact (f := fun q => F.plaque c (0, q))
      ((at' F 0).plaque_contDiff c).continuous (isCompact_Icc.prod isCompact_Icc) isOpen_empty
        fun q hq e => hc c q hq e
  obtain ⟨O₁, hO₁, hO₁o, hpO₁⟩ := mem_nhds_iff.1
    ((eventually_all.2 h1).and (eventually_all.2 h2))
  have hPs : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, F.strand r' (0, s) ∈ O ∩ O₁ → P r' s :=
    fun r' s hs hm => interior_subset (s := {s | P r' s}) ((hO₁ hm.2).1 r' s hs rfl)
  refine ⟨O ∩ O₁, fun t p => Φ t (inv p), ⟨hpO, hpO₁⟩, ⟨hO.inter hO₁o, ?_,
    fun p hp => hright p hp.1, fun r' s hs hm t => ?_, fun r' s hs hm t => ?_,
    fun c q hq hm t => ((hO₁ hm.2).2 c q hq rfl).elim⟩⟩
  · exact hΦj.comp_contDiffOn (contDiffOn_fst.prodMk ((hinv.mono inter_subset_left).comp
      contDiffOn_snd fun z hz => hz.2))
  · obtain ⟨s', hs', h⟩ := hPs r' s hs hm
    show Φ t (inv (F.strand r' (0, s))) = F.strand r' (t, s)
    rw [(h 0).1, (h t).1, ← hΦ0 0 s', (hVe _ hs').self_of_nhds, hΦ0]
  · obtain ⟨s', hs', h⟩ := hPs r' s hs hm
    have e0 : F.strand r' (0, s) = Φ 0 (s', 0, 0) := (h 0).1.trans (hΦ0 0 s').symm
    have hd : DifferentiableAt ℝ inv (F.strand r' (0, s)) :=
      (hinv.contDiffAt (hO.mem_nhds hm.1)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun p => Φ t (inv p)) _ (F.strand r' (0, s)) :=
      ((hΦs t).differentiable (by simp) _).hasFDerivAt.comp _ hd.hasFDerivAt
    refine ⟨1, one_pos, 0, ?_⟩
    have hν : ∀ t, fderiv ℝ (Φ t) (s', 0, 0) (0, 1, 0) = F.framing r (t, s') := fun t => by
      rw [hΦd]
      simp
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, (h 0).2, ← hν 0, e0,
      fderiv_inverse_apply (Φ := Φ 0) (inv := inv) (v := (s', 0, 0))
        ((hΦs 0).differentiable (by simp) _) (e0 ▸ hd) (hVe _ hs') (0, 1, 0),
      (hVe _ hs').self_of_nhds, hν t, (h t).2]
    simp

end Local

/-! ### One family of maps of space -/

section Assembly

/-- A displacement cut off inside an open set is smooth. -/
theorem contDiff_cutoff {χ : ℝ × ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (hsupp : tsupport χ ⊆ O) {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (univ ×ˢ O)) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => χ z.2 • (G z.1 z.2 - z.2) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z.2 ∈ O
  · exact (hχ.contDiffAt.comp z contDiffAt_snd).smul
      ((hG.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hz⟩)).sub contDiffAt_snd)
  · have h0 : ∀ᶠ p in 𝓝 z.2, χ p = 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hsupp h)
    refine contDiffAt_const (c := (0 : ℝ × ℝ × ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h0] with w hw
    rw [hw, zero_smul]

/-- The differential of a displacement cut off inside an open set. -/
theorem hasFDerivAt_cutoff {χ : ℝ × ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {O : Set (ℝ × ℝ × ℝ)}
    (hsupp : tsupport χ ⊆ O) {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hg : p ∈ O → DifferentiableAt ℝ g p) (v : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (fun p => χ p • (g p - p)) p ∧
      fderiv ℝ (fun p => χ p • (g p - p)) p v =
        fderiv ℝ χ p v • (g p - p) + χ p • (fderiv ℝ g p v - v) := by
  by_cases hp : p ∈ O
  · have h := (hχ.differentiable (by simp) p).hasFDerivAt.smul
      ((hg hp).hasFDerivAt.sub (hasFDerivAt_id p))
    have h' : HasFDerivAt (fun p => χ p • (g p - p)) _ p := h
    refine ⟨h'.differentiableAt, ?_⟩
    rw [h'.fderiv]
    simp [add_comm]
  · have h0 : χ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hsupp h)
    have h1 : (fun p => χ p • (g p - p)) =ᶠ[𝓝 p] fun _ => 0 := h0.mono fun w hw => by
      simp [hw]
    refine ⟨(differentiableAt_const _).congr_of_eventuallyEq h1, ?_⟩
    rw [h1.fderiv_eq, h0.fderiv_eq, h0.self_of_nhds]
    simp

/-- **Maps that follow a family near every point make maps of space that follow it.** The maps are
needed only near a compact subset of the open cube; the points of the first diagram outside it do
not move. -/
theorem exists_followsOn_univ (F : Diagram.Family A B univ) {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hKo : K ⊆ openCube)
    (hloc : ∀ p ∈ K, ∃ O G, p ∈ O ∧ FollowsOn F O G)
    (hstill : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, F.strand r (0, s) ∉ K → ∀ t,
      F.strand r (t, s) = F.strand r (0, s) ∧ F.framing r (t, s) = F.framing r (0, s))
    (hplaque : ∀ c, ∀ q ∈ unitSquare, F.plaque c (0, q) ∈ K) :
    ∃ H, FollowsOn F univ H ∧ ∀ t, ∀ p ∉ openCube, H t p = p := by
  have hcube : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) := isOpen_openCube'
  choose! O G hp hG using hloc
  have hU : ∀ p : K, IsOpen (O p ∩ openCube) := fun p => (hG p p.2).isOpen.inter hcube
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun p : K => O p ∩ openCube) hU
    fun p hpK => mem_iUnion.2 ⟨⟨p, hpK⟩, hp p hpK, hKo hpK⟩
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK (isOpen_biUnion fun p _ => hU p) hT
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ × ℝ) hL.isClosed
    (fun i : T => O i ∩ openCube) (fun i => hU i) fun p hpL => by
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (hLU hpL)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hpi⟩
  have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (f i).contMDiff.contDiff
  have hfO : ∀ i, tsupport (f i) ⊆ O i := fun i => (hf i).trans inter_subset_left
  have hf0 : ∀ i p, 0 ≤ f i p := fun i p => f.nonneg i p
  have hf1 : ∀ p, ∑ i, f i p ≤ 1 := fun p => by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_le_one p
  have hfL : ∀ p ∈ L, ∑ i, f i p = 1 := fun p hpL => by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one hpL
  have hGi : ∀ i : T, FollowsOn F (O i) (G i) := fun i => hG i i.1.2
  have hmem : ∀ i p, f i p ≠ 0 → p ∈ O i := fun i p h => hfO i (subset_tsupport _ h)
  let H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t p => p + ∑ i, f i p • (G i t p - p)
  have hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 :=
    contDiff_snd.add (ContDiff.sum fun i _ =>
      contDiff_cutoff (hfs i) (hGi i).isOpen (hfO i) (hGi i).contDiffOn)
  -- a ribbon is carried along, and the directions in which the cut-offs vary do not matter
  have hpt : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      F.strand r (t, s) = F.strand r (0, s) ∧ F.framing r (t, s) = F.framing r (0, s) ∨
        ∀ᶠ p in 𝓝 (F.strand r (0, s)), ∑ i, f i p = 1 := by
    intro r s hs t
    by_cases h : F.strand r (0, s) ∈ K
    · exact Or.inr (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 (hKL h)) hfL)
    · exact Or.inl (hstill r s hs h t)
  refine ⟨H, ⟨isOpen_univ, hH.contDiffOn, fun p _ => ?_, fun r s hs _ t => ?_,
    fun r s hs _ t => ?_, fun c q hq _ t => ?_⟩, fun t p hp => ?_⟩
  · show p + ∑ i, f i p • (G i 0 p - p) = p
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    by_cases h : f i p = 0
    · rw [h, zero_smul]
    · rw [(hGi i).start p (hmem i p h), sub_self, smul_zero]
  · show F.strand r (0, s) + ∑ i, f i (F.strand r (0, s)) • (G i t (F.strand r (0, s)) -
      F.strand r (0, s)) = F.strand r (t, s)
    have e : ∀ i, f i (F.strand r (0, s)) • (G i t (F.strand r (0, s)) - F.strand r (0, s)) =
        f i (F.strand r (0, s)) • (F.strand r (t, s) - F.strand r (0, s)) := fun i => by
      by_cases h : f i (F.strand r (0, s)) = 0
      · rw [h, zero_smul, zero_smul]
      · rw [(hGi i).strand r s hs (hmem i _ h) t]
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_smul]
    rcases hpt r s hs t with h | h
    · rw [h.1, sub_self, smul_zero, add_zero]
    · rw [h.self_of_nhds, one_smul, add_sub_cancel]
  · set p := F.strand r (0, s) with hpdef
    set v := F.framing r (0, s) with hv
    have hex : ∀ i : T, ∃ a > (0 : ℝ), ∃ w : ℝ, p ∈ O i → fderiv ℝ (G i t) p v =
        a • F.framing r (t, s) + w • deriv (fun u => F.strand r (t, u)) s := fun i => by
      by_cases h : p ∈ O i
      · obtain ⟨a, ha, w, h'⟩ := (hGi i).framing r s hs h t
        exact ⟨a, ha, w, fun _ => h'⟩
      · exact ⟨1, one_pos, 0, fun h' => absurd h' h⟩
    choose a ha w haw using hex
    have hterm := fun i => hasFDerivAt_cutoff (hfs i) (hfO i) (g := G i t) (p := p)
      (fun h => (hGi i).differentiableAt h t) v
    have hd : fderiv ℝ (H t) p v = v + ∑ i, (fderiv ℝ (f i) p v • (G i t p - p) +
        f i p • (fderiv ℝ (G i t) p v - v)) := by
      have h1 : HasFDerivAt (fun p => p + ∑ i, f i p • (G i t p - p)) _ p :=
        (hasFDerivAt_id p).add (HasFDerivAt.fun_sum fun i _ => (hterm i).1.hasFDerivAt)
      show fderiv ℝ (fun p => p + ∑ i, f i p • (G i t p - p)) p v = _
      rw [h1.fderiv, add_apply, sum_apply]
      exact congrArg (v + ·) (Finset.sum_congr rfl fun i _ => (hterm i).2)
    -- the terms with the differentials of the cut-offs cancel
    have hcancel : ∑ i, fderiv ℝ (f i) p v • (G i t p - p) = 0 := by
      have e : ∀ i, fderiv ℝ (f i) p v • (G i t p - p) =
          fderiv ℝ (f i) p v • (F.strand r (t, s) - p) := fun i => by
        by_cases h : p ∈ O i
        · rw [(hGi i).strand r s hs h t]
        · have h0 : f i =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h' => h (hfO i h')
          rw [h0.fderiv_eq]
          simp
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_smul]
      rcases hpt r s hs t with h | h
      · rw [h.1, sub_self, smul_zero]
      · have h1 : HasFDerivAt (fun p => ∑ i, f i p) (∑ i, fderiv ℝ (f i) p) p :=
          HasFDerivAt.fun_sum fun i _ => ((hfs i).differentiable (by simp) p).hasFDerivAt
        have h2 : HasFDerivAt (fun p => ∑ i, f i p) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p :=
          (hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq h
        have h3 := congrArg (fun M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => M v) (h1.unique h2)
        simp only [sum_apply, zero_apply] at h3
        rw [h3, zero_smul]
    have hsum : ∑ i, f i p • (fderiv ℝ (G i t) p v - v) =
        (∑ i, f i p * a i) • F.framing r (t, s) +
          (∑ i, f i p * w i) • deriv (fun u => F.strand r (t, u)) s - (∑ i, f i p) • v := by
      rw [Finset.sum_smul, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : f i p = 0
      · simp [h]
      · rw [haw i (hmem i p h), smul_sub, smul_add, smul_smul, smul_smul]
    have hrest : (1 - ∑ i, f i p) • v = (1 - ∑ i, f i p) • F.framing r (t, s) := by
      rcases hpt r s hs t with h | h
      · rw [h.2]
      · rw [h.self_of_nhds, sub_self, zero_smul, zero_smul]
    refine ⟨(1 - ∑ i, f i p) + ∑ i, f i p * a i, ?_, ∑ i, f i p * w i, ?_⟩
    · by_cases h : ∃ i, f i p ≠ 0
      · obtain ⟨i, hi⟩ := h
        have : 0 < ∑ i, f i p * a i :=
          Finset.sum_pos' (fun i _ => mul_nonneg (hf0 i p) (ha i).le)
            ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hf0 i p) (Ne.symm hi)) (ha i)⟩
        linarith [hf1 p]
      · push Not at h
        simp [h]
    · rw [hd, Finset.sum_add_distrib, hcancel, zero_add, hsum]
      have : v + ((∑ i, f i p * a i) • F.framing r (t, s) +
          (∑ i, f i p * w i) • deriv (fun u => F.strand r (t, u)) s - (∑ i, f i p) • v) =
          (1 - ∑ i, f i p) • v + (∑ i, f i p * a i) • F.framing r (t, s) +
            (∑ i, f i p * w i) • deriv (fun u => F.strand r (t, u)) s := by
        rw [sub_smul, one_smul]
        abel
      rw [this, hrest, ← add_smul]
  · show F.plaque c (0, q) + ∑ i, f i (F.plaque c (0, q)) • (G i t (F.plaque c (0, q)) -
      F.plaque c (0, q)) = F.plaque c (t, q)
    have e : ∀ i, f i (F.plaque c (0, q)) • (G i t (F.plaque c (0, q)) - F.plaque c (0, q)) =
        f i (F.plaque c (0, q)) • (F.plaque c (t, q) - F.plaque c (0, q)) := fun i => by
      by_cases h : f i (F.plaque c (0, q)) = 0
      · rw [h, zero_smul, zero_smul]
      · rw [(hGi i).plaque c q hq (hmem i _ h) t]
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_smul,
      hfL _ (interior_subset (hKL (hplaque c q hq))), one_smul, add_sub_cancel]
  · show p + ∑ i, f i p • (G i t p - p) = p
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    have h : f i p = 0 := by
      by_contra h
      exact hp ((hf i) (subset_tsupport _ h)).2
    rw [h, zero_smul]

/-- **The ends of a rigid family of ribbon diagrams are isotopic**: the family is carried along by
maps of space. -/
theorem IsRigid.isotopicB {F : Diagram.Family A B univ} (hF : IsRigid F) :
    (at' F 0).IsotopicB (at' F 1) := by
  -- the parameters near the free ends, where nothing moves
  let N : Fin F.graph.ribbons → Set ℝ := fun r => interior {s | s ∈ Icc (0 : ℝ) 1 → ∀ t,
    F.strand r (t, s) = F.strand r (0, s) ∧ F.framing r (t, s) = F.framing r (0, s)}
  let K : Set (ℝ × ℝ × ℝ) := (⋃ r, (fun s => F.strand r (0, s)) '' (Icc (0 : ℝ) 1 \ N r)) ∪
    ⋃ c, (fun q => F.plaque c (0, q)) '' unitSquare
  have hK : IsCompact K := (isCompact_iUnion fun r => (isCompact_Icc.diff isOpen_interior).image
    ((at' F 0).strand_contDiff r).continuous).union (isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image ((at' F 0).plaque_contDiff c).continuous)
  have hKo : K ⊆ openCube := by
    rintro _ (h | h) <;> obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 h
    · refine (at' F 0).strand_mem_openCube i x hx.1 fun e he hxe => hx.2 ?_
      refine mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 ?_)
      rw [hxe]
      exact hF.free (i, e) he
    · exact (at' F 0).plaque_mem_openCube i x hx
  have hplaque : ∀ c, ∀ q ∈ unitSquare, F.plaque c (0, q) ∈ K := fun c q hq =>
    Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  obtain ⟨H, hH, hout⟩ := exists_followsOn_univ F hK hKo (fun p hp => by
      by_cases h : ∃ c, ∃ q ∈ unitSquare, F.plaque c (0, q) = p
      · obtain ⟨c, q, hq, rfl⟩ := h
        exact hF.exists_followsOn_plaque c hq
      · rcases hp with hp | hp <;> obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
        · exact exists_followsOn_strand F i hx.1 fun c q hq e => h ⟨c, q, hq, e⟩
        · exact absurd ⟨i, x, hx, rfl⟩ h)
    (fun r s hs h => by
      have hN : s ∈ N r := by
        by_contra hN
        exact h (Or.inl (mem_iUnion.2 ⟨r, s, ⟨hs, hN⟩, rfl⟩))
      exact interior_subset hN hs) hplaque
  refine .inl ⟨H, contDiffOn_univ.1 (hH.contDiffOn.mono fun _ _ => ⟨mem_univ _, mem_univ _⟩),
    fun p => hH.start p (mem_univ p), ⟨Icc 0 1, isThreeBall_cube, subset_rfl, fun t p hp =>
      hout t p fun h => hp (openCube_subset_interior_cube h)⟩, fun t _ => ⟨hH.injOn hF t, at' F t,
        hH.figure_eq t⟩, congrArg _ (hH.figure_eq 1)⟩

end Assembly

end FurtherNotions.StraightLegs

end
