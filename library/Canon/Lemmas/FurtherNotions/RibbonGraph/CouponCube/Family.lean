/-
A coupon moved inside a cube does not change a morphism of the skein category.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.Extension
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Exists
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.View
import Canon.Lemmas.FurtherNotions.RibbonGraph.CubeIsotopy

/-!
# Moving one coupon

Let two smooth families of ribbon diagrams over a surface begin with one diagram and differ only by
a coupon and the near parts of its legs. For small times the diagrams of each family meet a cube
round the coupon in ribbon diagrams of the cube that deform into each other, so the two families
give the same morphisms of the skein category.

## Main results

* `FurtherNotions.CouponCube.exists_scaling`: the framing of a vertical leg can be made constant.
* `FurtherNotions.CouponCube.IsCouponCube.exists_isView`: the parts of the diagrams in the cube.
* `FurtherNotions.CouponCube.IsCouponCube.eventually_isDeformableTo`: they deform into each other.
* `FurtherNotions.CouponCube.exists_isCubeRelation_of_coupon`: the difference of the two families
  vanishes in a cube.
-/

open FurtherNotions
open CategoryTheory MonoidalCategory Set Function Filter TopologicalSpace RibbonGraphB
open RibbonDiagramB RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u w

noncomputable section

namespace FurtherNotions.CouponCube

/-! ### The framing of a vertical leg -/

section

/-- A smooth framing of a vertical curve in space that is the first coordinate direction up to a
positive factor and a multiple of the velocity becomes this direction after multiplication with a
smooth function and addition of a smooth multiple of the velocity. -/
theorem exists_constant_framing {g N : ℝ → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (hN : ContDiff ℝ ∞ N)
    {y z : ℝ} (hy : ∀ u ∈ Icc (0 : ℝ) 1, (g u).1 = y ∧ (g u).2.1 = z)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, deriv g u ≠ 0)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ α > (0 : ℝ), ∃ δ : ℝ,
      N u = α • (1, 0, 0) + δ • deriv g u) :
    ∃ a d : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ d ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      0 < a u ∧ a u • N u + d u • deriv g u = (1, 0, 0) := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  -- the velocity is vertical
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, (deriv g u).1 = 0 ∧ (deriv g u).2.1 = 0 := by
    intro u hu
    have h0 : HasDerivAt g (deriv g u) u := (hg.differentiable (by simp) u).hasDerivAt
    have huniq := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) u hu
    constructor
    · exact huniq.eq_deriv _ (hasFDerivAt_fst.comp_hasDerivAt u h0).hasDerivWithinAt
        ((hasDerivWithinAt_const u _ y).congr (fun v hv => (hy v hv).1) (hy u hu).1)
    · exact huniq.eq_deriv _ (hasFDerivAt_fst.comp_hasDerivAt u
        (hasFDerivAt_snd.comp_hasDerivAt u h0)).hasDerivWithinAt
          ((hasDerivWithinAt_const u _ z).congr (fun v hv => (hy v hv).2) (hy u hu).2)
  have hd' : ∀ u ∈ Icc (0 : ℝ) 1, (deriv g u).2.2 ≠ 0 := fun u hu h0 =>
    hv u hu (Prod.ext (hd u hu).1 (Prod.ext (hd u hu).2 h0))
  set W : Set ℝ := {u | (N u).1 ≠ 0} ∩ {u | (deriv g u).2.2 ≠ 0} with hW
  have hWo : IsOpen W := (isOpen_ne_fun hN.continuous.fst continuous_const).inter
    (isOpen_ne_fun hg'.continuous.snd.snd continuous_const)
  have hN1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (N u).1 ∧ (N u).2.1 = 0 := by
    intro u hu
    obtain ⟨α, hα, δ, e⟩ := h u hu
    rw [e]
    simp [hd u hu, hα]
  have hKW : Icc (0 : ℝ) 1 ⊆ W := fun u hu => ⟨(hN1 u hu).1.ne', hd' u hu⟩
  have h1 : ContDiffOn ℝ ∞
      (fun u => ((N u).1⁻¹, -((N u).1⁻¹ * (N u).2.2 * (deriv g u).2.2⁻¹))) W := by
    have h2 : ContDiffOn ℝ ∞ (fun u => (N u).1⁻¹) W := hN.fst.contDiffOn.inv fun u hu => hu.1
    have h3 : ContDiffOn ℝ ∞ (fun u => (deriv g u).2.2⁻¹) W :=
      hg'.snd.snd.contDiffOn.inv fun u hu => hu.2
    exact h2.prodMk ((h2.mul hN.snd.snd.contDiffOn).mul h3).neg
  obtain ⟨φ, hφ, hφW⟩ := CouponTurn.exists_contDiff_eventuallyEq isCompact_Icc hWo hKW h1
  refine ⟨fun u => (φ u).1, fun u => (φ u).2, hφ.fst, hφ.snd, fun u hu => ?_⟩
  have h2 := (hφW u hu).self_of_nhds
  have h3 := hN1 u hu
  have h4 := hd' u hu
  simp only [h2]
  refine ⟨inv_pos.2 h3.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp [hd u hu, h3.1.ne']
  · simp [hd u hu, h3.2]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {S : SurfaceDiagram U A B} {c : Fin S.graph.coupons} {ε : ℝ × ℝ × ℝ → M × ℝ}
  {Θ : M × ℝ → ℝ × ℝ × ℝ}

/-- One leg in `exists_scaling`. -/
theorem exists_scaling_leg (hε : IsSurfaceCube U ε) (hΘ : IsCubeInverse ε Θ)
    (p : Leg (legRow S.colouring c false) (legRow S.colouring c true)) {m y : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) 1)
    (hv : ∀ s ∈ Icc 0 m, ∃ t ∈ Icc (0 : ℝ) 1, S.strand (legBase S.colouring c p).1
      (fromEnd (legBase S.colouring c p).2 s) = ε (1 / 2, y, t) ∧ ∃ α > (0 : ℝ), ∃ δ : ℝ,
        S.framing (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) =
          α • spaceDeriv ε (1 / 2, y, t) (1, 0, 0) +
            δ • spaceDeriv (S.strand (legBase S.colouring c p).1)
              (fromEnd (legBase S.colouring c p).2 s) 1) :
    ∃ a d : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ d ∧ ∀ u ∈ Icc (0 : ℝ) 1, 0 < a u ∧
      viewFrame Θ S.colouring c S.strand S.framing (fun _ => m) (fun _ => a) (fun _ => d) p u =
        (1, 0, 0) := by
  have hcurve : ContDiff ℝ ∞ (viewCurve Θ S.colouring c S.strand (fun _ => m) p) :=
    contMDiff_iff_contDiff.1 (hΘ.contMDiff.comp
      ((S.contMDiff_strand _).comp (contDiff_legTime p m).contMDiff))
  have hframe : ContDiff ℝ ∞ fun u => pullDeriv Θ
      (S.strand (legBase S.colouring c p).1 (legTime S.colouring c p m u))
      (S.framing (legBase S.colouring c p).1 (legTime S.colouring c p m u)) :=
    contDiff_pullDeriv hΘ.contMDiff ((S.strand_contMDiff _).2.comp (contDiff_legTime p m))
      ((S.framing_contMDiff _).1.comp (contDiff_legTime p m).contMDiff)
      ((S.framing_contMDiff _).2.comp (contDiff_legTime p m))
  have hk : m * legSign S.colouring c p ≠ 0 := mul_ne_zero hm.1.ne' fun h0 => by
    have := legSign_mul_self S.colouring c p
    simp [h0] at this
  -- the points of the piece
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, ∃ t, (1 / 2, y, t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
      S.strand (legBase S.colouring c p).1 (legTime S.colouring c p m u) = ε (1 / 2, y, t) ∧
      ∃ α > (0 : ℝ), ∃ δ : ℝ,
        S.framing (legBase S.colouring c p).1 (legTime S.colouring c p m u) =
          α • spaceDeriv ε (1 / 2, y, t) (1, 0, 0) +
            δ • spaceDeriv (S.strand (legBase S.colouring c p).1)
              (legTime S.colouring c p m u) 1 := by
    intro u hu
    have h3 := fromEnd_mem p.isLeft hu
    obtain ⟨t, ht, e⟩ := hv (m * fromEnd p.isLeft u)
      ⟨mul_nonneg hm.1.le h3.1, mul_le_of_le_one_right hm.1.le h3.2⟩
    exact ⟨t, ⟨⟨by norm_num, hy.1, ht.1⟩, by norm_num, hy.2, ht.2⟩, e⟩
  have hplace : ∀ u ∈ Icc (0 : ℝ) 1,
      (viewCurve Θ S.colouring c S.strand (fun _ => m) p u).1 = 1 / 2 ∧
        (viewCurve Θ S.colouring c S.strand (fun _ => m) p u).2.1 = y := by
    intro u hu
    obtain ⟨t, hz, e, -⟩ := hpt u hu
    have h3 : viewCurve Θ S.colouring c S.strand (fun _ => m) p u = (1 / 2, y, t) := by
      rw [viewCurve, e]
      exact (hΘ.left _ hz).self_of_nhds
    rw [h3]
    exact ⟨rfl, rfl⟩
  have hne : ∀ u ∈ Icc (0 : ℝ) 1,
      deriv (viewCurve Θ S.colouring c S.strand (fun _ => m) p) u ≠ 0 := by
    intro u hu h0
    obtain ⟨t, hz, e, -⟩ := hpt u hu
    have h3 := (smul_eq_zero.1 ((deriv_viewCurve hΘ p u).symm.trans h0)).resolve_left hk
    rw [e] at h3
    have h4 := injective_of_det3_pos _ (hΘ.det3_pullDeriv_pos hε hz) (h3.trans (map_zero _).symm)
    exact (S.framing_independent (legBase S.colouring c p).1 _ (legTime_mem p hm hu)).ne_zero 0 h4
  have hfr : ∀ u ∈ Icc (0 : ℝ) 1, ∃ α > (0 : ℝ), ∃ δ : ℝ, pullDeriv Θ
      (S.strand (legBase S.colouring c p).1 (legTime S.colouring c p m u))
      (S.framing (legBase S.colouring c p).1 (legTime S.colouring c p m u)) =
        α • (1, 0, 0) + δ • deriv (viewCurve Θ S.colouring c S.strand (fun _ => m) p) u := by
    intro u hu
    obtain ⟨t, hz, e, α, hα, δ, h3⟩ := hpt u hu
    refine ⟨α, hα, δ / (m * legSign S.colouring c p), ?_⟩
    rw [deriv_viewCurve hΘ, smul_smul, div_mul_cancel₀ _ hk, h3, map_add, map_smul, map_smul, e,
      hΘ.pullDeriv_spaceDeriv hε hz]
  obtain ⟨a, d, ha, hd, had⟩ := exists_constant_framing hcurve hframe hplace hne hfr
  exact ⟨a, d, ha, hd, had⟩

/-- **The framings of vertical legs can be made constant.** Let the initial pieces, of the lengths
`m`, of the legs of the coupon `c` be vertical in the cube `ε`, framed by the first coordinate
direction up to positive factors and multiples of the velocities. Then, in the view through a left
inverse `Θ` of the cube, smooth functions `a` and `d` make the framings of the pieces constant. -/
theorem exists_scaling (hε : IsSurfaceCube U ε) (hΘ : IsCubeInverse ε Θ)
    {m : Leg (legRow S.colouring c false) (legRow S.colouring c true) → ℝ}
    (hm : ∀ p, 0 < m p ∧ m p < 1 / 2)
    (hv : ∀ p, ∀ s ∈ Icc 0 (m p), ∃ t ∈ Icc (0 : ℝ) 1, S.strand (legBase S.colouring c p).1
      (fromEnd (legBase S.colouring c p).2 s) = ε (1 / 2, legPlace S.colouring c p, t) ∧
        ∃ α > (0 : ℝ), ∃ δ : ℝ,
          S.framing (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) =
            α • spaceDeriv ε (1 / 2, legPlace S.colouring c p, t) (1, 0, 0) +
              δ • spaceDeriv (S.strand (legBase S.colouring c p).1)
                (fromEnd (legBase S.colouring c p).2 s) 1) :
    ∃ a d : Leg (legRow S.colouring c false) (legRow S.colouring c true) → ℝ → ℝ,
      (∀ p, ContDiff ℝ ∞ (a p)) ∧ (∀ p, ContDiff ℝ ∞ (d p)) ∧ ∀ p, ∀ u ∈ Icc (0 : ℝ) 1,
        0 < a p u ∧ viewFrame Θ S.colouring c S.strand S.framing m a d p u = (1, 0, 0) := by
  have hplace (p) : legPlace S.colouring c p ∈ Icc (0 : ℝ) 1 := by
    have h := free_mem S.colouring c p
    exact ⟨h.1.2.1, h.2.2.1⟩
  choose a d ha hd had using fun p => exists_scaling_leg hε hΘ p (hm p) (hplace p) (hv p)
  exact ⟨a, d, ha, hd, had⟩

end

/-! ### The families -/

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The second coordinates of the points of a face at which the legs leave the cube. -/
def facePlace {Γ : RibbonGraphB} (x : Γ.Colouring C) (c : Fin Γ.coupons) (top : Bool)
    (i : Fin (Γ.legs c top).length) : ℝ :=
  rowY (legRow x c top) (i.cast (length_legRow x c top).symm)

/-- Measuring the distance from an end twice gives the parameter back. -/
theorem fromEnd_fromEnd (e : Bool) (s : ℝ) : fromEnd e (fromEnd e s) = s := by
  cases e <;> simp [fromEnd, level, outward]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {S : SurfaceDiagram U A B} {c : Fin S.graph.coupons} {ε : ℝ × ℝ × ℝ → M × ℝ} {b' b : ℝ}

/-- The conditions on a leg in a cube round a coupon, for an entry of the rows of the legs. -/
theorem IsCouponCube.exists_length (H : IsCouponCube S c (facePlace S.colouring c) ε b' b)
    (p : Leg (legRow S.colouring c false) (legRow S.colouring c true)) : ∃ m ∈ Ioo b' b,
      S.strand (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 m) =
        ε (1 / 2, legPlace S.colouring c p, level !p.isLeft) ∧
      (∀ s ∈ Ico 0 m, ∃ t ∈ Ioo (0 : ℝ) 1,
        S.strand (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) =
          ε (1 / 2, legPlace S.colouring c p, t)) ∧
      (∀ s ∈ Icc 0 m, ∀ t ∈ Icc (0 : ℝ) 1,
        S.strand (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) =
          ε (1 / 2, legPlace S.colouring c p, t) → ∃ α > (0 : ℝ), ∃ δ : ℝ,
        S.framing (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) =
          α • spaceDeriv ε (1 / 2, legPlace S.colouring c p, t) (1, 0, 0) +
            δ • spaceDeriv (S.strand (legBase S.colouring c p).1)
              (fromEnd (legBase S.colouring c p).2 s) 1) ∧
      ∀ s ∈ Ioc m b,
        S.strand (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) ∉
          ε '' Icc 0 1 := by
  rcases p with j | j
  · exact H.leg false (j.cast (length_legRow S.colouring c false))
  · exact H.leg true (j.cast (length_legRow S.colouring c true))

variable [T2Space M] {Θ : M × ℝ → ℝ × ℝ × ℝ}

/-- **The parts of the diagrams in the cube.** Let a smooth family of diagrams begin with the
diagram `S` and stand still in the middle parts of the legs of the coupon `c`. For small times its
diagrams meet a cube round the coupon, in which the legs are vertical, in ribbon diagrams of the
cube. -/
theorem IsCouponCube.exists_isView (H : IsCouponCube S c (facePlace S.colouring c) ε b' b)
    (hΘ : IsCubeInverse ε Θ) :
    ∃ m : Leg (legRow S.colouring c false) (legRow S.colouring c true) → ℝ,
      ∃ a d : Leg (legRow S.colouring c false) (legRow S.colouring c true) → ℝ → ℝ,
        ∀ {γ : Fin S.graph.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
          {κ : Fin S.graph.coupons → ℝ × ℝ × ℝ → M × ℝ}, IsSmoothFamily univ γ ν κ →
        ∀ hS : ∀ t, ∃ T : SurfaceDiagram U A B, T.data = dataAt S.colouring γ ν κ t,
          S.data = dataAt S.colouring γ ν κ 0 →
          (∀ r e top, (r, e) ∈ S.graph.legs c top → ∀ t s, b' ≤ |s - level e| →
            |s - level e| ≤ b → γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s)) →
          ∀ᶠ t in 𝓝 (0 : ℝ), IsView (ofData _ (hS t)) c ε Θ m a d := by
  choose m hm hfree hin hframe hout using H.exists_length
  have hm' : ∀ p, m p ∈ Ioo (0 : ℝ) (1 / 2) := fun p =>
    ⟨H.pos.trans (hm p).1, (hm p).2.trans H.lt_half⟩
  have hclosed : ∀ p, ∀ s ∈ Icc 0 (m p), ∃ z ∈ Icc (0 : ℝ) 1,
      S.strand (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) =
        ε (1 / 2, legPlace S.colouring c p, z) := by
    intro p s hs
    rcases hs.2.eq_or_lt with rfl | h
    · exact ⟨_, level_mem_Icc _, hfree p⟩
    · obtain ⟨z, hz, e⟩ := hin p s ⟨hs.1, h⟩
      exact ⟨z, Ioo_subset_Icc_self hz, e⟩
  obtain ⟨a, d, ha, hd, had⟩ := exists_scaling H.isSurfaceCube hΘ hm' fun p s hs => by
    obtain ⟨z, hz, e⟩ := hclosed p s hs
    exact ⟨z, hz, e, hframe p s hs z hz e⟩
  refine ⟨m, a, d, fun {γ ν κ} hs hS h0 hstill => ?_⟩
  obtain ⟨h1, h2, h3⟩ := eq_of_data_eq h0
  have hup : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (fun q => Θ (κ c (t, q))) q (0, 1)).2.2 := by
    have hG : ContDiff ℝ ∞ fun z => Θ (κ c z) := by
      have h := hs.plaque c
      rw [univ_prod_univ] at h
      exact contMDiff_iff_contDiff.1 (hΘ.contMDiff.comp
        ((contMDiffOn_univ.1 h.1).prodMk (contDiffOn_univ.1 h.2).contMDiff))
    have hG' : ∀ t q, fderiv ℝ (fun q => Θ (κ c (t, q))) q (0, 1) =
        fderiv ℝ (fun z => Θ (κ c z)) (t, q) (0, 0, 1) := fun t q => by
      have h := (hG.differentiable (by simp) (t, q)).hasFDerivAt.comp q
        (hasFDerivAt_prodMk_right t q)
      exact DFunLike.congr_fun h.fderiv (0, 1)
    have hL : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
    refine hL.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t q => 0 < (fderiv ℝ (fun q => Θ (κ c (t, q))) q (0, 1)).2.2) fun q hq => ?_
    simp only [hG']
    have hc : Continuous fun z : ℝ × ℝ × ℝ => (fderiv ℝ (fun z => Θ (κ c z)) z (0, 0, 1)).2.2 :=
      ((hG.continuous_fderiv (by simp)).clm_apply continuous_const).snd.snd
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    obtain ⟨z, hz, e, w, hw, e'⟩ := H.plaque q hq
    beta_reduce
    simp only [← hG', ← h3]
    rw [fderiv_comp_space (hΘ.contMDiff.mdifferentiableAt (by simp))
      ((S.contMDiff_plaque c).mdifferentiableAt (by simp)), ← e, ← e',
      hΘ.pullDeriv_spaceDeriv H.isSurfaceCube (openCube_subset_Icc hz)]
    exact hw
  choose q hq using fun top i => exists_legBase S.colouring c
    (List.get_mem (S.graph.legs c top) i)
  filter_upwards [H.eventually_mem (fun top i => rowY_mem _ _) hs h0, hup,
    H.eventually_near hs h0 (fun r e top h t s h1 h2 => (hstill r e top h t s h1 h2).1)
      (m := fun top i => m (q top i)) (fun top i => (hm _).1.le)
      (fun top i => by rw [← hq]; exact hout _)] with t hmem hup hnear
  have hr : ∀ p, ((legBase S.colouring c p).1, (legBase S.colouring c p).2) ∈
    S.graph.legs c !p.isLeft := legBase_mem S.colouring c
  have hmid : ∀ p s, b' ≤ s → s ≤ b →
      γ (legBase S.colouring c p).1 (t, fromEnd (legBase S.colouring c p).2 s) =
        S.strand (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) ∧
      ν (legBase S.colouring c p).1 (t, fromEnd (legBase S.colouring c p).2 s) =
        S.framing (legBase S.colouring c p).1 (fromEnd (legBase S.colouring c p).2 s) :=
    fun p s hs hs' => by
      have h4 := hstill _ _ _ (hr p) t (fromEnd (legBase S.colouring c p).2 s)
      rw [abs_fromEnd_sub, abs_of_nonneg (H.pos.le.trans hs)] at h4
      exact ⟨(h4 hs hs').1.trans (h1 _ _).symm, (h4 hs hs').2.trans (h2 _ _).symm⟩
  have hstrand : ∀ p : Leg (legRow S.colouring c false) (legRow S.colouring c true),
      ∀ u ∈ Icc (0 : ℝ) 1, u ≠ level (!p.isLeft) →
        γ (legBase S.colouring c p).1 (t, legTime S.colouring c p (m p) u) ∈ ε '' openCube := by
    intro p u hu hu'
    have hσ := mul_fromEnd_mem (hm' p) p.isLeft hu
    rcases le_total (m p * fromEnd p.isLeft u) b' with h4 | h4
    · refine hmem.1 _ _ _ (hr p) _ (legTime_mem p (hm' p) hu) ?_
      rw [abs_legTime_sub p (hm' p).1.le hu]
      exact h4
    · have h5 : m p * fromEnd p.isLeft u < m p := by
        refine mul_lt_of_lt_one_right (hm' p).1
          (lt_of_le_of_ne (fromEnd_mem _ hu).2 fun h => hu' ?_)
        rw [← fromEnd_fromEnd p.isLeft u, h, ← fromEnd_level_not p.isLeft, fromEnd_fromEnd]
      obtain ⟨z, hz, e⟩ := hin p _ ⟨hσ.1, h5⟩
      rw [legTime, (hmid p _ h4 (h5.le.trans (hm p).2.le)).1, e]
      exact ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, legPlace_mem S.colouring c p⟩, hz⟩, rfl⟩
  have hstrand' : ∀ p : Leg (legRow S.colouring c false) (legRow S.colouring c true),
      γ (legBase S.colouring c p).1 (t, legTime S.colouring c p (m p) (level !p.isLeft)) =
        ε (1 / 2, legPlace S.colouring c p, level !p.isLeft) := fun p => by
    rw [legTime_free, (hmid p _ (hm p).1.le (hm p).2.le).1, hfree]
  have hrest : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r (t, s) ∈ ε '' Icc 0 1 →
      ∃ p : Leg (legRow S.colouring c false) (legRow S.colouring c true), ∃ u ∈ Icc (0 : ℝ) 1,
        (legBase S.colouring c p).1 = r ∧ legTime S.colouring c p (m p) u = s := by
    intro r s hs hrs
    obtain ⟨top, i, rfl, σ, hσ, rfl⟩ := hnear.1 r s hs hrs
    have h4 : fromEnd (q top i).isLeft (σ / m (q top i)) ∈ Icc (0 : ℝ) 1 :=
      fromEnd_mem _ ⟨div_nonneg hσ.1 (hm' _).1.le, div_le_one_of_le₀ hσ.2 (hm' _).1.le⟩
    refine ⟨q top i, _, h4, congrArg Prod.fst (hq top i), ?_⟩
    rw [legTime, fromEnd_fromEnd, mul_div_cancel₀ _ (hm' _).1.ne']
    exact congrArg (fun e => fromEnd e.2 σ) (hq top i)
  have hvert : ∀ p : Leg (legRow S.colouring c false) (legRow S.colouring c true),
      ∀ᶠ u in 𝓝[Icc 0 1] (level !p.isLeft),
        (viewCurve Θ S.colouring c (fun r s => γ r (t, s)) m p u).1 = 1 / 2 ∧
          (viewCurve Θ S.colouring c (fun r s => γ r (t, s)) m p u).2.1 =
            legPlace S.colouring c p ∧
          viewFrame Θ S.colouring c (fun r s => γ r (t, s)) (fun r s => ν r (t, s)) m a d p u =
            (1, 0, 0) := by
    intro p
    have hc : Continuous fun u => m p * fromEnd p.isLeft u :=
      continuous_const.mul (contDiff_fromEnd _).continuous
    have h4 : m p * fromEnd p.isLeft (level !p.isLeft) ∈ Ioo b' b := by
      rw [fromEnd_level_not, mul_one]
      exact hm p
    have hev := (hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h4)).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with u hu hu'
    have h5 : viewCurve Θ S.colouring c (fun r s => γ r (t, s)) m p =ᶠ[𝓝 u]
        viewCurve Θ S.colouring c S.strand m p :=
      hu.mono fun v hv => congrArg Θ (hmid p _ hv.1.le hv.2.le).1
    have h6 := hmid p _ hu.self_of_nhds.1.le hu.self_of_nhds.2.le
    obtain ⟨z, hz, e⟩ := hclosed p _ ⟨(mul_fromEnd_mem (hm' p) p.isLeft hu').1,
      mul_le_of_le_one_right (hm' p).1.le (fromEnd_mem _ hu').2⟩
    have h7 : viewFrame Θ S.colouring c (fun r s => γ r (t, s)) (fun r s => ν r (t, s)) m a d p u =
        viewFrame Θ S.colouring c S.strand S.framing m a d p u := by
      rw [viewFrame, viewFrame, h5.deriv_eq, legTime, h6.1, h6.2]
    rw [h5.self_of_nhds, h7, viewCurve, legTime, e, (hΘ.left _ ?_).self_of_nhds]
    · exact ⟨rfl, rfl, (had p u hu').2⟩
    · have h8 := legPlace_mem S.colouring c p
      exact ⟨⟨by norm_num, h8.1.le, hz.1⟩, by norm_num, h8.2.le, hz.2⟩
  exact ⟨H.isSurfaceCube, hΘ, hm', ha, hd, fun p u hu => (had p u hu).1, hmem.2, hup, hnear.2,
    hstrand, hstrand', hrest, hvert⟩

/-- **The parts of the diagrams in the cube deform into each other**, for small times. -/
theorem IsCouponCube.eventually_isDeformableTo
    (H : IsCouponCube S c (facePlace S.colouring c) ε b' b)
    {γ : Fin S.graph.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ : Fin S.graph.coupons → ℝ × ℝ × ℝ → M × ℝ} (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ T : SurfaceDiagram U A B, T.data = dataAt S.colouring γ ν κ t)
    (h0 : S.data = dataAt S.colouring γ ν κ 0)
    (hstill : ∀ r e top, (r, e) ∈ S.graph.legs c top → ∀ t s, b' ≤ |s - level e| →
      |s - level e| ≤ b → γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ E E' : Diagram (boundary (legRow S.colouring c false))
      (boundary (legRow S.colouring c true)), E.IsDeformableTo E' ∧
        S.figure.inside (ε '' Icc 0 1) = E.figure.push ε ∧
        (ofData _ (hS t)).figure.inside (ε '' Icc 0 1) = E'.figure.push ε := by
  obtain ⟨Θ, hΘ⟩ := exists_isCubeInverse H.isSurfaceCube
  obtain ⟨m, a, d, h⟩ := H.exists_isView hΘ
  obtain ⟨δ, hδ, hview⟩ := Metric.eventually_nhds_iff_ball.1 (h hs hS h0 hstill)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
  have ht' : ∀ τ ∈ Icc (0 : ℝ) 1, τ * t ∈ Metric.ball (0 : ℝ) δ := fun τ hτ => by
    rw [mem_ball_zero_iff, norm_mul, Real.norm_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg t) hτ.2).trans_lt (mem_ball_zero_iff.1 ht)
  have hv := hview 0 (Metric.mem_ball_self hδ)
  have hφ : ∀ p : Leg (legRow S.colouring c false) (legRow S.colouring c true),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1 * t, legTime S.colouring c p (m p) z.2) := fun p =>
    (contDiff_fst.mul contDiff_const).prodMk ((contDiff_legTime p (m p)).comp contDiff_snd)
  have hγ : ∀ p : Leg (legRow S.colouring c false) (legRow S.colouring c true),
      ContDiff ℝ ∞ fun z : ℝ × ℝ =>
        viewCurve Θ S.colouring c (fun r s => γ r (z.1 * t, s)) m p z.2 := fun p => by
    have h := hs.strand (legBase S.colouring c p).1
    rw [univ_prod_univ] at h
    exact contMDiff_iff_contDiff.1 ((hΘ.contMDiff.comp ((contMDiffOn_univ.1 h.1).prodMk
      (contDiffOn_univ.1 h.2).contMDiff)).comp (hφ p).contMDiff)
  have hν : ∀ p : Leg (legRow S.colouring c false) (legRow S.colouring c true),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => viewFrame Θ S.colouring c (fun r s => γ r (z.1 * t, s))
        (fun r s => ν r (z.1 * t, s)) m a d p z.2 := fun p => by
    have h := hs.strand (legBase S.colouring c p).1
    have h' := hs.framing (legBase S.colouring c p).1
    rw [univ_prod_univ] at h h'
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
        deriv (viewCurve Θ S.colouring c (fun r s => γ r (z.1 * t, s)) m p) z.2 := by
      simp only [← fderiv_apply_one_eq_deriv]
      exact (ContDiff.fderiv (f := fun z : ℝ × ℝ =>
        viewCurve Θ S.colouring c (fun r s => γ r (z.1 * t, s)) m p)
        ((hγ p).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
        (by simp)).clm_apply contDiff_const
    exact (((hv.contDiff_left p).comp contDiff_snd).smul (contDiff_pullDeriv hΘ.contMDiff
      ((contDiffOn_univ.1 h.2).comp (hφ p)) ((contMDiffOn_univ.1 h'.1).comp (hφ p).contMDiff)
      ((contDiffOn_univ.1 h'.2).comp (hφ p)))).add
        (((hv.contDiff_right p).comp contDiff_snd).smul h1)
  have hκ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => Θ (κ c (z.1 * t, z.2)) := by
    have h := hs.plaque c
    rw [univ_prod_univ] at h
    exact contMDiff_iff_contDiff.1 ((hΘ.contMDiff.comp ((contMDiffOn_univ.1 h.1).prodMk
      (contDiffOn_univ.1 h.2).contMDiff)).comp
        ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd).contMDiff)
  have h1 := IsPicture.isDeformableTo (fun p => (hγ p).contDiffOn) (fun p => (hν p).contDiffOn)
    hκ.contDiffOn (fun τ hτ => (hview _ (ht' τ hτ)).isPicture) (legsColour S.colouring c)
  refine ⟨_, _, h1, ?_, ?_⟩
  · refine Eq.trans ?_ (hview _ (ht' 0 (left_mem_Icc.2 zero_le_one))).figure_inside
    have h2 : S = ofData _ (hS (0 * t)) := data_injective (by rw [data_ofData, zero_mul, ← h0])
    exact congrArg (fun T : SurfaceDiagram U A B => T.figure.inside (ε '' Icc 0 1)) h2
  · refine Eq.trans ?_ (hview _ (ht' 1 (right_mem_Icc.2 zero_le_one))).figure_inside
    have h2 : ofData _ (hS t) = ofData _ (hS (1 * t)) :=
      data_injective (by rw [data_ofData, data_ofData, one_mul])
    exact congrArg (fun T : SurfaceDiagram U A B => T.figure.inside (ε '' Icc 0 1)) h2

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Moving one coupon.** Round a coupon `c` of a diagram `S` over a surface there are distances
`b' < b` with this property: let two smooth families of diagrams on the graph of `S` begin with `S`,
differ only by the coupon `c` and by its legs at distances less than `b'` from it, and stand still
in these legs at distances between `b'` and `b`. Then for small times the difference of their
diagrams vanishes in a cube. -/
theorem exists_isCubeRelation_of_coupon (hθ : TensorCat.IsRibbon θ) (S : SurfaceDiagram U A B)
    (c : Fin S.graph.coupons) :
    ∃ b' b : ℝ, 0 < b' ∧ b' < b ∧ b < 1 / 2 ∧
      ∀ (γ γ' : Fin S.graph.ribbons → ℝ × ℝ → M × ℝ)
        (ν ν' : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
        (κ κ' : Fin S.graph.coupons → ℝ × ℝ × ℝ → M × ℝ) (_ : IsSmoothFamily univ γ ν κ)
        (_ : IsSmoothFamily univ γ' ν' κ')
        (hS : ∀ p, ∃ T : SurfaceDiagram U A B, T.data = dataAt S.colouring γ ν κ p)
        (hS' : ∀ p, ∃ T : SurfaceDiagram U A B, T.data = dataAt S.colouring γ' ν' κ' p),
        S.data = dataAt S.colouring γ ν κ 0 → S.data = dataAt S.colouring γ' ν' κ' 0 →
        (∀ c' ≠ c, κ c' = κ' c') →
        (∀ r p s, (∀ e top, (r, e) ∈ S.graph.legs c top → b' ≤ |s - level e|) →
          γ r (p, s) = γ' r (p, s) ∧ ν r (p, s) = ν' r (p, s)) →
        (∀ r e top, (r, e) ∈ S.graph.legs c top → ∀ p s, b' ≤ |s - level e| →
          |s - level e| ≤ b → γ r (p, s) = γ r (0, s) ∧ ν r (p, s) = ν r (0, s)) →
        ∀ᶠ p in 𝓝 (0 : ℝ),
          SurfaceDiagram.IsCubeRelation k θ ![1, -1] ![ofData _ (hS p), ofData _ (hS' p)] := by
  obtain ⟨ε, b', b, H⟩ := exists_isCouponCube S c (x := facePlace S.colouring c)
    (fun top i j hij => strictMono_rowY _ hij) fun top i => rowY_mem _ _
  refine ⟨b', b, H.pos, H.lt, H.lt_half, ?_⟩
  intro γ γ' ν ν' κ κ' hs hs' hS hS' h0 h0' hκ hγ hstill
  have hstill' : ∀ r e top, (r, e) ∈ S.graph.legs c top → ∀ p s, b' ≤ |s - level e| →
      |s - level e| ≤ b → γ' r (p, s) = γ' r (0, s) ∧ ν' r (p, s) = ν' r (0, s) := by
    intro r e top h p s h1 h2
    have h3 : ∀ e' top', (r, e') ∈ S.graph.legs c top' → b' ≤ |s - level e'| := fun e' top' _ => by
      by_cases h4 : e' = e
      · rwa [h4]
      · have h5 : |level e' - level e| = 1 := by
          rw [Bool.eq_not_of_ne h4]
          cases e <;> simp [level]
        have h6 := abs_sub_le (level e') s (level e)
        rw [h5, abs_sub_comm] at h6
        linarith [H.lt, H.lt_half]
    have h4 := hγ r p s h3
    have h5 := hγ r 0 s h3
    have h6 := hstill r e top h p s h1 h2
    exact ⟨h4.1.symm.trans (h6.1.trans h5.1), h4.2.symm.trans (h6.2.trans h5.2)⟩
  filter_upwards [H.eventually_isDeformableTo hs hS h0 hstill,
    H.eventually_isDeformableTo hs' hS' h0' hstill',
    H.eventually_outside_eq (fun top i => rowY_mem _ _) hs hs' hS hS' h0 h0' hκ hγ]
    with p ⟨E, F, h1, h2, h3⟩ ⟨E', F', h1', h2', h3'⟩ hout
  have h4 : E.figure = E'.figure := figure_eq_of_push_eq H.isSurfaceCube (h2.symm.trans h2')
  exact FurtherNotions.RibbonCube.isCubeRelation_of_isDeformableTo k hθ H.isSurfaceCube
    ((h1.symm.trans (Diagram.isDeformableTo_of_figure_eq h4)).trans h1') h3 h3' hout

end

end FurtherNotions.CouponCube

end
