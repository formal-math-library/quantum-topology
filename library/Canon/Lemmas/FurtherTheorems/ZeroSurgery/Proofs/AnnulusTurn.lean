/-
A map to the circle on an annulus, made to turn with the height.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CoreBand
import Mathlib.Topology.Homotopy.Lifting

/-!
# Turning a map on the annulus about the filled suture

A map of a filling that is minus one near the two discs, and does not wind between them along the
annulus about the filled suture, is multiplied by the exponential of a smooth function supported on
the annulus to one that is minus one there.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_annulusTurn`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

open scoped unitInterval in
/-- A map of an annulus to the circle that is one at both ends is the exponential of a function that
is zero at one end and a whole number at the other. -/
theorem exists_annulusLift {h : Circle × ℝ → Circle} (hc : ContinuousOn h (univ ×ˢ Icc (-1) 1))
    (h0 : ∀ z, h (z, -1) = 1) (h1 : ∀ z, h (z, 1) = 1) :
    ∃ (L : Circle × ℝ → ℝ) (m : ℤ), ContinuousOn L (univ ×ˢ Icc (-1) 1) ∧
      (∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, Circle.exp (2 * π * L (z, t)) = h (z, t)) ∧
      (∀ z, L (z, -1) = 0) ∧ ∀ z, L (z, 1) = m := by
  have hm (s : I) : 2 * (s : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  let H : C(I × Circle, Circle) := ⟨fun p => h (p.2, 2 * p.1 - 1),
    hc.comp_continuous (by fun_prop) fun p => ⟨trivial, hm p.1⟩⟩
  have hH (z) : H (0, z) = Circle.exp ((0 : C(Circle, ℝ)) z) := by
    show h (z, 2 * ((0 : I) : ℝ) - 1) = _
    rw [show 2 * ((0 : I) : ℝ) - 1 = -1 by norm_num, h0]
    simp
  set G := Circle.isCoveringMap_exp.liftHomotopy H 0 hH
  have hG (p) : Circle.exp (G p) = H p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 hH) p
  have hG0 (z) : G (0, z) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero H 0 hH z
  have hint (z) : ∃ n : ℤ, G (1, z) / (2 * π) = n := by
    have h2 : Circle.exp (G (1, z)) = 1 := by
      rw [hG]
      show h (z, 2 * ((1 : I) : ℝ) - 1) = 1
      rw [show 2 * ((1 : I) : ℝ) - 1 = 1 by norm_num, h1]
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h2
    exact ⟨n, by rw [hn]; field_simp⟩
  obtain ⟨m, hm1⟩ := hint 1
  set p : ℝ → I := fun t => projIcc 0 1 zero_le_one ((t + 1) / 2)
  refine ⟨fun q => G (p q.2, q.1) / (2 * π), m, ?_, fun z t ht => ?_, fun z => ?_, fun z => ?_⟩
  · exact (((G.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_fst)
      ).div_const _)).continuousOn
  · have hpt : ((p t : I) : ℝ) = (t + 1) / 2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    show Circle.exp (2 * π * (G (p t, z) / (2 * π))) = h (z, t)
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hG]
    show h (z, 2 * (p t : ℝ) - 1) = _
    rw [hpt]
    ring_nf
  · show G (p (-1), z) / (2 * π) = 0
    rw [show p (-1) = 0 by simp [p], hG0, zero_div]
  · show G (p 1, z) / (2 * π) = m
    rw [show p 1 = 1 by simp [p], ← hm1]
    exact eq_of_isPreconnected_of_int isPreconnected_univ
      (((G.continuous.comp (by fun_prop)).div_const _).continuousOn
        (f := fun z => G (1, z) / (2 * π)))
      (fun z _ => hint z) (mem_univ z) (mem_univ 1)

/-- A continuous function whose exponential is smooth agrees near each point with a smooth
function. -/
theorem exists_contMDiffOn_eqOn_of_exp {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {F : N → ℂ} {O E : Set N} (hO : IsOpen O)
    (hF : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ F O) {w : N → ℝ} {x : N} (hx : x ∈ O) (hxE : x ∈ E)
    (hw : ContinuousWithinAt w E x)
    (he : ∀ y ∈ O ∩ E, (Circle.exp (2 * π * w y) : ℂ) = F y) :
    ∃ U ∈ 𝓝 x, ∃ g : N → ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U ∧ EqOn g w (U ∩ E) := by
  have hFx : F x ≠ 0 := he x ⟨hx, hxE⟩ ▸ Circle.coe_ne_zero _
  set q : N → ℂ := fun y => F y / F x
  have hq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ q O := by
    have : ContDiff ℝ ∞ fun z : ℂ => z / F x := contDiff_id.div_const _
    exact this.contMDiff.comp_contMDiffOn hF
  set V := O ∩ q ⁻¹' Complex.slitPlane
  have hV : IsOpen V := hq.continuousOn.isOpen_inter_preimage hO Complex.isOpen_slitPlane
  have hxV : x ∈ V := ⟨hx, by
    show F x / F x ∈ Complex.slitPlane
    rw [div_self hFx]
    exact Complex.one_mem_slitPlane⟩
  obtain ⟨T, hT, hTw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hw.preimage_mem_nhdsWithin (Metric.ball_mem_nhds (w x) (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨V ∩ T, inter_mem (hV.mem_nhds hxV) hT,
    fun y => w x + (Complex.log (q y)).im / (2 * π), ?_, fun y hy => ?_⟩
  · have hlog : ContDiffOn ℝ ∞ (fun z : ℂ => w x + (Complex.log z).im / (2 * π))
        Complex.slitPlane := fun z hz =>
      (contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp z
        ((Complex.contDiffAt_log hz).restrict_scalars ℝ)).div_const _)).contDiffWithinAt
    exact hlog.contMDiffOn.comp (hq.mono fun y hy => hy.1.1) fun y hy => hy.1.2
  · have hd : |w y - w x| < 1 / 2 := by simpa [Real.dist_eq] using hTw ⟨hy.1.2, hy.2⟩
    have h1 : q y = Complex.exp ((2 * π * (w y - w x) : ℝ) * Complex.I) := by
      show F y / F x = _
      rw [← he y ⟨hy.1.1.1, hy.2⟩, ← he x ⟨hx, hxE⟩, ← Circle.coe_div, ← Circle.exp_sub,
        Circle.coe_exp, mul_sub]
    have h2 := abs_lt.1 hd
    show w x + (Complex.log (q y)).im / (2 * π) = w y
    rw [h1, Complex.log_exp (by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      nlinarith [Real.pi_pos]) (by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      nlinarith [Real.pi_pos])]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    field_simp
    ring

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}
  {α : M → ℂ}

/-- On the annulus a map that is minus one on the two discs and does not wind from one to the other
is minus the inverse of the exponential of a function that is zero at both ends. -/
theorem exists_lift_annulus (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f)
    (hα : ContinuousOn α Q.side) (hα1 : ∀ x ∈ Q.side, ‖α x‖ = 1)
    (hcap : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, α (f b w) = -1) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc (-1) 1))
    (hθα : ∀ t ∈ Icc (-1 : ℝ) 1, (Circle.exp (θ t) : ℂ) = α (ι (c (1, t))))
    (hθe : θ (-1) = θ 1) :
    ∃ L : Circle × ℝ → ℝ, ContinuousOn L (univ ×ˢ Icc (-1) 1) ∧
      (∀ z, ∀ t ∈ Icc (-1 : ℝ) 1,
        α (ι (c (z, t))) * (Circle.exp (2 * π * L (z, t)) : ℂ) = -1) ∧
      ∀ z b, L (z, Piece.sideSign b) = 0 := by
  classical
  obtain ⟨U, -, hPU, -, hιs, -⟩ := hQ.exists_nhds
  have hI : (univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ)) ⊆ univ ×ˢ Icc (-2) 2 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
  have hside (p) (hp : p ∈ (univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ))) : c p ∈ P.side :=
    Piece.edge_subset_side (hc.mapsTo (hI hp))
  have hn (p) (hp : p ∈ (univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ))) : ‖α (ι (c p))‖ = 1 :=
    hα1 _ (hQ.subset ⟨_, hside p hp, rfl⟩)
  set h : Circle × ℝ → Circle := fun p => if hp : ‖α (ι (c p))‖ = 1 then
    ⟨-starRingEnd ℂ (α (ι (c p))),
      mem_sphere_zero_iff_norm.2 (by rw [norm_neg, RCLike.norm_conj, hp])⟩
    else 1
  have hh (p) (hp : p ∈ (univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ))) :
      (h p : ℂ) = -starRingEnd ℂ (α (ι (c p))) := by
    exact congrArg ((↑) : Circle → ℂ) (dif_pos (hn p hp))
  have hend (z) (b) : h (z, Piece.sideSign b) = 1 := Subtype.ext <| by
    obtain ⟨w, hw, hwx⟩ := (hc.rim_cap b).ge ⟨_, ⟨(z, Piece.sideSign b), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
    refine (hh _ ⟨trivial, Piece.sideSign_mem b⟩).trans ?_
    rw [← hwx, hcap b w (sphere_subset_closedBall hw)]
    simp
  have hcon : ContinuousOn h (univ ×ˢ Icc (-1) 1) :=
    IsInducing.subtypeVal.continuousOn_iff.2 <| ((Complex.continuous_conj.comp_continuousOn
      (hα.comp ((hιs.continuousOn.mono hPU).comp (hc.continuousOn.mono hI) hside)
        fun p hp => hQ.subset ⟨_, hside p hp, rfl⟩)).neg).congr hh
  obtain ⟨L, m, hL, hLh, h0, h1⟩ := exists_annulusLift hcon (fun z => hend z false)
    fun z => hend z true
  have hL1 (z) (t) (ht : t ∈ Icc (-1 : ℝ) 1) :
      α (ι (c (z, t))) * (Circle.exp (2 * π * L (z, t)) : ℂ) = -1 := by
    rw [hLh z t ht, hh _ ⟨trivial, ht⟩, mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hn _ ⟨trivial, ht⟩]
    simp
  refine ⟨L, hL, hL1, fun z b => ?_⟩
  -- the two lifts differ by a constant
  have hconst := eq_of_isPreconnected_of_int (S := Icc (-1 : ℝ) 1)
    (f := fun t => (θ t - π) / (2 * π) + L (1, t)) isPreconnected_Icc
    (((hθ.sub continuousOn_const).div_const _).add
      (hL.comp (by fun_prop) fun t ht => ⟨trivial, ht⟩)) (fun t ht => by
        have h2 := hL1 1 t ht
        rw [← hθα t ht, ← Circle.coe_mul, ← Circle.exp_add] at h2
        have h3 : Circle.exp (θ t + 2 * π * L (1, t)) = Circle.exp π :=
          Subtype.ext (h2.trans (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]))
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h3
        exact ⟨n, by field_simp; linear_combination hn⟩)
    (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
  simp only [h0, h1, hθe, add_right_inj] at hconst
  cases b
  exacts [h0 z, (h1 z).trans hconst.symm]

/-- A map that is minus one near the two discs and does not wind from one to the other is, times the
exponential of a smooth function that is zero on the core, minus one on the annulus. -/
theorem exists_annulusTurn [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f) (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ α)
    (hα1 : ∀ x ∈ Q.side, ‖α x‖ = 1)
    (hcap : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ᶠ x in 𝓝 (f b w), α x = -1) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc (-1) 1))
    (hθα : ∀ t ∈ Icc (-1 : ℝ) 1, (Circle.exp (θ t) : ℂ) = α (ι (c (1, t))))
    (hθe : θ (-1) = θ 1) :
    ∃ W : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W ∧ (∀ y ∈ coreEdge P c, W y = 0) ∧
      ∀ y ∈ P.edge, α (ι y) * (Circle.exp (2 * π * W y) : ℂ) = edgeMap ι c α y := by
  classical
  obtain ⟨L, hL, hLα, hL0⟩ := exists_lift_annulus hQ hc hα.continuous.continuousOn hα1
    (fun b w hw => (hcap b w hw).self_of_nhds) hθ hθα hθe
  have hI : (univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ)) ⊆ univ ×ˢ Icc (-2) 2 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨U, hU, hPU, -, hιs, -⟩ := hQ.exists_nhds
  have hci := hc.injOn.mono hI
  have hcK : IsCompact (univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ)) := isCompact_univ.prod isCompact_Icc
  set A := c '' (univ ×ˢ Icc (-1) 1)
  have hA : IsClosed A := (hcK.image_of_continuousOn (hc.continuousOn.mono hI)).isClosed
  set κ := invFunOn c (univ ×ˢ Icc (-1) 1)
  have hκ : ContinuousOn κ A := continuousOn_invFunOn hcK (hc.continuousOn.mono hI) hci
  set w : N → ℝ := fun y => if y ∈ A then L (κ y) else 0
  have hwc (z) (t) (ht : t ∈ Icc (-1 : ℝ) 1) : w (c (z, t)) = L (z, t) := by
    simp only [w, if_pos (show c (z, t) ∈ A from ⟨_, mk_mem_prod trivial ht, rfl⟩)]
    rw [show κ (c (z, t)) = (z, t) from hci.leftInvOn_invFunOn (mk_mem_prod trivial ht)]
  have hend (y) (hy : y ∈ coreEdge P c) (hyA : y ∈ A) :
      ∃ z b, c (z, Piece.sideSign b) = y := by
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hyA
    rcases ht.1.eq_or_lt with h | h
    · exact ⟨z, false, by rw [Piece.sideSign, h]⟩
    · refine ⟨z, true, ?_⟩
      rw [Piece.sideSign, ← ht.2.antisymm (not_lt.1 fun h' => hy.2 ⟨_, ⟨trivial, h, h'⟩, rfl⟩)]
  have hw0 (y) (hy : y ∈ coreEdge P c) : w y = 0 := by
    by_cases hyA : y ∈ A
    · obtain ⟨z, b, rfl⟩ := hend y hy hyA
      rw [hwc z _ (Piece.sideSign_mem b), hL0]
    · exact if_neg hyA
  have hcov : P.edge ⊆ coreEdge P c ∪ A := fun y hy => (mem_coreEdge_or hy).imp id
    fun ⟨z, t, ht, hzt⟩ => ⟨_, ⟨trivial, Ioo_subset_Icc_self ht⟩, hzt⟩
  have hwE : ContinuousOn w P.edge := by
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      hc.isCompact_coreEdge.isClosed hA) hcov
    · exact continuousOn_const.congr hw0
    · exact (hL.comp hκ fun y hy => invFunOn_mem hy).congr fun y hy => if_pos hy
  have hexp (y) (hy : y ∈ A) :
      (Circle.exp (2 * π * w y) : ℂ) = -starRingEnd ℂ (α (ι y)) := by
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hy
    have h1 := hLα z t ht
    have h2 : ‖α (ι (c (z, t)))‖ = 1 := by
      have := congrArg norm h1
      rwa [norm_mul, Circle.norm_coe, mul_one, norm_neg, norm_one] at this
    have h4 : starRingEnd ℂ (α (ι (c (z, t)))) * α (ι (c (z, t))) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
      simp
    calc _ = starRingEnd ℂ (α (ι (c (z, t)))) * α (ι (c (z, t))) *
          (Circle.exp (2 * π * L (z, t)) : ℂ) := by rw [h4, one_mul, hwc z t ht]
      _ = _ := by rw [mul_assoc, h1, mul_neg_one]
  suffices hloc : ∀ x ∈ P.edge, ∃ U ∈ 𝓝 x, ∃ g : N → ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U ∧
      EqOn g w (U ∩ P.edge) by
    obtain ⟨W, hW, hWw⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡 3)
      P.isCompact_edge.isClosed hloc
    refine ⟨W, hW, fun y hy => (hWw hy.1).trans (hw0 y hy), fun y hy => ?_⟩
    rw [hWw hy]
    rcases mem_coreEdge_or (c := c) hy with h | ⟨z, t, ht, rfl⟩
    · rw [hw0 y h, edgeMap_of_mem h]
      simp
    · rw [hwc z t (Ioo_subset_Icc_self ht), hLα z t (Ioo_subset_Icc_self ht), edgeMap_annulus ht]
  intro x hx
  rcases mem_coreEdge_or (c := c) hx with h | ⟨z, t, ht, rfl⟩
  · have h1 : ∀ᶠ y in 𝓝 x, (Circle.exp (2 * π * w y) : ℂ) = 1 := by
      by_cases hxA : x ∈ A
      · obtain ⟨z, b, rfl⟩ := hend x h hxA
        obtain ⟨v, hv, hvz⟩ :=
          (hc.rim_cap b).ge ⟨_, ⟨(z, Piece.sideSign b), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
        have h2 := hcap b v (sphere_subset_closedBall hv)
        rw [hvz] at h2
        filter_upwards [(hιs.continuousOn.continuousAt
          (hU.mem_nhds (hPU (Piece.edge_subset_side hx)))).eventually h2] with y hy
        by_cases hyA : y ∈ A
        · rw [hexp y hyA, hy]
          simp
        · simp [w, if_neg hyA]
      · filter_upwards [hA.isOpen_compl.mem_nhds hxA] with y hy
        simp [w, if_neg hy]
    obtain ⟨O, hO1, hO, hxO⟩ := mem_nhds_iff.1 h1
    exact exists_contMDiffOn_eqOn_of_exp hO contMDiffOn_const hxO hx (hwE x hx)
      fun y hy => hO1 hy.1
  · obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hc.isOpen_annulus
    have hOA (y) (hy : y ∈ P.edge) : y ∈ O ↔ y ∈ c '' (univ ×ˢ Ioo (-1) 1) :=
      Set.ext_iff.1 hOeq ⟨y, hy⟩
    exact exists_contMDiffOn_eqOn_of_exp (hU.inter hO)
      (((Complex.conjCLE.contDiff.neg.contMDiff.comp hα).comp_contMDiffOn hιs).mono
        inter_subset_left)
      ⟨hPU (Piece.edge_subset_side hx), (hOA _ hx).2 ⟨_, ⟨trivial, ht⟩, rfl⟩⟩ hx (hwE _ hx)
      fun y hy => hexp y (image_mono (prod_mono_right Ioo_subset_Icc_self) ((hOA y hy.2).1 hy.1.2))

end FurtherTheorems.ZeroSurgery
