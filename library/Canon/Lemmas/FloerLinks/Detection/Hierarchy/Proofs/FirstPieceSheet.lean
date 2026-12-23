/-
Lemmas only: the step sheet of the exterior of a link, made a product near the edge.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.StepSheet
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceSqueeze
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceTaut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.MovedSheet
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting

/-!
# The step sheet of the exterior of a link

The exterior being taut, the class of a sheet which is the angle on the edge holds a step sheet
with the same values on the edge: one of greatest Euler characteristic.  Squeezed in the tubes
along a path of sheets it is again the angle of the discs near the edge, and is still a step sheet.

## Main results

* `FloerLinks.Detection.IsLinkExterior.exists_isLinkExterior_of_isStepSheet`
* `FloerLinks.Detection.IsLinkExterior.exists_isLinkExterior_isStepSheet`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real unitInterval

namespace FloerLinks.Detection.IsLinkExterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ ψ : SphereThree → ℂ}

/-- A point of a tube is in the exterior exactly outside the open unit tube. -/
theorem tube_mem_side_iff (hX : IsLinkExterior L τ E φ) {i : Fin n} {p : Circle × ℂ} :
    τ i p ∈ E.side ↔ 1 ≤ ‖p.2‖ := by
  rw [hX.side_eq, mem_compl_iff, mem_iUnion]
  constructor
  · exact fun h => not_lt.1 fun hp => h ⟨i, p, ⟨trivial, mem_ball_zero_iff.2 hp⟩, rfl⟩
  · rintro h ⟨j, q, ⟨-, hq⟩, he⟩
    obtain ⟨rfl, rfl⟩ := hX.tube_eq_iff.1 he
    exact (mem_ball_zero_iff.1 hq).not_ge h

/-- The exterior has a step sheet with the sheet's values on the edge. -/
theorem exists_isStepSheet (hX : IsLinkExterior L τ E φ)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) :
    ∃ ψ, E.IsSheet ψ ∧ E.IsStepSheet ψ ∧ EqOn ψ φ E.edge := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hband : {x | E.height x = 0 ∧ |E.sign x| ≤ (1 : ℝ)} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => by
      have h : |E.sign x| ≤ 1 := hx.2
      norm_num [hX.sign_eq] at h
  have hs : E.IsStraight φ 1 := by
    refine ⟨one_pos, le_rfl, ∅, fun p => p.1, isOpen_empty, hX.sutures_eq.le, ?_, ?_, ?_⟩
    · exact fun p hp => absurd hp.1 (notMem_empty p.1)
    · rw [hX.sutures_eq, hband, empty_prod]
      exact bijOn_empty _
    · exact fun x hx => absurd hx (by simp [hX.sutures_eq])
  have ho : E.IsSideChoice 1 fun _ => 0 :=
    ⟨contMDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ => Or.inl (Eventually.of_forall fun _ => rfl)⟩
  have hedge : ∀ {k ψ}, E.IsShifted φ 1 (fun _ => 0) k ψ → EqOn ψ φ E.edge := fun h x hx =>
    h.eq_of_notMem_band zero_le_one hx (by norm_num [hX.sign_eq])
  obtain ⟨φ₁, k, ψ, -, -, ⟨χ, -, hχs, hχe⟩, hψ, hstep⟩ :=
    Piece.exists_isStepSheet_of_isTaut hN (hX.isTaut hW) hX.isSheet hs ho 0
      fun k _ χ _ hχ => hX.not_hasTrivialCircle (hedge hχ)
  exact ⟨ψ, hψ.isSheet, hstep, fun x hx => (hχe hx).trans (hedge hχs hx)⟩

/-- The displacement of a sheet by the squeeze in a tube. -/
private def squeezeShift (τ : Circle × ℂ → SphereThree) (ψ : SphereThree → ℂ) (u : ℝ)
    (p : Circle × ℂ) : ℂ :=
  ψ (τ (p.1, squeeze 1 u p.2)) - ψ (τ p)

/-- A sheet squeezed in the tubes. -/
private def squeezed (τ : Fin n → Circle × ℂ → SphereThree) (ψ : SphereThree → ℂ) (u : ℝ)
    (x : SphereThree) : ℂ :=
  ψ x + ∑ i, extend (τ i) (squeezeShift (τ i) ψ u) 0 x

private theorem squeezed_tube (hX : IsLinkExterior L τ E φ) (ψ : SphereThree → ℂ) (u : ℝ)
    (i : Fin n) (p : Circle × ℂ) :
    squeezed τ ψ u (τ i p) = ψ (τ i (p.1, squeeze 1 u p.2)) := by
  rw [squeezed, Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h),
    (hX.isOpenEmbedding i).injective.extend_apply, squeezeShift, add_sub_cancel]
  exact extend_apply' _ _ _ fun ⟨q, hq⟩ => hj (hX.tube_eq_iff.1 hq).1

private theorem squeezed_eq_self (hX : IsLinkExterior L τ E φ) (ψ : SphereThree → ℂ) (u : ℝ)
    {x : SphereThree} (hx : ∀ i, x ∉ τ i '' (univ ×ˢ closedBall 0 3)) :
    squeezed τ ψ u x = ψ x := by
  by_cases h : ∃ i, x ∈ range (τ i)
  · obtain ⟨i, p, rfl⟩ := h
    have hp : 3 ≤ ‖p.2‖ := le_of_lt <| not_le.1 fun hle =>
      hx i ⟨p, ⟨trivial, mem_closedBall_zero_iff.2 hle⟩, rfl⟩
    rw [squeezed_tube hX, squeeze_of_outside one_pos u (by linarith)]
  · have h0 : ∀ i, extend (τ i) (squeezeShift (τ i) ψ u) 0 x = 0 := fun i =>
      extend_apply' _ _ _ fun ⟨q, hq⟩ => h ⟨i, q, hq⟩
    rw [squeezed, Finset.sum_eq_zero fun i _ => h0 i, add_zero]

private theorem squeezed_zero (hX : IsLinkExterior L τ E φ) (ψ : SphereThree → ℂ) :
    squeezed τ ψ 0 = ψ := funext fun x => by
  by_cases h : ∃ i, x ∈ range (τ i)
  · obtain ⟨i, p, rfl⟩ := h
    rw [squeezed_tube hX, squeeze_zero]
  · exact squeezed_eq_self hX ψ 0 fun i hi => h ⟨i, image_subset_range _ _ hi⟩

private theorem isClosed_tubes (hX : IsLinkExterior L τ E φ) :
    IsClosed (⋃ i, τ i '' (univ ×ˢ closedBall 0 3)) :=
  (isCompact_iUnion fun i => (isCompact_univ.prod (isCompact_closedBall _ _)).image
    (hX.isOpenEmbedding i).continuous).isClosed

private theorem contMDiff_squeezed (hX : IsLinkExterior L τ E φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × SphereThree => squeezed τ ψ p.1 p.2 := by
  rintro ⟨u, x⟩
  by_cases hx : x ∈ ⋃ i, τ i '' (univ ×ˢ closedBall 0 3)
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
    have hl := hX.isLocalDiffeomorph i p
    have hsq : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × ℂ => squeeze 1 q.1 q.2 := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_squeeze 1).contMDiff
    have hcomp : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × (Circle × ℂ) => ψ (τ i (q.2.1, squeeze 1 q.1 q.2.2)) :=
      hψ.comp ((hX.isLocalDiffeomorph i).contMDiff.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
        (hsq.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))))
    have hi : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
        (fun q : ℝ × SphereThree => (q.1, hl.localInverse q.2)) (u, τ i p) :=
      contMDiffAt_fst.prodMk (hl.localInverse_contMDiffAt.comp (u, τ i p) contMDiffAt_snd)
    refine ((hcomp.contMDiffAt.comp _ hi)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hl.localInverse_eventuallyEq_right] with q hq
    exact (congrArg (squeezed τ ψ q.1) hq).symm.trans (squeezed_tube hX ψ q.1 i _)
  · refine (hψ.contMDiffAt.comp _ contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds ((isClosed_tubes hX).isOpen_compl.mem_nhds
      (show x ∈ (⋃ i, τ i '' (univ ×ˢ closedBall 0 3))ᶜ from hx))] with q hq
    exact squeezed_eq_self hX ψ q.1 fun i hi => hq (mem_iUnion.2 ⟨i, hi⟩)

/-- Outside the tubes a squeezed sheet is the sheet; inside it is read through the squeeze. -/
private theorem exists_tube_or_eventuallyEq (hX : IsLinkExterior L τ E φ) (ψ : SphereThree → ℂ)
    (u : ℝ) (x : SphereThree) :
    (∃ i z w, τ i (z, w) = x) ∨ squeezed τ ψ u =ᶠ[𝓝 x] ψ := by
  by_cases hx : x ∈ ⋃ i, τ i '' (univ ×ˢ closedBall 0 3)
  · obtain ⟨i, ⟨z, w⟩, -, h⟩ := mem_iUnion.1 hx
    exact Or.inl ⟨i, z, w, h⟩
  · right
    filter_upwards [(isClosed_tubes hX).isOpen_compl.mem_nhds hx] with y hy
    exact squeezed_eq_self hX ψ u fun i hi => hy (mem_iUnion.2 ⟨i, hi⟩)

/-- A derivative in a disc of a tube is one on the sphere. -/
private theorem mfderiv_disc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hX : IsLinkExterior L τ E φ) {g : SphereThree → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g)
    (i : Fin n) (z : Circle) (w : ℂ) :
    ∃ A : ℂ →L[ℝ] V, HasFDerivAt (fun v => g (τ i (z, v))) A w ∧
      range A ⊆ range (mfderiv (𝓡 3) 𝓘(ℝ, V) g (τ i (z, w))) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => τ i (z, v)) w :=
    ((hX.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp)).comp w
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hgd := hg.mdifferentiableAt (by simp) (x := τ i (z, w))
  have hD : DifferentiableAt ℝ (fun v => g (τ i (z, v))) w := (hgd.comp w hd).differentiableAt
  refine ⟨_, hD.hasFDerivAt, ?_⟩
  rintro _ ⟨v, rfl⟩
  have h := mfderiv_comp w hgd hd
  rw [mfderiv_eq_fderiv] at h
  exact ⟨_, (congrArg (fun T => T v) h).symm⟩

/-- Where the value is the angle round a whole circle of a disc, the imaginary part grows along
it. -/
private theorem hasDerivAt_im_angle {g : ℂ → ℂ} {w : ℂ}
    (hang : ∀ v : ℂ, ‖v‖ = ‖w‖ → g v = v / (‖v‖ : ℂ)) (h1 : g w = 1) :
    HasDerivAt (fun t : ℝ => (g ((Circle.exp t : ℂ) * w)).im) 1 0 := by
  have h : (fun t : ℝ => (g ((Circle.exp t : ℂ) * w)).im) = Real.sin := funext fun t => by
    have hn : ‖(Circle.exp t : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    rw [hang w rfl] at h1
    rw [hang _ hn, hn, mul_div_assoc, h1, mul_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [h]
  simpa using Real.hasDerivAt_sin 0

private theorem hasDerivAt_circle_mul (w : ℂ) :
    HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ) * w) (Complex.I * w) 0 := by
  have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const w
  simpa [Circle.coe_exp] using this

/-- A smooth map which is the angle on a torus of the edge is transverse to the edge where it is
one there. -/
private theorem transverse_of_angle (hX : IsLinkExterior L τ E φ) {g : SphereThree → ℂ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (i : Fin n) (z : Circle)
    (hang : ∀ v : ℂ, ‖v‖ = 1 → g (τ i (z, v)) = v / (‖v‖ : ℂ)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, (g y).im)) (τ i (z, 1))) := by
  obtain ⟨A, hA, hAr⟩ := mfderiv_disc hX
    (E.isCompactSide.contMDiff.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp hg)) i z 1
  have hheight : ∀ v : ℂ, ‖v‖ < 2 → E.height (τ i (z, v)) = ‖v‖ ^ 2 - 1 := hX.height_tube i z
  have hrad : (A 1).1 = 2 := by
    have hl : HasDerivAt (fun t : ℝ => E.height (τ i (z, (t : ℂ)))) (A 1).1 1 := by
      have := hA.comp_hasDerivAt_of_eq (1 : ℝ) (hasDerivAt_id (1 : ℝ)).ofReal_comp (by simp)
      exact this.fst
    refine hl.unique ?_
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) 2 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).sub_const 1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 2 by norm_num)] with t ht
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    rw [hheight _ (hn.symm ▸ ht.2), hn]
  have hang' : A Complex.I = (0, 1) := by
    have hl : HasDerivAt (fun t : ℝ => (E.height (τ i (z, (Circle.exp t : ℂ))),
        (g (τ i (z, (Circle.exp t : ℂ)))).im)) (A Complex.I) 0 := by
      have := hA.comp_hasDerivAt_of_eq (0 : ℝ) (by simpa using hasDerivAt_circle_mul 1) (by simp)
      exact this
    refine hl.unique (HasDerivAt.prodMk ?_ ?_)
    · rw [show (fun t : ℝ => E.height (τ i (z, (Circle.exp t : ℂ)))) = fun _ => (0 : ℝ) from
        funext fun t => by rw [hheight _ (by simp), Circle.norm_coe]; norm_num]
      exact hasDerivAt_const _ _
    · have := hasDerivAt_im_angle (g := fun v => g (τ i (z, v))) (w := 1)
        (fun v hv => hang v (by simpa using hv)) (by rw [hang 1 (by simp)]; simp)
      simpa using this
  intro b
  obtain ⟨c, hc⟩ := hAr (mem_range_self
    ((b.1 / 2) • (1 : ℂ) + (b.2 - b.1 / 2 * (A 1).2) • Complex.I))
  refine ⟨c, hc.trans ?_⟩
  rw [map_add, map_smul, map_smul, hang']
  refine Prod.ext ?_ ?_
  · show b.1 / 2 * (A 1).1 + _ * 0 = b.1
    rw [hrad]
    ring
  · show b.1 / 2 * (A 1).2 + _ * 1 = b.2
    ring

private theorem isSheet_squeezed (hX : IsLinkExterior L τ E φ) (hψ : E.IsSheet ψ)
    (he : EqOn ψ φ E.edge) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : E.IsSheet (squeezed τ ψ u) := by
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (squeezed τ ψ u) :=
    (contMDiff_squeezed hX hψ.contMDiff).comp (contMDiff_const.prodMk contMDiff_id)
  have hside : ∀ {i z w}, τ i (z, w) ∈ E.side → τ i (z, squeeze 1 u w) ∈ E.side := fun h =>
    hX.tube_mem_side_iff.2 (norm_squeeze_mem_Icc hu (hX.tube_mem_side_iff.1 h)).1
  have hfix : ∀ w : ℂ, ‖w‖ = 1 → squeeze 1 u w = w := fun w hw => by
    have h := squeezeRadius_mem_Icc (a := 1) hu (le_refl (1 : ℝ))
    rw [squeeze, hw, le_antisymm h.2 h.1, div_one, one_smul]
  have hang : ∀ i z, ∀ v : ℂ, ‖v‖ = 1 → squeezed τ ψ u (τ i (z, v)) = v / (‖v‖ : ℂ) :=
    fun i z v hv => by
      rw [squeezed_tube hX, hfix v hv,
        he (hX.torus_subset_edge i ⟨(z, v), ⟨trivial, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩),
        hX.angle_tube i z v (by linarith) (by linarith)]
  have hedge : EqOn (squeezed τ ψ u) φ E.edge := fun x hx => by
    rw [hX.edge_eq] at hx
    obtain ⟨i, ⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hx
    rw [mem_sphere_zero_iff_norm] at hv
    rw [hang i z v hv, hX.angle_tube i z v (by linarith) (by linarith)]
  refine ⟨hsm, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x _ hs => ?_,
    fun x hx => ?_⟩
  · rcases exists_tube_or_eventuallyEq hX ψ u x with ⟨i, z, w, rfl⟩ | h
    · rw [squeezed_tube hX]
      exact hψ.norm_eq_one _ (hside hx)
    · rw [h.eq_of_nhds]
      exact hψ.norm_eq_one x hx
  · rcases exists_tube_or_eventuallyEq hX ψ u x with ⟨i, z, w, rfl⟩ | h
    swap
    · rw [(show (fun y => (squeezed τ ψ u y).im) =ᶠ[𝓝 x] fun y => (ψ y).im from
        h.fun_comp Complex.im).mfderiv_eq]
      exact hψ.regular x hx (h.eq_of_nhds ▸ h1)
    have hw : 1 ≤ ‖w‖ := hX.tube_mem_side_iff.1 hx
    intro h0
    by_cases hc : u < 1 ∨ 1 + 1 < ‖w‖
    · set q : Circle × ℂ := (z, squeeze 1 u w) with hq
      have h1' : ψ (τ i q) = 1 := (squeezed_tube hX ψ u i (z, w)).symm.trans h1
      have hreg := hψ.regular _ (hside hx) h1'
      have hτ := hX.isLocalDiffeomorph i
      have hg := hψ.contMDiff_im.mdifferentiableAt (by simp) (x := τ i q)
      have hs : DifferentiableAt ℝ (squeeze 1 u) w :=
        ((contDiff_squeeze 1).comp (contDiff_prodMk_right u)).differentiable (by simp) w
      have hkd : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (Prod.map id (squeeze 1 u)) (z, w) :=
        mdifferentiableAt_id.prodMap hs.mdifferentiableAt
      have hks : Surjective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (Prod.map id (squeeze 1 u)) (z, w)) := by
        rw [mfderiv_prodMap mdifferentiableAt_id hs.mdifferentiableAt]
        intro b
        obtain ⟨c, hc'⟩ := surjective_fderiv_squeeze one_pos hu hw hc b.2
        refine ⟨(b.1, c), Prod.ext ?_ ?_⟩
        · show mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) z b.1 = b.1
          rw [mfderiv_id]
          rfl
        · show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (squeeze 1 u) w c = b.2
          rw [mfderiv_eq_fderiv]
          exact hc'
      have hcomp : (fun y => (squeezed τ ψ u y).im) ∘ τ i =
          ((fun y => (ψ y).im) ∘ τ i) ∘ Prod.map id (squeeze 1 u) :=
        funext fun p => congrArg Complex.im (squeezed_tube hX ψ u i p)
      refine hreg (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨v', hv'⟩ := (hτ.mfderivToContinuousLinearEquiv (by simp) q).surjective v
      obtain ⟨v'', rfl⟩ := hks v'
      have hΦ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (squeezed τ ψ u y).im) (τ i (z, w)) :=
        (Complex.imCLM.contDiff.contMDiff.comp hsm).mdifferentiableAt (by simp)
      have e₁ := mfderiv_comp (z, w) hΦ (hτ.contMDiff.mdifferentiableAt (by simp))
      have e₂ := mfderiv_comp (z, w) (hg.comp q (hτ.contMDiff.mdifferentiableAt (by simp))) hkd
      have e₃ := mfderiv_comp q hg (hτ.contMDiff.mdifferentiableAt (by simp))
      have hA : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ)
          ((fun y => (squeezed τ ψ u y).im) ∘ τ i) (z, w) v'' =
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ)
            (((fun y => (ψ y).im) ∘ τ i) ∘ Prod.map id (squeeze 1 u)) (z, w) v'' :=
        congrArg (fun f => (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) f (z, w) v'' : ℝ)) hcomp
      have z₁ : (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ)
          ((fun y => (squeezed τ ψ u y).im) ∘ τ i) (z, w) v'' : ℝ) = 0 :=
        (congrArg (fun T => T v'') e₁).trans
          ((congrArg (fun T => T (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ i) (z, w) v'')) h0).trans
            rfl)
      rw [← hv']
      exact (congrArg (fun T => T (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (Prod.map id (squeeze 1 u)) (z, w) v'')) e₃).symm.trans
          ((congrArg (fun T => T v'') e₂).symm.trans (hA.symm.trans z₁))
    · push Not at hc
      obtain ⟨A, hA, hAr⟩ := mfderiv_disc hX (Complex.imCLM.contDiff.contMDiff.comp hsm) i z w
      have hu1 : u = 1 := le_antisymm hu.2 hc.1
      have hd := hasDerivAt_im_angle (g := fun v => squeezed τ ψ u (τ i (z, v)))
        (w := w) (fun v hv => by
          have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by linarith)
          show squeezed τ ψ u (τ i (z, v)) = _
          rw [squeezed_tube hX, hu1, squeeze_one_of_le one_pos (by linarith) (by linarith [hc.2])]
          have hn : ‖v / (‖v‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv0)]
          rw [he (hX.torus_subset_edge i ⟨(z, v / (‖v‖ : ℂ)),
              ⟨trivial, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩),
            hX.angle_tube i z _ (by linarith) (by linarith), hn, Complex.ofReal_one, div_one]) h1
      obtain ⟨c, hc'⟩ := hAr (mem_range_self (Complex.I * w))
      have hc0 : A (Complex.I * w) = 0 :=
        hc'.symm.trans ((congrArg (fun T => T c) h0).trans rfl)
      have hAI : A (Complex.I * w) = 1 :=
        (hA.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_circle_mul w) (by simp)).unique hd
      exact one_ne_zero (hAI.symm.trans hc0)
  · have hx' : x ∈ E.rim (squeezed τ ψ u) := ⟨hx, h1⟩
    rw [hX.rim_eq hedge] at hx'
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx'
    exact transverse_of_angle hX hsm i z (hang i z)
  · rw [hX.sign_eq] at hs
    exact absurd hs two_ne_zero
  · rw [hX.filled_eq] at hx
    exact hx.elim

/-- The squeezed sheet is the sheet turned by an angle which is zero on the edge. -/
private theorem exists_lift (hX : IsLinkExterior L τ E φ) (hψ : E.IsSheet ψ)
    (he : EqOn ψ φ E.edge) :
    ∃ F : SphereThree → ℝ, ContinuousOn F E.side ∧ (∀ x ∈ E.edge, F x = 0) ∧
      ∀ x ∈ E.side, squeezed τ ψ 1 x = ψ x * Complex.exp (F x * Complex.I) := by
  classical
  have hp : ∀ q : I × E.side, squeezed τ ψ q.1 q.2 / ψ q.2 ∈ Submonoid.unitSphere ℂ := fun q => by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div,
      (isSheet_squeezed hX hψ he q.1.2).norm_eq_one _ q.2.2, hψ.norm_eq_one _ q.2.2, div_one]
  let H : C(I × E.side, Circle) := ⟨fun q => ⟨_, hp q⟩, by
    refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun q => ?_) _
    · exact (contMDiff_squeezed hX hψ.contMDiff).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
    · exact hψ.contMDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)
    · exact norm_ne_zero_iff.1 (by rw [hψ.norm_eq_one _ q.2.2]; exact one_ne_zero)⟩
  have hne : ∀ x : E.side, ψ x ≠ 0 := fun x =>
    norm_ne_zero_iff.1 (by rw [hψ.norm_eq_one _ x.2]; exact one_ne_zero)
  have h0 : ∀ x : E.side, H (0, x) = Circle.exp ((ContinuousMap.const E.side (0 : ℝ)) x) :=
    fun x => by
      rw [ContinuousMap.const_apply, Circle.exp_zero]
      refine Subtype.ext ?_
      show squeezed τ ψ 0 x / ψ x = 1
      rw [squeezed_zero hX, div_self (hne x)]
  set G := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const E.side 0) h0
  have hG : ∀ q, Circle.exp (G q) = H q := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ h0) q
  let F : SphereThree → ℝ := extend Subtype.val (fun x : E.side => G (1, x)) 0
  have hF : ∀ x : E.side, F x = G (1, x) := fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨F, continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [show E.side.domRestrict F = fun x => G (1, x) from funext hF]
    exact G.continuous.comp (continuous_const.prodMk continuous_id)
  · rw [hF ⟨x, Piece.edge_subset_side hx⟩]
    have hone : ∀ t : I, Circle.exp (G (t, ⟨x, Piece.edge_subset_side hx⟩)) = Circle.exp 0 :=
      fun t => by
        rw [hG, Circle.exp_zero]
        refine Subtype.ext ?_
        show squeezed τ ψ t x / ψ x = 1
        have hx' := hx
        rw [hX.edge_eq] at hx'
        obtain ⟨i, ⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hx'
        rw [mem_sphere_zero_iff_norm] at hv
        have h := squeezeRadius_mem_Icc (a := 1) t.2 (le_refl (1 : ℝ))
        rw [squeezed_tube hX, squeeze, hv, le_antisymm h.2 h.1, div_one, one_smul,
          div_self (hne ⟨_, Piece.edge_subset_side hx⟩)]
    have hconst := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun t : I => G (t, ⟨x, Piece.edge_subset_side hx⟩)) (g₂ := fun _ => (0 : ℝ))
      (G.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (funext hone) 0 (Circle.isCoveringMap_exp.liftHomotopy_zero H _ h0 _)
    exact congrFun hconst 1
  · rw [hF ⟨x, hx⟩, ← Circle.coe_exp, hG]
    exact (mul_div_cancel₀ _ (hne ⟨x, hx⟩)).symm

/-- **A step sheet with the values of the angle on the edge can be made the angle near the edge**,
keeping it a step sheet with a homeomorphic sheet. -/
theorem exists_isLinkExterior_of_isStepSheet (hX : IsLinkExterior L τ E φ) (hψ : E.IsSheet ψ)
    (hstep : E.IsStepSheet ψ) (he : EqOn ψ φ E.edge) :
    ∃ φ', IsLinkExterior L τ E φ' ∧ E.IsStepSheet φ' ∧
      Nonempty (E.sheet φ' ≃ₜ E.sheet ψ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hpath : E.IsSheetPath (squeezed τ ψ) :=
    ⟨contMDiff_squeezed hX hψ.contMDiff, fun u hu => isSheet_squeezed hX hψ he hu⟩
  obtain ⟨F, hF, hF0, hFψ⟩ := exists_lift hX hψ he
  have hmoved := Piece.IsMovedSheet.of_path (Piece.HasSameSets.refl E) hpath hF fun x hx => by
    rw [squeezed_zero hX]
    exact hFψ x hx
  rw [squeezed_zero hX] at hmoved
  have hedge : EqOn (squeezed τ ψ 1) ψ E.edge := fun x hx => by
    rw [hFψ x (Piece.edge_subset_side hx), hF0 x hx]
    simp
  refine ⟨squeezed τ ψ 1, ⟨hX.isOpenEmbedding, hX.isLocalDiffeomorph, hX.disjoint, hX.range_core,
    hX.side_eq, hX.height_tube, hX.one_le_height, hX.sign_eq, hX.filled_eq,
    hmoved.isSheet, fun i z w hw1 hw2 => ?_⟩, ?_⟩
  · have hw0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have hn : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
    rw [squeezed_tube hX, squeeze_one_of_le one_pos hw1.le (by linarith),
      he (hX.torus_subset_edge i ⟨(z, w / (‖w‖ : ℂ)),
        ⟨trivial, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩),
      hX.angle_tube i z _ (by linarith) (by linarith), hn, Complex.ofReal_one, div_one]
  obtain ⟨hm, ht, φ₀, δ, o, k, hs, ho, hrep, hnext⟩ := hstep
  have hrim : E.rim (squeezed τ ψ 1) = E.rim ψ :=
    Set.ext fun x => and_congr_right fun hx => by rw [hedge hx]
  obtain ⟨e, -, hes⟩ := hmoved.exists_motion
  let θ : E.sheet (squeezed τ ψ 1) ≃ₜ E.sheet ψ :=
    e.toHomeomorph.subtype fun x => (Set.ext_iff.1 hes x).symm
  refine ⟨⟨hmoved.meetsEdge hm, hrim ▸ ht, φ₀, δ, o, k, hs, ho,
    ⟨hmoved.isSheet, ?_, hrep.sphereFree.of_homeomorph θ.symm⟩, fun χ hχ => ?_⟩, ⟨θ⟩⟩
  · obtain ⟨a, b, v, ha, hb, hv, hψv, hve⟩ := hrep.isShifted
    refine ⟨a, b, fun x => v x + F x / (2 * π), ha, hb, hv.add (hF.div_const _), fun x hx => ?_,
      fun x hx => by
      show v x + F x / (2 * π) = _
      rw [hF0 x hx, zero_div, add_zero, hve x hx]⟩
    rw [hFψ x hx, hψv x hx, mul_add, Circle.exp_add, Circle.coe_mul, mul_assoc,
      ← Circle.coe_exp, mul_div_cancel₀ _ (by positivity)]
  · rw [eulerCharacteristic_eq_of_homotopyEquiv θ.toHomotopyEquiv]
    exact hnext χ hχ

/-- **A link exterior in whose complement spheres bound balls has a step sheet which is the angle
near the edge.** -/
theorem exists_isLinkExterior_isStepSheet (hX : IsLinkExterior L τ E φ)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) :
    ∃ φ', IsLinkExterior L τ E φ' ∧ E.IsStepSheet φ' := by
  obtain ⟨ψ, hψ, hstep, he⟩ := hX.exists_isStepSheet hW
  obtain ⟨φ', hX', hs, -⟩ := hX.exists_isLinkExterior_of_isStepSheet hψ hstep he
  exact ⟨φ', hX', hs⟩

end FloerLinks.Detection.IsLinkExterior

end
