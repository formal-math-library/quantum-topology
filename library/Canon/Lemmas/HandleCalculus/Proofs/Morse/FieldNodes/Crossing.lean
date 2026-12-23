/-
The crossings of the sides of boxes with a cut, as systems of tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.FamilyFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex

/-!
# The tubes of boxes in a cut

Followed to the level of a cut, the sides of boxes whose orbits meet the level, and no two of
which lie on one orbit, are a system of tubes.  Boxes with crossed first unit circles have these
properties once their second coordinate is scaled down.

## Main definitions

* `HandleCalculus.Cerf.crossPoint φ h`: the crossing of an orbit with the cut.
* `HandleCalculus.Cerf.boxSide`, `sideTube φ h c`: the tube of a box in a cut.

## Main results

* `HandleCalculus.Cerf.crossPoint_eq_iff`, `contMDiffAt_crossPoint`.
* `HandleCalculus.Cerf.isTubeSystem_sideTube`: the tubes of good boxes are tubes in the level.
* `HandleCalculus.Cerf.exists_good_scale`, `exists_good_scale_family`: boxes with crossed circles
  become good when narrow, uniformly in compact families of flows.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The negative of a cut is a cut of the reversed field. -/
theorem isFlowCut_neg (hh : IsFlowCut X h) : IsFlowCut (fun x => -X x) fun x => -h x := by
  refine ⟨hh.contMDiff.neg, fun x hx => ?_⟩
  have hd : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => -h y) x (-X x) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) h x (X x) := by
    have e := ((hh.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (-h) x (-X x) = mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x (X x)
    rw [e]
    exact (congrArg Neg.neg (map_neg _ _)).trans (neg_neg _)
  rw [hd]
  exact hh.pos x (neg_eq_zero.1 hx)

/-- The point at which the orbit of a point crosses the cut. -/
def crossPoint (φ : ℝ → M → M) (h : M → ℝ) (x : M) : M := φ (-IsFlowCut.crossTime φ h x) x

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The crossing lies in the level. -/
theorem apply_crossPoint {x : M} (hx : x ∈ IsFlowCut.crossed φ h) :
    h (crossPoint φ h x) = 0 :=
  IsFlowCut.apply_crossTime hx

/-- The crossing is constant along orbits. -/
theorem crossPoint_flow (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : x ∈ IsFlowCut.crossed φ h) (t : ℝ) : crossPoint φ h (φ t x) = crossPoint φ h x := by
  rw [crossPoint, (hh.crossTime_flow hφ hx t).2, ← hφ.map_add, crossPoint]
  ring_nf

/-- Two crossed points have one crossing exactly when they lie on one orbit. -/
theorem crossPoint_eq_iff (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x y : M}
    (hx : x ∈ IsFlowCut.crossed φ h) :
    (y ∈ IsFlowCut.crossed φ h ∧ crossPoint φ h x = crossPoint φ h y) ↔ ∃ t, φ t x = y := by
  refine ⟨fun ⟨hy, e⟩ => ⟨IsFlowCut.crossTime φ h y - IsFlowCut.crossTime φ h x, ?_⟩, ?_⟩
  · rw [sub_eq_add_neg, hφ.map_add,
      show φ (-IsFlowCut.crossTime φ h x) x = φ (-IsFlowCut.crossTime φ h y) y from e,
      hφ.apply_neg]
  · rintro ⟨t, rfl⟩
    exact ⟨(hh.crossTime_flow hφ hx t).1, (crossPoint_flow hh hφ hx t).symm⟩

/-- The point of the level on the orbit is the crossing. -/
theorem crossPoint_eq_of_flow_eq (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x y : M} {t : ℝ}
    (ht : φ t x = y) (hy : h y = 0) : x ∈ IsFlowCut.crossed φ h ∧ crossPoint φ h x = y := by
  subst ht
  refine ⟨⟨t, hy⟩, ?_⟩
  rw [crossPoint, hh.crossTime_eq hφ (t := -t) (by rwa [neg_neg]), neg_neg]

/-- The crossing depends smoothly on the point. -/
theorem contMDiffAt_crossPoint (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : x ∈ IsFlowCut.crossed φ h) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (crossPoint φ h) x :=
  hφ.contMDiff.contMDiffAt.comp x
    (((contDiff_neg.contMDiff.contMDiffAt).comp x (hh.contMDiffAt_crossTime hφ hx).2).prodMk
      contMDiffAt_id)

/-- The crossed orbits form an open set. -/
theorem isOpen_crossed (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) :
    IsOpen (IsFlowCut.crossed φ h) :=
  isOpen_iff_mem_nhds.2 fun _ hx => (hh.contMDiffAt_crossTime hφ hx).1

/-! ### The sides of a box -/

/-- The side of a box, with the angle as first coordinate and the disc filled by the plane. -/
def boxSide (p : ℝ × ℂ) : ℂ × ℂ := ((Circle.exp p.1 : ℂ), squash p.2)

theorem norm_boxSide_fst (p : ℝ × ℂ) : ‖(boxSide p).1‖ = 1 := Circle.norm_coe _

theorem boxSide_mem_boxDomain (p : ℝ × ℂ) : boxSide p ∈ boxDomain :=
  ⟨by rw [norm_boxSide_fst]; norm_num, (norm_squash_lt_one p.2).trans one_lt_two⟩

theorem boxSide_mem_boxOrbits (p : ℝ × ℂ) : boxSide p ∈ boxOrbits := by
  show ‖(boxSide p).1‖ * ‖(boxSide p).2‖ < 1
  rw [norm_boxSide_fst, one_mul]
  exact norm_squash_lt_one p.2

theorem contDiff_boxSide : ContDiff ℝ ∞ boxSide := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (Circle.exp p.1 : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact h1.prodMk (contDiff_squash.comp contDiff_snd)

/-- The tube of a box in a cut: the crossings of its side. -/
def sideTube (φ : ℝ → M → M) (h : M → ℝ) (c : ℂ × ℂ → M) (p : ℝ × ℂ) : M :=
  crossPoint φ h (c (boxSide p))

/-- A box is good for a cut if the orbits of its side cross the cut. -/
def IsCrossedSide (φ : ℝ → M → M) (h : M → ℝ) (c : ℂ × ℂ → M) : Prop :=
  ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → c q ∈ IsFlowCut.crossed φ h

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
theorem IsCrossedSide.boxSide_mem {c : ℂ × ℂ → M} (hc : IsCrossedSide φ h c) (p : ℝ × ℂ) :
    c (boxSide p) ∈ IsFlowCut.crossed φ h :=
  hc _ (norm_boxSide_fst p) (norm_squash_lt_one p.2)

/-- The tube of a box is smooth and immersed. -/
theorem contMDiff_sideTube (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {c : ℂ × ℂ → M}
    (hc : IsFlowBox φ c) (hs : IsCrossedSide φ h c) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (sideTube φ h c) ∧
      ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (sideTube φ h c) p) := by
  set τ : ℝ × ℂ → ℝ := fun p => IsFlowCut.crossTime φ h (c (boxSide p))
  have hcs : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (fun p => c (boxSide p)) p := fun p =>
    ((hc.isLocalDiffeomorphAt _ (boxSide_mem_boxDomain p)).contMDiffAt).comp p
      contDiff_boxSide.contMDiff.contMDiffAt
  have hτ : ContDiff ℝ ∞ τ := contMDiff_iff_contDiff.1 fun p =>
    (hh.contMDiffAt_crossTime hφ (hs.boxSide_mem p)).2.comp
      (f := fun q => c (boxSide q)) p (hcs p)
  set Θ : ℝ × ℂ → ℂ × ℂ := fun p => boxFlow (-τ p) (boxSide p)
  have hΘm : ∀ p, Θ p ∈ boxOrbits := fun p => boxFlow_mem_boxOrbits (boxSide_mem_boxOrbits p) _
  have hΘ : ContDiff ℝ ∞ Θ := by
    simp only [Θ, boxFlow_apply]
    exact ((hτ.neg.neg.exp).smul contDiff_boxSide.fst).prodMk
      ((hτ.neg.exp).smul contDiff_boxSide.snd)
  have e : sideTube φ h c = boxExtend φ c ∘ Θ := funext fun p => by
    rw [comp_apply, ← hc.flow_boxExtend hφ (boxSide_mem_boxOrbits p),
      hc.boxExtend_of_mem hφ (boxSide_mem_boxOrbits p) (boxSide_mem_boxDomain p)]
    rfl
  have hsm : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (sideTube φ h c) p := fun p => by
    rw [e]
    exact (hc.isLocalDiffeomorphAt_boxExtend hφ (hΘm p)).contMDiffAt.comp p
      hΘ.contMDiff.contMDiffAt
  have hinj : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (sideTube φ h c) p) := by
    intro p
    have hg := hc.isLocalDiffeomorphAt_boxExtend hφ (hΘm p)
    rw [e, mfderiv_comp p (hg.mdifferentiableAt (by simp))
      (hΘ.contMDiff.mdifferentiable (by simp) p)]
    refine (hg.mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
    rw [mfderiv_eq_fderiv]
    -- a smooth left inverse up to the sine of the angle
    set s₀ := p.1
    set K : ℂ × ℂ → ℝ × ℂ := fun q =>
      ((q.1 * (Circle.exp (-s₀) : ℂ)).im / ‖q.1‖, unsquash (‖q.1‖ • q.2))
    have hne : (Θ p).1 ≠ 0 := by simp [Θ, boxFlow_apply, boxSide]
    have hnΘ : ∀ q, ‖(Θ q).1‖ = Real.exp (τ q) := fun q => by
      simp [Θ, boxFlow_apply, norm_smul, norm_boxSide_fst, -Complex.real_smul, abs_of_pos,
        Real.exp_pos]
    have hsnd : ∀ q, ‖(Θ q).1‖ • (Θ q).2 = squash q.2 := fun q => by
      rw [hnΘ]
      simp [Θ, boxFlow_apply, boxSide, smul_smul, ← Real.exp_add, -Complex.real_smul]
    have hK : DifferentiableAt ℝ K (Θ p) := by
      refine ContDiffAt.differentiableAt (n := (∞ : WithTop ℕ∞)) ?_ (by simp)
      have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖) (Θ p) := contDiffAt_fst.norm ℝ hne
      have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
          (q.1 * (Circle.exp (-s₀) : ℂ)).im / ‖q.1‖) (Θ p) :=
        (Complex.imCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.mul contDiffAt_const)).div hn
          (norm_ne_zero_iff.2 hne)
      have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖ • q.2) (Θ p) := hn.smul contDiffAt_snd
      exact h1.prodMk ((contDiffAt_unsquash (by rw [hsnd]; exact norm_squash_lt_one _)).comp _ h2)
    have eK : K ∘ Θ = fun q => (Real.sin (q.1 - s₀), q.2) := funext fun q => by
      refine Prod.ext ?_ (by simp only [K, comp_apply, hsnd, unsquash_squash])
      simp only [K, comp_apply]
      rw [hnΘ]
      have : (Θ q).1 * (Circle.exp (-s₀) : ℂ) =
          Real.exp (τ q) • (Circle.exp (q.1 - s₀) : ℂ) := by
        simp only [Θ, boxFlow_apply, boxSide, neg_neg, Complex.real_smul, sub_eq_add_neg,
          Circle.exp_add, Circle.coe_mul]
        ring
      rw [this, Complex.smul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, smul_eq_mul,
        mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    have hd : HasFDerivAt (fun q : ℝ × ℂ => (Real.sin (q.1 - s₀), q.2))
        (ContinuousLinearMap.id ℝ (ℝ × ℂ)) p := by
      have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const s₀).sin
      have h2 := h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      simpa [s₀, ContinuousLinearMap.fst_prod_snd] using h2
    have h3 := ((hK.hasFDerivAt.comp p (hΘ.differentiable (by simp) p).hasFDerivAt).unique
      (eK ▸ hd))
    intro u v huv
    have h4 : ∀ x, fderiv ℝ K (Θ p) (fderiv ℝ Θ p x) = x := fun x => DFunLike.congr_fun h3 x
    exact ((h4 u).symm.trans (congrArg (fderiv ℝ K (Θ p)) huv)).trans (h4 v)
  refine ⟨?_, fun p => ?_⟩
  · have h' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (sideTube φ h c) := hsm
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
    exact h'
  · have h' := hinj p
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
    exact h'

/-- Finitely many boxes with crossed sides, no two points of which lie on one orbit, give tubes
in the level of the cut. -/
theorem isTubeSystem_sideTube (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {m : ℕ}
    {c : Fin m → ℂ × ℂ → M} (hc : ∀ i, IsFlowBox φ (c i)) (hs : ∀ i, IsCrossedSide φ h (c i))
    (honce : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
      ∀ t, φ t (c i q) = c j q' → i = j ∧ q = q') :
    IsTubeSystem {x | h x = 0} fun i => sideTube φ h (c i) where
  contMDiff i := (contMDiff_sideTube hh hφ (hc i) (hs i)).1
  periodic i t w := by
    simp only [sideTube, boxSide, Circle.exp_add, Circle.exp_two_pi, mul_one]
  mfderiv_injective i := (contMDiff_sideTube hh hφ (hc i) (hs i)).2
  mem i p := apply_crossPoint ((hs i).boxSide_mem p)
  injective i j s t w w' e := by
    obtain ⟨u, hu⟩ := (crossPoint_eq_iff hh hφ ((hs i).boxSide_mem (s, w))).1
      ⟨(hs j).boxSide_mem (t, w'), e⟩
    obtain ⟨rfl, e2⟩ := honce i j _ _ (norm_boxSide_fst _) (norm_squash_lt_one _)
      (norm_boxSide_fst _) (norm_squash_lt_one _) u hu
    refine ⟨rfl, by simpa [boxSide] using congrArg unsquash (congrArg Prod.snd e2), ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext (congrArg Prod.fst e2))
    exact ⟨k, by linarith⟩

variable [T2Space M]

/-- Boxes of all members of a family of flows with one cut, with disjoint images and crossed
first circles, are, narrowed enough in the second coordinate, boxes with crossed sides no two
points of which lie on one orbit, uniformly over a compact set of parameters. -/
theorem exists_good_scale_family {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M}
    (hψs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 4))) (𝓡 4) ∞
      fun q : ℝ × ℝ × M => ψ q.1 q.2.1 q.2.2)
    (hh : ∀ u, IsFlowCut (W u) h) (hψ : ∀ u, IsFlowOf (ψ u) (W u)) {J : Set ℝ} (hJ : IsCompact J)
    {m : ℕ} {c : Fin m → ℂ × ℂ → M} (hc : ∀ u i, IsFlowBox (ψ u) (c i))
    (hdis : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain))
    (hcore : ∀ u ∈ J, ∀ i (a : ℂ), ‖a‖ = 1 → c i (a, 0) ∈ IsFlowCut.crossed (ψ u) h) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ u ∈ J, ∀ i q, ‖q.1‖ = 1 → ‖q.2‖ < δ → c i q ∈ IsFlowCut.crossed (ψ u) h) ∧
      ∀ u ∈ J, ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ → ‖q'.1‖ = 1 → ‖q'.2‖ < δ →
        ∀ t, ψ u t (c i q) = c j q' → i = j ∧ q = q' := by
  let side : Fin m × Circle × ℂ → M := fun z => c z.1 ((z.2.1 : ℂ), z.2.2)
  let s : Set (ℝ × Fin m × Circle × ℂ) := J ×ˢ (univ ×ˢ (univ ×ˢ {0}))
  have hsc : IsCompact s :=
    hJ.prod (isCompact_univ.prod (isCompact_univ.prod isCompact_singleton))
  have hside : ∀ z : ℝ × Fin m × Circle × ℂ, ‖z.2.2.2‖ < 2 →
      ContinuousAt (fun z : ℝ × Fin m × Circle × ℂ => (z.1, side z.2)) z := fun z hz => by
    refine continuousAt_fst.prodMk (ContinuousAt.comp (g := side) ?_ continuousAt_snd)
    refine (continuousAt_prod_of_discrete_left (f := side) (x := z.2)).2 ?_
    exact ((hc z.1 z.2.1).isLocalDiffeomorphAt ((z.2.2.1 : ℂ), z.2.2.2)
      ⟨(Circle.norm_coe _).trans_lt one_lt_two, hz⟩).contMDiffAt.continuousAt.comp
        (f := fun y : Circle × ℂ => ((y.1 : ℂ), y.2)) (x := z.2.2) (by fun_prop)
  have hs0 : ∀ z ∈ s,
      z.2.2.2 = 0 ∧ ‖z.2.2.2‖ < 2 ∧ side z.2 ∈ IsFlowCut.crossed (ψ z.1) h := by
    rintro ⟨v, i, u, a⟩ ⟨hv, -, -, rfl⟩
    exact ⟨rfl, by simp, hcore v hv i u (Circle.norm_coe u)⟩
  let P : ℝ × Fin m × Circle × ℂ → ℝ × M := fun z => (z.1, crossPoint (ψ z.1) h (side z.2))
  have hP : ∀ z ∈ s, ContinuousAt P z := fun z hz =>
    continuousAt_fst.prodMk <| ContinuousAt.comp
      (g := fun y : ℝ × M => crossPoint (ψ y.1) h y.2)
      (f := fun z : ℝ × Fin m × Circle × ℂ => (z.1, side z.2)) (x := z)
      (contMDiffAt_familyCrossing hh hψ hψs (hs0 z hz).2.2).continuousAt
      (hside z (hs0 z hz).2.1)
  have hinj : InjOn P s := by
    rintro ⟨w, i, u, a⟩ hz ⟨w', j, v, b⟩ hz' e
    obtain ⟨rfl, -, hx⟩ := hs0 _ hz
    obtain ⟨rfl, -, hy⟩ := hs0 _ hz'
    obtain ⟨rfl, e⟩ : w = w' ∧ crossPoint (ψ w) h (side (i, u, 0)) =
        crossPoint (ψ w') h (side (j, v, 0)) := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    obtain ⟨t, ht⟩ := (crossPoint_eq_iff (hh w) (hψ w) hx).1 ⟨hy, e⟩
    have hij : i = j := by
      by_contra hne
      have h1 := box_tendsto_center (hc w i) (x := (u : ℂ))
        ((Circle.norm_coe _).trans_lt one_lt_two)
      have h2 := box_tendsto_center (hc w j) (x := (v : ℂ))
        ((Circle.norm_coe _).trans_lt one_lt_two)
      have h3 : Tendsto (fun r => ψ w r (c j ((v : ℂ), 0))) atTop (𝓝 (c i 0)) := by
        refine (h1.comp (tendsto_atTop_add_const_right atTop t tendsto_id)).congr fun r => ?_
        rw [comp_apply, id, (hψ w).map_add]
        exact congrArg (ψ w r) ht
      have h0 : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
      exact disjoint_left.1 (hdis hne) (mem_image_of_mem _ h0)
        (tendsto_nhds_unique h2 h3 ▸ mem_image_of_mem _ h0)
    subst hij
    obtain ⟨-, huv⟩ := box_core_eq (hψ w) (hc w i) (Circle.norm_coe u) (Circle.norm_coe v) ht
    rw [Circle.coe_inj.1 huv]
  have hloc : ∀ z ∈ s, ∃ U ∈ 𝓝 z, InjOn P U := by
    intro z₀ hz₀
    obtain ⟨-, hlt, hx₀⟩ := hs0 z₀ hz₀
    set T := fun z : ℝ × Fin m × Circle × ℂ => IsFlowCut.crossTime (ψ z.1) h (side z.2)
    have hT : ContinuousAt T z₀ := ContinuousAt.comp
      (g := fun y : ℝ × M => IsFlowCut.crossTime (ψ y.1) h y.2)
      (f := fun z : ℝ × Fin m × Circle × ℂ => (z.1, side z.2)) (x := z₀)
      (contMDiffAt_familyCrossTime hh hψ hψs hx₀).2.continuousAt (hside z₀ hlt)
    have hlog : 0 < Real.log 2 / 4 := by positivity
    have hev : ∀ᶠ z in 𝓝 z₀, z.2.1 = z₀.2.1 ∧ ‖z.2.2.2‖ < 1 ∧
        side z.2 ∈ IsFlowCut.crossed (ψ z.1) h ∧ |T z - T z₀| < Real.log 2 / 4 := by
      refine (((continuous_fst.comp continuous_snd).tendsto z₀).eventually
        (p := fun i => i = z₀.2.1)
        ((isOpen_discrete {z₀.2.1}).mem_nhds rfl)).and (Eventually.and ?_ (Eventually.and ?_ ?_))
      · exact (continuous_snd.snd.snd.norm.tendsto z₀).eventually
          (eventually_lt_nhds (by simp [(hs0 z₀ hz₀).1]))
      · exact (hside z₀ hlt).eventually (contMDiffAt_familyCrossTime hh hψ hψs hx₀).1
      · exact (tendsto_iff_norm_sub_tendsto_zero.1 hT).eventually (eventually_lt_nhds hlog)
    refine ⟨_, hev, ?_⟩
    rintro ⟨w, i, u, a⟩ ⟨rfl, ha, hx, hTx⟩ ⟨w', j, v, b⟩ ⟨rfl, hb, hy, hTy⟩ e
    obtain ⟨rfl, e⟩ : w = w' ∧ crossPoint (ψ w) h (side (z₀.2.1, u, a)) =
        crossPoint (ψ w') h (side (z₀.2.1, v, b)) := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    obtain ⟨t, ht⟩ : ∃ t, t = T (w, z₀.2.1, v, b) - T (w, z₀.2.1, u, a) := ⟨_, rfl⟩
    have hflow : ψ w t (c z₀.2.1 ((u : ℂ), a)) = c z₀.2.1 ((v : ℂ), b) := by
      rw [ht, sub_eq_add_neg, (hψ w).map_add]
      show ψ w (T (w, z₀.2.1, v, b)) (crossPoint (ψ w) h (side (z₀.2.1, u, a))) = _
      rw [e]
      exact (hψ w).apply_neg _ _
    have habs : |t| < Real.log 2 := by
      rw [abs_lt] at hTx hTy
      rw [ht, abs_lt]
      constructor <;> linarith
    have hexp : ∀ r : ℝ, |r| < Real.log 2 → Real.exp r < 2 := fun r hr => by
      rw [← Real.exp_log two_pos]
      exact Real.exp_lt_exp.2 ((le_abs_self r).trans_lt hr)
    have hm : boxFlow t (((u : ℂ), a) : ℂ × ℂ) ∈ boxDomain := by
      refine ⟨?_, ?_⟩
      · simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp, Circle.norm_coe,
          mul_one]
        exact hexp _ (by rwa [abs_neg])
      · simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
        nlinarith [hexp t habs, norm_nonneg a, Real.exp_pos t, ha]
    rw [(hc w z₀.2.1).flow_eq _ ⟨(Circle.norm_coe _).trans_lt one_lt_two, ha.trans one_lt_two⟩ t hm]
      at hflow
    have e1 := (hc w z₀.2.1).injOn hm
      ⟨(Circle.norm_coe _).trans_lt one_lt_two, hb.trans one_lt_two⟩ hflow
    have e2 := congrArg (fun q : ℂ × ℂ => ‖q.1‖) e1
    simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp, Circle.norm_coe,
      mul_one] at e2
    obtain ht0 : t = 0 := by simpa using (Real.exp_eq_one_iff _).1 e2
    simp only [boxFlow_apply, ht0, neg_zero, Real.exp_zero, one_smul, Prod.mk.injEq] at e1
    rw [Circle.coe_inj.1 e1.1, e1.2]
  obtain ⟨U, hU, hPU⟩ := hinj.exists_mem_nhdsSet hsc hP hloc
  have hcr : ∀ᶠ z in 𝓝ˢ s, z ∈ U ∧ side z.2 ∈ IsFlowCut.crossed (ψ z.1) h :=
    Filter.Eventually.and hU (eventually_nhdsSet_iff_forall.2 fun z hz =>
      (hside z (hs0 z hz).2.1).eventually
        (contMDiffAt_familyCrossTime hh hψ hψs (hs0 z hz).2.2).1)
  obtain ⟨V, hV, hsV, hVsub⟩ := eventually_nhdsSet_iff_exists.1 hcr
  obtain ⟨U₁, U₂, -, hU₂, hU₁, h0, hUV⟩ := generalized_tube_lemma
    ((hJ.prod (isCompact_univ (X := Fin m × Circle)))) (isCompact_singleton (x := (0 : ℂ)))
    (hV.preimage (show Continuous fun z : (ℝ × Fin m × Circle) × ℂ =>
      (z.1.1, z.1.2.1, z.1.2.2, z.2) by fun_prop)) (by
      rintro ⟨⟨w, i, u⟩, a⟩ ⟨⟨hw, -⟩, rfl⟩
      exact hsV ⟨hw, mem_univ _, mem_univ _, rfl⟩)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU₂ 0 (h0 rfl)
  have hm : ∀ w ∈ J, ∀ k (r : ℂ × ℂ) (hr : ‖r.1‖ = 1), ‖r.2‖ < min δ 1 →
      (w, k, (⟨r.1, mem_sphere_zero_iff_norm.2 hr⟩ : Circle), r.2) ∈ V := fun w hw k r hr hr2 =>
    hUV (show ((w, k, (⟨r.1, mem_sphere_zero_iff_norm.2 hr⟩ : Circle)), r.2) ∈ _ from
      ⟨hU₁ ⟨hw, mem_univ _⟩, hδU (mem_ball_zero_iff.2 (hr2.trans_le (min_le_left _ _)))⟩)
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _,
    fun w hw i q hq₁ hq₂ => (hVsub _ (hm w hw i q hq₁ hq₂)).2,
    fun w hw i j q q' hq₁ hq₂ hq'₁ hq'₂ t ht => ?_⟩
  have hx := (hVsub _ (hm w hw i q hq₁ hq₂)).2
  have e := congrArg Prod.snd (hPU (hVsub _ (hm w hw i q hq₁ hq₂)).1
    (hVsub _ (hm w hw j q' hq'₁ hq'₂)).1
    (Prod.ext rfl ((crossPoint_eq_iff (hh w) (hψ w) hx).2 ⟨t, ht⟩).2))
  exact ⟨congrArg Prod.fst e, Prod.ext (congrArg (fun z => ((z.2.1 : Circle) : ℂ)) e)
    (congrArg (fun z : Fin m × Circle × ℂ => z.2.2) e)⟩

/-- Boxes with disjoint images and crossed first circles are, narrowed enough in the second
coordinate, boxes with crossed sides no two points of which lie on one orbit. -/
theorem exists_good_scale (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {m : ℕ}
    {c : Fin m → ℂ × ℂ → M} (hc : ∀ i, IsFlowBox φ (c i))
    (hdis : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain))
    (hcore : ∀ i u, ‖u‖ = 1 → c i (u, 0) ∈ IsFlowCut.crossed φ h) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ (∀ i q, ‖q.1‖ = 1 → ‖q.2‖ < δ → c i q ∈ IsFlowCut.crossed φ h) ∧
      ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ → ‖q'.1‖ = 1 → ‖q'.2‖ < δ →
        ∀ t, φ t (c i q) = c j q' → i = j ∧ q = q' := by
  obtain ⟨δ, hδ, hδ1, hcr, honce⟩ := exists_good_scale_family (W := fun _ => X) (ψ := fun _ => φ)
    (hφ.contMDiff.comp contMDiff_snd) (fun _ => hh) (fun _ => hφ) (J := {0}) isCompact_singleton
    (fun _ => hc) hdis fun _ _ => hcore
  exact ⟨δ, hδ, hδ1, hcr 0 rfl, honce 0 rfl⟩

end HandleCalculus.Cerf

end
