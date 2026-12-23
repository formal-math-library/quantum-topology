/-
The cyclic cover of a collar with a handle whose core has the rotations of a lens space.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.SquareCorners
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.Collar

/-!
# The handle

`(z₁, z₂)` with `z₁ ≠ 0` goes to the point over the belt with circle coordinate the direction of
`z₁`, time `-log |z₁|` and disc coordinate `z₂ (z₁ / |z₁|) ^ q` stretched by `|z₁|`.  Gluing the
cover of the collar to the plane of pairs by this map adds one fixed point, at the origin, where
the rotations have weights `1` and `-q`.

## Main definitions and results

* `Knot.CassonGordon.handlePoint`, `Knot.CassonGordon.Collar.handleMap`.
* `Knot.CassonGordon.Collar.handle`, its smoothness, separation and action.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open _root_.Knot.CassonGordon
open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface (pairEquiv)

/-- The coordinates over the belt of a pair with non-zero first entry. -/
def handlePoint (q : ℤ) (z : ℂ × ℂ) : (ℂ × Circle) × ℝ :=
  ((discStretch ‖z.1‖ (z.2 * ((Complex.circleArg z.1 ^ q : Circle) : ℂ)), Complex.circleArg z.1),
    -Real.log ‖z.1‖)

/-- The pair with given coordinates over the belt. -/
def handlePair (q : ℤ) (x : (ℂ × Circle) × ℝ) : ℂ × ℂ :=
  ((Real.exp (-x.2) : ℂ) * (x.1.2 : ℂ),
    discStretch (Real.exp x.2) x.1.1 * (((x.1.2 ^ q)⁻¹ : Circle) : ℂ))

/-- The first entry of the pair with given coordinates is not zero. -/
theorem handlePair_fst_ne_zero (q : ℤ) (x : (ℂ × Circle) × ℝ) : (handlePair q x).1 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)

/-- The pair of the coordinates of a pair. -/
theorem handlePair_handlePoint (q : ℤ) {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    handlePair q (handlePoint q z) = z := by
  have hp := norm_pos_iff.2 hz
  refine Prod.ext ?_ ?_
  · show ((Real.exp (- -Real.log ‖z.1‖) : ℝ) : ℂ) * (Complex.circleArg z.1 : ℂ) = z.1
    rw [neg_neg, Real.exp_log hp, Complex.norm_mul_circleArg]
  · show discStretch (Real.exp (-Real.log ‖z.1‖))
        (discStretch ‖z.1‖ (z.2 * ((Complex.circleArg z.1 ^ q : Circle) : ℂ))) *
        (((Complex.circleArg z.1 ^ q)⁻¹ : Circle) : ℂ) = z.2
    rw [Real.exp_neg, Real.exp_log hp, discStretch_inv hp, mul_assoc, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one, mul_one]

/-- The coordinates of the pair with given coordinates. -/
theorem handlePoint_handlePair (q : ℤ) (x : (ℂ × Circle) × ℝ) :
    handlePoint q (handlePair q x) = x := by
  obtain ⟨⟨w, u⟩, t⟩ := x
  have he := Real.exp_pos (-t)
  have hn : ‖(handlePair q ((w, u), t)).1‖ = Real.exp (-t) := by
    show ‖((Real.exp (-t) : ℝ) : ℂ) * (u : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg he.le]
  have ha : Complex.circleArg (handlePair q ((w, u), t)).1 = u :=
    Complex.circleArg_ofReal_mul_coe he u
  rw [handlePoint, hn, ha, Real.log_exp, neg_neg]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  show discStretch (Real.exp (-t))
    (discStretch (Real.exp t) w * (((u ^ q)⁻¹ : Circle) : ℂ) * ((u ^ q : Circle) : ℂ)) = w
  rw [mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one, Real.exp_neg,
    discStretch_inv (Real.exp_pos t)]

/-- The coordinates are smooth. -/
theorem contMDiffAt_handlePoint (q : ℤ) {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓘(ℝ, ℂ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ (handlePoint q) z := by
  have hfst : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ Prod.fst z := contDiffAt_fst.contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ Prod.snd z := contDiffAt_snd.contMDiffAt
  have harg : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 1) ∞ (fun z : ℂ × ℂ => Complex.circleArg z.1) z :=
    (Complex.contMDiffAt_circleArg hz).comp z hfst
  have hn : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : ℂ × ℂ => ‖z.1‖) z :=
    ((contDiffAt_norm ℝ hz).comp z contDiffAt_fst).contMDiffAt
  have hpow : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : ℂ × ℂ => z.2 * ((Complex.circleArg z.1 ^ q : Circle) : ℂ)) z :=
    (ContDiff.contMDiff (f := fun x : ℂ × ℂ => x.1 * x.2)
      (contDiff_fst.mul contDiff_snd)).contMDiffAt.comp z (hsnd.prodMk_space
        ((Manifold.contMDiff_circle_coe _).comp z
          ((Torus.contMDiff_circle_zpow q _).comp z harg)))
  have hstretch : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : ℂ × ℂ =>
        discStretch ‖z.1‖ (z.2 * ((Complex.circleArg z.1 ^ q : Circle) : ℂ))) z :=
    ((contDiffOn_discStretch.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (‖z.1‖, z.2 * ((Complex.circleArg z.1 ^ q : Circle) : ℂ)) ∈
        Ioi (0 : ℝ) ×ˢ (univ : Set ℂ) from ⟨norm_pos_iff.2 hz, mem_univ _⟩))).contMDiffAt).comp z
      (f := fun z : ℂ × ℂ => (‖z.1‖, z.2 * ((Complex.circleArg z.1 ^ q : Circle) : ℂ)))
      (hn.prodMk_space hpow)
  have hlog : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : ℂ × ℂ => -Real.log ‖z.1‖) z :=
    (((contDiffAt_norm ℝ hz).comp z contDiffAt_fst).log
      (norm_ne_zero_iff.2 hz)).neg.contMDiffAt
  exact (hstretch.prodMk harg).prodMk hlog

/-- The pairs are smooth. -/
theorem contMDiff_handlePair (q : ℤ) :
    ContMDiff ((𝓘(ℝ, ℂ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℂ) ∞ (handlePair q) := by
  have hmul : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : ℂ × ℂ => x.1 * x.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  refine ContMDiff.prodMk_space ?_ ?_
  · refine hmul.comp (ContMDiff.prodMk_space ?_
      (Manifold.contMDiff_circle_coe.comp (contMDiff_snd.comp contMDiff_fst)))
    exact (ContDiff.contMDiff (f := fun t : ℝ => (Real.exp (-t) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg))).comp contMDiff_snd
  · refine hmul.comp (ContMDiff.prodMk_space ?_
      (Manifold.contMDiff_circle_coe.comp
        (((Torus.contMDiff_circle_zpow q).comp (contMDiff_snd.comp contMDiff_fst)).inv)))
    intro x
    exact ((contDiffOn_discStretch.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (Real.exp x.2, x.1.1) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℂ) from
        ⟨Real.exp_pos x.2, mem_univ _⟩))).contMDiffAt).comp x
      (f := fun x : (ℂ × Circle) × ℝ => (Real.exp x.2, x.1.1))
      ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).prodMk_space
        (contMDiff_fst.comp contMDiff_fst) x)

/-- The pairs with non-zero first entry, in real coordinates. -/
def handleDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{x | (pairEquiv.symm x).1 ≠ 0},
    isOpen_ne_fun (continuous_fst.comp pairEquiv.symm.continuous) continuous_const⟩

/-- The coordinates as a partial diffeomorphism of real four space. -/
def handleChart (q : ℤ) :
    PartialDiffeomorph (𝓡 4) ((𝓘(ℝ, ℂ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 4))
      ((ℂ × Circle) × ℝ) ∞ where
  toFun x := handlePoint q (pairEquiv.symm x)
  invFun x := pairEquiv (handlePair q x)
  source := handleDomain
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := by
    show (pairEquiv.symm (pairEquiv (handlePair q x))).1 ≠ 0
    rw [pairEquiv.symm_apply_apply]
    exact handlePair_fst_ne_zero q x
  left_inv' x hx := by
    rw [handlePair_handlePoint q hx, pairEquiv.apply_symm_apply]
  right_inv' x _ := by
    rw [pairEquiv.symm_apply_apply, handlePoint_handlePair]
  open_source := handleDomain.isOpen
  open_target := isOpen_univ
  contMDiffOn_toFun x hx := ((contMDiffAt_handlePoint q hx).comp x
    pairEquiv.symm.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
  contMDiffOn_invFun :=
    (pairEquiv.contDiff.contMDiff.comp (contMDiff_handlePair q)).contMDiffOn

/-- The coordinates of rotated pairs. -/
theorem handlePoint_rot (q : ℤ) (ζ : Circle) {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    handlePoint q ((ζ : ℂ) * z.1, ((ζ ^ (-q) : Circle) : ℂ) * z.2) =
      (((handlePoint q z).1.1, ζ * (handlePoint q z).1.2), (handlePoint q z).2) := by
  have ha : Complex.circleArg ((ζ : ℂ) * z.1) = ζ * Complex.circleArg z.1 := by
    rw [Complex.circleArg_mul (Circle.coe_ne_zero _) hz, Complex.circleArg_coe]
  rw [handlePoint, handlePoint, norm_mul, Circle.norm_coe, one_mul, ha]
  refine Prod.ext (Prod.ext (congrArg (discStretch ‖z.1‖) ?_) rfl) rfl
  show ((ζ ^ (-q) : Circle) : ℂ) * z.2 * _ = _
  rw [mul_comm ((ζ ^ (-q) : Circle) : ℂ), mul_assoc, ← Circle.coe_mul, mul_zpow, zpow_neg,
    inv_mul_cancel_left]

/-- The rotation of weights `1` and `-q` in pairs. -/
theorem cornerRot_pairEquiv {p : ℕ} [NeZero p] (q : ℤ) (g : Multiplicative (ZMod p)) (z : ℂ × ℂ) :
    SquareSurface.cornerRot p ((-q : ℤ) : ZMod p) g (pairEquiv z) =
      pairEquiv ((ZMod.toCircle g.toAdd : ℂ) * z.1,
        ((ZMod.toCircle g.toAdd ^ (-q) : Circle) : ℂ) * z.2) := by
  rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul]
  exact SquareSurface.realRot_pairEquiv _ _ z

namespace Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
  (p : ℕ) [NeZero p] {β : Belt N} (col : Collar β W) (q : ℤ)

/-- The gluing map of the handle. -/
def handleMap (x : EuclideanSpace ℝ (Fin 4)) : RootSpace p col.angle :=
  col.beltLift p (handleChart q x)

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 4) ∞ W] [NeZero p] in
/-- The gluing map is injective on its domain. -/
theorem injOn_handleMap : InjOn (col.handleMap p q) handleDomain := fun _ hx _ hy h =>
  (handleChart q).toPartialEquiv.injOn hx hy (col.beltLift_injective p h)

/-- The gluing map is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt_handleMap {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ handleDomain) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (col.handleMap p q) x :=
  IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := col.beltLift p)
    (⟨handleChart q, hx, fun _ _ => rfl⟩ :
      IsLocalDiffeomorphAt (𝓡 4) ((𝓘(ℝ, ℂ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ (handleChart q) x)
    (col.isLocalDiffeomorph_beltLift p _)

/-- **The cover with its handle.** -/
def handle : OpenGluing (EuclideanSpace ℝ (Fin 4)) (RootSpace p col.angle) :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt handleDomain (col.handleMap p q)
    (col.injOn_handleMap p q) fun _ hx => col.isLocalDiffeomorphAt_handleMap p q hx).choose

/-- The domain of the gluing. -/
theorem handle_U : (col.handle p q).U = handleDomain :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt handleDomain (col.handleMap p q)
    (col.injOn_handleMap p q) fun _ hx =>
      col.isLocalDiffeomorphAt_handleMap p q hx).choose_spec.1

/-- The gluing map. -/
theorem handle_σ : (col.handle p q).σ = col.handleMap p q :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt handleDomain (col.handleMap p q)
    (col.injOn_handleMap p q) fun _ hx =>
      col.isLocalDiffeomorphAt_handleMap p q hx).choose_spec.2.2.1

/-- The gluing is smooth. -/
theorem isSmooth_handle : (col.handle p q).IsSmooth (𝓡 4) ∞ :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt handleDomain (col.handleMap p q)
    (col.injOn_handleMap p q) fun _ hx =>
      col.isLocalDiffeomorphAt_handleMap p q hx).choose_spec.2.2.2

/-- The image of the gluing is the part over the belt. -/
theorem handle_V : ((col.handle p q).V : Set (RootSpace p col.angle)) = range (col.beltLift p) := by
  rw [handle, (OpenGluing.exists_of_isLocalDiffeomorphAt handleDomain (col.handleMap p q)
    (col.injOn_handleMap p q) fun _ hx =>
      col.isLocalDiffeomorphAt_handleMap p q hx).choose_spec.2.1]
  ext y
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(handleChart q).invFun x, (handleChart q).map_target' (mem_univ x),
      congrArg (col.beltLift p) ((handleChart q).right_inv' (mem_univ x))⟩

/-- The glued manifold. -/
@[reducible] def Filled : Type := (col.handle p q).Space

/-- It is a manifold. -/
instance : IsManifold (𝓡 4) ∞ (col.Filled p q) := OpenGluing.isManifold (col.isSmooth_handle p q)

/-- It is a manifold of class one. -/
instance : IsManifold (𝓡 4) 1 (col.Filled p q) := IsManifold.of_le (n := ∞) (by simp)

/-- It is Hausdorff. -/
instance [T2Space N] [T2Space W] : T2Space (col.Filled p q) := by
  refine OpenGluing.t2Space _ fun x y hx hy => ?_
  rw [col.handle_U p q] at hx
  replace hx : (pairEquiv.symm x).1 = 0 := not_not.1 hx
  replace hy : y ∉ range (col.beltLift p) := fun h => hy ((col.handle_V p q).ge h)
  set R := ‖(pairEquiv.symm x).2‖ + 1
  have hc := col.isCylinderEnd_lift p
  let K : Set (RootSpace p col.angle) :=
    col.lift p '' ((β.lift p '' (closedBall 0 (hyperbolicRadius R) ×ˢ univ)) ×ˢ Ici 0)
  have hK : IsClosed K := by
    have hA : IsClosed ((β.lift p '' (closedBall 0 (hyperbolicRadius R) ×ˢ univ)) ×ˢ Ici (0 : ℝ)) :=
      ((((isCompact_closedBall 0 _).prod isCompact_univ).image
        (β.isOpenEmbedding_lift p).continuous).isClosed).prod isClosed_Ici
    convert (hc.isClosed_tail 0).sdiff (hc.isOpenEmbedding.isOpenMap _ hA.isOpen_compl) using 1
    rw [← image_sdiff hc.isOpenEmbedding.injective]
    refine congrArg (col.lift p '' ·) (Set.ext fun z => ?_)
    exact ⟨fun hz => ⟨⟨mem_univ _, hz.2⟩, not_not.2 hz⟩, fun hz => not_not.1 hz.2⟩
  refine ⟨pairEquiv '' (ball 0 1 ×ˢ ball 0 R), Kᶜ, pairEquiv.isOpenMap _
    (isOpen_ball.prod isOpen_ball), hK.isOpen_compl, ⟨pairEquiv.symm x, ⟨?_, ?_⟩,
      pairEquiv.apply_symm_apply x⟩, fun h => ?_, ?_⟩
  · simp [hx]
  · simp [R]
  · obtain ⟨⟨z, t⟩, ⟨⟨w, -, rfl⟩, -⟩, rfl⟩ := h
    exact hy ⟨(w, t), rfl⟩
  · rintro _ ⟨⟨z₁, z₂⟩, ⟨h1, h2⟩, rfl⟩ hU
    rw [col.handle_U p q] at hU
    replace hU : z₁ ≠ 0 := by
      simpa [handleDomain] using hU
    rw [mem_ball_zero_iff] at h1 h2
    have e : col.handleMap p q (pairEquiv (z₁, z₂)) =
        col.beltLift p (handlePoint q (z₁, z₂)) :=
      congrArg (fun z => col.beltLift p (handlePoint q z)) (pairEquiv.symm_apply_apply _)
    rw [col.handle_σ p q, e, mem_compl_iff, not_not]
    refine ⟨(β.lift p (handlePoint q (z₁, z₂)).1, -Real.log ‖z₁‖),
      ⟨⟨_, ⟨?_, mem_univ _⟩, rfl⟩, ?_⟩, rfl⟩
    · have hp := norm_pos_iff.2 hU
      rw [mem_closedBall_zero_iff]
      show ‖discStretch ‖z₁‖ (z₂ * ((Complex.circleArg z₁ ^ q : Circle) : ℂ))‖ ≤ _
      rcases eq_or_ne z₂ 0 with rfl | hz₂
      · simp [(hyperbolicRadius_pos R).le]
      rw [norm_discStretch hp (mul_ne_zero hz₂ (Circle.coe_ne_zero _)), norm_mul, Circle.norm_coe,
        mul_one]
      refine strictMono_hyperbolicRadius.monotone ?_
      have hi : 0 < ‖z₂‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz₂)
      rcases le_or_gt (‖z₂‖ - ‖z₂‖⁻¹) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos hp.le h).trans
          ((norm_nonneg z₂).trans h2.le)
      · exact (mul_le_of_le_one_left h.le h1.le).trans (by linarith)
    · exact neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) h1.le)

/-- The roots of unity act on real four space by the rotations. -/
@[reducible]
def rotAction : MulAction (Multiplicative (ZMod p)) (EuclideanSpace ℝ (Fin 4)) where
  smul g x := SquareSurface.cornerRot p ((-q : ℤ) : ZMod p) g x
  one_smul x := by
    show SquareSurface.cornerRot p ((-q : ℤ) : ZMod p) 1 x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    show SquareSurface.cornerRot p ((-q : ℤ) : ZMod p) (g * h) x = _
    rw [map_mul]
    rfl

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 4) ∞ W] in
/-- The rotations keep the domain and correspond to the roots of unity. -/
theorem handleMap_rot (g : Multiplicative (ZMod p)) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ handleDomain) :
    SquareSurface.cornerRot p ((-q : ℤ) : ZMod p) g x ∈ handleDomain ∧
      col.handleMap p q (SquareSurface.cornerRot p ((-q : ℤ) : ZMod p) g x) =
        g • col.handleMap p q x := by
  obtain ⟨z, rfl⟩ := pairEquiv.surjective x
  have hz : z.1 ≠ 0 := by simpa [handleDomain] using hx
  rw [cornerRot_pairEquiv]
  refine ⟨?_, ?_⟩
  · show (pairEquiv.symm (pairEquiv _)).1 ≠ 0
    rw [pairEquiv.symm_apply_apply]
    exact mul_ne_zero (Circle.coe_ne_zero _) hz
  · show col.beltLift p (handlePoint q _) = g • col.beltLift p (handlePoint q _)
    rw [pairEquiv.symm_apply_apply, pairEquiv.symm_apply_apply, handlePoint_rot q _ hz,
      smul_beltLift]

end Collar

end FurtherProofs.RationalSurgery.Knot.CassonGordon
