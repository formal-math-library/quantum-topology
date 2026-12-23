/-
The coframe of the three-torus on the shell that is glued to the exterior of a knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Glued
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.Turn

/-!
# A coframe of the torus side of a closure

The piece of the three-torus that is glued to the exterior of a knot has the constant coframe, which
is turned by the first circle coordinate.  This is the field in the coordinates of the tube.

## Main definitions and results

* `FurtherNotions.ClosureFrame.shellField`: the field in the coordinates of the tube.
* `FurtherNotions.ClosureFrame.pieceCoframe`: the coframe.
* `FurtherNotions.ClosureFrame.pieceCoframe_mfderiv`: the coframe in the coordinates of the tube is the
  field, turned by the direction of the disc coordinate.
-/

open Set Filter Function
open scoped Manifold Topology ContDiff Real

noncomputable section

namespace FurtherNotions.ClosureFrame

open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Manifold3.KKT

attribute [local instance] finrank_real_complex_fact'

/-- The coordinates of the three-torus as an angle and a point of the plane of the square. -/
def flatCoords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (2 * π * x 0, ⟨4 * x 1, 2 * x 2⟩)
      map_add' := fun x y => Prod.ext (by simp; ring) (Complex.ext (by simp; ring) (by simp; ring))
      map_smul' := fun c x => Prod.ext (by simp; ring) (Complex.ext (by simp; ring) (by simp; ring))
      invFun := fun v => !₂[v.1 / (2 * π), v.2.re / 4, v.2.im / 2]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp
      right_inv := fun v => by
        have := Real.pi_ne_zero
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> field_simp }

/-- The point of the torus with given coordinates. -/
theorem proj_flatCoords_symm (a : ℝ) (z : ℂ) :
    Manifold.FlatTorus.proj (flatCoords.symm (a, z)) = squareInTorus (Circle.exp a) z := by
  have hπ := Real.pi_ne_zero
  refine Manifold.FlatTorus.piCircle.injective (funext fun i => ?_)
  have h1 : ∀ v : ℝ × ℂ, flatCoords.symm v = !₂[v.1 / (2 * π), v.2.re / 4, v.2.im / 2] :=
    fun _ => rfl
  refine (Manifold.FlatTorus.piCircle_proj _ i).trans
    (Eq.trans ?_ (congrFun (Manifold.FlatTorus.piCircle.apply_symm_apply _) i).symm)
  rw [h1]
  fin_cases i
  · simp; field_simp
  · simp; ring_nf
  · simp; ring_nf

/-- The place in the square of a point of the shell with coordinates `p`. -/
def place (p : ℝ × ℂ) : ℂ := squarePoint (‖p.2‖ ^ 2)⁻¹ (Circle.exp p.1)

/-- The place in the square is smooth on the shell. -/
theorem contDiffAt_place {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) : ContDiffAt ℝ ∞ place p := by
  have hp0 : ‖p.2‖ ^ 2 ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => squarePoint a.1 a.2) ((‖p.2‖ ^ 2)⁻¹, Circle.exp p.1) :=
    contDiffAt_squarePoint (by positivity) (discriminant_pos (by positivity) (circle_re_sq_add _)
      (Or.inl (inv_lt_one_of_one_lt₀ (by nlinarith))))
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (‖q.2‖ ^ 2)⁻¹) p :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt.inv hp0
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (Circle.exp q.1 : ℂ)) p := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp.contDiffAt
  exact h1.comp p (h2.prodMk h3)

/-- The derivative of the map of the shell to the torus, in coordinates. -/
def shellField (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (Complex.imCLM.comp (p.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ)).prod (fderiv ℝ place p)

/-- The map of the shell to the torus has the derivative `shellField`. -/
theorem mfderiv_squareInTorus_place {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) (v : ℝ × ℂ) :
    flatCoords (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q : ℝ × ℂ => squareInTorus (phase q.2) (place q))
      p v) = shellField p v := by
  have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans hp)
  let θ : ℂ → ℝ := fun w => Complex.arg (w / p.2) + Complex.arg p.2
  have hθ : HasFDerivAt θ (Complex.imCLM.comp (p.2⁻¹ • (1 : ℂ →L[ℝ] ℂ))) p.2 := by
    have h1 : HasDerivAt (fun w : ℂ => Complex.log (w / p.2)) (p.2⁻¹) p.2 := by
      have h2 := ((hasDerivAt_id p.2).div_const p.2).clog (by simp [div_self hp0])
      simpa [div_self hp0] using h2
    refine ((Complex.imCLM.hasFDerivAt.comp p.2 h1.complexToReal_fderiv).add_const
      (Complex.arg p.2)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact congrArg (· + Complex.arg p.2) (Complex.log_im _).symm
  have hl : HasFDerivAt (fun q : ℝ × ℂ => (θ q.2, place q)) (shellField p) p :=
    (hθ.comp p hasFDerivAt_snd).prodMk
      ((contDiffAt_place hp).differentiableAt (by simp)).hasFDerivAt
  have hphase : ∀ w : ℂ, w ≠ 0 → phase w = Circle.exp (θ w) := fun w hw => by
    refine Circle.ext ?_
    show _ = ((Circle.exp (Complex.arg (w / p.2) + Complex.arg p.2) : Circle) : ℂ)
    rw [Circle.exp_add, Circle.coe_mul]
    refine (coe_phase hw).trans (Eq.trans ?_
      (congrArg₂ (· * ·) (coe_phase (div_ne_zero hw hp0)).symm (coe_phase hp0).symm))
    rw [norm_div]
    push_cast
    have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
    have h2 : (‖p.2‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp0
    field_simp
  have hev : (fun q : ℝ × ℂ => squareInTorus (phase q.2) (place q)) =ᶠ[𝓝 p]
      Manifold.FlatTorus.proj ∘ fun q => flatCoords.symm (θ q.2, place q) := by
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp0] with q hq
    rw [comp_apply, proj_flatCoords_symm, hphase _ hq]
  have hd := (((Manifold.FlatTorus.contMDiff_proj (d := 3) 1 _).mdifferentiableAt
    one_ne_zero).hasMFDerivAt.comp p (((flatCoords.symm :
      ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp p hl).hasMFDerivAt))
  rw [hev.mfderiv_eq]
  refine (congrArg flatCoords ((DFunLike.congr_fun hd.mfderiv v).trans
    (DFunLike.congr_fun (Manifold.FlatTorus.mfderiv_proj _) _))).trans ?_
  exact flatCoords.apply_symm_apply _

/-- **The coframe of the piece**: the constant coframe, turned by the first circle coordinate. -/
def pieceCoframe (y : piece) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (axisTurn (torusCoord 0 y.1)).comp (flatCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)

/-- The values of the coframe of the piece. -/
theorem pieceCoframe_apply (y : piece) (u : EuclideanSpace ℝ (Fin 3)) :
    pieceCoframe y u = axisTurn (torusCoord 0 y.1) (flatCoords u) := rfl

/-- The coframe of the piece has no zeros. -/
theorem injective_pieceCoframe (y : piece) : Injective (pieceCoframe y) := by
  refine Injective.comp (g := axisTurn (torusCoord 0 y.1)) (fun v w h => ?_) flatCoords.injective
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (mul_left_cancel₀ (Circle.coe_ne_zero _) h2)

/-- The coframe of the piece is continuous. -/
theorem continuous_pieceCoframe :
    Continuous fun u : TangentBundle (𝓡 3) piece => pieceCoframe u.proj u.2 := by
  have h1 : Continuous fun u : TangentBundle (𝓡 3) piece => torusCoord 0 u.proj.1 :=
    (contMDiff_torusCoord 0).continuous.comp
      (continuous_subtype_val.comp (FiberBundle.continuous_proj _ _))
  have h2 : Continuous fun u : TangentBundle (𝓡 3) piece => (u.2 : EuclideanSpace ℝ (Fin 3)) := by
    refine (Manifold.FlatTorus.continuous_tangentBundle_snd.comp ((contMDiff_subtype_val (I := 𝓡 3)
      (n := 1) (U := piece)).continuous_tangentMap le_rfl)).congr fun u => ?_
    exact DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val (I := 𝓡 3) _ u.proj) u.2
  have h3 : Continuous fun u : TangentBundle (𝓡 3) piece =>
      flatCoords (u.2 : EuclideanSpace ℝ (Fin 3)) := flatCoords.continuous.comp h2
  exact h3.fst.prodMk ((continuous_subtype_val.comp h1).mul h3.snd)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1}

omit [T2Space M] in
/-- The map of the shell to the torus is differentiable. -/
theorem mdifferentiableAt_toTorus (T : Knot.Tube K) {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) :
    MDifferentiableAt (𝓡 3) (𝓡 3) (toTorus T) (T 0 p) :=
  (contMDiffAt_toTorus T (norm_pos_iff.1 (one_pos.trans hp)) (discriminant_pos (by positivity)
    (circle_re_sq_add _) (Or.inl (inv_lt_one_of_one_lt₀ (by nlinarith))))).mdifferentiableAt
      (by simp)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The map of the shell to the torus in the coordinates of the tube. -/
theorem toTorus_comp_tube (T : Knot.Tube K) :
    toTorus T ∘ T 0 = fun q => squareInTorus (phase q.2) (place q) := funext fun q => by
  show toTorus T (T 0 (q.1, q.2)) = _
  rw [toTorus, discCoord_apply, (shell_data T).2]
  rfl

omit [T2Space M] in
/-- The derivative of the map of the shell to the torus in the coordinates of the tube. -/
theorem mfderiv_toTorus_tube (T : Knot.Tube K) {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) (v : ℝ × ℂ) :
    flatCoords (mfderiv (𝓡 3) (𝓡 3) (toTorus T) (T 0 p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v)) =
      shellField p v := by
  let D : (ℝ × ℂ → T3) → EuclideanSpace ℝ (Fin 3) := fun f => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v
  have h1 : D (toTorus T ∘ T 0) = mfderiv (𝓡 3) (𝓡 3) (toTorus T) (T 0 p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v) :=
    DFunLike.congr_fun (mfderiv_comp p (mdifferentiableAt_toTorus T hp)
      ((T.contMDiff_self 0).mdifferentiable (by simp) p)) v
  exact (congrArg flatCoords (h1.symm.trans (congrArg D (toTorus_comp_tube T)))).trans
    (mfderiv_squareInTorus_place hp v)

/-- The coframe of the piece in the coordinates of the tube. -/
theorem pieceCoframe_mfderiv (T : Knot.Tube K) {p : ℝ × ℂ} (h₁ : 1 < ‖p.2‖) (h₂ : ‖p.2‖ < 2)
    (hx : T 0 p ∈ exteriorInterior T) (v : ℝ × ℂ) :
    pieceCoframe ((gluing T).σ ⟨T 0 p, hx⟩) (mfderiv (𝓡 3) (𝓡 3) (gluing T).σ ⟨T 0 p, hx⟩
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v)) = axisTurn (phase p.2) (shellField p v) := by
  set x : exteriorInterior T := ⟨T 0 p, hx⟩
  have hxU : x ∈ shellBand T := ⟨p, ⟨trivial, mem_ball_zero_iff.2 h₂⟩, rfl⟩
  have hσ : MDifferentiableAt (𝓡 3) (𝓡 3) (gluing T).σ x :=
    ContMDiffAt.mdifferentiableAt ((isSmooth_gluing T).1 x hxU) (by simp)
  have hev : Subtype.val ∘ (gluing T).σ =ᶠ[𝓝 x] toTorus T ∘ Subtype.val := by
    filter_upwards [(shellBand T).isOpen.mem_nhds hxU] with z hz
    obtain ⟨s, w, g₁, g₂, g⟩ := exists_of_mem_shellBand T hz
    show (toPiece T z.1).1 = toTorus T z.1
    rw [← g, coe_toPiece T g₁.le g₂]
  have hval : ∀ {U : TopologicalSpace.Opens T3} (z : U),
      MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → T3) z := fun z =>
    (contMDiff_subtype_val (n := 1) z).mdifferentiableAt one_ne_zero
  have h1 : ∀ u : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) (𝓡 3) (gluing T).σ x u : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) (toTorus T) (T 0 p) u := fun u => by
    have h2 := (mfderiv_comp x (hval _) hσ).symm.trans (hev.mfderiv_eq.trans
      (mfderiv_comp x (mdifferentiableAt_toTorus T h₁)
        ((contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero)))
    rw [Manifold.mfderiv_opens_subtype_val, Manifold.mfderiv_opens_subtype_val] at h2
    exact DFunLike.congr_fun h2 u
  have h2 : torusCoord 0 ((gluing T).σ x).1 = phase p.2 := by
    show torusCoord 0 (toPiece T x.1).1 = _
    rw [coe_toPiece T h₁.le h₂]
    refine (congrArg (torusCoord 0) (congrFun (toTorus_comp_tube T) p)).trans ?_
    exact torusCoord_zero _ _ _
  rw [← mfderiv_toTorus_tube T h₁, ← h2]
  exact congrArg (pieceCoframe ((gluing T).σ x)) (h1 _)

end FurtherNotions.ClosureFrame

end
