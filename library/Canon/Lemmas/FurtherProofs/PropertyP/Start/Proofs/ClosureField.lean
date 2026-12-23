/-
The map to the circle and the field on the closed manifold of a knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Duals
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.EdgeRates

/-!
# The field on the closed manifold of a knot

The closed manifold of a knot is its exterior with a punctured torus times a circle in place of
the tube.  The angle of a surface exterior and the circle coordinate of the torus part fit together
to a map to the circle, and a field of the sphere that turns the angle next to the tube extends by
the coordinate field of the torus part.

## Main definitions and results

* `FurtherProofs.PropertyP.closedAngle`
* `FurtherProofs.PropertyP.exists_closedField`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

section Push

variable {N Y : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A field that is the image of another along a map turns a function as that one turns its
pull-back. -/
theorem turnRate_of_mfderiv_eq {ι : N → Y} {x : N} (hd : MDifferentiableAt (𝓡 3) (𝓡 3) ι x)
    {Θ : Y → ℂ} (hΘ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) Θ (ι x))
    {V : N → EuclideanSpace ℝ (Fin 3)} {X : Y → EuclideanSpace ℝ (Fin 3)}
    (hX : X (ι x) = mfderiv (𝓡 3) (𝓡 3) ι x (V x)) :
    turnRate X Θ (ι x) = turnRate V (Θ ∘ ι) x := by
  have h : ∀ u : Y → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (ι x) →
      rateAlong X u (ι x) = rateAlong V (u ∘ ι) x := fun u hu =>
    (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (ι x)) hX).trans
      (DFunLike.congr_fun (mfderiv_comp x hu hd) (V x)).symm
  unfold turnRate
  rw [h (fun y => (Θ y).im) (MDifferentiableAt.comp (g := fun z : ℂ => z.im) _
      Complex.imCLM.differentiableAt.mdifferentiableAt hΘ),
    h (fun y => (Θ y).re) (MDifferentiableAt.comp (g := fun z : ℂ => z.re) _
      Complex.reCLM.differentiableAt.mdifferentiableAt hΘ)]
  rfl

end Push

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The complement of the closed tube is the open exterior. -/
theorem mem_exteriorInterior_iff (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (x : SphereThree) : x ∈ exteriorInterior T ↔ 0 < E.height x := by
  rw [hX.height_pos_iff]
  by_cases hx : x ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hx
    rw [apply_mem_exteriorInterior_iff]
    constructor
    · rintro h ⟨⟨z, v⟩, ⟨-, hv⟩, e⟩
      have e' := hX.isSeifertFramedTube.1.isOpenEmbedding.injective (e.trans (hT t w))
      rw [mem_closedBall_zero_iff, (Prod.ext_iff.1 e').2] at hv
      exact h.not_ge hv
    · exact fun h => not_le.1 fun hw =>
        h ⟨(Circle.exp t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, (hT t w).symm⟩
  · refine iff_of_true ?_ ?_
    · show 0 < GaugeAnalysis.KnotExterior.levelFn T x
      rw [GaugeAnalysis.KnotExterior.levelFn_of_notMem T hx]
      exact one_pos
    · rintro ⟨⟨z, v⟩, -, rfl⟩
      exact hx ⟨(Complex.arg z, v), (hT _ _).trans (by rw [Circle.exp_arg]; rfl)⟩

/-- The angle of the exterior and the circle coordinate of the torus part. -/
def closedAngle (φ : SphereThree → ℂ) : Closed T → ℂ :=
  glueFun T (fun x => φ x.1) fun y => (torusCoord 0 y.1 : ℂ)

/-- The two parts of the angle agree on the shell. -/
theorem closedAngle_agree (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {x : exteriorInterior T} (hx : x ∈ shellBand T) :
    (torusCoord 0 (toPiece T x.1).1 : ℂ) = φ x.1 := by
  obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
  rw [← e, coe_toPiece T h₁.le h₂, torusCoord_zero_toTorus,
    coe_phase (norm_pos_iff.1 (one_pos.trans h₁)), show T 0 (t, w) = _ from hT t w,
    hX.angle_tube _ w (by linarith) h₂]

/-- The angle on the torus part. -/
theorem closedAngle_inr (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (y : piece) : closedAngle T φ ((gluing T).inr y) = (torusCoord 0 y.1 : ℂ) :=
  glueFun_inr T (g := fun y => (torusCoord 0 y.1 : ℂ))
    (fun _ hx => closedAngle_agree T hX hT hx) y

/-- The angle is smooth. -/
theorem contMDiff_closedAngle (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (closedAngle T φ) :=
  contMDiff_glueFun T (hX.isSheet.contMDiff.comp contMDiff_subtype_val)
    ((contMDiff_coe_sphere.comp (contMDiff_torusCoord 0)).comp contMDiff_subtype_val)
    fun _ hx => closedAngle_agree T hX hT hx

/-- The angle has norm one. -/
theorem norm_closedAngle (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (p : Closed T) : ‖closedAngle T φ p‖ = 1 := by
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · exact hX.isSheet.norm_eq_one _ ((mem_exteriorInterior_iff T hX hT _).1 x.2).le
  · exact (congrArg norm (closedAngle_inr T hX hT y)).trans (Circle.norm_coe _)

/-- A constant field of the torus turns the coordinates at constant speed. -/
theorem turnRate_torusCoord (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) (y : piece) :
    turnRate (fun _ : piece => v) (fun z => (torusCoord i z.1 : ℂ)) y = 2 * Real.pi * v i := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun z : T3 => (torusCoord i z : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_torusCoord i)
  refine (turnRate_of_mfderiv_eq (ι := (Subtype.val : piece → T3)) (X := fun _ => v)
    (Θ := fun z : T3 => (torusCoord i z : ℂ))
    ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))
    ((hs _).mdifferentiableAt (by simp))
    (by rw [Manifold.mfderiv_opens_subtype_val]; rfl)).symm.trans ?_
  obtain ⟨x, hx⟩ := Manifold.FlatTorus.proj_surjective y.1
  have hc : ∀ x : EuclideanSpace ℝ (Fin 3), (torusCoord i (Manifold.FlatTorus.proj x) : ℂ) =
      Complex.exp ((2 * Real.pi * x i : ℝ) * Complex.I) := fun x => by
    rw [torusCoord, Manifold.FlatTorus.piCircle_proj, Circle.coe_exp]
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 2 * Real.pi * x i)
      ((2 * Real.pi) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.const_mul _
  have hi : rateAlong (fun _ => v) (fun z : T3 => (torusCoord i z : ℂ).im) y.1 =
      Real.cos (2 * Real.pi * x i) * (2 * Real.pi * v i) := by
    rw [rateAlong, ← hx, Manifold.FlatTorus.mfderiv_proj_eq_fderiv,
      show (fun z : T3 => (torusCoord i z : ℂ).im) ∘ Manifold.FlatTorus.proj =
        fun x => Real.sin (2 * Real.pi * x i) from funext fun x => by
          rw [comp_apply, hc, Complex.exp_ofReal_mul_I_im], hd.sin.fderiv]
    rfl
  have hr : rateAlong (fun _ => v) (fun z : T3 => (torusCoord i z : ℂ).re) y.1 =
      -Real.sin (2 * Real.pi * x i) * (2 * Real.pi * v i) := by
    rw [rateAlong, ← hx, Manifold.FlatTorus.mfderiv_proj_eq_fderiv,
      show (fun z : T3 => (torusCoord i z : ℂ).re) ∘ Manifold.FlatTorus.proj =
        fun x => Real.cos (2 * Real.pi * x i) from funext fun x => by
          rw [comp_apply, hc, Complex.exp_ofReal_mul_I_re], hd.cos.fderiv]
    rfl
  rw [turnRate, hi, hr, ← hx, hc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination 2 * Real.pi * v i * Real.sin_sq_add_cos_sq (2 * Real.pi * x i)

/-- The turn rate of a multiple of a field. -/
theorem turnRate_smul {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (Y : N → EuclideanSpace ℝ (Fin 3)) (a : N → ℝ) (Θ : N → ℂ) (x : N) :
    turnRate (fun y => a y • Y y) Θ x = a x * turnRate Y Θ x := by
  have h : ∀ u : N → ℝ, rateAlong (fun y => a y • Y y) u x = a x * rateAlong Y u x := fun u =>
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x).map_smul _ _
  simp only [turnRate, h]
  ring

/-- **The field on the closed manifold.** A field of the sphere that turns the angle at unit speed
next to the tube extends, from any positive height on, to a field that turns the angle of the closed
manifold at unit speed wherever the given one does and on the torus part. -/
theorem exists_closedField (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {V : SphereThree → EuclideanSpace ℝ (Fin 3)}
    (hVs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) SphereThree))
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 3 / 4) :
    ∃ X : Closed T → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 3) (Closed T))) ∧
      (∀ x : exteriorInterior T, κ ≤ E.height x →
        X ((gluing T).inl x) = mfderiv (𝓡 3) (𝓡 3) (gluing T).inl x (V x)) ∧
      ∀ p, (∀ x : exteriorInterior T, (gluing T).inl x = p → turnRate V φ x = 1) →
        turnRate X (closedAngle T φ) p = 1 := by
  set ι := (gluing T).inl
  set j := (gluing T).inr
  have hιd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι := fun x =>
    (gluing T).isLocalDiffeomorphAt_inl (isSmooth_gluing T) x
  have hjd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j := fun y =>
    (gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) y
  have hι : Injective ι := (gluing T).inl_injective
  have hj : Injective j := (gluing T).inr_injective
  have hh := E.isCompactSide.contMDiff
  let ρ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s / κ - 1)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hρ0 : ∀ s, s ≤ κ / 2 → ρ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hκ]; linarith)
  have hρ1 : ∀ s, κ ≤ s → ρ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hκ]; linarith)
  let f : exteriorInterior T → ℝ := fun x => ρ (E.height x)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := (hρ.contMDiff.comp hh).comp contMDiff_subtype_val
  set χ : Closed T → ℝ := extend ι f 0
  have hχι : ∀ x, χ (ι x) = f x := fun x => hι.extend_apply _ _ x
  have hχ0 : ∀ p ∉ range ι, χ p = 0 := fun p hp => extend_apply' _ _ _ hp
  have hmem := mem_exteriorInterior_iff T hX hT
  have hK : IsCompact {x : exteriorInterior T | κ / 2 ≤ E.height x} := by
    rw [Subtype.isCompact_iff, show {x : exteriorInterior T | κ / 2 ≤ E.height x} =
      Subtype.val ⁻¹' {x | κ / 2 ≤ E.height x} from rfl, image_preimage_eq_of_subset]
    · exact (isClosed_le continuous_const hh.continuous).isCompact
    · rw [Subtype.range_coe_subtype]
      exact fun x (hx : κ / 2 ≤ E.height x) => (hmem x).2 (by linarith)
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ :=
    Manifold.contMDiff_extend_zero hιd hι hf hK fun x hx => hρ0 _ (not_le.1 hx).le
  -- a point off the torus part is far from the tube
  have hout : ∀ x : exteriorInterior T, E.height x < 1 → ι x ∈ range j := fun x hx => by
    obtain ⟨z, w, e, -, hw⟩ := exists_tube_of_height_lt hX ((hmem _).1 x.2).le hx
    refine ⟨(gluing T).σ x, (gluing T).inr_σ ⟨(Complex.arg z, w),
      ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, ?_⟩⟩
    rw [e]
    exact (hT _ _).trans (by rw [Circle.exp_arg])
  set v : EuclideanSpace ℝ (Fin 3) :=
    (2 * Real.pi)⁻¹ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let A : exteriorInterior T → EuclideanSpace ℝ (Fin 3) := fun x => f x • V x
  let B : piece → EuclideanSpace ℝ (Fin 3) := fun y => (1 - χ (j y)) • v
  have hA : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, A x⟩ : TangentBundle (𝓡 3) (exteriorInterior T)) :=
    hf.smul_section (Manifold.contMDiff_opens_vectorField hVs)
  have hB : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, B y⟩ : TangentBundle (𝓡 3) piece) :=
    (contMDiff_const.sub (hχ.comp hjd.contMDiff)).smul_section
      (contMDiff_const.smul_section (Manifold.contMDiff_opens_vectorField
        (Manifold.FlatTorus.contMDiff_torusFrame 0)))
  let X₁ : Closed T → EuclideanSpace ℝ (Fin 3) := fun p =>
    Manifold.pushFieldZero (I := 𝓡 3) (J := 𝓡 3) ι (fun x => A x) p
  let X₂ : Closed T → EuclideanSpace ℝ (Fin 3) := fun p =>
    Manifold.pushFieldZero (I := 𝓡 3) (J := 𝓡 3) j (fun y => B y) p
  have hX₁ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun p => (⟨p, X₁ p⟩ : TangentBundle (𝓡 3) (Closed T)) :=
    Manifold.contMDiff_pushFieldZero hιd hι hA hK fun x hx => by
      show f x • V x = 0
      rw [show f x = 0 from hρ0 _ (not_le.1 hx).le, zero_smul]
  have hX₂ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun p => (⟨p, X₂ p⟩ : TangentBundle (𝓡 3) (Closed T)) := by
    refine Manifold.contMDiff_pushFieldZero_of_isClosed_image hjd hj hB
      (K := {y | j y ∉ ι '' {x | κ < E.height x}}) ?_ fun y hy => ?_
    · rw [show j '' {y | j y ∉ ι '' {x | κ < E.height x}} = (ι '' {x | κ < E.height x})ᶜ from ?_]
      · exact ((gluing T).isOpenEmbedding_inl.isOpenMap _ ((isOpen_lt continuous_const
          hh.continuous).preimage continuous_subtype_val)).isClosed_compl
      · ext p
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hp
          obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
          · have hx : E.height x ≤ κ := not_lt.1 fun h => hp ⟨x, h, rfl⟩
            obtain ⟨y, hy⟩ := hout x (by linarith)
            exact ⟨y, fun h => hp (by rwa [hy] at h), hy⟩
          · exact ⟨y, hp, rfl⟩
    · obtain ⟨x, hx, e⟩ := not_not.1 hy
      show (1 - χ (j y)) • v = 0
      rw [← e, hχι, show f x = 1 from hρ1 _ (le_of_lt hx), sub_self, zero_smul]
  have h₁ : ∀ x, X₁ (ι x) = mfderiv (𝓡 3) (𝓡 3) ι x (A x) := fun x =>
    Manifold.pushFieldZero_apply hι _ x
  have h₁' : ∀ p ∉ range ι, X₁ p = 0 := fun p hp => Manifold.pushFieldZero_of_notMem_range _ hp
  have h₂ : ∀ y, X₂ (j y) = mfderiv (𝓡 3) (𝓡 3) j y (B y) := fun y =>
    Manifold.pushFieldZero_apply hj _ y
  have h₂' : ∀ p ∉ range j, X₂ p = 0 := fun p hp => Manifold.pushFieldZero_of_notMem_range _ hp
  refine ⟨fun p => X₁ p + (1 : ℝ) • X₂ p, hX₁.add_section (contMDiff_const.smul_section hX₂),
    fun x hx => ?_, fun p hp => ?_⟩
  · have h0 : X₂ (ι x) = 0 := by
      by_cases hx' : ι x ∈ range j
      · obtain ⟨y, hy⟩ := hx'
        rw [← hy, h₂, show B y = 0 by
          show (1 - χ (j y)) • v = 0
          rw [hy, hχι, show f x = 1 from hρ1 _ hx, sub_self, zero_smul]]
        exact map_zero _
      · exact h₂' _ hx'
    show X₁ (ι x) + (1 : ℝ) • X₂ (ι x) = _
    rw [h0, smul_zero, add_zero, h₁, show A x = V x by
      show f x • V x = V x
      rw [show f x = 1 from hρ1 _ hx, one_smul]]
  · have hΘ := (contMDiff_closedAngle T hX hT).mdifferentiableAt (by simp) (x := p)
    have hz : ∀ X : Closed T → EuclideanSpace ℝ (Fin 3), X p = 0 →
        turnRate X (closedAngle T φ) p = 0 := fun X h0 => by
      have h : ∀ u : Closed T → ℝ, rateAlong X u p = 0 := fun u => by
        rw [rateAlong, h0]
        exact map_zero _
      rw [turnRate, h, h]
      ring
    have t₁ : turnRate X₁ (closedAngle T φ) p = χ p := by
      by_cases hp' : p ∈ range ι
      · obtain ⟨x, rfl⟩ := hp'
        refine (turnRate_of_mfderiv_eq ((hιd x).contMDiffAt.mdifferentiableAt (by simp)) hΘ
          (h₁ x)).trans ((turnRate_smul (fun x => V x.1) f _ x).trans ?_)
        rw [show turnRate (fun x : exteriorInterior T => V x.1) (closedAngle T φ ∘ ι) x = 1 from
          (turnRate_of_mfderiv_eq (ι := (Subtype.val : exteriorInterior T → SphereThree))
            ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))
            (hX.isSheet.contMDiff.mdifferentiableAt (by simp)) (X := V)
            (by rw [Manifold.mfderiv_opens_subtype_val]; rfl)).symm.trans (hp x rfl), mul_one, hχι]
      · rw [hz _ (h₁' p hp'), hχ0 p hp']
    have t₂ : turnRate X₂ (closedAngle T φ) p = 1 - χ p := by
      by_cases hp' : p ∈ range j
      · obtain ⟨y, rfl⟩ := hp'
        refine (turnRate_of_mfderiv_eq ((hjd y).contMDiffAt.mdifferentiableAt (by simp)) hΘ
          (h₂ y)).trans ((turnRate_smul (fun _ => v) (fun y => 1 - χ (j y)) _ y).trans ?_)
        rw [show closedAngle T φ ∘ j = fun z => (torusCoord 0 z.1 : ℂ) from
          funext (closedAngle_inr T hX hT), turnRate_torusCoord,
          show 2 * Real.pi * v 0 = 1 by simp [v]; field_simp, mul_one]
      · rw [hz _ (h₂' p hp')]
        obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
        · have hx : 1 ≤ E.height x := not_lt.1 fun h => hp' (hout x h)
          rw [show χ ((gluing T).proj (Sum.inl x)) = f x from hχι x,
            show f x = 1 from hρ1 _ (by linarith), sub_self]
        · exact absurd (mem_range_self y) hp'
    rw [turnRate_add_smul X₁ X₂ (fun _ => 1), t₁, t₂]
    ring

end FurtherProofs.PropertyP

end
