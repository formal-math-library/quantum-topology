/-
The infinitesimal action of the gauge group on the connections of a surface bundle.
-/
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.GaugePath

/-!
# The infinitesimal action of the gauge group

A section `ζ` of the adjoint bundle, read as an equivariant function on the total space, acts on
connections by the variation `d_A ζ = dζ + [A, ζ]`: this is the derivative of the pullbacks by a
path of gauge transformations with velocity `ζ`.

## Main results

* `FurtherTheorems.ClassicalChernSimons.variation_gaugePath`.
-/

open Bundle MulOpposite Set Manifold ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {A : P.Connection} {Φ : ℝ → P.Gauge} {γ : ℝ → P.Connection}

omit [FiniteDimensional ℝ E] in
variable (A) in
/-- The velocity of a smooth path of gauge transformations is smooth. -/
theorem contMDiff_gaugeVelocity (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ)) :
    ContMDiff (pathModel P) 𝓘(ℝ, E) ∞ fun z => @id E (gaugeVelocity A Φ z) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    Manifold.contMDiff_tangentBundle_mk (fun _ _ => rfl) contMDiff_id contMDiff_const
  have h2 : ContMDiff P.IQ P.IQ.tangent ∞
      fun q : P.bundle.E => (⟨q, 0⟩ : TangentBundle P.IQ P.bundle.E) :=
    contMDiff_zeroSection ℝ (TangentSpace P.IQ : P.bundle.E → Type)
  exact A.2.contMDiff.comp ((hΦ.contMDiff_tangentMap le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm.comp
      ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd))))

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The derivative of the path of a point, through the map of the path. -/
theorem mfderiv_gaugePathMap_line (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ)) (t : ℝ)
    (q : P.bundle.E) :
    (mfderiv (pathModel P) P.IQ (gaugePathMap Φ) (t, q) ((1, 0) : ℝ × P.EQ) : P.EQ) =
      mfderiv 𝓘(ℝ, ℝ) P.IQ (fun t => (Φ t).toDiffeomorph q) t (1 : ℝ) := by
  have e := mfderiv_comp_apply_of_eq (g := gaugePathMap Φ) (f := fun t : ℝ => (t, q)) t
    (hΦ.mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const) rfl
    (1 : ℝ)
  rw [mfderiv_prod_left] at e
  exact e.symm

omit [FiniteDimensional ℝ E] in
/-- The velocity of a path of gauge transformations is equivariant. -/
theorem gaugeVelocity_smul (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ)) (g : G) (t : ℝ)
    (q : P.bundle.E) :
    gaugeVelocity A Φ (t, op g • q) = LieGroup.adjoint I G g⁻¹ (gaugeVelocity A Φ (t, q)) := by
  have hA : P.bundle.IsConnection I P.IQ P.isSmooth A.1 := A.2
  have key : ∀ (x p : P.bundle.E) (u v : P.EQ), p = op g • x →
      v = (mfderiv P.IQ P.IQ (fun r : P.bundle.E => op g • r) x u : P.EQ) →
      A.1 p v = LieGroup.adjoint I G g⁻¹ (A.1 x u) := by
    rintro x _ u _ rfl rfl
    exact hA.equivariant g x u
  refine key (gaugePathMap Φ (t, q)) _ _ _ ((Φ t).map_smul g q) ?_
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) P.IQ (fun t => (Φ t).toDiffeomorph q) t :=
    (hΦ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have e := mfderiv_comp_apply_of_eq (g := fun r : P.bundle.E => op g • r)
    (f := fun t => (Φ t).toDiffeomorph q) t ((P.isSmooth.contMDiff_smul.comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)) hd rfl (1 : ℝ)
  rw [show ((fun r : P.bundle.E => op g • r) ∘ fun t => (Φ t).toDiffeomorph q) =
    fun t => (Φ t).toDiffeomorph (op g • q) from funext fun t => ((Φ t).map_smul g q).symm] at e
  refine (mfderiv_gaugePathMap_line hΦ t (op g • q)).trans (e.trans ?_)
  exact congrArg (fun v : P.EQ => (mfderiv P.IQ P.IQ (fun r : P.bundle.E => op g • r)
    (gaugePathMap Φ (t, q)) v : P.EQ)) (mfderiv_gaugePathMap_line hΦ t q).symm

/-- **The infinitesimal action.** The pullbacks of a connection by a path of gauge transformations
have the derivative `d_A ζ` for the velocity `ζ` of the path. -/
theorem variation_gaugePath (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ))
    (hγ : ∀ t, P.IsPullback (Φ t) (γ t) A) {t : ℝ} {a : P.Variation}
    (ha : P.HasVariation γ t 1 a) (q : P.bundle.E) (w : TangentSpace P.IQ q) :
    a.1 q w = @id (GroupLieAlgebra I G)
        (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (gaugeVelocity A Φ (t, q))) q w) +
      ⁅(γ t).1 q w, gaugeVelocity A Φ (t, q)⁆ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hA : P.bundle.IsConnection I P.IQ P.isSmooth A.1 := A.2
  have hγs := isSmoothFamily_gaugePath hΦ hγ
  have hζ := contMDiff_gaugeVelocity A hΦ
  let e₀ : ℝ × P.EQ := (1, 0)
  let e₁ : ℝ × P.EQ := (0, w)
  let θ (z : ℝ × P.bundle.E) : TangentSpace (pathModel P) z →L[ℝ] GroupLieAlgebra I G :=
    A.1 (gaugePathMap Φ z) ∘L mfderiv (pathModel P) P.IQ (gaugePathMap Φ) z
  let φ : ∀ z : ℝ × P.bundle.E, TangentSpace (pathModel P) z →L[ℝ] GroupLieAlgebra I G :=
    LieGroup.familyForm fun t => (γ t).1
  let T : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let τ (z : ℝ × P.bundle.E) : TangentSpace (pathModel P) z [⋀^Fin 1]→L[ℝ] E :=
    (T (gaugeVelocity A Φ z)).compContinuousAlternatingMap
      (differential (pathModel P) (Prod.fst : ℝ × P.bundle.E → ℝ) z)
  -- the curvature vanishes, as the velocity is vertical
  have h0 : LieGroup.curvatureForm I (pathModel P) θ (t, q) e₀ e₁ = 0 := by
    refine (LieGroup.curvatureForm_comp_mfderiv hΦ
      (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections A.2) (t, q) e₀
        e₁).trans ?_
    obtain ⟨η, hη⟩ := SurfaceBundle.exists_eq_mfderiv_orbit (gaugePathMap Φ (t, q))
      (u := mfderiv (pathModel P) P.IQ (gaugePathMap Φ) (t, q) e₀) (by
        have e := mfderiv_comp_apply_of_eq (g := P.bundle.proj) (f := gaugePathMap Φ) (t, q)
          (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
          (hΦ.mdifferentiableAt (by simp)) rfl e₀
        rw [show P.bundle.proj ∘ gaugePathMap Φ = P.bundle.proj ∘ Prod.snd from
          funext fun z => (Φ z.1).proj_apply z.2] at e
        have e' := mfderiv_comp_apply_of_eq (g := P.bundle.proj)
          (f := (Prod.snd : ℝ × P.bundle.E → P.bundle.E)) (t, q)
          (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
          (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := P.IQ)) rfl e₀
        rw [mfderiv_snd] at e'
        exact e.symm.trans (e'.trans (map_zero _)))
    exact (congrArg (fun v : P.EQ => LieGroup.curvatureForm I P.IQ A.1 (gaugePathMap Φ (t, q)) v
      (mfderiv (pathModel P) P.IQ (gaugePathMap Φ) (t, q) e₁)) hη.symm).trans
        (hA.curvatureForm_vertical _ η _)
  have hφs : ContMDiff (pathModel P).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (pathModel P) (ℝ × P.bundle.E) => @id E (φ v.1 v.2) :=
    LieGroup.contMDiff_familyForm (fun t => (γ t).1) hγs
  have h1 := ChernSimons.Universal.curvatureForm_eq_extDeriv θ (t, q) e₀ e₁
  have h2 := ChernSimons.Universal.curvatureForm_eq_extDeriv φ (t, q) e₀ e₁
  have h3 : LieGroup.curvatureForm I (pathModel P) φ (t, q) e₀ e₁ = a.1 q w :=
    LieGroup.curvatureForm_family_mixed (fun t => (γ t).1)
      (LieGroup.differentiableWithinAt_formInChart_family (fun t => (γ t).1) hγs (t, q)) (1 : ℝ) w
        (ha q w)
  have hdt : ∀ (z : ℝ × P.bundle.E) (v : ℝ × P.EQ),
      differential (pathModel P) (Prod.fst : ℝ × P.bundle.E → ℝ) z ![v] = v.1 := fun z v => by
    refine (differential_apply mdifferentiableAt_fst v).trans ?_
    rw [mfderiv_fst]
    rfl
  have hθ : LieGroup.oneForm θ = LieGroup.oneForm φ + τ := funext fun z =>
    ContinuousAlternatingMap.ext_fin_one (E := ℝ × P.EQ) fun v => by
      have hv : v = ((0, v.2) : ℝ × P.EQ) + v.1 • ((1, 0) : ℝ × P.EQ) := by ext <;> simp
      refine (congrArg (θ z) hv).trans (((map_add (θ z) _ _).trans
        (congrArg₂ (· + ·) ?_ (map_smul (θ z) _ _))).trans
          (congrArg (fun r : ℝ => φ z v + r • gaugeVelocity A Φ z) (hdt z v).symm))
      exact (gaugePath_apply hΦ hγ z.1 z.2 v.2).symm.trans
        (LieGroup.familyForm_apply (fun t => (γ t).1) z v).symm
  have hs := isSmoothForm_functionForm (I := pathModel P)
    (contMDiff_fst : ContMDiff (pathModel P) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × P.bundle.E → ℝ))
  have h5 : extDeriv (pathModel P) τ (t, q) ![e₀, e₁] =
      -@id E (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (gaugeVelocity A Φ (t, q))) q w) := by
    have hslice := mfderiv_comp_apply_of_eq (g := fun z => @id E (gaugeVelocity A Φ z))
      (f := fun q : P.bundle.E => (t, q)) q (hζ.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) rfl w
    rw [mfderiv_prod_right] at hslice
    refine (extDeriv_bilinear_comp_apply T (f := fun z => @id E (gaugeVelocity A Φ z))
      (hζ.mdifferentiableAt (by simp)) (hs.extDeriv.differentiableWithinAt (t, q))
        ![e₀, e₁]).trans ?_
    rw [extDeriv_extDeriv hs, Fin.sum_univ_two]
    have r0 : Fin.removeNth (0 : Fin 2) ![e₀, e₁] = ![e₁] := funext fun i => by
      fin_cases i; rfl
    have r1 : Fin.removeNth (1 : Fin 2) ![e₀, e₁] = ![e₀] := funext fun i => by
      fin_cases i; rfl
    let L : ℝ × P.EQ →L[ℝ] E :=
      mfderiv (pathModel P) 𝓘(ℝ, E) (fun z => @id E (gaugeVelocity A Φ z)) (t, q)
    let δ : (ℝ × P.EQ) [⋀^Fin 1]→L[ℝ] ℝ :=
      differential (pathModel P) (Prod.fst : ℝ × P.bundle.E → ℝ) (t, q)
    have k0 : T (L e₀) (δ (Fin.removeNth (0 : Fin 2) ![e₀, e₁])) = 0 := by
      rw [r0, show δ ![e₁] = 0 from hdt (t, q) e₁, map_zero]
    have k1 : T (L e₁) (δ (Fin.removeNth (1 : Fin 2) ![e₀, e₁])) = L e₁ := by
      rw [r1, show δ ![e₀] = 1 from hdt (t, q) e₀]
      exact one_smul ℝ (L e₁)
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ((-1 : ℤ) ^ 0 • ·) k0)
      (congrArg ((-1 : ℤ) ^ 1 • ·) k1)) (map_zero (T (gaugeVelocity A Φ (t, q))))).trans ?_
    rw [smul_zero, zero_add, add_zero, pow_one, neg_one_smul]
    exact congrArg Neg.neg hslice.symm
  have hτs : IsSmoothForm (pathModel P) τ := IsSmoothForm.bilinear_comp T hζ hs.extDeriv
  let B := LieGroup.lieBracketCLM I G
  let x : E := gaugeVelocity A Φ (t, q)
  let y : E := (γ t).1 q w
  let z : E := mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (gaugeVelocity A Φ (t, q))) q w
  have hφ₀ : B (φ (t, q) e₀) (φ (t, q) e₁) = 0 := by
    rw [show φ (t, q) e₀ = @id E 0 from
      (LieGroup.familyForm_apply (fun t => (γ t).1) (t, q) e₀).trans (map_zero _)]
    exact (congrArg (fun L : E →L[ℝ] E => L (φ (t, q) e₁)) (map_zero B)).trans rfl
  have h7 : (0 : E) = (@id E (a.1 q w) + -z) + B x y := by
    refine (congrArg (@id E) h0.symm).trans (h1.trans (congrArg₂ (· + ·) ?_ ?_))
    · rw [hθ, extDeriv_add (LieGroup.isSmoothForm_oneForm hφs) hτs]
      refine congrArg₂ (· + ·) ?_ h5
      exact (add_zero _).symm.trans ((congrArg (_ + ·) hφ₀.symm).trans
        (h2.symm.trans (congrArg (@id E) h3)))
    · exact congrArg (B x) (gaugePath_apply hΦ hγ t q w).symm
  have h8 : B y x = -B x y := ChernSimons.Universal.lieBracketCLM_skew x y
  have h9 : ∀ u b : E, 0 = u + -z + b → u = z + -b := fun u b h =>
    sub_eq_zero.1 ((by abel : u - (z + -b) = u + -z + b).trans h.symm)
  exact (h9 _ _ h7).trans (congrArg (z + ·) h8.symm)

end FurtherTheorems.ClassicalChernSimons

end
