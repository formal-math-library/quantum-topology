/-
The interpolation of two classifying maps of a path of flat connections.
-/
import Canon.ChernSimons.Classical.Prequantum
import Canon.Lemmas.Gauge.BundleProduct
import Canon.Lemmas.Gauge.ClassifyingHomotopy
import Canon.Lemmas.Gauge.HyperplaneFlat

/-!
# Interpolation along paths of flat connections

Two maps of `ℝ × P` whose slices classify a path of flat connections pull the universal
connection back to connections that agree along the slices.  The segment between the two is flat
along the hyperplanes without component along the path, so a classifying map of it covers a map
of bases along which the Chern–Weil form vanishes.

## Main results

* `ChernSimons.SurfaceBundle.exists_flatInterpolation`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

variable (P) in
/-- The model of `ℝ × P`. -/
private abbrev pathModel := 𝓘(ℝ, ℝ).prod P.IQ

variable (P) in
/-- The model of `ℝ × (ℝ × P)`. -/
private abbrev squareModel := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ)

/-- **The interpolation.**  Two maps of `ℝ × P` whose slices classify the same flat connections
are joined, up to maps with the same pullbacks, by a map whose sides are paths of classifying
maps and along whose base the Chern–Weil form vanishes. -/
theorem exists_flatInterpolation [CompleteSpace E] {γ : ℝ → P.Connection}
    (hflat : ∀ t, (γ t).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    {K J : ℝ × P.bundle.E → D.bundle.E} (hK : ContMDiff P.pathModel D.IP ∞ K)
    (hKg : ∀ (g : G) t q, K (t, op g • q) = op g • K (t, q))
    (hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hJ : ContMDiff P.pathModel D.IP ∞ J) (hJg : ∀ (g : G) t q, J (t, op g • q) = op g • J (t, q))
    (hJs : ∀ t, (fun q => J (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1) :
    ∃ (W : ℝ × (ℝ × P.bundle.E) → D.bundle.E) (w : ℝ × (ℝ × P.surface.carrier) → D.B),
      ContMDiff P.squareModel D.IP ∞ W ∧
      (∀ (g : G) s t q, W (s, (t, op g • q)) = op g • W (s, (t, q))) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB ∞ w ∧
      (∀ s t q, w (s, (t, P.bundle.proj q)) = D.bundle.proj (W (s, (t, q)))) ∧
      Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB w D.chernWeilForm = 0 ∧
      (∀ t, PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection (γ t).1
        fun z : ℝ × P.bundle.E => W (z.1, (t, z.2))) ∧
      (∀ z, D.connection (W (0, z)) ∘L mfderiv P.pathModel D.IP (fun z => W (0, z)) z =
        D.connection (K z) ∘L mfderiv P.pathModel D.IP K z) ∧
      ∀ z, D.connection (W (1, z)) ∘L mfderiv P.pathModel D.IP (fun z => W (1, z)) z =
        D.connection (J z) ∘L mfderiv P.pathModel D.IP J z := by
  have : SecondCountableTopology P.surface.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) P.surface.carrier
  let _ := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := ℝ) ℝ
  have := P.bundle.isManifold_prodTotal P.IQ 𝓘(ℝ, ℝ) ℝ
  let R := P.bundle.prod ℝ (Homeomorph.refl (ℝ × P.surface.carrier))
  have hR := P.isSmooth.prod 𝓘(ℝ, ℝ) ℝ
  let _ := R.prodTotalChartedSpace (H' := ModelProd ℝ P.HQ) (HX := ℝ) ℝ
  have := R.isManifold_prodTotal P.pathModel 𝓘(ℝ, ℝ) ℝ
  let S := R.prod ℝ (Homeomorph.refl (ℝ × (ℝ × P.surface.carrier)))
  have hS := hR.prod 𝓘(ℝ, ℝ) ℝ
  -- the two connections on `ℝ × P`
  let α₀ : ∀ z : R.E, TangentSpace P.pathModel z →L[ℝ] GroupLieAlgebra I G := fun z =>
    D.connection (K z) ∘L mfderiv P.pathModel D.IP K z
  let α₁ : ∀ z : R.E, TangentSpace P.pathModel z →L[ℝ] GroupLieAlgebra I G := fun z =>
    D.connection (J z) ∘L mfderiv P.pathModel D.IP J z
  have hα₀ : R.IsConnection I P.pathModel hR α₀ :=
    PrincipalBundle.isConnection_comp_mfderiv hR hK (fun g z => hKg g z.1 z.2) D.isConnection
  have hα₁ : R.IsConnection I P.pathModel hR α₁ :=
    PrincipalBundle.isConnection_comp_mfderiv hR hJ (fun g z => hJg g z.1 z.2) D.isConnection
  -- the segment between them
  let β₀ : ∀ x : S.E, TangentSpace P.squareModel x →L[ℝ] GroupLieAlgebra I G := fun x =>
    α₀ (show ℝ × R.E from x).2 ∘L
      mfderiv P.squareModel P.pathModel (fun x : S.E => (show ℝ × R.E from x).2) x
  let β₁ : ∀ x : S.E, TangentSpace P.squareModel x →L[ℝ] GroupLieAlgebra I G := fun x =>
    α₁ (show ℝ × R.E from x).2 ∘L
      mfderiv P.squareModel P.pathModel (fun x : S.E => (show ℝ × R.E from x).2) x
  have hβ₀ : S.IsConnection I P.squareModel hS β₀ := hα₀.prod 𝓘(ℝ, ℝ) ℝ
  have hβ₁ : S.IsConnection I P.squareModel hS β₁ := hα₁.prod 𝓘(ℝ, ℝ) ℝ
  let α : ∀ x : ℝ × (ℝ × P.bundle.E), TangentSpace P.squareModel x →L[ℝ]
      GroupLieAlgebra I G := fun x =>
    (1 - x.1) • β₀ (show S.E from x) + x.1 • β₁ (show S.E from x)
  have hα : S.IsConnection I P.squareModel hS α := by
    have hfst : ContMDiff P.squareModel.tangent 𝓘(ℝ, ℝ) ∞
        fun v : TangentBundle P.squareModel (ℝ × (ℝ × P.bundle.E)) => v.1.1 :=
      (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := P.pathModel) (n := ∞)).comp
        (Bundle.contMDiff_proj _)
    refine ⟨?_, fun g p v => ?_, fun p ξ => ?_⟩
    · exact (((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := E)).smul contDiff_snd).contMDiff.comp
          ((contMDiff_const.sub hfst).prodMk_space hβ₀.contMDiff)).add
        (((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := E)).smul contDiff_snd).contMDiff.comp
          (hfst.prodMk_space hβ₁.contMDiff))
    · show (1 - (show ℝ × R.E from p).1) • β₀ (op g • p) _ +
          (show ℝ × R.E from p).1 • β₁ (op g • p) _ = _
      rw [hβ₀.equivariant, hβ₁.equivariant, ← (LieGroup.adjoint I G g⁻¹).map_smul,
        ← (LieGroup.adjoint I G g⁻¹).map_smul, ← map_add]
      rfl
    · show (1 - (show ℝ × R.E from p).1) • β₀ p _ + (show ℝ × R.E from p).1 • β₁ p _ = ξ
      rw [hβ₀.vertical, hβ₁.vertical, ← add_smul, sub_add_cancel, one_smul]
  have hdim : Module.finrank ℝ (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) ≤ 4 := by simp
  obtain ⟨W₀, hW₀⟩ := D.exists_connectionMap (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) hdim
    P.squareModel S hS α hα
  obtain ⟨W, hW⟩ : ∃ W : ℝ × (ℝ × P.bundle.E) → D.bundle.E,
      ContMDiff P.squareModel D.IP ∞ W ∧
      (∀ (g : G) s t q, W (s, (t, op g • q)) = op g • W (s, (t, q))) ∧
      ∀ x, D.connection (W x) ∘L mfderiv P.squareModel D.IP W x = α x :=
    ⟨W₀, hW₀.1, fun g s t q => hW₀.2.1 g (show S.E from (s, (t, q))), hW₀.2.2⟩
  obtain ⟨w, hw, hwW⟩ := hR.exists_baseMap_prod D.isSmooth (IX := 𝓘(ℝ, ℝ))
    (K := (W : ℝ × R.E → D.bundle.E)) hW.1 fun g s z => hW.2.1 g s z.1 z.2
  -- the slices
  have mfderiv_slice_apply : ∀ (t : ℝ) (z : ℝ × P.bundle.E)
      (v : TangentSpace P.pathModel z),
      mfderiv P.pathModel P.squareModel
          (fun z : ℝ × P.bundle.E => (z.1, (t, z.2))) z v =
        ((v.1, ((0 : ℝ), v.2)) : ℝ × (ℝ × P.EQ)) := fun t z v => by
    rw [mfderiv_prodMk (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_const.prodMk contMDiff_snd).mdifferentiableAt (n := ∞) (by simp)), mfderiv_fst,
      mfderiv_prodMk mdifferentiableAt_const
        (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)), mfderiv_const, mfderiv_snd]
    rfl
  have hι : ∀ t, ContMDiff P.pathModel P.squareModel ∞
      fun z : ℝ × P.bundle.E => (z.1, (t, z.2)) := fun t =>
    (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := P.IQ) (n := ∞)).prodMk
      ((contMDiff_const (I := 𝓘(ℝ, ℝ).prod P.IQ) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (M' := ℝ)).prodMk
        contMDiff_snd)
  have hslice : ∀ (F : ℝ × P.bundle.E → D.bundle.E), ContMDiff P.pathModel D.IP ∞ F →
      (∀ t, (fun q => F (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1) →
      ∀ (t : ℝ) q (v : P.EQ), D.connection (F (t, q))
          (mfderiv P.pathModel D.IP F (t, q) (((0 : ℝ), v) : ℝ × P.EQ)) = (γ t).1 q v :=
      fun F hF hFs t q v => by
    have e := mfderiv_comp_apply_of_eq (g := F) (f := fun q : P.bundle.E => (t, q)) q
      (hF.mdifferentiableAt (by simp))
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)) rfl v
    have hd : mfderiv P.IQ P.pathModel (fun q : P.bundle.E => (t, q)) q v =
        (((0 : ℝ), v) : ℝ × P.EQ) := by
      rw [mfderiv_prod_right]
      rfl
    rw [hd] at e
    exact (congrArg (D.connection (F (t, q))) e.symm).trans
      (ContinuousLinearMap.ext_iff.1 ((hFs t).2.2 q) v)
  have hpull : ∀ t (z : ℝ × P.bundle.E),
      α (z.1, (t, z.2)) ∘L
          mfderiv P.pathModel P.squareModel (fun z : ℝ × P.bundle.E => (z.1, (t, z.2))) z =
        (γ t).1 z.2 ∘L mfderiv P.pathModel P.IQ Prod.snd z := fun t z =>
      ContinuousLinearMap.ext fun v => by
    show α (z.1, (t, z.2)) (mfderiv P.pathModel P.squareModel _ z v) =
      (γ t).1 z.2 (mfderiv P.pathModel P.IQ Prod.snd z v)
    rw [mfderiv_slice_apply, mfderiv_snd]
    show (1 - z.1) • α₀ (show R.E from (t, z.2))
        (mfderiv P.squareModel P.pathModel Prod.snd ((z.1, (t, z.2)) : ℝ × (ℝ × P.bundle.E))
          ((v.1, ((0 : ℝ), v.2)) : ℝ × (ℝ × P.EQ))) +
      z.1 • α₁ (show R.E from (t, z.2))
        (mfderiv P.squareModel P.pathModel Prod.snd ((z.1, (t, z.2)) : ℝ × (ℝ × P.bundle.E))
          ((v.1, ((0 : ℝ), v.2)) : ℝ × (ℝ × P.EQ))) = (γ t).1 z.2 v.2
    rw [mfderiv_snd]
    refine (congrArg₂ (· + ·) (congrArg _ (hslice K hK hKs t z.2 v.2))
      (congrArg _ (hslice J hJ hJs t z.2 v.2))).trans ?_
    rw [← add_smul, sub_add_cancel, one_smul]
  -- flatness along the hyperplanes
  have hαd : ∀ x : ℝ × (ℝ × P.bundle.E), DifferentiableWithinAt ℝ
      (LieGroup.formInChart I P.squareModel α x) (range P.squareModel)
      (extChartAt P.squareModel x x) := fun x =>
    LieGroup.differentiableWithinAt_formInChart hα.contMDiff x
  have hcw : ∀ x : ℝ × (ℝ × P.bundle.E),
      LieGroup.invariantForms.chernWeilForm I P.squareModel D.form α x = 0 := fun x => by
    obtain ⟨s, t, q⟩ := x
    let ℓ : ℝ × (ℝ × P.EQ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ P.EQ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × P.EQ))
    refine LieGroup.chernWeilForm_eq_zero_of_hyperplane D.form ℓ
      (e := ((0 : ℝ), ((1 : ℝ), (0 : P.EQ)))) rfl fun u v hu hv => ?_
    let u' : TangentSpace P.pathModel ((s, q) : ℝ × P.bundle.E) :=
      (Prod.fst (α := ℝ) (β := ℝ × P.EQ) u, (Prod.snd (α := ℝ) (β := ℝ × P.EQ) u).2)
    let v' : TangentSpace P.pathModel ((s, q) : ℝ × P.bundle.E) :=
      (Prod.fst (α := ℝ) (β := ℝ × P.EQ) v, (Prod.snd (α := ℝ) (β := ℝ × P.EQ) v).2)
    have lift : ∀ (a : ℝ × (ℝ × P.EQ)), a.2.1 = 0 →
        mfderiv P.pathModel P.squareModel (fun z : ℝ × P.bundle.E => (z.1, (t, z.2))) (s, q)
          ((a.1, a.2.2) : ℝ × P.EQ) = a := fun a ha => by
      exact (mfderiv_slice_apply t ((s, q) : ℝ × P.bundle.E) _).trans
        (Prod.ext rfl (Prod.ext ha.symm rfl))
    have e := LieGroup.curvatureForm_comp_mfderiv (hι t) hαd ((s, q) : ℝ × P.bundle.E) u' v'
    rw [lift u hu, lift v hv] at e
    refine e.symm.trans ?_
    rw [show (fun z : ℝ × P.bundle.E => α (z.1, (t, z.2)) ∘L
        mfderiv P.pathModel P.squareModel (fun z : ℝ × P.bundle.E => (z.1, (t, z.2))) z) =
      fun z => (γ t).1 z.2 ∘L mfderiv P.pathModel P.IQ Prod.snd z from funext (hpull t)]
    exact (LieGroup.curvatureForm_comp_mfderiv contMDiff_snd
      (fun p => LieGroup.differentiableWithinAt_formInChart (γ t).2.contMDiff p) _ u' v').trans
      ((hflat t).2 q _ _)
  have hend : ∀ (s : ℝ) (z : ℝ × P.bundle.E) (v : TangentSpace P.pathModel z),
      α (s, z) (mfderiv P.pathModel P.squareModel
        (fun z : ℝ × P.bundle.E => (s, z)) z v) =
      (1 - s) • α₀ (show R.E from z) v + s • α₁ (show R.E from z) v := fun s z v => by
    rw [mfderiv_prod_right]
    show (1 - s) • α₀ (show R.E from z)
        (mfderiv P.squareModel P.pathModel Prod.snd
          ((s, z) : ℝ × (ℝ × P.bundle.E)) (((0 : ℝ), v) : ℝ × (ℝ × P.EQ))) +
      s • α₁ (show R.E from z)
        (mfderiv P.squareModel P.pathModel Prod.snd
          ((s, z) : ℝ × (ℝ × P.bundle.E)) (((0 : ℝ), v) : ℝ × (ℝ × P.EQ))) = _
    rw [mfderiv_snd]
    rfl
  refine ⟨W, w, hW.1, hW.2.1, hw,
    fun s t q => hwW s (show R.E from (t, q)), ?_, fun t => ?_, fun z => ?_, fun z => ?_⟩
  · refine hR.eq_zero_of_pullback_prod ?_
    have hkc : (w ∘ Prod.map id R.proj : ℝ × R.E → D.B) = D.bundle.proj ∘ W :=
      funext fun z => hwW z.1 z.2
    erw [← Manifold.pullback_comp (hw.mdifferentiable (by simp))
        ((contMDiff_id.prodMap hR.contMDiff_proj).mdifferentiable (by simp)), hkc,
      Manifold.pullback_comp (D.isSmooth.contMDiff_proj.mdifferentiable (by simp))
        (hW.1.mdifferentiable (by simp)), D.pullback_chernWeilForm,
      ← LieGroup.chernWeilForm_comp_mfderiv hW.1 D.form
        (fun p => LieGroup.differentiableWithinAt_formInChart D.isConnection.contMDiff p)]
    exact (congrArg (LieGroup.invariantForms.chernWeilForm I P.squareModel D.form)
      (funext hW.2.2)).trans
      (funext hcw)
  · refine ⟨hW.1.comp (hι t), fun g s q => hW.2.1 g s t q, fun z => ?_⟩
    refine (comp_mfderiv_comp (hW.1.mdifferentiable (by simp))
      ((hι t).mdifferentiable (by simp)) D.connection z).trans ?_
    rw [hW.2.2]
    exact hpull t z
  all_goals
    refine (comp_mfderiv_comp (hW.1.mdifferentiable (by simp))
      ((contMDiff_const.prodMk contMDiff_id : ContMDiff P.pathModel P.squareModel ∞
        fun z : ℝ × P.bundle.E => (_, z)).mdifferentiable (by simp)) D.connection z).trans ?_
    rw [hW.2.2]
    refine ContinuousLinearMap.ext fun v => (hend _ z v).trans ?_
    simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add]
    rfl

end ChernSimons.SurfaceBundle

end
