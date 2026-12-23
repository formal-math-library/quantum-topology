/-
Frames of the prequantum line bundle from fields of twisted holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.EntryFunction
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsCurve
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PotentialChart
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Tip
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.TipFamily

/-!
# Frames from fields of twisted holomorphic forms

A field of twisted holomorphic forms over the representations is a one-form on the irreducible locus
of the moduli space.  If it has the curvature of the prequantum line bundle off a nowhere dense set,
it is the connection form of frames near every class, reducible ones included, in genus two.

## Main definitions

* `FurtherTheory.Faithful.IsFormField`: smooth fields of twisted holomorphic forms.
* `FurtherTheory.Faithful.IsHiggsForm`: the one-form of a field.
* `FurtherTheory.Faithful.HasBundleCurvature`: one-forms with the curvature of the line bundle.

## Main result

* `FurtherTheory.Faithful.IsFormField.exists_isFrameFamily`
-/

open Complex Filter FlatConnection Function QuantumRep.SUn Set Topology
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Over the markings `h z`, `z` in `U`, and the representations `ρ` with classes in `O` the
functions `B z ρ` are twisted holomorphic forms, compatible with conjugation and smooth in `z`, the
entries of `ρ` and the point of the half-plane together. -/
structure IsFormField (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (U : Set T)
    (O : Set (SpecialUnitaryModuli g n d))
    (B : T → centralHolonomyVariety g _ (specialUnitaryCentre n d) → ℂ → Matrix (Fin n) (Fin n) ℂ) :
    Prop where
  isVarietyForm : ∀ z ∈ U, ∀ ρ, Quotient.mk'' ρ ∈ O → IsVarietyForm (h z) ρ (B z ρ)
  trace_eq_zero : ∀ z ∈ U, ∀ ρ, Quotient.mk'' ρ ∈ O → ∀ x ∈ upperHalfPlaneSet,
    (B z ρ x).trace = 0
  smul_eq : ∀ z ∈ U, ∀ ρ, Quotient.mk'' ρ ∈ O → ∀ k : Matrix.specialUnitaryGroup (Fin n) ℂ,
    ∀ x ∈ upperHalfPlaneSet, B z (ConjAct.toConjAct k • ρ) x = k.1 * B z ρ x * star k.1
  isEntrySmoothAt : ∀ z ∈ U, ∀ ρ, Quotient.mk'' ρ ∈ O → ∀ x ∈ upperHalfPlaneSet,
    IsEntrySmoothAt (fun (y : T × ℂ) ρ => B y.1 ρ y.2) (z, x) ρ

/-- A field of twisted holomorphic forms over all representations gives one over the irreducible
ones. -/
theorem isHiggsField_of_isVarietyForm {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {O : Set (SpecialUnitaryModuli g n d)}
    {b : centralHolonomyVariety g _ (specialUnitaryCentre n d) → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ∀ ρ, Quotient.mk'' ρ ∈ O → IsVarietyForm h ρ (b ρ))
    (h0 : ∀ ρ, Quotient.mk'' ρ ∈ O → ∀ x ∈ upperHalfPlaneSet, (b ρ x).trace = 0)
    (hk : ∀ ρ, Quotient.mk'' ρ ∈ O → ∀ k : Matrix.specialUnitaryGroup (Fin n) ℂ,
      ∀ x ∈ upperHalfPlaneSet, b (ConjAct.toConjAct k • ρ) x = k.1 * b ρ x * star k.1) :
    IsHiggsField h (Subtype.val ⁻¹' O) fun ρ => b ρ.1 := by
  refine ⟨fun ρ hρ => ⟨fun i j => ?_, fun x => h0 ρ.1 hρ x x.2, fun x y => ?_⟩,
    fun ρ ρ' k hρ hk' x hx => ?_⟩
  · exact (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiable.comp_differentiableOn
      (hb ρ.1 hρ).differentiableOn
  · have h1 := (hb ρ.1 hρ).apply_moebius x y y.2
    rw [(hasDerivAt_moebius _ y.2).deriv, moebius_coe] at h1
    simpa only [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, automorphyFactor] using h1
  · have h1 : ρ'.1 = ConjAct.toConjAct k • ρ.1 := injective_entries <| funext fun y => by
      have h2 := (hk' (FreeGroup.of y)).trans (holonomy_conjugate k ρ _).symm
      simp only [IrreducibleRep.holonomy, FreeGroup.lift_apply_of] at h2
      exact h2
    rw [h1, hk ρ.1 hρ k x hx]

/-- The field over the irreducible representations. -/
theorem IsFormField.isHiggsField {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {U : Set T}
    {O : Set (SpecialUnitaryModuli g n d)}
    {B : T → centralHolonomyVariety g _ (specialUnitaryCentre n d) → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : IsFormField h U O B) {z : T} (hz : z ∈ U) :
    IsHiggsField (h z) (Subtype.val ⁻¹' O) fun ρ => B z ρ.1 :=
  isHiggsField_of_isVarietyForm (hB.isVarietyForm z hz) (hB.trace_eq_zero z hz) (hB.smul_eq z hz)

section Form

variable (Q : QuantumModuli g n d)

/-- The one-form `β` is that of the field `b` of twisted holomorphic forms over `O`: its value on
the velocity of a curve of representations is the pairing of `b` with every map that is equivariant
for the velocity. -/
def IsHiggsForm (h : SurfaceGroupExtension g →* SL(2, ℝ)) (O : Set (irreducibleModuli g n d))
    (b : IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ) : Prop :=
  letI := Q.charted
  ∀ (γ : ℝ → IrreducibleRep g n d) (χ : ℂ → ℝ) (p : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ι : RelatorGroup g →* SL(2, ℝ)), IsSmoothRepCurve γ → (γ 0).toModuli ∈ O →
    (∀ x, ι (PresentedGroup.of x) = markedGenerator h x) → IsCutoff ι χ →
    IsAffineSection h (γ 0) (fun x => velocity γ (FreeGroup.of x)) p →
    β (γ 0).toModuli (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) = conj (higgsPairing χ (b (γ 0)) p)

/-- The one-form `β` along a family of representations. -/
def formAlong {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)
    (F : P → IrreducibleRep g n d) (x : P) : P →L[ℝ] ℂ :=
  letI := Q.charted
  (β (F x).toModuli).comp
    (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun x => (F x).toModuli) x :
      P →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)))

/-- Along smooth families of representations the one-form `β` has, at the class `m`, the curvature
of the prequantum line bundle. -/
def HasBundleCurvature
    (β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)
    (m : irreducibleModuli g n d) : Prop :=
  letI := Q.charted
  ∀ (F : EuclideanSpace ℝ (Fin (moduliDim g n)) → IrreducibleRep g n d)
    (x : EuclideanSpace ℝ (Fin (moduliDim g n))),
    (∀ᶠ y in 𝓝 x, IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) F y) →
    (F x).toModuli = m → ∀ u v,
      fderiv ℝ (formAlong Q β F) x u v - fderiv ℝ (formAlong Q β F) x v u =
        -(2 * π * I) * Q.form m
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) (𝓡 (moduliDim g n))
            (fun x => (F x).toModuli) x u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) (𝓡 (moduliDim g n))
            (fun x => (F x).toModuli) x v)

open scoped Matrix.Norms.Operator in
/-- The symplectic form is smooth along smooth families of representations. -/
theorem contDiffAt_form {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → IrreducibleRep g n d} {x : P} (hF : ∀ᶠ y in 𝓝 x, IsSmoothFamilyAt 𝓘(ℝ, P) F y)
    (u v : P) : letI := Q.charted
    ContDiffAt ℝ ∞ (fun y => Q.form (F y).toModuli
      (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun y => (F y).toModuli) y u)
      (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun y => (F y).toModuli) y v)) x := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  have h1 := contDiffAt_wordForm (τ := traceRe n)
    (fun y => hF.self_of_nhds.contDiffAt_holonomyHom y) (surfaceWord g) u v
  refine (h1.const_smul (2 * ampleMultiple n d * (1 / (16 * π ^ 2)) : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hF.eventually_nhds] with y hy
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg (F y)
  have hd := hL.mfderiv_family hy
    ((IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg hy.self_of_nhds).mdifferentiableAt
      (by simp))
  have h2 := IsAtiyahBottForm.apply_tangentMap hL Q.symplecticForm_eq
    ⟨_, variation_mem_tangentCocycles hy u⟩ ⟨_, variation_mem_tangentCocycles hy v⟩
  rw [← hd, ← hd, atiyahBottPairing_variation hy, ← mul_assoc] at h2
  exact h2

/-- The one-form of a field that is smooth in the matrix entries is smooth along families. -/
theorem IsHiggsForm.differentiableAt_formAlong {Q : QuantumModuli g n d}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {O : Set (SpecialUnitaryModuli g n d)} (hO : IsOpen O)
    {b : centralHolonomyVariety g _ (specialUnitaryCentre n d) → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ∀ ρ, Quotient.mk'' ρ ∈ O → ∀ x ∈ upperHalfPlaneSet,
      IsEntrySmoothAt (fun (x : ℂ) ρ => b ρ x) x ρ)
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' O) (fun ρ => b ρ.1) β) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : P → IrreducibleRep g n d} {x : P}
    (hF : ∀ᶠ y in 𝓝 x, IsSmoothFamilyAt 𝓘(ℝ, P) F y) (hx : (F x).toModuli.1 ∈ O) :
    DifferentiableAt ℝ (formAlong Q β F) x := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  have hxO : ∀ᶠ y in 𝓝 x, (F y).toModuli.1 ∈ O :=
    (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg hF.self_of_nhds).continuousAt.eventually
      ((hO.preimage continuous_subtype_val).mem_nhds hx)
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hF.and hxO)
  have hbs : ContDiffOn ℝ ∞ (fun y : (ℝ × P) × ℂ => b (F y.1.2).1 y.2)
      ((univ ×ˢ V) ×ˢ upperHalfPlaneSet) := fun y hy => by
    have h1 := hV _ hy.1.2
    exact (IsEntrySmoothAt.comp (τ := fun y : (ℝ × P) × ℂ => y.2) (F := fun y => (F y.1.2).1)
      (hb _ h1.2 _ hy.2) (by fun_prop) (ContDiffAt.comp (g := fun x => entries (F x).1) y
        (contDiffAt_pi.2 fun x => contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => by
          simpa only [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, entries] using
            (h1.1 x i j).contDiffAt) (by fun_prop))).contDiffWithinAt
  obtain ⟨a, ha, haβ⟩ := exists_contDiffOn_higgsForm Q (T := ℝ) isOpen_univ hVo
    (h := fun _ => h) (fun _ _ => hh) (fun _ _ _ _ _ => contDiffAt_const) (fun y hy => (hV y hy).1)
    (b := fun _ ρ => b ρ.1) hbs (O := fun _ => Subtype.val ⁻¹' O) (fun _ _ y hy => (hV y hy).2)
    (β := fun _ => β) fun _ _ => hβ
  have h1 : (fun y => a (0, y)) =ᶠ[𝓝 x] formAlong Q β F :=
    eventually_of_mem (hVo.mem_nhds hxV) fun y hy =>
      ContinuousLinearMap.ext (haβ 0 (mem_univ _) y hy)
  exact (((ha.contDiffAt ((isOpen_univ.prod hVo).mem_nhds ⟨mem_univ _, hxV⟩)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).congr_of_eventuallyEq
      h1.symm

end Form

/-- **Frames from fields of twisted holomorphic forms** with the curvature of the line bundle off a
nowhere dense set, near every class. -/
theorem IsFormField.exists_isFrameFamily [FiniteDimensional ℝ T] (Q : QuantumModuli 2 2 0)
    {U : Set T} (hU : IsOpen U) {O : Set (SpecialUnitaryModuli 2 2 0)} (hO : IsOpen O)
    {h : T → SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : ∀ z ∈ U, IsTeichmullerPoint (h z))
    (hs : ∀ z ∈ U, ∀ x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)
    {B : T → centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0) → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hB : IsFormField h U O B)
    {β : T → irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hβ : ∀ z ∈ U, IsHiggsForm Q (h z) (Subtype.val ⁻¹' O) (fun ρ => B z ρ.1) (β z))
    {D : T → Set (SpecialUnitaryModuli 2 2 0)} (hD : ∀ z ∈ U, Dense (D z)ᶜ)
    (hc : ∀ z ∈ U, ∀ m : irreducibleModuli 2 2 0, m.1 ∈ O \ D z → HasBundleCurvature Q (β z) m)
    {m₀ : SpecialUnitaryModuli 2 2 0} (hm₀ : m₀ ∈ O) :
    ∃ O', IsOpen O' ∧ m₀ ∈ O' ∧ ∃ s, IsFrameFamily Q U O' (fun z m => β z m) s ∧
      ContinuousOn (fun y : T × Q.Total => s y.1 y.2) (U ×ˢ (Q.proj ⁻¹' O')) ∧
      ContinuousOn (fun y : T × Q.Total => fderiv ℝ (fun z => s z y.2) y.1)
        (U ×ˢ (Q.proj ⁻¹' O')) := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  have hBs : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {F : X → centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0)} {W : Set X},
      (∀ x ∈ W, ContDiffAt ℝ ∞ (fun x => entries (F x)) x ∧
        (Quotient.mk'' (F x) : SpecialUnitaryModuli 2 2 0) ∈ O) →
      ContDiffOn ℝ ∞ (fun y : (T × X) × ℂ => B y.1.1 (F y.1.2) y.2)
        ((U ×ˢ W) ×ˢ upperHalfPlaneSet) := fun {X} _ _ {F W} hF y hy => by
    have h1 := hF _ hy.1.2
    exact (IsEntrySmoothAt.comp (τ := fun y : (T × X) × ℂ => (y.1.1, y.2))
      (F := fun y => F y.1.2) (hB.isEntrySmoothAt _ hy.1.1 _ h1.2 _ hy.2) (by fun_prop)
        (ContDiffAt.comp (g := fun x => entries (F x)) y h1.1 (by fun_prop))).contDiffWithinAt
  suffices h1 : ∀ m : irreducibleModuli 2 2 0, m.1 ∈ O →
      ∃ O₁, IsOpen O₁ ∧ m.1 ∈ O₁ ∧ ∃ s, IsFrameFamily Q U O₁ (fun z m => β z m) s by
    obtain ⟨O', hO', hm', s, hs', -, hsc, hs''⟩ := HasConeCharts.exists_isFrameFamily
      Tip.hasConeChart Q hU hO h1
      (fun γ hγ hγO => exists_higgsForm_curve Q hU hh hs hγ (b := fun z t => B z (γ t))
        (hBs fun t _ => ⟨contDiffAt_pi.2 fun x => contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j =>
          (hγ x i j).contDiffAt, hγO t⟩) (fun z hz t => hB.isVarietyForm z hz _ (hγO t))
        (O := fun _ => Subtype.val ⁻¹' O) (B := fun z ρ => B z ρ.1)
        (fun z _ ρ t ht => ⟨show Quotient.mk'' ρ.1 ∈ O from ht ▸ hγO t,
          by rw [ht]; exact fun _ _ => rfl⟩) hβ) hm₀
    exact ⟨O', hO', hm', s, hs', hsc, hs''⟩
  intro m hm
  obtain ⟨F, hF⟩ := IsModuliAtlas.exists_chartFamily Q.smooth_iff hg m
  set e := extChartAt (𝓡 (moduliDim 2 2)) m with he
  have hFm : (F (e m)).toModuli = m := hF.self_of_nhds.2.trans (extChartAt_to_inv m)
  have hmt : ∀ᶠ y in 𝓝 (e m), y ∈ e.target := extChartAt_target_mem_nhds m
  have hmO : ∀ᶠ y in 𝓝 (e m), (e.symm y).1 ∈ O :=
    (continuousAt_extChartAt_symm (I := 𝓡 (moduliDim 2 2)) m).eventually (p := fun m => m.1 ∈ O) (by
      rw [extChartAt_to_inv]
      exact (hO.preimage continuous_subtype_val).mem_nhds hm)
  obtain ⟨V, hV, hVo, hmV⟩ := eventually_nhds_iff.1 (hF.and (hmt.and hmO))
  have hVO : ∀ y ∈ V, (F y).toModuli.1 ∈ O := fun y hy => (hV y hy).1.2 ▸ (hV y hy).2.2
  have hVF : ∀ y ∈ V, ∀ᶠ x in 𝓝 y,
      IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim 2 2))) F x := fun y hy =>
    eventually_of_mem (hVo.mem_nhds hy) fun x hx => (hV x hx).1.1
  obtain ⟨a, ha, haβ⟩ := exists_contDiffOn_higgsForm Q hU hVo hh hs (fun y hy => (hV y hy).1.1)
    (b := fun z ρ => B z ρ.1) (hBs fun y hy => ⟨contDiffAt_pi.2 fun x => contDiffAt_pi.2 fun i =>
      contDiffAt_pi.2 fun j => by
        simpa only [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, entries] using
          ((hV y hy).1.1 x i j).contDiffAt, hVO y hy⟩)
    (O := fun _ => Subtype.val ⁻¹' O) (fun z _ y hy => hVO y hy) hβ
  have hbij : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim 2 2))) (𝓡 (moduliDim 2 2))
      (fun x => (F x).toModuli) (e m)) := by
    have h2 := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 (moduliDim 2 2))
      (mem_extChartAt_target m)).bijective
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h2
    have h3 : (fun x => (F x).toModuli) =ᶠ[𝓝 (e m)] e.symm := hF.mono fun y hy => hy.2
    rwa [h3.mfderiv_eq]
  have hcurv : ∀ x ∈ V, ∀ z ∈ U, ∀ u v,
      fderiv ℝ (fun x => a (z, x)) x u v - fderiv ℝ (fun x => a (z, x)) x v u =
        -(2 * π * I) * Q.form (F x).toModuli
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim 2 2))) (𝓡 (moduliDim 2 2))
            (fun x => (F x).toModuli) x u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim 2 2))) (𝓡 (moduliDim 2 2))
            (fun x => (F x).toModuli) x v) := by
    intro x hx z hz u v
    have h2 : ContinuousAt (fderiv ℝ fun x => a (z, x)) x :=
      (((ha.contDiffAt ((hU.prod hVo).mem_nhds ⟨hz, hx⟩)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right (m := 0) (by simp)).continuousAt
    have h3 := (contDiffAt_form Q (hVF x hx) u v).continuousAt
    refine tendsto_nhds_unique_of_frequently_eq
      (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
        ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).tendsto
      (continuousAt_const.mul (continuous_ofReal.continuousAt.comp h3)).tendsto ?_
    have h5 : map e.symm (𝓝 x) = 𝓝 (e.symm x) := by
      have h6 := map_extChartAt_symm_nhdsWithin_range' (I := 𝓡 (moduliDim 2 2)) (x := m)
        (e.map_target (hV x hx).2.1)
      rwa [ModelWithCorners.range_eq_univ, nhdsWithin_univ, e.right_inv (hV x hx).2.1] at h6
    have h6 : ∃ᶠ y in 𝓝 (e.symm x), y.1 ∉ D z := mem_closure_iff_frequently.1
      ((hD z hz).preimage isOpen_irreducibleModuli.isOpenMap_subtype_val (e.symm x))
    rw [← h5, frequently_map] at h6
    refine (h6.and_eventually (hVo.mem_nhds hx)).mono fun y hy => ?_
    have hyF := (hV y hy.2).1.2
    have h7 := hc z hz (F y).toModuli ⟨hVO y hy.2, hyF ▸ hy.1⟩ F y (hVF y hy.2) rfl u v
    have h8 : (fun x => a (z, x)) =ᶠ[𝓝 y] formAlong Q (β z) F :=
      eventually_of_mem (hVo.mem_nhds hy.2) fun x hx => ContinuousLinearMap.ext (haβ z hz x hx)
    rw [← h8.fderiv_eq] at h7
    exact h7
  obtain ⟨O₁, hO₁, hm₁, s, hs⟩ := exists_isFrameFamily_of_family Q (x₀ := e m) (hVF _ hmV)
    (D := fun x v => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim 2 2))) (𝓡 (moduliDim 2 2))
      (fun x => (F x).toModuli) x v) (.of_forall fun x v => rfl) hbij (U := U)
    (β := fun z m => β z m) (a := a)
    (eventually_of_mem (hVo.mem_nhds hmV) fun x hx z hz =>
      ha.contDiffAt ((hU.prod hVo).mem_nhds ⟨hz, hx⟩))
    (eventually_of_mem (hVo.mem_nhds hmV) fun x hx z hz => haβ z hz x hx)
    (eventually_of_mem (hVo.mem_nhds hmV) hcurv)
  exact ⟨O₁, hO₁, hFm ▸ hm₁, s, hs⟩

end FurtherTheory.Faithful
