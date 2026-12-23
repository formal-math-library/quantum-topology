/-
Admissible maps between families of charts of a pair of complex Lagrangians.
-/
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherNotions.PerverseFamilies.SymplecticFamilies
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic

/-!
# Admissible maps between families of `L₀`-charts

The functions of two families of `L₀`-charts are compared by maps of their bases which agree on `L₀`
with the identity up to the Jacobian ideal of the function.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### Analytic multiples of a vector valued function

Near a point `z` the function `h` is an analytic multiple of `g` if `h u = A u (g u)` for an
analytic family `A u` of linear maps. If `g` is the derivative of a function `f`, this says that the
components of `h` lie in the Jacobian ideal of `f` at `z`.
-/

section AnalyticMultiple

open Filter Topology

variable {E F V W Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Near `z` the function `h` is an analytic multiple of the function `g`. -/
def IsMultiple (h : E → W) (g : E → V) (z : E) : Prop :=
  ∃ A : E → V →L[ℂ] W, AnalyticAt ℂ A z ∧ ∀ᶠ u in 𝓝 z, h u = A u (g u)

namespace IsMultiple

variable {h h' : E → W} {g g' : E → V} {k : E → Y} {z : E}

/-- The zero function is a multiple of every function. -/
theorem zero : IsMultiple (0 : E → W) g z :=
  ⟨0, analyticAt_const, by simp⟩

/-- Being a multiple depends only on the germs of the two functions. -/
theorem congr (hg : IsMultiple h g z) (e : h =ᶠ[𝓝 z] h') (e' : g =ᶠ[𝓝 z] g') :
    IsMultiple h' g' z :=
  hg.imp fun A H ↦ ⟨H.1, by
    filter_upwards [H.2, e, e'] with u h₁ h₂ h₃ using h₂.symm.trans (h₁.trans (congrArg (A u) h₃))⟩

/-- The sum of two multiples is a multiple. -/
theorem add (hg : IsMultiple h g z) (hg' : IsMultiple h' g z) : IsMultiple (h + h') g z := by
  obtain ⟨A, hA, e⟩ := hg
  obtain ⟨B, hB, e'⟩ := hg'
  exact ⟨A + B, hA.add hB, by filter_upwards [e, e'] with u h₁ h₂; simp [h₁, h₂]⟩

/-- A multiple of a multiple is a multiple. -/
theorem trans (hg : IsMultiple h g z) (hk : IsMultiple g k z) : IsMultiple h k z := by
  obtain ⟨A, hA, e⟩ := hg
  obtain ⟨B, hB, e'⟩ := hk
  refine ⟨fun u ↦ (A u).comp (B u), ?_, by filter_upwards [e, e'] with u h₁ h₂; simp [h₁, h₂]⟩
  exact ((ContinuousLinearMap.compL ℂ Y V W).analyticAt_bilinear _).comp₂ hA hB

/-- The composites with an analytic map of a function and of a multiple of it are a function and a
multiple of it. -/
theorem comp {φ : F → E} {y : F} (hg : IsMultiple h g (φ y)) (hφ : AnalyticAt ℂ φ y) :
    IsMultiple (h ∘ φ) (g ∘ φ) y := by
  obtain ⟨A, hA, e⟩ := hg
  exact ⟨A ∘ φ, hA.comp hφ, hφ.continuousAt.eventually e⟩

end IsMultiple

section Fibre

variable {P P' Y Y' : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup P']
  [NormedSpace ℂ P'] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Y']
  [NormedSpace ℂ Y']

/-- The derivative in the direction of the second variable. -/
def fibreDeriv (f : P × Y → V) (u : P × Y) : Y →L[ℂ] V :=
  (fderiv ℂ f u).comp (ContinuousLinearMap.inr ℂ P Y)

/-- The derivative in the direction of the second variable of an analytic function is analytic. -/
theorem analyticAt_fibreDeriv [CompleteSpace V] {f : P × Y → V} {z : P × Y}
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fibreDeriv f) z :=
  ((ContinuousLinearMap.compL ℂ Y (P × Y) V).flip (ContinuousLinearMap.inr ℂ P Y)).analyticAt _
    |>.comp hf.fderiv

/-- Functions that agree near a point have derivatives in the direction of the second variable that
agree near it. -/
theorem fibreDeriv_congr {f g : P × Y → V} {z : P × Y} (h : f =ᶠ[𝓝 z] g) :
    fibreDeriv f =ᶠ[𝓝 z] fibreDeriv g := by
  filter_upwards [h.fderiv (𝕜 := ℂ)] with u hu
  rw [fibreDeriv, fibreDeriv, hu]

/-- The derivative of the second variable in its own direction is the identity. -/
theorem fibreDeriv_snd (z : P × Y) : fibreDeriv (fun u : P × Y ↦ u.2) z = 1 := by
  rw [fibreDeriv, fderiv_snd]
  rfl

/-- The chain rule for a map that preserves the fibres. -/
theorem fibreDeriv_comp {f : P × Y → V} {τ : P' → P} {ψ : P' × Y' → Y} {z : P' × Y'}
    (hf : DifferentiableAt ℂ f (τ z.1, ψ z)) (hτ : DifferentiableAt ℂ τ z.1)
    (hψ : DifferentiableAt ℂ ψ z) : fibreDeriv (fun u ↦ f (τ u.1, ψ u)) z =
      (fibreDeriv f (τ z.1, ψ z)).comp (fibreDeriv ψ z) := by
  have h := hf.hasFDerivAt.comp z
    ((hτ.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℂ) (p := z))).prodMk hψ.hasFDerivAt)
  have e : fderiv ℂ (fun u ↦ f (τ u.1, ψ u)) z = _ := h.fderiv
  ext v
  simp [fibreDeriv, e]

set_option maxSynthPendingDepth 3 in
/-- After a map that preserves the fibres and is invertible on them, the derivative in the direction
of the fibres is an analytic multiple of the derivative of the composite. -/
theorem isMultiple_fibreDeriv_comp [CompleteSpace P] [CompleteSpace Y] [CompleteSpace V]
    {f : P × Y → V} {τ : P' → P} {ψ : P' × Y → Y} {z : P' × Y}
    (hf : AnalyticAt ℂ f (τ z.1, ψ z)) (hτ : AnalyticAt ℂ τ z.1)
    (hψ : AnalyticAt ℂ ψ z) (h : IsUnit (fibreDeriv ψ z)) :
    IsMultiple (fun u ↦ fibreDeriv f (τ u.1, ψ u)) (fibreDeriv fun u ↦ f (τ u.1, ψ u)) z := by
  have hJ := analyticAt_fibreDeriv hψ
  obtain ⟨a, ha⟩ := h
  have hi : AnalyticAt ℂ (fun u ↦ Ring.inverse (fibreDeriv ψ u)) z :=
    AnalyticAt.comp (g := Ring.inverse) (ha ▸ analyticAt_inverse a) hJ
  let c : (Y →L[ℂ] Y) →L[ℂ] (Y →L[ℂ] V) →L[ℂ] Y →L[ℂ] V := (ContinuousLinearMap.compL ℂ Y Y V).flip
  refine ⟨fun u ↦ c (Ring.inverse (fibreDeriv ψ u)), (c.analyticAt _).comp hi, ?_⟩
  have hG : ContinuousAt (fun u : P' × Y ↦ (τ u.1, ψ u)) z :=
    (hτ.continuousAt.comp (f := Prod.fst) continuousAt_fst).prodMk hψ.continuousAt
  filter_upwards [hG.eventually hf.eventually_analyticAt,
    continuousAt_fst.eventually hτ.eventually_analyticAt, hψ.eventually_analyticAt,
    hJ.continuousAt.eventually (Units.isOpen.mem_nhds ⟨a, ha⟩)] with u h₁ h₂ h₃ h₄
  rw [fibreDeriv_comp h₁.differentiableAt h₂.differentiableAt h₃.differentiableAt]
  refine (congrArg ((fibreDeriv f (τ u.1, ψ u)).comp) (Ring.mul_inverse_cancel _ h₄)).symm

end Fibre

end AnalyticMultiple

/-!
### Maps between families of `L₀`-charts

The functions of two families of `L₀`-charts may be carried to each other by a map of their bases
that is not a change of parameters. Such a map is admissible if near the critical points it moves
the points of `L₀` by an analytic multiple of the derivative of the function, and acts on the double
covers by its determinant. These maps form a category.
-/

section FamilyMaps

open CategoryTheory Bundle TopologicalSpace Topology Set Filter
open FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

variable {n : ℕ} {L : LagrangianPair n} {d d' d'' : ℕ}

/-- The point of `L₀` with given parameter and coordinates, in the symplectic manifold. -/
def zeroPt (F : LZeroChartFamily L d) (u : Coord d × Coord n) : L.ambient :=
  (F.chart u.1).toChart.symm (u.2, 0)

/-- The determinant of the derivative of the points of `L₀` in the direction of the coordinates. -/
def zeroDet (F : LZeroChartFamily L d) (z : F.base) : ℂ :=
  (F.pointDeriv F.zeroPoint z : Coord n →L[ℂ] Coord n).det

/-- Multiplication of a homomorphism between the lines of the two spin structures by a number. -/
def scaleHom (a : ℂ) (q : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)) :
    TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L) :=
  ⟨q.proj, a • q.snd⟩

/-- Multiplication by `b` and then by `a` is multiplication by `a b`. -/
theorem scaleHom_scaleHom (a b : ℂ) (q : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)) :
    scaleHom a (scaleHom b q) = scaleHom (a * b) q :=
  congrArg (TotalSpace.mk q.proj) (smul_smul a b q.snd)

/-- Multiplication by one changes nothing. -/
theorem scaleHom_one (q : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)) : scaleHom 1 q = q :=
  congrArg (TotalSpace.mk q.proj) (one_smul ℂ q.snd)

/-- Near the point `z` the map `fn` preserves the fibres over the parameters, and the points of `L₀`
below `fn u` and `u` differ by an analytic multiple of the derivative of the function. -/
structure IsAdmissibleAt (F' : LZeroChartFamily L d') (F : LZeroChartFamily L d)
    (fn : Coord d' × Coord n → Coord d × Coord n) (z : Coord d' × Coord n) : Prop where
  exists_param : ∃ τ : Coord d' → Coord d, AnalyticAt ℂ τ z.1 ∧ ∀ᶠ u in 𝓝 z, (fn u).1 = τ u.1
  analyticAt : AnalyticAt ℂ (fun u ↦ (fn u).2) z
  isUnit : IsUnit (fibreDeriv (fun u ↦ (fn u).2) z)
  zeroPt_eq : zeroPt F (fn z) = zeroPt F' z
  isMultiple : IsMultiple
    (fun u ↦ chartAt (Coord n × Coord n) (zeroPt F' z) (zeroPt F (fn u)) -
      chartAt (Coord n × Coord n) (zeroPt F' z) (zeroPt F' u)) (fibreDeriv F'.potential) z

namespace IsAdmissibleAt

variable {F'' : LZeroChartFamily L d''} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d}
  {fn : Coord d' × Coord n → Coord d × Coord n} {fn' : Coord d'' × Coord n → Coord d' × Coord n}
  {z : Coord d'' × Coord n}

/-- An admissible map is analytic. -/
theorem analyticAt_fn (h : IsAdmissibleAt F'' F' fn' z) : AnalyticAt ℂ fn' z := by
  obtain ⟨τ, hτ, e⟩ := h.exists_param
  refine ((hτ.comp (f := Prod.fst) analyticAt_fst).prod h.analyticAt).congr ?_
  filter_upwards [e] with u hu using Prod.ext hu.symm rfl

/-- After an admissible map the derivative in the direction of the coordinates is an analytic
multiple of that of the composite. -/
theorem isMultiple_fibreDeriv (h : IsAdmissibleAt F'' F' fn' z)
    (hF : AnalyticAt ℂ F'.potential (fn' z))
    (e : F''.potential =ᶠ[𝓝 z] F'.potential ∘ fn') :
    IsMultiple (fibreDeriv F'.potential ∘ fn') (fibreDeriv F''.potential) z := by
  obtain ⟨τ, hτ, e'⟩ := h.exists_param
  have hfn : (fun u ↦ (τ u.1, (fn' u).2)) =ᶠ[𝓝 z] fn' := by
    filter_upwards [e'] with u hu using Prod.ext hu.symm rfl
  refine (isMultiple_fibreDeriv_comp (hfn.self_of_nhds ▸ hF) hτ h.analyticAt h.isUnit).congr ?_
    (fibreDeriv_congr ?_)
  · exact hfn.fun_comp (fibreDeriv F'.potential)
  · exact (hfn.fun_comp F'.potential).trans e.symm

/-- The derivative of a composite in the direction of the coordinates. -/
theorem fibreDeriv_comp_snd (hF : IsAdmissibleAt F' F fn (fn' z))
    (h : IsAdmissibleAt F'' F' fn' z) :
    fibreDeriv (fun u ↦ ((fn ∘ fn') u).2) z =
      (fibreDeriv (fun u ↦ (fn u).2) (fn' z)).comp (fibreDeriv (fun u ↦ (fn' u).2) z) := by
  obtain ⟨τ, hτ, e⟩ := h.exists_param
  have hfn : (fun u ↦ (τ u.1, (fn' u).2)) =ᶠ[𝓝 z] fn' := by
    filter_upwards [e] with u hu using Prod.ext hu.symm rfl
  have hz : (τ z.1, (fn' z).2) = fn' z := hfn.self_of_nhds
  have H := fibreDeriv_comp (f := fun u ↦ (fn u).2) (τ := τ) (ψ := fun u ↦ (fn' u).2)
    (hz ▸ hF.analyticAt.differentiableAt) hτ.differentiableAt h.analyticAt.differentiableAt
  rw [hz] at H
  exact (fibreDeriv_congr (hfn.fun_comp fun u ↦ (fn u).2)).self_of_nhds.symm.trans H

/-- The composite of admissible maps is admissible. -/
theorem comp (hF : IsAdmissibleAt F' F fn (fn' z)) (h : IsAdmissibleAt F'' F' fn' z)
    (hF' : AnalyticAt ℂ F'.potential (fn' z)) (e : F''.potential =ᶠ[𝓝 z] F'.potential ∘ fn') :
    IsAdmissibleAt F'' F (fn ∘ fn') z := by
  obtain ⟨τ, hτ, e₁⟩ := hF.exists_param
  obtain ⟨τ', hτ', e₂⟩ := h.exists_param
  have ha := h.analyticAt_fn
  refine ⟨⟨τ ∘ τ', (e₂.self_of_nhds ▸ hτ).comp hτ', ?_⟩, hF.analyticAt.comp ha,
    hF.fibreDeriv_comp_snd h ▸ hF.isUnit.mul h.isUnit, hF.zeroPt_eq.trans h.zeroPt_eq, ?_⟩
  · filter_upwards [ha.continuousAt.eventually e₁, e₂] with u h₁ h₂
    exact h₁.trans (congrArg τ h₂)
  · refine (((hF.isMultiple.comp ha).trans (h.isMultiple_fibreDeriv hF' e)).add
      h.isMultiple).congr (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    simp only [Pi.add_apply, Function.comp_apply, h.zeroPt_eq]
    exact sub_add_sub_cancel _ _ _

end IsAdmissibleAt

/-- A point is critical exactly when the derivative of the function in the direction of the
coordinates vanishes there. -/
theorem mem_critical_iff {F : LZeroChartFamily L d} {z : F.base} :
    z ∈ F.critical ↔ fibreDeriv F.potential z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_)
    exact (F.differential_potential z.2 i).symm.trans (congrFun h i)
  · exact (F.differential_potential z.2 i).trans (congrArg (fun a : Coord n →L[ℂ] ℂ ↦
      a (Pi.single i 1)) h)

/-- The admissible maps between two families of `L₀`-charts, with maps of their double covers. -/
@[ext]
structure FamilyMap (F' : LZeroChartFamily L d') (F : LZeroChartFamily L d) where
  /-- The map of the parameters and the coordinates. -/
  fn : Coord d' × Coord n → Coord d × Coord n
  /-- The map of the double covers. -/
  cover : C(F'.rootCover, F.rootCover)
  continuousOn : ContinuousOn fn F'.base
  mapsTo : MapsTo fn F'.base F.base
  potential_eq : ∀ u ∈ F'.base, F'.potential u = F.potential (fn u)
  cover_fst : ∀ p, ((cover p).1.1 : Coord d × Coord n) = fn p.1.1
  cover_injective : ∀ p q, p.1.1 = q.1.1 → cover p = cover q → p = q
  isAdmissibleAt : ∀ z ∈ F'.critical, IsAdmissibleAt F' F fn z
  cover_snd : ∀ p, p.1.1 ∈ F'.critical → (cover p).1.2 = scaleHom
    (zeroDet F (cover p).1.1 * (fibreDeriv (fun u ↦ (fn u).2) p.1.1).det / zeroDet F' p.1.1) p.1.2

namespace FamilyMap

variable {F'' : LZeroChartFamily L d''} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d}
  (g : FamilyMap F' F)

/-- Near each point of the base the function of the first family is that of the second after the
map. -/
theorem potential_eventuallyEq (z : F'.base) : F'.potential =ᶠ[𝓝 z.1] F.potential ∘ g.fn :=
  eventually_of_mem (F'.base.isOpen.mem_nhds z.2) g.potential_eq

/-- The map of the bases. -/
def baseMap : C(F'.base, F.base) :=
  ⟨fun z ↦ ⟨g.fn z, g.mapsTo z.2⟩, g.continuousOn.domRestrict.subtype_mk _⟩

/-- The map of the double covers lies over the map of the bases. -/
theorem cover_fst' (p : F'.rootCover) : (g.cover p).1.1 = g.baseMap p.1.1 :=
  Subtype.ext (g.cover_fst p)

/-- An admissible map carries critical points to critical points. -/
theorem mapsTo_critical : MapsTo g.baseMap F'.critical F.critical := fun z hz ↦ by
  obtain ⟨A, -, h⟩ := (g.isAdmissibleAt z hz).isMultiple_fibreDeriv
    (F.analyticOn_potential _ (g.mapsTo z.2)) (g.potential_eventuallyEq z)
  refine mem_critical_iff.2 (h.self_of_nhds.trans ?_)
  rw [mem_critical_iff.1 hz, map_zero]

end FamilyMap

/-- The determinant of the derivative of the points of `L₀` is not zero. -/
theorem zeroDet_ne_zero (F : LZeroChartFamily L d) (z : F.base) : zeroDet F z ≠ 0 := by
  have h : Function.Injective (F.pointDeriv F.zeroPoint z : Coord n →L[ℂ] Coord n) :=
    Function.LeftInverse.injective (F.projectionDeriv_zeroPoint z)
  exact fun h0 ↦ (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 h)

/-- The derivative of a map to a Lagrangian in the direction of the coordinates depends only on the
map on the fibre. -/
theorem pointDeriv_eq {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} {z' : F'.base}
    {z : F.base} (hz : z.1.2 = z'.1.2)
    (h : ∀ᶠ q in 𝓝 z'.1.2,
      F.extend F.zeroPoint z (z.1.1, q) = F'.extend F'.zeroPoint z' (z'.1.1, q)) :
    (F.pointDeriv F.zeroPoint z : Coord n →L[ℂ] Coord n) = F'.pointDeriv F'.zeroPoint z' := by
  have key : ∀ {d : ℕ} (F : LZeroChartFamily L d) (z : F.base),
      (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (fun q ↦ F.extend F.zeroPoint z (z.1.1, q)) z.1.2 :
        Coord n →L[ℂ] Coord n) = F.pointDeriv F.zeroPoint z := fun F z ↦ by
    have hp : HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord _ × Coord n)
        (fun q : Coord n => (z.1.1, q)) z.1.2 (ContinuousLinearMap.inr ℂ (Coord _) (Coord n)) :=
      (hasFDerivAt_prodMk_right z.1.1 z.1.2).hasMFDerivAt
    exact (((F.contMDiffAt_zeroPoint z z.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (f := fun q : Coord n => (z.1.1, q)) z.1.2 hp).mfderiv
  rw [← key F, ← key F', hz]
  exact Filter.EventuallyEq.mfderiv_eq h

namespace FamilyMap

variable {F'' : LZeroChartFamily L d''} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d}

/-- A change of parameters keeps the points of `L₀`. -/
theorem zeroPt_param (g : F'.Hom F) {u : Coord d' × Coord n} (hu : u ∈ F'.base) :
    zeroPt F (g.param u.1, u.2) = zeroPt F' u :=
  ((g.isRestriction u.1).symm_eq hu).symm

/-- A change of parameters is an admissible map. -/
def ofHom (g : F'.Hom F) : FamilyMap F' F where
  fn u := (g.param u.1, u.2)
  cover := g.rootMap
  continuousOn := continuousOn_iff_continuous_domRestrict.2
    (continuous_subtype_val.comp g.baseMap.continuous)
  mapsTo u hu := (g.isRestriction u.1).mem_target hu
  potential_eq u hu := (g.isRestriction u.1).potential_eqOn hu
  cover_fst _ := rfl
  cover_injective p q h e :=
    Subtype.ext (Prod.ext h (congrArg (fun p : F.rootCover => p.1.2) e))
  isAdmissibleAt z hz := by
    have hs : (F'.chart z.1.1).toChart.source.Nonempty :=
      ⟨_, (F'.chart z.1.1).toChart.map_target z.2⟩
    refine ⟨⟨g.param, g.analyticAt_param _ hs, Eventually.of_forall fun _ ↦ rfl⟩, analyticAt_snd,
      fibreDeriv_snd z.1 ▸ isUnit_one, zeroPt_param g z.2,
      IsMultiple.zero.congr ?_ EventuallyEq.rfl⟩
    filter_upwards [F'.base.isOpen.mem_nhds z.2] with u hu
    simp [zeroPt_param g hu]
  cover_snd p hp := by
    have h : zeroDet F (g.baseMap p.1.1) = zeroDet F' p.1.1 := by
      refine congrArg ContinuousLinearMap.det (pointDeriv_eq rfl ?_)
      have ho : {q : Coord n | (p.1.1.1.1, q) ∈ F'.base} ∈ 𝓝 p.1.1.1.2 :=
        (F'.base.isOpen.preimage (by fun_prop)).mem_nhds p.1.1.2
      filter_upwards [ho] with q hq
      have e₁ := F.extend_apply F.zeroPoint (g.baseMap p.1.1) (g.baseMap ⟨_, hq⟩)
      exact e₁.trans ((g.zeroPoint_baseMap ⟨_, hq⟩).trans
        (F'.extend_apply F'.zeroPoint p.1.1 ⟨_, hq⟩).symm)
    have e : zeroDet F (g.rootMap p).1.1 * (fibreDeriv (fun u : Coord d' × Coord n ↦ u.2)
        p.1.1.1).det / zeroDet F' p.1.1 = 1 := by
      rw [fibreDeriv_snd, show (g.rootMap p).1.1 = g.baseMap p.1.1 from rfl, h]
      simp [ContinuousLinearMap.det, zeroDet_ne_zero]
    exact (scaleHom_one _).symm.trans (congrArg (scaleHom · _) e.symm)

/-- The composite of admissible maps. -/
def comp (g : FamilyMap F' F) (g' : FamilyMap F'' F') : FamilyMap F'' F where
  fn := g.fn ∘ g'.fn
  cover := g.cover.comp g'.cover
  continuousOn := g.continuousOn.comp g'.continuousOn g'.mapsTo
  mapsTo := g.mapsTo.comp g'.mapsTo
  potential_eq u hu := (g'.potential_eq u hu).trans (g.potential_eq _ (g'.mapsTo hu))
  cover_fst p := (g.cover_fst _).trans (congrArg g.fn (g'.cover_fst p))
  cover_injective p q h e := g'.cover_injective p q h (g.cover_injective _ _
    ((g'.cover_fst' p).trans ((congrArg g'.baseMap h).trans (g'.cover_fst' q).symm)) e)
  isAdmissibleAt z hz := (g.isAdmissibleAt _ (g'.mapsTo_critical hz)).comp
    (g'.isAdmissibleAt z hz) (F'.analyticOn_potential _ (g'.mapsTo z.2))
      (g'.potential_eventuallyEq z)
  cover_snd p hp := by
    have hp' := g'.mapsTo_critical hp
    have h := (g.isAdmissibleAt _ hp').fibreDeriv_comp_snd (g'.isAdmissibleAt _ hp)
    have e := g'.cover_fst' p
    refine (g.cover_snd (g'.cover p) (e ▸ hp')).trans ?_
    rw [g'.cover_snd p hp, scaleHom_scaleHom, h]
    refine congrArg (scaleHom · _) ?_
    have h0 := zeroDet_ne_zero F' (g'.cover p).1.1
    have hm : ∀ A B : Coord n →L[ℂ] Coord n, (A.comp B).det = A.det * B.det :=
      fun A B ↦ LinearMap.det_comp _ _
    rw [hm, g'.cover_fst p, ContinuousMap.comp_apply]
    field_simp

end FamilyMap

/-- The families of `L₀`-charts with any number of parameters. -/
structure ChartFamily (L : LagrangianPair n) where
  /-- The number of parameters. -/
  dim : ℕ
  /-- The family. -/
  family : LZeroChartFamily L dim

/-- The category of families of `L₀`-charts and admissible maps. -/
instance : Category (ChartFamily L) where
  Hom F' F := FamilyMap F'.family F.family
  id F := .ofHom ⟨id, fun _ _ ↦ analyticAt_id, fun _ ↦ ⟨subset_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  comp g' g := g.comp g'

end FamilyMaps

/-!
### Analytic multiples in other coordinates

If two analytic maps to a complex vector space differ by an analytic multiple of a function near a
point where they agree, so do their composites with an analytic map.

#### Main results

* `FurtherNotions.PerverseDescent.IsMultiple.comp_sub`
-/

section MultipleImage

open Filter Topology FurtherNotions.PerverseFamilies

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {g : E → Y} {z : E}

/-- **Analytic multiples in other coordinates.** -/
theorem IsMultiple.comp_sub {P P' : E → V} (h : IsMultiple (fun u ↦ P' u - P u) g z) {κ : V → W}
    (hκ : AnalyticAt ℂ κ (P z)) (hP : AnalyticAt ℂ P z) (hP' : AnalyticAt ℂ P' z)
    (hz : P' z = P z) : IsMultiple (fun u ↦ κ (P' u) - κ (P u)) g z := by
  have := FiniteDimensional.complete ℂ W
  have hG : AnalyticAt ℂ (fun w : V × V ↦ κ (w.1 + w.2)) (P z, 0) :=
    hκ.comp_of_eq (analyticAt_fst.add analyticAt_snd) (add_zero _)
  have hw : AnalyticAt ℂ (fun u ↦ (P u, P' u - P u)) z := hP.prod (hP'.sub hP)
  have hwz : (P z, P' z - P z) = (P z, 0) := by rw [hz, sub_self]
  refine IsMultiple.trans ⟨fun u ↦ meanDeriv (fun w : V × V ↦ κ (w.1 + w.2)) (P u, P' u - P u),
    (analyticAt_meanDeriv hG).comp_of_eq hw hwz, ?_⟩ h
  have ht : Tendsto (fun u ↦ (P u, P' u - P u)) (𝓝 z) (𝓝 (P z, 0)) :=
    hwz ▸ hw.continuousAt.tendsto
  filter_upwards [ht.eventually (eventually_eq_add_meanDeriv hG)] with u hu
  rw [add_sub_cancel, add_zero] at hu
  exact sub_eq_of_eq_add' hu

end MultipleImage

end FurtherNotions.PerverseDescent

end
