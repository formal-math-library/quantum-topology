import Canon.Lemmas.FurtherTheory.StolzTeichner.Coefficients
import Canon.Lemmas.FurtherTheory.StolzTeichner.GlobalFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneGroup
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneSpinors

/-!
# Properties of harmonic spinors

On the super Euclidean plane the spinor `F(z) θ` is harmonic if and only if `F` is antiholomorphic.
To be a harmonic spinor is a local property, and isometries preserve it.

## Main results

* `FurtherTheory.planeSpinor_mem_harmonicSpinors_iff`: the spinors on the plane.
* `FurtherTheory.PlaneChart.IsometricAt.exists_turn_coefficient`: the coefficients of spinors in two
  charts.
* `FurtherTheory.mem_harmonicSpinors_iff_local`: harmonic spinors are a sheaf.
* `FurtherTheory.EuclideanFamily.Isometry.pullback_mem`: isometries pull them back.
-/

open TopologicalSpace Set Filter Topology Complex
open scoped ComplexConjugate ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold
open Supermanifold (chartPreimage)

variable {A : Set (Opens pointPlane.space)} {hA : ∀ y, ∃ U ∈ A, y ∈ U} {O : Opens ℂ} {F : ℂ → ℂ}
  (hF : ContDiffOn ℝ ∞ F O)

theorem hasCoefficient_planeSpinor {U : Opens pointPlane.space} {x : pointPlane.space}
    (hx : x ∈ planeOpens O) (hU : x ∈ U) : HasCoefficient (planeSpinor hF) (smallChart U).coords.θ x
      (F (splitPlane 0 x.1).2) := by
  refine ⟨planeOpens O ⊓ U, inf_le_left, inf_le_right, pointPlane.restrict inf_le_left
    (planeFunction 0 (wholeOpens ⊤) (U := fibreOpens O) (F := fun x => F x.2)
    (hF.comp contDiff_snd.contDiffOn (mapsTo_snd_fibreOpens O))), ⟨hx, hU⟩, ?_, ?_⟩
  · exact (hasValue_planeFunction _ x hx).restrict _ ⟨hx, hU⟩
  · rfl

theorem hasValue_smallChart {U : Opens pointPlane.space} {x : pointPlane.space} (hU : x ∈ U) :
    pointPlane.HasValue (smallChart U).coords.z x (splitPlane 0 x.1).2 :=
  (hasValue_zCoord x).restrict le_top hU

theorem planeSpinor_mem_harmonicSpinors_iff :
    planeSpinor hF ∈ harmonicSpinors (wholeFamily A hA) (planeOpens O) ↔
      DifferentiableOn ℂ (fun w => conj (F w)) O := by
  have hd : ∀ w ∈ O, HasFDerivAt F (fderiv ℝ F w) w := fun w hw =>
    ((hF.contDiffAt (O.2.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  constructor
  · rintro ⟨-, h⟩ w hw
    let x : pointPlane.space := ⟨ofComplex w, trivial⟩
    have hx : x ∈ planeOpens O := ofComplex_mem ⟨w, hw⟩
    obtain ⟨U, hU, hxU⟩ := hA x
    obtain ⟨f, hf⟩ := h _ ⟨U, hU, rfl⟩ x hxU hx
    have hp : ContinuousAt (fun w => (⟨ofComplex w, trivial⟩ : pointPlane.space)) w :=
      (ofComplex.continuous.subtype_mk _).continuousAt
    have key : ∀ᶠ v in 𝓝 w, f v = F v ∧ ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L v ∧
        cliffordMul 1 (L 1, 0) + cliffordMul I (L I, 0) = 0 := by
      filter_upwards [hp.eventually hf, hp.eventually (U.2.mem_nhds hxU)]
        with v ⟨w', L, h₁, h₂, h₃⟩ hv
      obtain rfl := (h₁.unique hv (hasValue_smallChart hv)).trans (splitPlane_ofComplex v)
      obtain ⟨W, hW, hW', g, hvW, hg, e⟩ := h₂
      refine ⟨?_, L, h₃⟩
      have k := (lineCoeff_of_restrict_eq e hvW hg).symm
      rw [planeSpinor_apply, lineCoeff_smul] at k
      exact k.trans (congrArg F (splitPlane_ofComplex _))
    obtain ⟨-, L, hL, hD⟩ := key.self_of_nhds
    have e : f =ᶠ[𝓝 w] F := key.mono fun _ h => h.1
    exact ((dirac_eq_zero_iff (hL.congr_of_eventuallyEq e.symm)).1 hD).differentiableWithinAt
  · refine fun h => ⟨parity_planeSpinor hF, ?_⟩
    rintro _ ⟨U, hU, rfl⟩ x hxU hx
    refine ⟨F, ?_⟩
    filter_upwards [U.2.mem_nhds hxU, (planeOpens O).2.mem_nhds hx] with y hyU hy
    exact ⟨_, _, hasValue_smallChart hyU, hasCoefficient_planeSpinor hF hy hyU, hd _ hy,
      (dirac_eq_zero_iff (hd _ hy)).2 (h.differentiableAt (O.2.mem_nhds hy))⟩

section Pullback

variable {M N S : CSManifold.{u}}

/-- The functions on a supermanifold of dimension `0|0` are locally constant. -/
theorem CSManifold.exists_forall_restrict_eq (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    {V : Opens S.space} {s : S.space} (hs : s ∈ V) : ∃ (W : Opens S.space) (h : W ≤ V), s ∈ W ∧
      ∀ b : S.functions V, ∃ c, S.restrict h b = algebraMap ℂ _ c := by
  obtain ⟨t, ht⟩ := S.locallyTrivial s
  revert t
  rw [h₀, h₁]
  intro t ht
  refine ⟨chartPreimage t.chart (t.coords V), t.preimage_coords_le V, t.mem_preimage_coords ht hs,
    fun b => ⟨ExteriorAlgebra.algebraMapInv (t.eval ht hs b),
      (t.triv _ (t.coords_le V)).injective (Subtype.ext (funext fun y => ?_))⟩⟩
  obtain rfl : y = t.point ht hs := Subtype.ext (Subsingleton.elim _ _)
  rw [AlgEquiv.commutes]
  exact (DFunLike.congr_fun (f := (Algebra.ofId ℂ _).comp ExteriorAlgebra.algebraMapInv)
    (g := AlgHom.id ℂ _) (ExteriorAlgebra.hom_ext (Subsingleton.elim _ _)) (t.eval ht hs b)).symm

/-- Over a supermanifold of dimension `0|0` isometries turn the coordinates by constants. -/
theorem PlaneChart.IsometricAt.exists_turn (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    {p : CSManifold.Hom M S} {c c' : PlaneChart M} {y : M.space} (h : IsometricAt p c c' y) :
    ∃ (a : ℂ) (v : Circle) (W : Opens M.space) (hW : W ≤ c.domain) (hW' : W ≤ c'.domain), y ∈ W ∧
      (∀ x ∈ W, ∀ w, M.HasValue c.coords.z x w → M.HasValue c'.coords.z x (a + v ^ 2 * w)) ∧
        M.restrict hW' c'.coords.θ = conj (v : ℂ) • M.restrict hW c.coords.θ := by
  obtain ⟨V, g, W, hW, hW', hV, hy, hs⟩ := h
  obtain ⟨V₀, hV₀, hyV, hc⟩ := S.exists_forall_restrict_eq h₀ h₁ (hV hy)
  have hval : ∀ {b : S.functions V} {c}, S.restrict hV₀ b = algebraMap ℂ _ c → ∀ s ∈ V₀,
      S.HasValue b s c := fun e s hs =>
    (hasValue_restrict_iff hV₀ hs).1 (e ▸ S.hasValue_algebraMap hs _)
  obtain ⟨a, ha⟩ := hc g.shift.z
  obtain ⟨t, ht⟩ := hc g.shift.θ
  obtain ⟨v, hv⟩ := hc g.spin
  obtain ⟨r, hr⟩ := hc ↑g.spin⁻¹
  have ht0 : S.restrict hV₀ g.shift.θ = 0 := eq_zero_of_eq_neg (by
    rw [← map_neg, ← g.shift.parity_θ, (S.restrict hV₀).map_parity, ht,
      ComplexSuperalgebra.parity_algebraMap])
  obtain ⟨φ, v', hφ, hv1, hvs, hvi⟩ := g.exists_value (hV hy)
  obtain rfl : v' = v := hvs.symm.trans ((hφ _ _).1 (hval hv _ hyV))
  obtain rfl : conj v' = r := hvi.symm.trans ((hφ _ _).1 (hval hr _ hyV))
  have hres : ∀ b : S.functions V,
      M.restrict (inf_le_left : W ⊓ Opens.comap p.toContinuousMap V₀ ≤ W)
        (M.restrict hV (p.pullback V b)) =
          M.restrict inf_le_right (p.pullback V₀ (S.restrict hV₀ b)) :=
    fun b => by
      rw [p.pullback_restrict, M.restrict_restrict, M.restrict_restrict]
  refine ⟨a, ⟨v', mem_sphere_zero_iff_norm.2 hv1⟩, W ⊓ Opens.comap p.toContinuousMap V₀,
    inf_le_left.trans hW, inf_le_left.trans hW', ⟨hy, hyV⟩, fun x hx w hw => ?_, ?_⟩
  · exact (hasValue_restrict_iff hW' hx.1).1
      (PlaneIsometry.Sends.hasValue hs hx.1 (hval ha _ hx.2) (hval hv _ hx.2)
      (hw.restrict hW hx.1))
  · have e := congrArg (fun m => M.restrict (inf_le_left : W ⊓ Opens.comap p.toContinuousMap V₀ ≤ W)
      (PlanePoint.θ m)) hs
    have e' : M.restrict (inf_le_left.trans hW') c'.coords.θ = M.restrict inf_le_left
        (M.restrict hV (p.pullback V g.shift.θ) +
          M.restrict hV (p.pullback V ↑g.spin⁻¹) * M.restrict hW c.coords.θ) :=
      (M.restrict_restrict _ _ _).symm.trans e
    rw [e', map_add, map_mul, hres, hres, ht0, hr, map_zero, map_zero, zero_add, AlgHom.commutes,
      AlgHom.commutes, M.restrict_restrict, ← Algebra.smul_def]


/-- Over a supermanifold of dimension `0|0`, where two charts meet, an element `v` of `Spin(2)`
turns the coordinate `z` by `v²` and the coefficients of spinors by `v`. -/
theorem PlaneChart.IsometricAt.exists_turn_coefficient (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    {p : Hom M S} {c c' : PlaneChart M} {y : M.space} (h : IsometricAt p c c' y) :
    ∃ (b : ℂ) (v : Circle), ∀ᶠ x in 𝓝 y,
      (∀ w, M.HasValue c.coords.z x w → M.HasValue c'.coords.z x (b + v ^ 2 * w)) ∧
        ∀ {U : Opens M.space} (a : M.functions U) (w : ℂ), HasCoefficient a c.coords.θ x w →
          HasCoefficient a c'.coords.θ x (v * w) := by
  obtain ⟨b, v, W, hW, hW', hy, hz, hθ⟩ := h.exists_turn h₀ h₁
  refine ⟨b, v, ?_⟩
  filter_upwards [W.2.mem_nhds hy] with x hx
  refine ⟨hz x hx, fun a w ⟨W₁, k, k', f, hxW, hf, e⟩ => ?_⟩
  have hx₁ : x ∈ W₁ ⊓ W := ⟨hxW, hx⟩
  refine ⟨W₁ ⊓ W, inf_le_left.trans k, inf_le_right.trans hW', (v : ℂ) • M.restrict inf_le_left f,
    hx₁, (hf.restrict _ hx₁).smul hx₁ _, ?_⟩
  have e₁ := congrArg (M.restrict (inf_le_left : W₁ ⊓ W ≤ W₁)) e
  have e₂ := congrArg (M.restrict (inf_le_right : W₁ ⊓ W ≤ W)) hθ
  rw [map_mul, M.restrict_restrict, M.restrict_restrict] at e₁
  rw [map_smul, M.restrict_restrict, M.restrict_restrict] at e₂
  rw [e₁, e₂, smul_mul_smul_comm, mul_conj, normSq_eq_norm_sq, Circle.norm_coe, one_pow, ofReal_one,
    one_smul]

/-- Near the point `x` the coefficient of the function `a` in the chart `c` satisfies the Dirac
equation. -/
def PlaneChart.IsHarmonicAt (c : PlaneChart M) {U : Opens M.space} (a : M.functions U)
    (x : M.space) : Prop :=
  ∃ f : ℂ → ℂ, ∀ᶠ y in 𝓝 x, ∃ (w : ℂ) (L : ℂ →L[ℝ] ℂ), M.HasValue c.coords.z y w ∧
    HasCoefficient a c.coords.θ y (f w) ∧ HasFDerivAt f L w ∧
      cliffordMul 1 (L 1, 0) + cliffordMul I (L I, 0) = 0

/-- Over a supermanifold of dimension `0|0` isometries preserve harmonic spinors. -/
theorem PlaneChart.IsHarmonicAt.pullback (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0) {φ : Hom M N}
    {p : Hom M S} {c' : PlaneChart M} {c : PlaneChart N} {y : M.space}
    (h : IsometricAt p c' (c.pullback φ) y) {U : Opens N.space} {a : N.functions U}
    (ha : c.IsHarmonicAt a (φ y)) : c'.IsHarmonicAt (φ.pullback U a) y := by
  obtain ⟨b, v, W, hW, hW', hy, hz, hθ⟩ := h.exists_turn h₀ h₁
  obtain ⟨f, hf⟩ := ha
  refine ⟨fun w => conj (v : ℂ) * f (b + v ^ 2 * w), ?_⟩
  filter_upwards [W.2.mem_nhds hy, φ.toContinuousMap.continuous.continuousAt.eventually hf]
    with x hx ⟨w, L, hw, hc, hL, hD⟩
  obtain ⟨w', hw', -⟩ := c'.coords.conj x (hW hx)
  obtain rfl := HasValue.unique (hW' hx) (hw.pullback φ) (hz x hx w' hw')
  have hd := (dirac_eq_zero_iff hL).1 hD
  have hd' : DifferentiableAt ℂ (fun w => conj (conj (v : ℂ) * f (b + v ^ 2 * w))) w' := by
    simp only [map_mul, conj_conj]
    exact (DifferentiableAt.comp (g := fun w => conj (f w)) w' hd (by fun_prop)).const_mul _
  have hL' : DifferentiableAt ℝ (fun w => conj (v : ℂ) * f (b + v ^ 2 * w)) w' :=
    (hL.differentiableAt.comp w' (by fun_prop)).const_mul _
  refine ⟨w', _, hw', ?_, hL'.hasFDerivAt, (dirac_eq_zero_iff hL'.hasFDerivAt).2 hd'⟩
  obtain ⟨W₁, k, k', g, hxW, hg, e⟩ := hc
  let W₂ : Opens M.space := W ⊓ Opens.comap φ.toContinuousMap W₁
  have hx₂ : x ∈ W₂ := ⟨hx, hxW⟩
  refine ⟨W₂, inf_le_right.trans (OrderHomClass.mono (Opens.comap φ.toContinuousMap) k),
    inf_le_left.trans hW, conj (v : ℂ) • M.restrict inf_le_right (φ.pullback W₁ g), hx₂,
    ((hg.pullback φ).restrict _ hx₂).smul hx₂ _, ?_⟩
  have e₁ := congrArg (M.restrict (inf_le_right : W₂ ≤ _)) (congrArg (φ.pullback W₁) e)
  have e₂ := congrArg (M.restrict (inf_le_left : W₂ ≤ W)) hθ
  rw [map_smul, M.restrict_restrict, M.restrict_restrict] at e₂
  rw [map_mul, map_mul, φ.pullback_restrict, φ.pullback_restrict, M.restrict_restrict,
    M.restrict_restrict] at e₁
  rw [e₁, smul_mul_assoc, ← mul_smul_comm, ← e₂]
  rfl

theorem PlaneChart.isHarmonicAt_restrict_iff {c : PlaneChart M} {U U' : Opens M.space} {x : M.space}
    (h : U ≤ U') (hx : x ∈ U) {a : M.functions U'} :
    c.IsHarmonicAt (M.restrict h a) x ↔ c.IsHarmonicAt a x := by
  refine exists_congr fun f => ⟨fun hf => ?_, fun hf => ?_⟩
  · refine hf.mono fun y ⟨w, L, h₁, ⟨W, k, k', g, hxW, hg, e⟩, h₃⟩ => ?_
    exact ⟨w, L, h₁, ⟨W, k.trans h, k', g, hxW, hg, (M.restrict_restrict _ _ _).symm.trans e⟩, h₃⟩
  · filter_upwards [hf, U.2.mem_nhds hx] with y ⟨w, L, h₁, h₂, h₃⟩ hy
    exact ⟨w, L, h₁, HasCoefficient.restrict h₂ h hy, h₃⟩

variable {Y : EuclideanFamily S}

theorem restrict_mem_harmonicSpinors {U V : Opens Y.total.space} (h : V ≤ U)
    {a : Y.total.functions U} (ha : a ∈ harmonicSpinors Y U) :
    Y.total.restrict h a ∈ harmonicSpinors Y V :=
  ⟨((Y.total.restrict h).map_parity a).symm.trans
    ((congrArg (Y.total.restrict h) ha.1).trans (map_neg _ _)),
    fun c hc x hxc hx => (PlaneChart.isHarmonicAt_restrict_iff h hx).2 (ha.2 c hc x hxc (h hx))⟩

/-- To be a harmonic spinor is a local property. -/
theorem mem_harmonicSpinors_iff_local {U : Opens Y.total.space} {a : Y.total.functions U} :
    a ∈ harmonicSpinors Y U ↔ ∀ x ∈ U, ∃ (V : Opens Y.total.space) (h : V ≤ U), x ∈ V ∧
      Y.total.restrict h a ∈ harmonicSpinors Y V := by
  refine ⟨fun h x hx => ⟨U, le_rfl, hx, (Y.total.restrict_refl U a).symm ▸ h⟩, fun h => ⟨?_, ?_⟩⟩
  · refine eq_of_locally_eq fun x hx => ?_
    obtain ⟨V, hV, hxV, h, -⟩ := h x hx
    exact ⟨V, hV, hxV, ((Y.total.restrict hV).map_parity a).trans (h.trans (map_neg _ _).symm)⟩
  · intro c hc x hxc hx
    obtain ⟨V, hV, hxV, -, h⟩ := h x hx
    exact (PlaneChart.isHarmonicAt_restrict_iff hV hxV).1 (h c hc x hxc hxV)

/-- Isometries pull harmonic spinors back to harmonic spinors. -/
theorem EuclideanFamily.Isometry.pullback_mem {S' : CSManifold.{u}} (h₀ : S'.evenDim = 0)
    (h₁ : S'.oddDim = 0) {f : Hom S' S} {Y' : EuclideanFamily S'} (φ : Isometry f Y' Y)
    {U : Opens Y.total.space} {a : Y.total.functions U} (ha : a ∈ harmonicSpinors Y U) :
    φ.map.pullback U a ∈ harmonicSpinors Y' (Opens.comap φ.map.toContinuousMap U) := by
  refine ⟨?_, fun c' hc' x hx hxU => ?_⟩
  · exact ((φ.map.pullback U).map_parity a).symm.trans
      ((congrArg (φ.map.pullback U) ha.1).trans (map_neg _ _))
  · obtain ⟨c, hc, hxc⟩ := Y.exists_chart (φ.map x)
    exact PlaneChart.IsHarmonicAt.pullback h₀ h₁ (φ.isometricAt c' hc' c hc x hx hxc)
      (ha.2 c hc _ hxc hxU)

end Pullback

end FurtherTheory

end
