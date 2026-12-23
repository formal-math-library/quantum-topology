/-
A knot is fibred when the angle of its closed manifold is homotopic to a fibration.
-/
import Canon.Bridge.Proofs.TwistedAlexander.FibredOfCommutator
import Canon.Knot.Fibred
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.Knot.MilnorFibration
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.ExteriorKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.FibrationKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.DoubleProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosureField

/-!
# Fibred closed manifolds of knots

When the angle of the closed manifold of a knot is homotopic to a map without critical points, the
closed manifold is fibred over the circle, so the kernel of the class of the angle is finitely
generated.  Then so is the commutator subgroup of the group of the knot, and by Stallings' theorem
the knot is fibred.

## Main results

* `FurtherProofs.InstantonKnot.isFibred_of_fg_ker`
* `FurtherProofs.InstantonKnot.isFibred_of_closedAngle`
-/

open Set Topology Metric GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- The open exterior of a knot is homeomorphic to its complement. -/
theorem nonempty_exteriorInterior_homeomorph {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) :
    Nonempty (exteriorInterior T ≃ₜ K.complement) := by
  have h : (exteriorInterior T : Set M) = interior T.exterior := by
    ext y
    rw [T.interior_exterior, mem_compl_iff, Knot.Tube.closedTube, mem_iUnion]
    constructor
    · rintro hy ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      obtain rfl := Subsingleton.elim i 0
      exact not_le.2 ((apply_mem_exteriorInterior_iff T t w).1 hy) (mem_closedBall_zero_iff.1 hw)
    · intro hy
      by_cases h1 : y ∈ range (T 0)
      · obtain ⟨⟨t, w⟩, rfl⟩ := h1
        exact (apply_mem_exteriorInterior_iff T t w).2 (not_le.1 fun hw =>
          hy ⟨0, (t, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩)
      · show 0 < levelFn T y
        rw [levelFn_of_notMem T h1]
        exact one_pos
  obtain ⟨e⟩ := T.nonempty_complement_homeomorph_interior_exterior
  exact ⟨(Homeomorph.setCongr h).trans e.symm⟩

/-- **A knot is fibred when its closed manifold has a finitely generated kernel.** -/
theorem isFibred_of_fg_ker {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) {E : C(Closed T, Circle)}
    (hE : ∀ y : piece, E ((gluing T).inr y) = torusCoord 0 y.1)
    {θ : FundamentalGroup (Closed T) ((gluing T).inl (ShellPoint.base.inExterior T)) →*
      Multiplicative ℤ} (hθ : ∀ γ, Circle.windingNumber _ (FundamentalGroup.map E _ γ) = θ γ)
    (h : θ.ker.FG) : Knot.IsFibred K := by
  have := K.pathConnectedSpace_complement_knot
  obtain ⟨e⟩ := nonempty_exteriorInterior_homeomorph T
  obtain ⟨hs, hfg⟩ := surjective_and_fg_ker_exterior T hE hθ h
  set x := ShellPoint.base.inExterior T
  let f : FundamentalGroup (exteriorInterior T) x ≃* FundamentalGroup K.complement (e x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (e : C(exteriorInterior T, K.complement)) x)
      (FundamentalGroup.map_homeomorph_bijective e x)
  have hc : IsCyclic (Abelianization (FundamentalGroup (exteriorInterior T) x)) := by
    have := K.isCyclic_abelianization_fundamentalGroup_complement (e x)
    exact isCyclic_of_surjective f.abelianizationCongr.symm f.abelianizationCongr.symm.surjective
  rw [MonoidHom.ker_eq_commutator_of_isCyclic_abelianization _ hs] at hfg
  exact Knot.isFibred_of_fg_commutator K (e x) (f.fg_commutator hfg)

open PropertyP Canon Canon.Sutured

/-- **A knot is fibred when its closed manifold is.** -/
theorem isFibred_of_closedAngle {K : Canon.Knot} {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)
    (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (h : IsFibredMap (PropertyP.closedAngle T φ)) : _root_.Knot.IsFibred L := by
  obtain ⟨u, hu, h0, -⟩ := h
  have hE := contMDiff_closedAngle T hX hT
  have hE1 := norm_closedAngle T hX hT
  have hexp : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => Complex.exp (u y * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contMDiff.comp hu
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => closedAngle T φ y * Complex.exp (u y * Complex.I) :=
    (contDiff_fst.mul contDiff_snd).contMDiff.comp (hE.prodMk_space hexp)
  have hf1 : ∀ y, ‖closedAngle T φ y * Complex.exp (u y * Complex.I)‖ = 1 := fun y => by
    rw [norm_mul, hE1, Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨X, hXs, hturn⟩ := exists_turnRate_eq_one hf hf1 h0
  obtain ⟨Θ, hΘ, hΘ0, hΘadd, -, -, hΘf⟩ := exists_turningFlow hf hf1 hXs hturn
  let e : C(Closed T, Circle) :=
    ⟨fun y => ⟨closedAngle T φ y, mem_sphere_zero_iff_norm.2 (hE1 y)⟩, hE.continuous.subtype_mk _⟩
  let f : C(Closed T, Circle) := ⟨fun y => ⟨_, mem_sphere_zero_iff_norm.2 (hf1 y)⟩,
    hf.continuous.subtype_mk _⟩
  have hef : f.Homotopic e := ⟨
    { toFun := fun p => e p.2 * Circle.exp ((1 - p.1) * u p.2)
      continuous_toFun := by
        have := hu.continuous
        fun_prop
      map_zero_left := fun y => Circle.ext (by
        show (e y : ℂ) * (Circle.exp ((1 - (0 : ℝ)) * u y) : ℂ) = _
        rw [sub_zero, one_mul, Circle.coe_exp]
        rfl)
      map_one_left := fun y => by simp }⟩
  refine isFibred_of_fg_ker T (E := e) (fun y => Circle.ext (closedAngle_inr T hX hT y))
    (θ := (Circle.windingNumber _).comp (FundamentalGroup.map e _)) (fun γ => rfl) ?_
  refine fg_ker_of_trivializations (EuclideanSpace ℝ (Fin 3)) f
    (Knot.Milnor.exists_trivialization_of_equivariant Θ hΘ.continuous hΘ0 hΘadd f.continuous
      one_ne_zero fun s x => Circle.ext ?_) fun γ => Circle.windingNumber_eq_of_homotopic_maps hef γ
  rw [one_mul, Circle.coe_mul, Circle.coe_exp]
  exact hΘf s x

end FurtherProofs.InstantonKnot

end
