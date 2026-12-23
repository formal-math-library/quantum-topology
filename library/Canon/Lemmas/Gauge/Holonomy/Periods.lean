/-
Periods of the closed one-forms of a flat SU(2)-connection along paths.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SublevelPotential
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.Gauge.Holonomy.Classification
import Canon.Lemmas.Gauge.TorsionExistence.Primitives
import Canon.Lemmas.SU2Rep.Invariants
import Canon.SU2Rep.TangentSpace
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Periods of closed forms with values in `su(2)`

Let `A` be a flat `SU(2)`-connection with transport `τ`.  The periods of a closed one-form `η` with
values in `su(2)` are the integrals of `η` along paths, carried to the start of the path by `τ`.
They depend on the homotopy class of the path alone and are additive up to `τ`.  They are described
here without integrals: near every point `η` is the covariant derivative of a section, and the
periods are its increments.

## Main results

* `FurtherNotions.FlatCohomology.exists_hasPeriods`: closed forms have periods.
* `FurtherNotions.FlatCohomology.HasPeriods.exists_covariantExtDeriv_eq_iff`: a form is exact exactly
  when its periods on the loops at a point are the increments of a vector.
* `FurtherNotions.FlatCohomology.IsCrossed.exists_hasPeriods_sub`: every function on paths that is
  additive up to `τ` gives the periods of a closed form, up to the increments of a section.
-/

namespace FurtherNotions.FlatCohomology

open Gauge SU2Rep

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set Filter IsReidemeisterTorsion SemidirectProduct

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

theorem conj_mul_apply (g g' : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjLinearEquiv (g * g') X = conjLinearEquiv g (conjLinearEquiv g' X) := by
  simp only [conjLinearEquiv_apply, _root_.mul_inv_rev, Submonoid.coe_mul, mul_assoc]

theorem conj_inv_conj (g : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjLinearEquiv g⁻¹ (conjLinearEquiv g X) = X := by
  rw [← conj_mul_apply, inv_mul_cancel]
  simp [conjLinearEquiv_apply]

theorem conj_conj_inv (g : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjLinearEquiv g (conjLinearEquiv g⁻¹ X) = X := by
  rw [← conj_mul_apply, mul_inv_cancel]
  simp [conjLinearEquiv_apply]

section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- A function with matrix values as a form of degree zero. -/
abbrev zeroForm (I : ModelWithCorners ℝ E H) (s : M → Matrix (Fin 2) (Fin 2) ℂ) :
    (y : M) → TangentSpace I y [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (s y)

/-- Read in a primitive, the covariant derivative of a function is its derivative. -/
theorem hasMFDerivAt_conj {U : Set M} {h : M → specialUnitaryGroup (Fin 2) ℂ}
    (hh : IsPrimitiveOn A U h) {x : M} (hx : x ∈ U) {s : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hs : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x) :
    MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => conjLinearEquiv (h y) (s y)) x ∧
      ∀ v : TangentSpace I x, NormedSpace.fromTangentSpace (conjLinearEquiv (h x) (s x))
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => conjLinearEquiv (h y) (s y)) x v) =
          conjLinearEquiv (h x) (A.covariantExtDeriv (zeroForm I s) x ![v]) := by
  have hq := (hh.hasMFDerivAt hx).mul' hs.hasMFDerivAt
  obtain ⟨hd, hd'⟩ := mfderiv_mul_star_apply (hh.hasMFDerivAt hx).mdifferentiableAt
    (show MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ) * s z) x from hq.mdifferentiableAt)
  refine ⟨hd, fun v => (hd' v).trans ?_⟩
  have h1 : NormedSpace.fromTangentSpace ((h x : Matrix (Fin 2) (Fin 2) ℂ) * s x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ) * s z) x v) =
      (h x : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace (s x)
          (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x v) +
        (h x : Matrix (Fin 2) (Fin 2) ℂ) * A x ![v] * s x := by
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
      hq.mfderiv).trans ?_
    change (h x : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace (s x)
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x v) +
      NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ)) x v) * s x = _
    rw [hh.deriv_eq x hx v]
  rw [A.covariantExtDeriv_constOfIsEmpty_apply s x hs v, hh.deriv_eq x hx v, h1, star_mul,
    star_connection_apply, conjLinearEquiv_apply, coe_inv_specialUnitaryGroup]
  noncomm_ring

variable [FiniteDimensional ℝ E] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Read in a primitive, a section with vanishing covariant derivative is locally constant. -/
theorem eventually_conj_eq {U W : Set M} {h : M → specialUnitaryGroup (Fin 2) ℂ} (hU : IsOpen U)
    (hh : IsPrimitiveOn A U h) (hW : IsOpen W) {s : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hs : ∀ y ∈ W, MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s y)
    (h0 : ∀ y ∈ W, A.covariantExtDeriv (zeroForm I s) y = 0) {x : M} (hx : x ∈ U ∩ W) :
    ∀ᶠ y in 𝓝 x, conjLinearEquiv (h y) (s y) = conjLinearEquiv (h x) (s x) :=
  Manifold.eventually_eq_of_mfderiv_eq_zero (I := I) (hU.inter hW)
    (fun y hy => (hasMFDerivAt_conj hh hy.1 (hs y hy.2)).1)
    (fun y hy => ContinuousLinearMap.ext fun v => by
      refine ((hasMFDerivAt_conj hh hy.1 (hs y hy.2)).2 v).trans ?_
      rw [h0 y hy.2]
      exact map_zero (conjLinearEquiv (h y))) hx

/-- **Parallel sections are transported.**  Near every point of an open set on which the covariant
derivative of `s` vanishes, the transport along short paths preserves `s`. -/
theorem exists_nhds_transport_eq (hA : A.IsFlat) (hτ : IsTransport A τ) {W : Set M}
    (hW : IsOpen W) {s : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hs : ∀ y ∈ W, MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s y)
    (h0 : ∀ y ∈ W, A.covariantExtDeriv (zeroForm I s) y = 0) {x : M} (hx : x ∈ W) :
    ∃ V ∈ 𝓝 x, ∀ ⦃a b : M⦄ (γ : Path a b), (∀ t, γ t ∈ V) →
      conjLinearEquiv (τ.toFun γ) (s b) = s a := by
  obtain ⟨U, h, hU, -, hxU, hh⟩ := exists_isPrimitiveOn A hA x
  refine ⟨_, inter_mem (hU.mem_nhds hxU) (eventually_conj_eq hU hh hW hs h0 ⟨hxU, hx⟩),
    fun a b γ hγ => ?_⟩
  have ha : conjLinearEquiv (h a) (s a) = conjLinearEquiv (h x) (s x) := by simpa using (hγ 0).2
  have hb : conjLinearEquiv (h b) (s b) = conjLinearEquiv (h x) (s x) := by simpa using (hγ 1).2
  rw [hτ hU hh γ fun t => (hγ t).1, conj_mul_apply, hb, ← ha, conj_inv_conj]

/-- **Transported sections are parallel.**  A section that the transport preserves on an open set
is smooth there, with vanishing covariant derivative. -/
theorem contMDiffAt_of_transport_eq (hA : A.IsFlat) (hτ : IsTransport A τ) {W : Set M}
    (hW : IsOpen W) {s : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hs : ∀ ⦃a b : M⦄ (γ : Path a b), (∀ t, γ t ∈ W) → conjLinearEquiv (τ.toFun γ) (s b) = s a)
    {x : M} (hx : x ∈ W) :
    ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ s x ∧
      A.covariantExtDeriv (zeroForm I s) x = 0 := by
  have : LocallyPathConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨U, h, hU, -, hxU, hh⟩ := exists_isPrimitiveOn A hA x
  have hev : ∀ᶠ y in 𝓝 x, conjLinearEquiv (h y) (s y) = conjLinearEquiv (h x) (s x) := by
    filter_upwards [((hU.inter hW).pathComponentIn x).mem_nhds
      (mem_pathComponentIn_self ⟨hxU, hx⟩)] with y hy
    have h1 := hs hy.somePath fun t => (hy.somePath_mem t).2
    rw [hτ hU hh _ fun t => (hy.somePath_mem t).1, conj_mul_apply] at h1
    rw [← h1, conj_conj_inv]
  have hsm : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ s x := by
    have hstar : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        (fun z => star (h z : Matrix (Fin 2) (Fin 2) ℂ)) x :=
      (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp_contMDiffAt
        (hh.contMDiffAt x hxU)
    refine (((contDiff_fst (𝕜 := ℝ)).mul (contDiff_const (c := conjLinearEquiv (h x) (s x)))).mul
      contDiff_snd).comp_contMDiffAt (hstar.prodMk_space (hh.contMDiffAt x hxU))
        |>.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    change s y = star (h y : Matrix (Fin 2) (Fin 2) ℂ) * conjLinearEquiv (h x) (s x) * h y
    rw [← hy]
    refine (conj_inv_conj (h y) (s y)).symm.trans ?_
    rw [conjLinearEquiv_apply, inv_inv]
    rfl
  refine ⟨hsm, ContinuousAlternatingMap.ext fun v => ?_⟩
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  have h2 := (hasMFDerivAt_conj hh hxU (hsm.mdifferentiableAt (by simp))).2 (v 0)
  have h3 : mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => conjLinearEquiv (h y) (s y)) x =
      0 := by
    rw [EventuallyEq.mfderiv_eq hev]
    exact mfderiv_const
  rw [h3] at h2
  rw [hv]
  exact (conjLinearEquiv (h x)).map_eq_zero_iff.1 h2.symm

end

/-! ### Functions on paths that are additive up to the transport -/

section Crossed

universe u

variable {M : Type u} [TopologicalSpace M] {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- The adjoint action of `SU(2)` on `su(2)`. -/
abbrev ad : Representation ℝ (specialUnitaryGroup (Fin 2) ℂ) su2 :=
  adRep (MonoidHom.id (specialUnitaryGroup (Fin 2) ℂ))

theorem ad_inv_ad (g : specialUnitaryGroup (Fin 2) ℂ) (X : su2) : ad g⁻¹ (ad g X) = X := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem ad_ad_inv (g : specialUnitaryGroup (Fin 2) ℂ) (X : su2) : ad g (ad g⁻¹ X) = X := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- The adjoint action on the additive group of `su(2)`. -/
def adAut : specialUnitaryGroup (Fin 2) ℂ →* MulAut (Multiplicative su2) where
  toFun g :=
    { toFun := fun X => Multiplicative.ofAdd (ad g X.toAdd)
      invFun := fun X => Multiplicative.ofAdd (ad g⁻¹ X.toAdd)
      left_inv := fun X => congrArg Multiplicative.ofAdd (ad_inv_ad g X.toAdd)
      right_inv := fun X => congrArg Multiplicative.ofAdd (ad_ad_inv g X.toAdd)
      map_mul' := fun X Y => congrArg Multiplicative.ofAdd (map_add (ad g) X.toAdd Y.toAdd) }
  map_one' := MulEquiv.ext fun X => congrArg Multiplicative.ofAdd (by rw [map_one]; rfl)
  map_mul' g h := MulEquiv.ext fun X => congrArg Multiplicative.ofAdd (by rw [map_mul]; rfl)

/-- The vector `X`, read in the frame `g`, together with the frame. -/
def affine (g : specialUnitaryGroup (Fin 2) ℂ) (X : su2) :
    Multiplicative su2 ⋊[adAut] specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Multiplicative.ofAdd (ad g X), g⟩

/-- The increment between two frames with vectors. -/
theorem affine_inv_mul (g g' : specialUnitaryGroup (Fin 2) ℂ) (X X' : su2) :
    (affine g X)⁻¹ * affine g' X' =
      ⟨Multiplicative.ofAdd (ad (g⁻¹ * g') X' - X), g⁻¹ * g'⟩ := by
  refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
  change ad g⁻¹ (-ad g X) + ad g⁻¹ (ad g' X') = _
  rw [map_neg, ad_inv_ad, map_mul, Module.End.mul_apply]
  abel

/-- The quotient of two frames with vectors. -/
theorem affine_mul_inv (g g' : specialUnitaryGroup (Fin 2) ℂ) (X X' : su2) :
    affine g' X' * (affine g X)⁻¹ =
      ⟨Multiplicative.ofAdd (ad g' (X' - X)), g' * g⁻¹⟩ := by
  refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
  change ad g' X' + ad g' (ad g⁻¹ (-ad g X)) = _
  rw [map_neg, ad_inv_ad, ← map_add]
  abel_nf

/-- The function `Z` on paths, with values in `su(2)`, depends on the homotopy class alone and is
additive up to the transport `τ`. -/
structure IsCrossed (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ))
    (Z : ∀ ⦃a b : M⦄, Path a b → su2) : Prop where
  /-- Homotopic paths have the same value. -/
  homotopic : ∀ ⦃a b : M⦄ ⦃γ γ' : Path a b⦄, γ.Homotopic γ' → Z γ = Z γ'
  /-- The value of a concatenation. -/
  trans : ∀ ⦃a b c : M⦄ (γ : Path a b) (γ' : Path b c),
    Z (γ.trans γ') = Z γ + ad (τ.toFun γ) (Z γ')

namespace IsCrossed

variable {Z Z' : ∀ ⦃a b : M⦄, Path a b → su2}

/-- The function together with the transport is a transport in the semidirect product. -/
def lift (hZ : IsCrossed τ Z) :
    PathTransport M (Multiplicative su2 ⋊[adAut] specialUnitaryGroup (Fin 2) ℂ) where
  toFun γ := ⟨Multiplicative.ofAdd (Z γ), τ.toFun γ⟩
  map_trans γ γ' := SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hZ.trans γ γ'))
    (τ.map_trans γ γ')
  map_homotopic h := SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hZ.homotopic h))
    (τ.map_homotopic h)

/-- A transport in the semidirect product gives such a function. -/
theorem of_transport
    (θ : PathTransport M (Multiplicative su2 ⋊[adAut] specialUnitaryGroup (Fin 2) ℂ))
    (hθ : ∀ ⦃a b : M⦄ (γ : Path a b), (θ.toFun γ).right = τ.toFun γ) :
    IsCrossed τ fun _ _ γ => (θ.toFun γ).left.toAdd where
  homotopic _ _ _ _ h := by rw [θ.map_homotopic h]
  trans _ _ _ γ γ' := by
    rw [θ.map_trans, ← hθ γ]
    rfl

/-- Two such functions that agree on short paths are equal. -/
theorem eq_of_forall_nhds (hZ : IsCrossed τ Z) (hZ' : IsCrossed τ Z')
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ ⦃a b⦄ (γ : Path a b), (∀ t, γ t ∈ U) → Z γ = Z' γ)
    {a b : M} (γ : Path a b) : Z γ = Z' γ :=
  congrArg (fun k : Multiplicative su2 ⋊[adAut] specialUnitaryGroup (Fin 2) ℂ => k.left.toAdd)
    (PathTransport.eq_of_forall_nhds hZ.lift hZ'.lift (fun x => by
      obtain ⟨U, hU, hUZ⟩ := h x
      exact ⟨U, hU, fun a b δ hδ => SemidirectProduct.ext
        (congrArg Multiplicative.ofAdd (hUZ δ hδ)) rfl⟩) γ)

variable (τ) in
/-- The function zero. -/
theorem zero : IsCrossed τ fun _ _ _ => 0 where
  homotopic _ _ _ _ _ := rfl
  trans _ _ _ _ _ := by rw [map_zero, add_zero]

/-- Sums. -/
theorem add (hZ : IsCrossed τ Z) (hZ' : IsCrossed τ Z') :
    IsCrossed τ fun _ _ γ => Z γ + Z' γ where
  homotopic _ _ _ _ h := by rw [hZ.homotopic h, hZ'.homotopic h]
  trans _ _ _ γ γ' := by rw [hZ.trans, hZ'.trans, map_add]; abel

/-- Differences. -/
theorem sub (hZ : IsCrossed τ Z) (hZ' : IsCrossed τ Z') :
    IsCrossed τ fun _ _ γ => Z γ - Z' γ where
  homotopic _ _ _ _ h := by rw [hZ.homotopic h, hZ'.homotopic h]
  trans _ _ _ γ γ' := by rw [hZ.trans, hZ'.trans, map_sub]; abel

/-- Multiples. -/
theorem smul (hZ : IsCrossed τ Z) (r : ℝ) : IsCrossed τ fun _ _ γ => r • Z γ where
  homotopic _ _ _ _ h := by rw [hZ.homotopic h]
  trans _ _ _ γ γ' := by rw [hZ.trans, map_smul, smul_add]

variable (τ) in
/-- The increments of a section, carried to the start of the path. -/
theorem increment (w : M → su2) : IsCrossed τ fun a b γ => ad (τ.toFun γ) (w b) - w a where
  homotopic _ _ _ _ h := by rw [τ.map_homotopic h]
  trans _ _ _ γ γ' := by
    rw [τ.map_trans, map_mul, Module.End.mul_apply, map_sub]
    abel

/-- The value of a constant path. -/
theorem refl (hZ : IsCrossed τ Z) (x : M) : Z (Path.refl x) = 0 := by
  have h := hZ.trans (Path.refl x) (Path.refl x)
  rw [hZ.homotopic ⟨Path.Homotopy.reflTrans _⟩, τ.map_refl, map_one, Module.End.one_apply] at h
  exact left_eq_add.1 h

/-- The value of the reversed path. -/
theorem symm (hZ : IsCrossed τ Z) {a b : M} (γ : Path a b) :
    Z γ.symm = -ad (τ.toFun γ)⁻¹ (Z γ) := by
  have h : Z γ + ad (τ.toFun γ) (Z γ.symm) = 0 := by
    rw [← hZ.trans, ← hZ.refl a]
    exact hZ.homotopic (Nonempty.map Path.Homotopy.symm ⟨Path.Homotopy.reflTransSymm γ⟩)
  rw [← map_neg, ← eq_neg_of_add_eq_zero_right h, ad_inv_ad]

/-- If the values on the loops at a point are the increments of a vector, the function consists of
the increments of a section through this vector. -/
theorem exists_eq_increment [PathConnectedSpace M] (hZ : IsCrossed τ Z) (x₀ : M) {w₀ : su2}
    (hw₀ : ∀ p : Path x₀ x₀, Z p = ad (τ.toFun p) w₀ - w₀) :
    ∃ w : M → su2, w x₀ = w₀ ∧
      ∀ ⦃a b : M⦄ (γ : Path a b), Z γ = ad (τ.toFun γ) (w b) - w a := by
  set σ : ∀ y, Path x₀ y := fun y => PathConnectedSpace.somePath x₀ y
  refine ⟨fun y => ad (τ.toFun (σ y))⁻¹ (Z (σ y) + w₀), ?_, fun a b γ => ?_⟩
  · simp only [hw₀, sub_add_cancel, ad_inv_ad]
  have hsymm : τ.toFun (σ b).symm = (τ.toFun (σ b))⁻¹ := τ.toFun_symm (σ b)
  have h := hw₀ (((σ a).trans γ).trans (σ b).symm)
  simp only [hZ.trans, τ.map_trans, hsymm, hZ.symm, map_mul, Module.End.mul_apply, map_neg] at h
  have h' := congrArg (ad (τ.toFun (σ a))⁻¹) h
  simp only [map_add, map_sub, map_neg, ad_inv_ad] at h'
  simp only [map_add]
  linear_combination (norm := abel) h'

end IsCrossed

end Crossed

/-! ### The periods of a closed form -/

section Periods

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A section with values in `su(2)` as a form of degree zero. -/
abbrev sectionForm (I : ModelWithCorners ℝ E H) (f : M → su2) :
    (y : M) → TangentSpace I y [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  zeroForm I fun y => (f y : Matrix (Fin 2) (Fin 2) ℂ)

/-- The function `Z` gives the periods of the one-form `η` along the paths: it is additive up to
the transport, and near every point `η` is the covariant derivative of a section whose increments,
carried to the start of the path, are the values of `Z` on the short paths. -/
structure HasPeriods (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ))
    (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ))
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (Z : ∀ ⦃a b : M⦄, Path a b → su2) : Prop extends IsCrossed τ Z where
  /-- The local primitives. -/
  exists_primitive : ∀ x, ∃ (U : Set M) (f : M → su2), IsOpen U ∧ x ∈ U ∧
    (∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun z => (f z : Matrix (Fin 2) (Fin 2) ℂ)) y) ∧
    (∀ y ∈ U, A.covariantExtDeriv (sectionForm I f) y = η y) ∧
    ∀ ⦃a b : M⦄ (γ : Path a b), (∀ t, γ t ∈ U) → Z γ = ad (τ.toFun γ) (f b) - f a

variable {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}
  {η η' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {Z Z' : ∀ ⦃a b : M⦄, Path a b → su2}

/-- A function is smooth at a point exactly when it is as a form of degree zero. -/
theorem contDiffWithinAt_formInChart_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : M → V) (x : M) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) (range I)
        (extChartAt I x x) ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ f x := by
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
    Manifold.formInChart_constOfIsEmpty]
  exact ⟨fun h => ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)).symm.contDiff
    (n := ∞)).comp_contDiffWithinAt h, fun h =>
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)).contDiff
        (n := ∞)).comp_contDiffWithinAt h⟩

/-- The covariant derivative of a linear combination of two sections. -/
theorem covariantExtDeriv_add_smul {f f' : M → su2} {x : M} (r : ℝ)
    (hf : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun z => (f z : Matrix (Fin 2) (Fin 2) ℂ)) x)
    (hf' : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun z => (f' z : Matrix (Fin 2) (Fin 2) ℂ)) x) :
    A.covariantExtDeriv (sectionForm I (f + r • f')) x =
      A.covariantExtDeriv (sectionForm I f) x + r • A.covariantExtDeriv (sectionForm I f') x := by
  have h1 := differentiableWithinAt_formInChart_zeroForm (hf.mdifferentiableAt (by simp))
  have h2 := differentiableWithinAt_formInChart_zeroForm (hf'.mdifferentiableAt (by simp))
  rw [← A.covariantExtDeriv_smul_apply, ← A.covariantExtDeriv_add_apply h1
    (by rw [Manifold.formInChart_smul]; exact h2.const_smul r)]
  rfl

/-- Sums of forms with their periods. -/
theorem HasPeriods.add (hZ : HasPeriods A τ η Z) (hZ' : HasPeriods A τ η' Z') :
    HasPeriods A τ (η + η') fun _ _ γ => Z γ + Z' γ where
  toIsCrossed := hZ.toIsCrossed.add hZ'.toIsCrossed
  exists_primitive x := by
    obtain ⟨U, f, hU, hx, hf, hd, hγ⟩ := hZ.exists_primitive x
    obtain ⟨U', f', hU', hx', hf', hd', hγ'⟩ := hZ'.exists_primitive x
    refine ⟨U ∩ U', f + (1 : ℝ) • f', hU.inter hU', ⟨hx, hx'⟩, fun y hy => ?_, fun y hy => ?_,
      fun a b γ h => ?_⟩
    · rw [one_smul]
      exact (hf y hy.1).add (hf' y hy.2)
    · rw [covariantExtDeriv_add_smul 1 (hf y hy.1) (hf' y hy.2), hd y hy.1, hd' y hy.2, one_smul]
      rfl
    · rw [hγ γ fun t => (h t).1, hγ' γ fun t => (h t).2, one_smul, Pi.add_apply, Pi.add_apply,
        map_add]
      abel

/-- Multiples of forms with their periods. -/
theorem HasPeriods.smul (hZ : HasPeriods A τ η Z) (r : ℝ) :
    HasPeriods A τ (r • η) fun _ _ γ => r • Z γ where
  toIsCrossed := hZ.toIsCrossed.smul r
  exists_primitive x := by
    obtain ⟨U, f, hU, hx, hf, hd, hγ⟩ := hZ.exists_primitive x
    refine ⟨U, r • f, hU, hx, fun y hy => ?_, fun y hy => ?_, fun a b γ h => ?_⟩
    · exact (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := r)).smul (hf y hy)
    · rw [Pi.smul_apply, ← hd y hy, ← A.covariantExtDeriv_smul_apply]
      rfl
    · rw [hγ γ h, Pi.smul_apply, Pi.smul_apply, map_smul, smul_sub]

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Existence of the periods** of a closed form. -/
theorem exists_hasPeriods [CompactSpace M] (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hη : η ∈ lieAlgebraForms I M (specialUnitaryGroup (Fin 2) ℂ) 1)
    (hd : A.covariantExtDeriv η = 0) : ∃ Z, HasPeriods A τ η Z := by
  classical
  have hL : HasLocalFrames A (traceForm 2) 3 := fun x => exists_isParallelFrameOn A hA x
  -- local primitives
  have hloc : ∀ x : M, ∃ (U : Set M) (h : M → specialUnitaryGroup (Fin 2) ℂ) (f : M → su2),
      IsOpen U ∧ x ∈ U ∧ IsPrimitiveOn A U h ∧
      (∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        (fun z => (f z : Matrix (Fin 2) (Fin 2) ℂ)) y) ∧
      ∀ y ∈ U, A.covariantExtDeriv (sectionForm I f) y = η y := by
    intro x
    obtain ⟨U, h, hU, -, hxU, hh⟩ := exists_isPrimitiveOn A hA x
    obtain ⟨V, hV, hxV, hVU, hVp⟩ := hL.exists_isPrimitiveSet (hU.mem_nhds hxU)
    obtain ⟨θ, hθ, hθd⟩ := hVp 0 η (isLieForm_of_mem hη V) fun y _ => congrFun hd y
    have hmem : ∀ y ∈ V, θ y ![] ∈ su2 := fun y hy => by
      rw [← span_lieAlgebra_specialUnitaryGroup_two]
      exact (hθ y hy).2 _
    let f : M → su2 := fun y => if hy : y ∈ V then ⟨θ y ![], hmem y hy⟩ else 0
    have hf : ∀ y ∈ V, sectionForm I f y = θ y := fun y hy => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp [f, hy, Subsingleton.elim v ![]]
    refine ⟨V, h, f, hV, hxV, hh.mono hVU, fun y hy => ?_, fun y hy =>
      (covariantExtDeriv_congr_of_eqOn hV hf hy).trans (hθd y hy)⟩
    have h1 := (hθ y hy).1
    rw [Manifold.eq_constOfIsEmpty θ, contDiffWithinAt_formInChart_iff] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hy] with z hz
    simp [f, hz]
  choose U h f hU hxU hh hf hfd using hloc
  -- the transport with values in the semidirect product
  obtain ⟨θ, hθ⟩ := PathTransport.exists_forall_isPotentialOn U hU (fun x => ⟨x, hxU x⟩)
    (fun i y => affine (h i y) (f i y)) fun i j x hx => by
    have h1 := ((hh i).mono inter_subset_left).eventually_mul_inv_eq ((hU i).inter (hU j))
      ((hh j).mono inter_subset_right) hx
    have h2 := eventually_conj_eq (s := fun y => ((f j + (-1 : ℝ) • f i) y : Matrix _ _ ℂ))
      (hU j) (hh j) ((hU i).inter (hU j)) (fun y hy => ?_) (fun y hy => ?_) ⟨hx.2, hx⟩
    · filter_upwards [h1, h2] with y hy hy'
      rw [affine_mul_inv, affine_mul_inv, hy]
      have e : ∀ z, f j z - f i z = (f j + (-1 : ℝ) • f i) z := fun z => by
        simp [sub_eq_add_neg]
      rw [e, e]
      exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd (Subtype.ext hy')) rfl
    · have h3 := (hf j y hy.2).add ((contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul
        (hf i y hy.1))
      exact h3.mdifferentiableAt (by simp)
    · rw [covariantExtDeriv_add_smul (-1) (hf j y hy.2) (hf i y hy.1), hfd j y hy.2, hfd i y hy.1,
        neg_one_smul, add_neg_cancel]
  have hθτ : ∀ {a b : M} (γ : Path a b), (θ.toFun γ).right = τ.toFun γ := fun γ =>
    congrArg (fun τ' : PathTransport M (specialUnitaryGroup (Fin 2) ℂ) => τ'.toFun γ)
      (PathTransport.eq_of_forall_isPotentialOn (τ := θ.map rightHom) (τ' := τ) hU
        (fun x => ⟨x, hxU x⟩) (u := h) (fun i a b δ hδ => by
          change (θ.toFun δ).right = _
          rw [hθ i δ hδ, affine_inv_mul]) fun i => hτ (hU i) (hh i))
  refine ⟨_, IsCrossed.of_transport θ fun _ _ γ => hθτ γ, fun x => ⟨U x, f x, hU x, hxU x, hf x,
    hfd x, fun a b γ hγ => ?_⟩⟩
  rw [← hθτ γ, hθ x γ hγ, affine_inv_mul]
  rfl

/-- **Exactness.**  A form with periods is exact exactly when its periods on the loops at a point
are the increments of a vector. -/
theorem HasPeriods.exists_covariantExtDeriv_eq_iff [PathConnectedSpace M] (hA : A.IsFlat)
    (hτ : IsTransport A τ) (hZ : HasPeriods A τ η Z) (x₀ : M) :
    (∃ ζ ∈ lieAlgebraForms I M (specialUnitaryGroup (Fin 2) ℂ) 0, A.covariantExtDeriv ζ = η) ↔
      ∃ w₀ : su2, ∀ p : Path x₀ x₀, Z p = ad (τ.toFun p) w₀ - w₀ := by
  constructor
  · rintro ⟨ζ, hζ, hζη⟩
    let F : M → su2 := fun y => ⟨ζ y ![], by
      rw [← span_lieAlgebra_specialUnitaryGroup_two]
      exact hζ.2 y _⟩
    have hF : sectionForm I F = ζ := (Manifold.eq_constOfIsEmpty ζ).symm
    have hFs : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        fun y => (F y : Matrix (Fin 2) (Fin 2) ℂ) :=
      (Manifold.isSmoothForm_constOfIsEmpty_iff _).1
        (show Manifold.IsSmoothForm I (sectionForm I F) from hF.symm ▸ hζ.1)
    refine ⟨F x₀, fun p => hZ.toIsCrossed.eq_of_forall_nhds (IsCrossed.increment τ F)
      (fun x => ?_) p⟩
    obtain ⟨U, f, hU, hx, hf, hd, hγ⟩ := hZ.exists_primitive x
    obtain ⟨V, hV, hVt⟩ := exists_nhds_transport_eq hA hτ hU
      (s := fun y => ((f + (-1 : ℝ) • F) y : Matrix (Fin 2) (Fin 2) ℂ)) (fun y hy =>
        ((hf y hy).add ((contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul
          (hFs y))).mdifferentiableAt (by simp)) (fun y hy => by
        rw [covariantExtDeriv_add_smul (-1) (hf y hy) (hFs y), hd y hy, hF, hζη, neg_one_smul,
          add_neg_cancel]) hx
    refine ⟨U ∩ V, inter_mem (hU.mem_nhds hx) hV, fun a b δ hδ => ?_⟩
    have h1 : ad (τ.toFun δ) ((f + (-1 : ℝ) • F) b) = (f + (-1 : ℝ) • F) a :=
      Subtype.ext (hVt δ fun t => (hδ t).2)
    rw [hγ δ fun t => (hδ t).1]
    simp only [Pi.add_apply, neg_one_smul, Pi.neg_apply, map_add, map_neg] at h1
    linear_combination (norm := abel) h1
  · rintro ⟨w₀, hw₀⟩
    obtain ⟨w, -, hw⟩ := hZ.toIsCrossed.exists_eq_increment x₀ hw₀
    have key : ∀ x, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        (fun y => (w y : Matrix (Fin 2) (Fin 2) ℂ)) x ∧
          A.covariantExtDeriv (sectionForm I w) x = η x := by
      intro x
      obtain ⟨U, f, hU, hx, hf, hd, hγ⟩ := hZ.exists_primitive x
      obtain ⟨hs, h0⟩ := contMDiffAt_of_transport_eq hA hτ hU
        (s := fun y => ((w + (-1 : ℝ) • f) y : Matrix (Fin 2) (Fin 2) ℂ)) (fun a b δ hδ => by
          have h1 := (hw δ).symm.trans (hγ δ hδ)
          have h2 : ad (τ.toFun δ) ((w + (-1 : ℝ) • f) b) = (w + (-1 : ℝ) • f) a := by
            simp only [Pi.add_apply, neg_one_smul, Pi.neg_apply, map_add, map_neg]
            linear_combination (norm := abel) h1
          exact congrArg Subtype.val h2) hx
      have e : w = (w + (-1 : ℝ) • f) + (1 : ℝ) • f := by
        rw [neg_one_smul, one_smul, neg_add_cancel_right]
      have hws : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
          (fun y => (w y : Matrix (Fin 2) (Fin 2) ℂ)) x := by
        refine (hs.add (hf x hx)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp
      refine ⟨hws, ?_⟩
      have h3 := covariantExtDeriv_add_smul (A := A) 1 hs (hf x hx)
      rw [← e, h0, hd x hx, one_smul] at h3
      exact h3.trans (zero_add _)
    refine ⟨sectionForm I w, ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff _).2 fun x => (key x).1,
      fun y _ => ?_⟩, funext fun x => (key x).2⟩
    rw [span_lieAlgebra_specialUnitaryGroup_two]
    exact (w y).2

/-- **Every function on paths that is additive up to the transport gives the periods of a closed
form**, up to the increments of a section. -/
theorem IsCrossed.exists_hasPeriods_sub [T2Space M] [SigmaCompactSpace M] (hA : A.IsFlat)
    (hτ : IsTransport A τ) (hZ : IsCrossed τ Z) :
    ∃ η ∈ lieAlgebraForms I M (specialUnitaryGroup (Fin 2) ℂ) 1, A.covariantExtDeriv η = 0 ∧
      ∃ w : M → su2, HasPeriods A τ η fun a b γ => Z γ - (ad (τ.toFun γ) (w b) - w a) := by
  have : LocallyPathConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  -- potentials of the function
  have hpot : ∀ c : M, ∃ (P : Set M) (g : M → su2), IsOpen P ∧ c ∈ P ∧
      ∀ ⦃a b : M⦄ (γ : Path a b), (∀ t, γ t ∈ P) → Z γ = ad (τ.toFun γ) (g b) - g a := by
    intro c
    obtain ⟨U, hU, u, hu⟩ := PathTransport.exists_isPotentialOn_of_semilocallySimplyConnected
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M) hZ.lift c
    obtain ⟨P, hPU, hP, hcP⟩ := mem_nhds_iff.1 hU
    refine ⟨P, fun y => ad (u y).right⁻¹ (u y).left.toAdd, hP, hcP, fun a b γ hγ => ?_⟩
    have e : ∀ y, u y = affine (u y).right (ad (u y).right⁻¹ (u y).left.toAdd) := fun y =>
      SemidirectProduct.ext (congrArg Multiplicative.ofAdd (ad_ad_inv _ _).symm) rfl
    have h1 := hu γ fun t => hPU (hγ t)
    rw [e a, e b, affine_inv_mul] at h1
    have h2 : τ.toFun γ = (u a).right⁻¹ * (u b).right := congrArg (fun k => k.right) h1
    rw [h2]
    exact congrArg (fun k => k.left.toAdd) h1
  choose P g hP hcP hg using hpot
  -- the glued section
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (M := M) isClosed_univ P hP
    fun x _ => mem_iUnion.2 ⟨x, hcP x⟩
  let w : M → su2 := fun y => ∑ᶠ i, ρ i y • g i y
  let f : M → M → su2 := fun c y => g c y - w y
  have hdiff : ∀ i j : M, ∀ ⦃a b : M⦄ (γ : Path a b), (∀ t, γ t ∈ P i ∩ P j) →
      ad (τ.toFun γ) (g i b - g j b) = g i a - g j a := fun i j a b γ hγ => by
    have h1 := (hg i γ fun t => (hγ t).1).symm.trans (hg j γ fun t => (hγ t).2)
    rw [map_sub]
    linear_combination (norm := abel) h1
  have hsm : ∀ i j : M, ∀ y ∈ P i ∩ P j, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun z => ((g i z - g j z : su2) : Matrix (Fin 2) (Fin 2) ℂ)) y ∧
      A.covariantExtDeriv (sectionForm I fun z => g i z - g j z) y = 0 := fun i j y hy =>
    contMDiffAt_of_transport_eq hA hτ ((hP i).inter (hP j)) (fun a b γ hγ =>
      congrArg Subtype.val (hdiff i j γ hγ)) hy
  have hf : ∀ c, ∀ y ∈ P c, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun z => (f c z : Matrix (Fin 2) (Fin 2) ℂ)) y := by
    intro c y hy
    have he : (fun z => (f c z : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun z => ∑ᶠ i, ρ i z • ((g c z - g i z : su2) : Matrix (Fin 2) (Fin 2) ℂ) := by
      funext z
      have h1 : w z = ∑ i ∈ ρ.finsupport z, ρ i z • g i z :=
        (ρ.sum_finsupport_smul_eq_finsum z g).symm
      have h2 : f c z = ∑ i ∈ ρ.finsupport z, ρ i z • (g c z - g i z) := by
        simp only [f, h1, smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, ρ.sum_finsupport z (mem_univ z), one_smul]
      rw [h2, Submodule.coe_sum]
      exact ρ.sum_finsupport_smul_eq_finsum z fun i z =>
        ((g c z - g i z : su2) : Matrix (Fin 2) (Fin 2) ℂ)
    rw [he]
    exact ρ.contMDiffAt_finsum fun i hi => (hsm c i y ⟨hy, hρ i hi⟩).1
  let η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    fun y => A.covariantExtDeriv (sectionForm I (f y)) y
  have hη : ∀ c, ∀ y ∈ P c, A.covariantExtDeriv (sectionForm I (f c)) y = η y := by
    intro c y hy
    have e : f c = f y + (1 : ℝ) • fun z => g c z - g y z := by
      funext z
      simp [f]
    have h1 := covariantExtDeriv_add_smul (A := A) 1 (hf y y (hcP y)) (hsm c y y ⟨hy, hcP y⟩).1
    rw [← e, (hsm c y y ⟨hy, hcP y⟩).2, smul_zero] at h1
    exact h1.trans (add_zero _)
  have hL : HasLocalFrames A (traceForm 2) 3 := fun x => exists_isParallelFrameOn A hA x
  have hlie : ∀ c, IsLieForm (specialUnitaryGroup (Fin 2) ℂ) (P c) (sectionForm I (f c)) :=
    fun c y hy => ⟨(contDiffWithinAt_formInChart_iff _ y).2 (hf c y hy), fun _ => by
      rw [span_lieAlgebra_specialUnitaryGroup_two]
      exact (f c y).2⟩
  refine ⟨η, IsLieForm.mem fun x _ => ?_, funext fun x => ?_, w, ?_, fun x => ⟨P x, f x, hP x,
    hcP x, hf x, hη x, fun a b γ hγ => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hL.isLieForm_covariantExtDeriv (hP x) (hlie x) x (hcP x)
    have h3 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := I) x
      (mem_extChartAt_target x)
      (by rw [extChartAt_to_inv]; filter_upwards [(hP x).mem_nhds (hcP x)] with y hy using
        (hη x y hy).symm)
    exact ⟨h1.congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin (mem_range_self _)), h2⟩
  · exact (covariantExtDeriv_congr_of_eqOn (hP x) (fun y hy => (hη x y hy).symm) (hcP x)).trans
      (hL.covariantExtDeriv_covariantExtDeriv (hP x) (hlie x) (hcP x))
  · exact hZ.sub (IsCrossed.increment τ w)
  · rw [hg x γ hγ]
    simp only [f, map_sub]
    abel

end Periods

end

end FurtherNotions.FlatCohomology
