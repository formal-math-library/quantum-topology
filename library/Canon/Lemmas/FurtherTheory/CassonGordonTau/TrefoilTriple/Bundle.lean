/-
The half-turn bundle over the circle with a character of order two.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CoverMap
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.OpenGluing

/-!
# The half-turn bundle

The group of order four acts on the 3-torus: `(k, j)` multiplies the first two coordinates by
`(-1) ^ j`, adds `k / 2` to the first and `j / 2` to the last.  The quotient is the torus bundle
whose monodromy is the half turn of the fibre `(2 x₀, x₁)`; negating the middle coordinate is an
orientation reversing symmetry of it, and the translations of the first coordinate are a flow.

## Main definitions

* `FurtherTheory.CassonGordonTau.Triple.Bundle`: the quotient.
* `FurtherTheory.CassonGordonTau.Triple.mirror`: the symmetry.
* `FurtherTheory.CassonGordonTau.Triple.reparam`: the linear map to the coordinates of
  `Knot.CassonGordon.Hex`.

## Main results

* `FurtherTheory.CassonGordonTau.Triple.exists_orientation_bundle`.
* `FurtherTheory.CassonGordonTau.Triple.preserves_neg_mirror`.
-/

open Set Function Topology
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj proj_surjective contMDiff_of_comp_proj)
open Knot.CassonGordon.Hex (Plane toComplex omega timePoint torusCoord pick)

noncomputable section

namespace FurtherTheory.CassonGordonTau.Triple

/-- The group of the cover of the bundle. -/
abbrev Deck : Type := ZMod 2 × ZMod 2

/-- The sign of the half turn. -/
def sgn (j : ZMod 2) : ℤ := if j = 0 then 1 else -1

/-- A half of a residue, on the circle. -/
def half (j : ZMod 2) : AddCircle (1 : ℝ) := (((j.val : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))

theorem half_zero : half 0 = 0 := by simp [half]

theorem half_one : half 1 = (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  simp [half, ZMod.val_one]

theorem half_one_add_half_one : half 1 + half 1 = 0 := by
  rw [half_one, ← AddCircle.coe_add, add_halves, AddCircle.coe_period]

theorem zmod_two_cases (j : ZMod 2) : j = 0 ∨ j = 1 := by revert j; decide

theorem half_add (i j : ZMod 2) : half (i + j) = half i + half j := by
  rcases zmod_two_cases i with rfl | rfl
  · rw [zero_add, half_zero, zero_add]
  rcases zmod_two_cases j with rfl | rfl
  · rw [add_zero, half_zero, add_zero]
  rw [half_one_add_half_one, show (1 : ZMod 2) + 1 = 0 from rfl, half_zero]

theorem two_nsmul_half (j : ZMod 2) : 2 • half j = 0 := by
  rw [two_nsmul, ← half_add, show j + j = 0 by rcases zmod_two_cases j with rfl | rfl <;> rfl,
    half_zero]

theorem sgn_zsmul_half (i j : ZMod 2) : sgn i • half j = half j := by
  rcases zmod_two_cases i with rfl | rfl
  · simp [sgn]
  · rw [show sgn (1 : ZMod 2) = -1 from rfl, neg_one_zsmul, neg_eq_iff_add_eq_zero, ← two_nsmul,
      two_nsmul_half]

theorem sgn_add (i j : ZMod 2) : sgn (i + j) = sgn i * sgn j := by revert i j; decide

theorem coe_half_shift (j : ZMod 2) (t : ℝ) :
    ((t + (j.val : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) + half j := by
  rw [AddCircle.coe_add]
  rfl

/-- The action. -/
def deck (g : Deck) (q : FlatTorus 3) : FlatTorus 3 :=
  ![sgn g.2 • q 0 + half g.1, sgn g.2 • q 1, q 2 + half g.2]

/-- The affine lift of an element. -/
def deckLift (g : Deck) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(sgn g.2 : ℝ) * x 0 + (g.1.val : ℝ) / 2, (sgn g.2 : ℝ) * x 1,
    x 2 + (g.2.val : ℝ) / 2]

theorem deck_proj (g : Deck) (x : EuclideanSpace ℝ (Fin 3)) :
    deck g (proj x) = proj (deckLift g x) := by
  have h0 : ∀ (a : ℤ) (t : ℝ),
      a • (t : AddCircle (1 : ℝ)) = (((a : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) :=
    fun a t => by rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  funext i
  fin_cases i
  · show sgn g.2 • (x 0 : AddCircle (1 : ℝ)) + half g.1 = _
    rw [h0, ← coe_half_shift]
    rfl
  · show sgn g.2 • (x 1 : AddCircle (1 : ℝ)) = _
    rw [h0]
    rfl
  · show (x 2 : AddCircle (1 : ℝ)) + half g.2 = _
    rw [← coe_half_shift]
    rfl

theorem contMDiff_deck (g : Deck) : ContMDiff (𝓡 3) (𝓡 3) ∞ (deck g) := by
  refine contMDiff_of_comp_proj ?_
  rw [show deck g ∘ proj = proj ∘ deckLift g from funext (deck_proj g)]
  refine (Manifold.FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff ?_)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [deckLift] <;> fun_prop

theorem deck_zero (q : FlatTorus 3) : deck 0 q = q := by
  funext i
  fin_cases i <;> simp [deck, half_zero, show sgn 0 = 1 from rfl]

theorem deck_deck (g h : Deck) (q : FlatTorus 3) : deck g (deck h q) = deck (g + h) q := by
  funext i
  fin_cases i
  · simp only [deck, Fin.zero_eta, Matrix.cons_val_zero, Prod.fst_add, Prod.snd_add, sgn_add,
      mul_zsmul, half_add, zsmul_add, sgn_zsmul_half]
    abel
  · simp [deck, sgn_add, mul_zsmul]
  · simp only [deck, Prod.snd_add, half_add]
    show q 2 + half h.2 + half g.2 = q 2 + (half g.2 + half h.2)
    abel

instance : MulAction (Multiplicative Deck) (FlatTorus 3) where
  smul g := deck g.toAdd
  one_smul q := deck_zero q
  mul_smul g h q := (deck_deck g.toAdd h.toAdd q).symm

instance : ContinuousConstSMul (Multiplicative Deck) (FlatTorus 3) :=
  ⟨fun g => (contMDiff_deck g.toAdd).continuous⟩

theorem half_eq_zero_iff {j : ZMod 2} : half j = 0 ↔ j = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ half_zero⟩
  rcases zmod_two_cases j with rfl | rfl
  · rfl
  rw [half_one, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_one] at hn
  have : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective this
  omega

/-- The action is free. -/
theorem deck_eq_self {g : Deck} {q : FlatTorus 3} (h : deck g q = q) : g = 0 := by
  have h2 : q 2 + half g.2 = q 2 := congrFun h 2
  rw [add_eq_left, half_eq_zero_iff] at h2
  have h0 : sgn g.2 • q 0 + half g.1 = q 0 := congrFun h 0
  rw [h2, show sgn 0 = 1 from rfl, one_zsmul, add_eq_left, half_eq_zero_iff] at h0
  exact Prod.ext h0 h2

instance : IsCancelSMul (Multiplicative Deck) (FlatTorus 3) :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ h =>
    Multiplicative.toAdd.injective (deck_eq_self h)

/-- The torus bundle over the circle with monodromy the half turn. -/
abbrev Bundle : Type := MulAction.orbitRel.Quotient (Multiplicative Deck) (FlatTorus 3)

instance : IsManifold (𝓡 3) ∞ Bundle :=
  MulAction.isManifold_orbitRelQuotient fun g => contMDiff_deck g.toAdd

/-- The projection onto the bundle. -/
def toBundle : FlatTorus 3 → Bundle := Quotient.mk _

theorem isLocalDiffeomorph_toBundle : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toBundle :=
  MulAction.isLocalDiffeomorph_quotientMk fun g => contMDiff_deck g.toAdd

theorem contMDiff_toBundle : ContMDiff (𝓡 3) (𝓡 3) ∞ toBundle :=
  isLocalDiffeomorph_toBundle.contMDiff

theorem toBundle_eq_iff {q q' : FlatTorus 3} :
    toBundle q = toBundle q' ↔ ∃ g : Deck, deck g q' = q :=
  Quotient.eq''.trans ⟨fun ⟨g, h⟩ => ⟨g.toAdd, h⟩, fun ⟨g, h⟩ => ⟨Multiplicative.ofAdd g, h⟩⟩

theorem toBundle_surjective : Function.Surjective toBundle := Quotient.mk_surjective

instance : CompactSpace Bundle := Quotient.compactSpace

/-- The point of the torus below: the first coordinate doubled. -/
def torusPoint (q : FlatTorus 3) : FlatTorus 2 := ![2 • q 0, q 1]

theorem torusPoint_deck (g : Deck) (q : FlatTorus 3) :
    torusPoint (deck g q) = sgn g.2 • torusPoint q := by
  funext i
  fin_cases i
  · show 2 • (sgn g.2 • q 0 + half g.1) = sgn g.2 • (2 • q 0)
    rw [nsmul_add, two_nsmul_half, add_zero, smul_comm]
  · rfl

theorem toCircle_half (j : ZMod 2) : (AddCircle.toCircle (half j) : ℂ) = sgn j := by
  rcases zmod_two_cases j with rfl | rfl
  · simp [half_zero, sgn]
  · rw [half_one, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show ((2 * π / 1 * (1 / 2) : ℝ) : ℂ) * Complex.I = π * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
    simp [show sgn (1 : ZMod 2) = -1 from rfl]

theorem timePoint_deck (g : Deck) (q : FlatTorus 3) :
    timePoint (deck g q) = (sgn g.2 : ℂ) * timePoint q := by
  show (AddCircle.toCircle (q 2 + half g.2) : ℂ) = _
  rw [AddCircle.toCircle_add, Circle.coe_mul, toCircle_half, mul_comm]
  rfl

theorem continuous_torusPoint : Continuous torusPoint :=
  continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply (0 : Fin 3)).nsmul 2
    · exact continuous_apply (1 : Fin 3)

/-- The coordinates of `Knot.CassonGordon.Hex` over a point of space. -/
def reparamEquiv : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![(4 * x 0 - x 1) / 3, (2 * x 0 + x 1) / 3, x 2]
  invFun y := WithLp.toLp 2 ![(y 0 + y 1) / 2, 2 * y 1 - y 0, y 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv y := by ext i; fin_cases i <;> simp <;> ring

/-- The same, as a continuous linear equivalence. -/
def reparam : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  reparamEquiv.toContinuousLinearEquiv

theorem reparam_apply (x : EuclideanSpace ℝ (Fin 3)) :
    reparam x = WithLp.toLp 2 ![(4 * x 0 - x 1) / 3, (2 * x 0 + x 1) / 3, x 2] := rfl

theorem reparam_apply_two (x : EuclideanSpace ℝ (Fin 3)) : reparam x 2 = x 2 := rfl

theorem torusCoord_reparam (x : EuclideanSpace ℝ (Fin 3)) :
    torusCoord (reparam x) = toComplex (WithLp.toLp 2 ![2 * x 0, x 1]) := by
  simp [torusCoord, Knot.CassonGordon.Hex.toComplex_apply, pick, reparam_apply]
  linear_combination (-(2 * (x 0 : ℂ) + x 1) / 3) * Knot.CassonGordon.Hex.omega_sq

theorem torusPoint_proj (x : EuclideanSpace ℝ (Fin 3)) :
    torusPoint (proj x) = Knot.CassonGordon.Hex.torusPoint (proj (reparam x)) := by
  rw [Knot.CassonGordon.Hex.torusPoint_proj, torusCoord_reparam,
    ContinuousLinearEquiv.symm_apply_apply]
  funext i
  fin_cases i
  · show 2 • (x 0 : AddCircle (1 : ℝ)) = _
    rw [← AddCircle.coe_nsmul]
    simp [proj]
  · rfl

theorem timePoint_proj (x : EuclideanSpace ℝ (Fin 3)) :
    timePoint (proj x) = timePoint (proj (reparam x)) := rfl

/-- The linear part of a deck transformation keeps the orientation. -/
theorem preservesAt_deck (g : Deck) (p : FlatTorus 3) :
    (Manifold.FlatTorus.orientation 3).PreservesAt (Manifold.FlatTorus.orientation 3)
      (deck g) p := by
  obtain ⟨x, rfl⟩ := proj_surjective p
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (deck g) (proj x) :=
    (contMDiff_deck g).mdifferentiableAt (by simp)
  have hproj : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) (proj : _ → FlatTorus 3) y :=
    fun y => (Manifold.FlatTorus.contMDiff_proj (1 : WithTop ℕ∞)).mdifferentiableAt (by simp)
  have hlift : ContDiff ℝ ∞ (deckLift g) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [deckLift] <;> fun_prop
  have hpos : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (deckLift g) x := by
    refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    have hder : ∀ v, fderiv ℝ (deckLift g) x v =
        WithLp.toLp 2 ![(sgn g.2 : ℝ) * v 0, (sgn g.2 : ℝ) * v 1, v 2] := fun v => by
      have h1 : HasDerivAt (fun s : ℝ => deckLift g (x + s • v))
          (WithLp.toLp 2 ![(sgn g.2 : ℝ) * v 0, (sgn g.2 : ℝ) * v 1, v 2] :
            EuclideanSpace ℝ (Fin 3)) 0 := by
        refine ((hasDerivAt_const (0 : ℝ) (deckLift g x)).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2
            ![(sgn g.2 : ℝ) * v 0, (sgn g.2 : ℝ) * v 1, v 2] :
              EuclideanSpace ℝ (Fin 3)))).congr_deriv (by simp) |>.congr_of_eventuallyEq ?_
        refine Filter.Eventually.of_forall fun s => ?_
        ext i
        fin_cases i <;> simp [deckLift] <;> ring
      refine ((hlift.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 ?_
        (by simp)).unique h1
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [hder, Module.Basis.toMatrix_apply]
    rcases zmod_two_cases g.2 with h | h <;> simp [h, sgn]
  have hcomp : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.FlatTorus.orientation 3)
      (deck g ∘ proj) x := by
    rw [show deck g ∘ proj = proj ∘ deckLift g from funext (deck_proj g)]
    exact (Manifold.FlatTorus.preserves_proj 3 _).comp hpos (hproj _)
      (hlift.contMDiff.mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := proj) (w := x) (ψ := deck g)
    (Manifold.FlatTorus.preserves_proj 3 x) hcomp hd (hproj x)

/-- **The orientation of the bundle.** -/
theorem exists_orientation_bundle : ∃ oN : Manifold.Orientation (𝓡 3) Bundle,
    (Manifold.FlatTorus.orientation 3).Preserves oN toBundle := by
  refine (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
    isLocalDiffeomorph_toBundle Quotient.mk_surjective ?_).exists
  intro p p' e
  obtain ⟨g, hg⟩ := toBundle_eq_iff.1 e.symm
  exact ⟨deck g, hg, Filter.Eventually.of_forall fun z => toBundle_eq_iff.2 ⟨g, rfl⟩,
    (contMDiff_deck g).mdifferentiableAt (by simp), preservesAt_deck g p⟩

/-- The middle coordinate negated, in space. -/
def mirrorEquiv : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1, x 2]
  invFun x := WithLp.toLp 2 ![x 0, -x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

/-- The middle coordinate negated, on the torus. -/
def mirrorTorus (q : FlatTorus 3) : FlatTorus 3 := ![q 0, -q 1, q 2]

theorem mirrorTorus_proj (x : EuclideanSpace ℝ (Fin 3)) :
    mirrorTorus (proj x) = proj (mirrorEquiv x) := by
  funext i
  fin_cases i <;> simp [mirrorTorus, proj, mirrorEquiv]

theorem mirrorTorus_deck (g : Deck) (q : FlatTorus 3) :
    mirrorTorus (deck g q) = deck g (mirrorTorus q) := by
  funext i
  fin_cases i <;> simp [mirrorTorus, deck]

theorem mirrorTorus_mirrorTorus (q : FlatTorus 3) : mirrorTorus (mirrorTorus q) = q := by
  funext i
  fin_cases i <;> simp [mirrorTorus]

/-- The symmetry of the bundle. -/
def mirrorMap : Bundle → Bundle :=
  Quotient.lift (fun q => toBundle (mirrorTorus q)) fun q q' h => by
    obtain ⟨g, rfl⟩ := toBundle_eq_iff.1 (Quotient.sound h)
    exact toBundle_eq_iff.2 ⟨g, (mirrorTorus_deck g q').symm⟩

theorem mirrorMap_toBundle (q : FlatTorus 3) : mirrorMap (toBundle q) = toBundle (mirrorTorus q) :=
  rfl

theorem contMDiff_mirrorMap : ContMDiff (𝓡 3) (𝓡 3) ∞ mirrorMap := by
  intro y
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  have h : ContMDiff (𝓡 3) (𝓡 3) ∞ (mirrorMap ∘ toBundle) := by
    refine contMDiff_of_comp_proj ?_
    rw [show (mirrorMap ∘ toBundle) ∘ proj = (toBundle ∘ proj) ∘ mirrorEquiv from
      funext fun x => congrArg toBundle (mirrorTorus_proj x)]
    exact (contMDiff_toBundle.comp (Manifold.FlatTorus.contMDiff_proj ∞)).comp
      mirrorEquiv.toContinuousLinearEquiv.contDiff.contMDiff
  have hd := isLocalDiffeomorph_toBundle q
  have h0 : hd.localInverse (toBundle q) = q :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  refine ((h _).comp (toBundle q) hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source] with y hy
  exact congrArg mirrorMap (hd.localInverse_right_inv hy).symm

theorem mirrorMap_mirrorMap (y : Bundle) : mirrorMap (mirrorMap y) = y := by
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  rw [mirrorMap_toBundle, mirrorMap_toBundle, mirrorTorus_mirrorTorus]

/-- **The symmetry of the bundle as a diffeomorphism.** -/
def mirror : Bundle ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Bundle where
  toEquiv := Function.Involutive.toPerm mirrorMap mirrorMap_mirrorMap
  contMDiff_toFun := contMDiff_mirrorMap
  contMDiff_invFun := contMDiff_mirrorMap

/-- **The symmetry reverses every descended orientation.** -/
theorem preserves_neg_mirror {oN : Manifold.Orientation (𝓡 3) Bundle}
    (hN : (Manifold.FlatTorus.orientation 3).Preserves oN toBundle) :
    oN.Preserves (-oN) mirror := fun y => by
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hj : MDifferentiableAt (𝓡 3) (𝓡 3) (toBundle ∘ proj) x :=
    (contMDiff_toBundle.comp (Manifold.FlatTorus.contMDiff_proj ∞)).mdifferentiableAt (by simp)
  have hpres : ∀ z, (Manifold.Orientation.euclidean 3).PreservesAt oN (toBundle ∘ proj) z :=
    fun z => (hN _).comp (Manifold.FlatTorus.preserves_proj 3 z)
      (contMDiff_toBundle.mdifferentiableAt (by simp))
      ((Manifold.FlatTorus.contMDiff_proj (1 : WithTop ℕ∞)).mdifferentiableAt (by simp))
  let A := mirrorEquiv.toContinuousLinearEquiv
  have hA : (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      A x := by
    refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
      (D := (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
      (by rw [mfderiv_eq_fderiv]; exact A.fderiv) ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, A, mirrorEquiv]
  have hcomp : (Manifold.Orientation.euclidean 3).PreservesAt (-oN)
      (mirror ∘ (toBundle ∘ proj)) x := by
    rw [show mirror ∘ (toBundle ∘ proj) = (toBundle ∘ proj) ∘ A from
      funext fun z => congrArg toBundle (mirrorTorus_proj z)]
    refine (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hpres (A x))).comp hA ?_
      A.differentiableAt.mdifferentiableAt
    exact (contMDiff_toBundle.comp (Manifold.FlatTorus.contMDiff_proj ∞)).mdifferentiableAt
      (by simp)
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := toBundle ∘ proj) (w := x)
    (ψ := mirror) (hpres x) hcomp (mirror.mdifferentiable (by simp) _) hj

/-- The translations of the first coordinate, up to a half. -/
def flow : C(unitInterval × FlatTorus 3, FlatTorus 3) :=
  ⟨fun x => ![x.2 0 + (((x.1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)), x.2 1, x.2 2],
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop⟩

theorem flow_zero (q : FlatTorus 3) : flow (0, q) = q := by
  funext i
  show (![q 0 + (((((0 : unitInterval) : ℝ)) / 2 : ℝ) : AddCircle (1 : ℝ)), q 1, q 2] :
    FlatTorus 3) i = q i
  fin_cases i <;> simp

theorem flow_one (q : FlatTorus 3) : flow (1, q) = deck (1, 0) q := by
  funext i
  show (![q 0 + (((((1 : unitInterval) : ℝ)) / 2 : ℝ) : AddCircle (1 : ℝ)), q 1, q 2] :
    FlatTorus 3) i = deck (1, 0) q i
  fin_cases i <;> simp [deck, half_one, half_zero, show sgn 0 = 1 from rfl]

end FurtherTheory.CassonGordonTau.Triple
