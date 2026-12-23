/-
Bands about tori in products of three circles.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusPiece
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Stretch

/-!
# Bands about tori

In a product of three circles the product of two of them is a torus for every point of the third
one, and an arc of the third circle gives a collar of it.

## Main definitions and results

* `FurtherProofs.InstantonKnot.torusBand`: the collar.
* `FurtherProofs.InstantonKnot.isLocalDiffeomorph_torusPoint`: the three-torus as a product.
* `FurtherProofs.InstantonKnot.exists_preserves_left`, `exists_preserves_right`: orientations for
  which a collar keeps the orientation.
-/

open Manifold (FlatTorus)
open GaugeAnalysis.KnotClosure
open Set Topology Function Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- The product of the torus and the line, as a band about a torus in a product of three circles. -/
def torusBand (c k : ℝ) (p : FlatTorus 2 × ℝ) : (Circle × Circle) × Circle :=
  ((FlatTorus.piCircle p.1 0, Circle.exp (c + k * arctan p.2)), FlatTorus.piCircle p.1 1)

/-- A band of width at most a whole circle does not meet itself. -/
theorem injective_torusBand (c : ℝ) {k : ℝ} (h0 : 0 < k) (h2 : k ≤ 2) :
    Injective (torusBand c k) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := by simpa [torusBand, Prod.ext_iff] using h
  refine Prod.ext (FlatTorus.piCircle.injective (funext (Fin.forall_fin_two.2 ⟨h₁, h₃⟩))) ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₂
  have h₄ : k * |arctan s - arctan t| < 2 * π := by
    refine (mul_lt_mul_of_pos_left (abs_lt.2 ⟨?_, ?_⟩) h0).trans_le
      (mul_le_mul_of_nonneg_right h2 pi_pos.le) <;>
    linarith [neg_pi_div_two_lt_arctan s, neg_pi_div_two_lt_arctan t, arctan_lt_pi_div_two s,
      arctan_lt_pi_div_two t]
  have h₅ : |(m : ℝ)| < 1 := by
    rw [← abs_of_pos h0, ← abs_mul, show k * (arctan s - arctan t) = m * (2 * π) by linarith,
      abs_mul, abs_of_pos two_pi_pos] at h₄
    exact (mul_lt_iff_lt_one_left two_pi_pos).1 h₄
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h₅)
  exact arctan_injective (mul_left_cancel₀ h0.ne' (by simpa using hm))

/-- The points of a band. -/
theorem exists_torusBand_eq (c : ℝ) {k : ℝ} (x : (Circle × Circle) × Circle) {s : ℝ}
    (hs : x.1.2 = Circle.exp (c + k * arctan s)) :
    ∃ p, x = torusBand c k (p, s) := by
  refine ⟨FlatTorus.piCircle.symm ![x.1.1, x.2], ?_⟩
  simp [torusBand, ← hs]

/-- A band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_torusBand (c : ℝ) {k : ℝ} (h0 : 0 < k) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ∞ (torusBand c k) := by
  have h (i : Fin 2) := Manifold.contMDiff_pi_apply (M := fun _ : Fin 2 => Circle) (n := ∞)
    (fun _ : Fin 2 => 𝓡 1) i
  let e : ((Fin 2 → Circle) × Circle) ≃ₘ^∞⟮(ModelWithCorners.pi fun _ : Fin 2 => 𝓡 1).prod (𝓡 1),
      ((𝓡 1).prod (𝓡 1)).prod (𝓡 1)⟯ ((Circle × Circle) × Circle) :=
    { toFun x := ((x.1 0, x.2), x.1 1)
      invFun y := (![y.1.1, y.2], y.1.2)
      left_inv x := Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl
      right_inv _ := rfl
      contMDiff_toFun := (((h 0).comp contMDiff_fst).prodMk contMDiff_snd).prodMk
        ((h 1).comp contMDiff_fst)
      contMDiff_invFun := (Manifold.contMDiff_pi _ (Fin.forall_fin_two.2
        ⟨contMDiff_fst.comp contMDiff_fst, contMDiff_snd⟩)).prodMk
        (contMDiff_snd.comp contMDiff_fst) }
  have h₁ := isLocalDiffeomorph_stretch (a := fun t => c + k * arctan t)
    (.refl (𝓡 2) (FlatTorus 2) ∞) (contDiff_const.add (contDiff_const.mul contDiff_arctan))
    fun t => by
      rw [((hasDerivAt_arctan t).const_mul k |>.const_add c).deriv]
      positivity
  exact fun p => ((h₁ p).comp _ _ ((FlatTorus.piCircle.isLocalDiffeomorph.prodMap
    Manifold.isLocalDiffeomorph_circleExp) _)).comp _ _ (e.isLocalDiffeomorph _)

/-- The three-torus as a product of circles. -/
theorem isLocalDiffeomorph_torusPoint :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3) ∞
      fun x : (Circle × Circle) × Circle => torusPoint x.1.1 x.1.2 x.2 :=
  let e : ((Circle × Circle) × Circle) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod (𝓡 1), 𝓡 3⟯ T3 :=
    { toFun x := torusPoint x.1.1 x.1.2 x.2
      invFun y := ((torusCoord 0 y, torusCoord 1 y), torusCoord 2 y)
      left_inv x := by simp
      right_inv := torusPoint_torusCoord
      contMDiff_toFun x := contMDiffAt_torusPoint (contMDiff_fst.comp contMDiff_fst x)
        (contMDiff_snd.comp contMDiff_fst x) contMDiff_snd.contMDiffAt
      contMDiff_invFun := ((contMDiff_torusCoord 0).prodMk (contMDiff_torusCoord 1)).prodMk
        (contMDiff_torusCoord 2) }
  e.isLocalDiffeomorph

variable {S Y : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [ConnectedSpace S] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {u : S × ℝ → Y}

/-- The surface has an orientation for which a collar keeps the orientation. -/
theorem exists_preserves_left (o : Manifold.Orientation (𝓡 2) S) (oY : Manifold.Orientation (𝓡 3) Y)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) :
    ∃ o' : Manifold.Orientation (𝓡 2) S, (o'.prod Manifold3.realLine).Preserves oY u := by
  obtain h | h := Manifold.Orientation.forall_preservesAt_or_forall_neg
    (o.prod Manifold3.realLine) oY (n := ∞) (by simp) isPreconnected_univ fun p _ => hu p
  · exact ⟨o, fun p => h p trivial⟩
  · refine ⟨-o, ?_⟩
    rw [Manifold.Orientation.neg_prod, Manifold.Orientation.neg_preserves_iff]
    exact fun p => h p trivial

/-- The manifold has an orientation for which a collar keeps the orientation. -/
theorem exists_preserves_right (o : Manifold.Orientation (𝓡 2) S)
    (oY : Manifold.Orientation (𝓡 3) Y)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) :
    ∃ o' : Manifold.Orientation (𝓡 3) Y, (o.prod Manifold3.realLine).Preserves o' u := by
  obtain h | h := Manifold.Orientation.forall_preservesAt_or_forall_neg
    (o.prod Manifold3.realLine) oY (n := ∞) (by simp) isPreconnected_univ fun p _ => hu p
  exacts [⟨oY, fun p => h p trivial⟩, ⟨-oY, fun p => h p trivial⟩]

end FurtherProofs.InstantonKnot
