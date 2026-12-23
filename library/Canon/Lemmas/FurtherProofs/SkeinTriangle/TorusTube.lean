/-
The branched double cover of a ball which shows the picture of a crossing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CompactLift
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange
import Canon.Lemmas.FurtherProofs.SkeinTriangle.RestCover
import Canon.Lemmas.FurtherProofs.SkeinTriangle.SolidTorusRoot
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusBallEquation

/-!
# The tube over the ball

Over a ball which shows the picture of a crossing the three-torus is an open solid torus.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleCover.exists_isTube`: the half turn of the three-torus is
  the involution of the solid torus.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot (IsTube torusWind windOrientation isLocalDiffeomorph_torusWind)
open FurtherProofs.Orbifold (IsRootAt exists_isRootAt_of_ne_zero exists_lift_of_isRootAt)
open FurtherProofs.SingularCube (longArcs)
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The half turn changes the sign of the square root. -/
theorem torusRoot_torusTurn (x : FlatTorus 3) : torusRoot (torusTurn x) = -torusRoot x := by
  simp only [torusRoot, toPiCircle_torusTurn]
  have h1 (a b : Circle) : pillowVector a⁻¹ b⁻¹ = pillowVector a b := by
    rw [pillowVector, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj]
    simp [pillowVector]
  have h2 (a b : Circle) : rootVector a⁻¹ b⁻¹ = -rootVector a b := by
    rw [rootVector, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp [rootVector]
  rw [← smul_neg, ← h2, ← h1 (FlatTorus.toPiCircle x 1)]
  rfl

/-- The torus consists of the square roots of the values of the equation. -/
theorem existsUnique_torusFold (y : CircleSphere) (u : ℂ) (h : u ^ 2 = torusEquation y) :
    ∃! z, torusFold z = y ∧ torusRoot z = u := by
  obtain ⟨x, hx⟩ : ∃ x, torusFold x = y ∧ torusRoot x = u := by
    obtain ⟨z, rfl⟩ := surjective_torusFold y
    rw [← torusRoot_sq, sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with rfl | rfl
    · exact ⟨z, rfl, rfl⟩
    · exact ⟨torusTurn z, torusFold_eq_iff.2 (.inr rfl), torusRoot_torusTurn z⟩
  refine ⟨x, hx, fun x' hx' => ?_⟩
  rcases torusFold_eq_iff.1 (hx'.1.trans hx.1.symm) with h1 | rfl
  · exact h1
  · have h2 : torusRoot x = 0 :=
      self_eq_neg.1 (hx.2.trans (hx'.2.symm.trans (torusRoot_torusTurn x)))
    exact (torusEquation_torusFold_eq_zero_iff x).1
      (by rw [← torusRoot_sq, h2, zero_pow two_ne_zero])

/-- The points of the solid torus which are not fixed by the involution are connected. -/
theorem isPreconnected_setOf_conj_ne :
    IsPreconnected {x : Circle × ℂ | (x.1⁻¹, conj x.2) ≠ x} := by
  let q (p : ℝ × ℂ) : Circle × ℂ := (Circle.exp p.2.re, p.1 + p.2.im * Complex.I)
  let C : Set ℂ := {w | (∃ m : ℤ, w.re = m * Real.pi) ∧ w.im = 0}
  have hC : C.Countable := by
    refine (countable_range fun m : ℤ => ((m * Real.pi : ℝ) : ℂ)).mono ?_
    rintro w ⟨⟨m, hm⟩, hw⟩
    exact ⟨m, Complex.ext (by simp [hm]) (by simp [hw])⟩
  have h1 (p : ℝ × ℂ) : ((q p).1⁻¹, conj (q p).2) = q p ↔ p.2 ∈ C := by
    have h2 : (Circle.exp p.2.re)⁻¹ = Circle.exp p.2.re ↔ ∃ m : ℤ, p.2.re = m * Real.pi := by
      rw [← Circle.exp_neg, eq_comm, Circle.exp_eq_exp]
      exact exists_congr fun m => ⟨fun h => by linarith, fun h => by linarith⟩
    rw [Prod.ext_iff]
    exact and_congr h2 (Complex.conj_eq_iff_im.trans (by simp [q]))
  have h2 : q '' univ ×ˢ Cᶜ = {x : Circle × ℂ | (x.1⁻¹, conj x.2) ≠ x} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact fun h => hp.2 ((h1 p).1 h)
    · obtain ⟨t, ht⟩ := Circle.exp_surjective x.1
      have hx : q (x.2.re, ⟨t, x.2.im⟩) = x := Prod.ext ht (Complex.re_add_im x.2)
      exact fun h => ⟨_, ⟨mem_univ _, fun h' => h (hx ▸ (h1 _).2 h')⟩, hx⟩
  have hq : Continuous q := (Circle.exp.continuous.comp (by fun_prop)).prodMk (by fun_prop)
  rw [← h2]
  exact (isPreconnected_univ.prod (Set.Countable.isConnected_compl_of_one_lt_rank
    (by simp) hC).isPreconnected).image q hq.continuousOn

/-- A local diffeomorphism of the solid torus over the quotient carries the involution to the half
turn. -/
private theorem apply_conj {σ : Circle × ℂ → FlatTorus 3}
    (hσ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ)
    (h : ∀ x, torusFold (σ (x.1⁻¹, conj x.2)) = torusFold (σ x))
    (h0 : ∀ x, torusTurn (σ x) = σ x ↔ (x.1⁻¹, conj x.2) = x) (x : Circle × ℂ) :
    σ (x.1⁻¹, conj x.2) = torusTurn (σ x) := by
  have hc : Continuous (torusRoot ∘ σ) :=
    contMDiff_torusRoot.continuous.comp hσ.contMDiff.continuous
  have h1 (x : Circle × ℂ) (hx : (x.1⁻¹, conj x.2) ≠ x) : torusRoot (σ x) ≠ 0 := fun h2 =>
    hx ((h0 x).1 ((torusEquation_torusFold_eq_zero_iff _).1
      (by rw [← torusRoot_sq, h2, zero_pow two_ne_zero])))
  have h2 : EqOn ((fun x => torusRoot (σ (x.1⁻¹, conj x.2))) ^ 2) ((torusRoot ∘ σ) ^ 2)
      {x | (x.1⁻¹, conj x.2) ≠ x} := fun x _ =>
    (torusRoot_sq _).trans ((congrArg torusEquation (h x)).trans (torusRoot_sq _).symm)
  rcases isPreconnected_setOf_conj_ne.eq_or_eq_neg_of_sq_eq (hc.comp (by fun_prop)).continuousOn
    hc.continuousOn h2 (fun {x} => h1 x) with h2 | h2
  · -- near a fixed point the map is injective
    exfalso
    obtain ⟨Φ, hΦ, hΦσ⟩ := hσ (1, 0)
    let v (t : ℝ) : Circle × ℂ := (1, t * Complex.I)
    have hv (t : ℝ) : ((v t).1⁻¹, conj (v t).2) = v (-t) := by simp [v]
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, v t ∈ Φ.source :=
      ((by fun_prop : Continuous v).tendsto' 0 (1, 0) (by simp [v])).eventually
        (Φ.open_source.mem_nhds hΦ)
    obtain ⟨t, ⟨h4, h5⟩, ht⟩ := (((h3.and ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually
      h3)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    have h6 : v (-t) ≠ v t := fun h6 => ht (self_eq_neg.1 (by
      simpa [v] using (congrArg (fun x : Circle × ℂ => x.2.im) h6).symm))
    refine h6 (Φ.injOn h5 h4 ?_)
    rw [← hΦσ h5, ← hΦσ h4, ← hv]
    exact (existsUnique_torusFold _ _ (torusRoot_sq _)).unique ⟨h _, h2 ((hv t).trans_ne h6)⟩
      ⟨rfl, rfl⟩
  · by_cases hx : (x.1⁻¹, conj x.2) = x
    · rw [hx, (h0 x).2 hx]
    · refine (torusFold_eq_iff.1 (h x)).resolve_left fun h3 => h1 x hx ?_
      have h4 : torusRoot (σ (x.1⁻¹, conj x.2)) = -torusRoot (σ x) := h2 hx
      rw [h3] at h4
      exact self_eq_neg.1 h4

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ}
  {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {Θ : ProjectivePlane → ℝ × ProjectivePlane}
  {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {ι : Type*}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {e : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}

namespace IsTripleCover

variable (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c) (hh : IsSaddleRadius h)
  (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) (hU : cone ⊆ ⋃ i, U i)
  (hw : ∀ i, ∀ x : ℝ × ProjectivePlane, 0 < x.1 → coneMap x ∈ U i → ∃ w,
    IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap (e i) w x)
  (hB : IsTorusBall B) (hBe : ∀ i q, saddleMap h 2 (0, q) ∈ U i →
    IsConformalAt (𝓡 3) (torusEquation ∘ B) (fun q => e i (saddleMap h 2 (0, q))) q)
include hΘ hc hh h₁ h₀ hU hw hB hBe

/-- Near each point the equation of the four fibres has a square root on the solid torus. -/
private theorem exists_isRootAt_ball (x : Circle × ℂ) :
    ∃ r, IsRootAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) β (torusEquation ∘ B) r x := by
  by_cases hx : β x ∈ longArcs
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ((saddleMap_mem_cone_iff hh _).2 hx))
    obtain ⟨h2, h3⟩ := hΘ.restPoint_mem hc h₁ x
    have h4 := hΘ.coneMap_eq h2
    rw [h3, tripleMap_of_le hh h₁ le_rfl] at h4
    obtain ⟨w, hw⟩ := hw i _ (hΘ.pos h2) (by rwa [h4])
    exact (hΘ.isRootAt_rest hc h₁ hh h₀ hw).exists_of_isConformalAt (hBe i _ hi)
  · exact exists_isRootAt_of_ne_zero (hΘ.isLocalDiffeomorphAt_rest hc h₁ hh h₀
      ((hΘ.rest_mem_longArcs_iff hc h₁ hh x).not.1 hx)) (.of_forall hB.isEquation.contMDiff)
        ((hB.isEquation.eq_zero_iff _).not.2 hx)

/-- **The tube over the ball.**  If the four fibres have the angles of the matrices in the ball,
then the three-torus over the ball is the open solid torus of the triple cover. -/
theorem exists_isTube :
    ∃ σ : Circle × ℂ → FlatTorus 3, IsTube σ ∧ (∀ x, torusFold (σ x) = B (β x)) ∧
      (∀ a w, σ (a⁻¹, conj w) = torusTurn (σ (a, w))) ∧
      windOrientation.Preserves (FlatTorus.orientation 3) (σ ∘ torusWind) := by
  have hβ {x y : Circle × ℂ} : β x = β y ↔ x = y ∨ x = (y.1⁻¹, conj y.2) := hΘ.rest_eq_iff hc h₁
  have hβ' (x : Circle × ℂ) : β (x.1⁻¹, conj x.2) = β x := hβ.2 (.inr rfl)
  have h0 (x : Circle × ℂ) : torusEquation (B (β x)) = 0 ↔ (x.1⁻¹, conj x.2) = x :=
    (hB.torusEquation_eq_zero_iff _).trans (hΘ.rest_mem_longArcs_iff hc h₁ hh x)
  have h2 (a : Circle) (w : ℂ) (h : (torusEquation ∘ B) (β (a, w)) = 0) :
      (a = 1 ∨ a = -1) ∧ w.im = 0 := by
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((h0 (a, w)).1 h)
    refine ⟨?_, Complex.conj_eq_iff_im.1 h3⟩
    have h4 : (a : ℂ) * a = 1 := by
      rw [← Circle.coe_mul, ← Circle.coe_one, ← inv_mul_cancel a]
      exact congrArg (fun b : Circle => ((b * a : Circle) : ℂ)) h2.symm
    exact (mul_self_eq_one_iff.1 h4).imp (fun h => Circle.ext h) fun h => Circle.ext h
  obtain ⟨r, hr⟩ := exists_forall_isRootAt (fun a w => hβ' (a, w)) h2
    (hΘ.exists_isRootAt_ball hc hh h₁ h₀ hU hw hB hBe)
  obtain ⟨σ, hσ, hσB, -⟩ := exists_lift_of_isRootAt
    (fun x => (hr x).postcomp (hB.isLocalDiffeomorph _)) isRootAt_torusFold
    existsUnique_torusFold (by simp [Complex.finrank_real_complex]) rfl contMDiff_torusEquation
    fun y hy => surjective_mfderiv_torusEquation hy
  have h3 (x : Circle × ℂ) : torusTurn (σ x) = σ x ↔ (x.1⁻¹, conj x.2) = x := by
    rw [← torusEquation_torusFold_eq_zero_iff, hσB]
    exact h0 x
  have h4 := apply_conj hσ (fun x => by rw [hσB, hσB, comp_apply, comp_apply, hβ']) h3
  have h5 (x) := (isLocalDiffeomorph_torusWind x).comp _ _ (hσ _)
  refine ⟨σ, ⟨fun x y hxy => ?_, hσ⟩, hσB, fun a w => h4 (a, w), fun x => ?_⟩
  · have h6 : β x = β y :=
      hB.injective ((hσB x).symm.trans ((congrArg torusFold hxy).trans (hσB y)))
    refine (hβ.1 h6).elim id fun h7 => ?_
    rw [h7, h4] at hxy
    exact h7.trans ((h3 y).1 hxy)
  · refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => h5 x) (mem_univ (Real.pi / 2, (0 : ℂ))) ?_ (mem_univ x)
    have h6 : torusFold ∘ σ ∘ torusWind = B ∘ β ∘ torusWind := funext fun x => hσB _
    refine (preservesAt_torusFold fun h => ?_).of_comp_left (f := σ ∘ torusWind) ?_
      (contMDiff_torusFold.mdifferentiable (by simp) _) ((h5 _).mdifferentiableAt (by simp))
    · have h7 := congrArg (fun x : Circle × ℂ => (x.1 : ℂ).im) ((h3 _).1 h)
      simp [torusWind] at h7
      norm_num at h7
    · rw [h6]
      exact (hB.isOrientedBall.2.1 _).comp (hΘ.preservesAt_rest hc h₁ hh h₀)
        (hB.isLocalDiffeomorph.mdifferentiable (by simp) _)
        (((hΘ.contMDiff_rest hc h₁).comp isLocalDiffeomorph_torusWind.contMDiff).mdifferentiable
          (by simp) _)

end IsTripleCover

end FurtherProofs.SkeinTriangle
