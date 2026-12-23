/-
The cochain of degree one which counts the turns about a minimal cycle of triangles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.LinkDisc
import Canon.Lemmas.Triangulation.CofaceBound

/-!
# Turns about a minimal cycle of triangles

Let two integral cocycles of degree one be given near the closed star of a minimal cycle of
triangles of a closed four-manifold, and let their cup product be odd on the cycle.  Every cycle of
degree two near the minimal cycle is homologous to a multiple of it, so there the linking form of
the cycle is a multiple of the cup product.  Hence the number of turns of a path about the cycle is
a cochain whose coboundary is this multiple.

## Main definitions

* `HandleCalculus.Gompf.cupTwo`: the cup product modulo two.

## Main results

* `HandleCalculus.Gompf.simplexBdry_constantSystem`: cycles of triangles and the incidence matrix.
* `HandleCalculus.Gompf.exists_linkCochain`: the number of turns.
-/

open Finsupp Set Filter Topology
open HandleCalculus.Wall (ClosedFour)
open SpineCalculus.Singular (ofSimplices)
open Canon (SingularSimplex TwistedChains EdgeTwist chainBoundary twistedWithin)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Gompf

section

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- The boundary modulo two of a simplex is the sum of its faces. -/
theorem simplexBdry_single_apply {k : ℕ} (s : T.Simplex (k + 1)) (u : ZMod 2) (t : T.Simplex k) :
    (constantSystem X).simplexBdry T k (single s u) t = if t.1 ⊆ s.1 then u else 0 := by
  classical
  rw [SpineCalculus.Singular.LocalSystem.simplexBdry_single]
  have h1 : ∀ i : Fin (k + 2), (((-1 : ℤ) ^ (i : ℕ)) • single (s.face i) u :
      T.Simplex k →₀ ZMod 2) t = if s.face i = t then u else 0 := fun i => by
    rw [Finsupp.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      CharTwo.neg_eq, one_pow, one_mul, single_apply]
  simp only [constantSystem_segment, LinearEquiv.refl_apply, Finsupp.finsetSum_apply]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  by_cases ht : t.1 ⊆ s.1
  · obtain ⟨i, rfl⟩ := TriangulationB.Simplex.exists_face_eq ht
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj
      (TriangulationB.Simplex.face_injective s h)) (by simp), if_pos rfl, if_pos ht]
  · rw [if_neg ht]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h : s.face i = t => ht ?_
    rw [← h]
    exact Finset.erase_subset _ _

/-- The boundary modulo two of a chain of triangles, in terms of the incidence matrix. -/
theorem simplexBdry_constantSystem (c : T.Simplex 2 →₀ ZMod 2) :
    ⇑((constantSystem X).simplexBdry T 1 c) = c ᵥ* incidence T := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.coe_add, hx, hy, Finsupp.coe_add, Matrix.add_vecMul]
  | single s u =>
    funext t
    rw [simplexBdry_single_apply, Finsupp.single_eq_pi_single, Matrix.single_vecMul]
    show _ = u * if t.1 ⊆ s.1 then 1 else 0
    rw [mul_ite, mul_one, mul_zero]

/-- The value of a cochain on the singular chain of a chain of simplices. -/
theorem linearCombination_ofSimplices {k : ℕ} (f : SingularSimplex X k → ZMod 2)
    (c : T.Simplex k →₀ ZMod 2) :
    linearCombination (ZMod 2) f (ofSimplices T (ZMod 2) (ZMod 2) k c) =
      ∑ s, c s * f s.toSingular :=
  (linearCombination_mapDomain (ZMod 2) _ c).trans
    (Finsupp.sum_fintype _ _ fun _ => zero_smul _ _)

/-- Faces of faces with the same vertices agree. -/
theorem face_face_eq {k : ℕ} (τ : SingularSimplex X (k + 2)) {i i' : Fin (k + 3)}
    {j j' : Fin (k + 2)} (h : i.succAbove ∘ j.succAbove = i'.succAbove ∘ j'.succAbove) :
    (τ.face i).face j = (τ.face i').face j' := by
  refine ContinuousMap.ext fun t => congrArg τ ?_
  show stdSimplex.map i.succAbove (stdSimplex.map j.succAbove t) =
    stdSimplex.map i'.succAbove (stdSimplex.map j'.succAbove t)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, h]

/-- The cup product modulo two of two integral cochains of degree one. -/
def cupTwo (ξ η : SingularSimplex X 1 → ℤ) (σ : SingularSimplex X 2) : ZMod 2 :=
  ξ (σ.face 2) * η (σ.face 0)

variable {ξ η : SingularSimplex X 1 → ℤ} {O : Set X}
  (hξ : ∀ σ : SingularSimplex X 2, range σ ⊆ O → ξ (σ.face 1) = ξ (σ.face 2) + ξ (σ.face 0))
  (hη : ∀ σ : SingularSimplex X 2, range σ ⊆ O → η (σ.face 1) = η (σ.face 2) + η (σ.face 0))

include hξ hη

/-- The cup product of cocycles vanishes on boundaries. -/
theorem linearCombination_cupTwo_boundary {w : TwistedChains X (ZMod 2) 3}
    (hw : w ∈ twistedWithin (ZMod 2) O 3) :
    linearCombination (ZMod 2) (cupTwo ξ η) (chainBoundary X (ZMod 2) 2 w) = 0 := by
  rw [EdgeTwist.linearCombination_boundary, linearCombination_apply]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  have hf : ∀ i, range (τ.face i) ⊆ O := fun i => (range_comp_subset_range _ τ).trans (hw hτ)
  show w τ • (EdgeTwist.trivial X (ZMod 2)).coboundary 2 (cupTwo ξ η) τ = 0
  rw [EdgeTwist.coboundary_apply, Fin.sum_univ_four]
  have h1 := hξ _ (hf 3)
  have h2 := hη _ (hf 0)
  have e1 : (τ.face 1).face 2 = (τ.face 3).face 1 := face_face_eq τ (by decide)
  have e2 : (τ.face 1).face 0 = (τ.face 0).face 0 := face_face_eq τ (by decide)
  have e3 : (τ.face 2).face 2 = (τ.face 3).face 2 := face_face_eq τ (by decide)
  have e4 : (τ.face 2).face 0 = (τ.face 0).face 1 := face_face_eq τ (by decide)
  have e5 : (τ.face 0).face 2 = (τ.face 3).face 0 := face_face_eq τ (by decide)
  simp only [cupTwo, e1, e2, e3, e4, e5, h1, h2, Canon.trivial_height]
  push_cast
  rw [show ((0 : Fin (2 + 2)) : ℕ) = 0 from rfl, show ((1 : Fin (2 + 2)) : ℕ) = 1 from rfl,
    show ((2 : Fin (2 + 2)) : ℕ) = 2 from rfl, show ((3 : Fin (2 + 2)) : ℕ) = 3 from rfl]
  rw [smul_eq_mul]
  ring

end

variable {N : ClosedFour} {T : TriangulationB N.carrier}

/-- **The turns about a minimal cycle.**  Let `ξ` and `η` be integral cocycles of degree one near
the closed star of a minimal cycle of triangles whose cup product has the value `1` on the cycle.
Then there is a cochain `c` modulo two which has the value `1` on every circle about the cycle in a
chart in which the cycle is flat, and which is a cocycle up to a multiple of the cup product. -/
theorem exists_linkCochain (hT : T.IsOfClass (𝓡∂ 4) ∞)
    {Z : Submodule (ZMod 2) (T.Simplex 2 → ZMod 2)} (hZ : ∀ y, y ∈ Z ↔ y ᵥ* incidence T = 0)
    {z : T.Simplex 2 → ZMod 2} (hz : IsMinimalCycle Z z) {O : Set N.carrier}
    (hO : closedStar T (cycleBody z) ⊆ O)
    {ξ η : SingularSimplex N.carrier 1 → ℤ} (hξ : ∀ σ : SingularSimplex N.carrier 2,
      range σ ⊆ O → ξ (σ.face 1) = ξ (σ.face 2) + ξ (σ.face 0))
    (hη : ∀ σ : SingularSimplex N.carrier 2,
      range σ ⊆ O → η (σ.face 1) = η (σ.face 2) + η (σ.face 0))
    (h1 : ∑ s, z s * cupTwo ξ η s.toSingular = 1) :
    ∃ (ε : ZMod 2) (c : SingularSimplex N.carrier 1 → ZMod 2),
      (∀ σ : SingularSimplex N.carrier 2, range σ ⊆ nearNhd T (cycleBody z) \ cycleBody z →
        c (σ.face 1) = c (σ.face 2) + c (σ.face 0) + ε * cupTwo ξ η σ) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : C(E × ℂ, N.carrier)},
        IsOpenEmbedding j → range j ⊆ nearNhd T (cycleBody z) → (∀ p, j p ∈ cycleBody z ↔ p.2 = 0) →
          ∀ {p : E × ℂ}, p.2 ≠ 0 → c (j.comp (turn p)) = 1 := by
  obtain ⟨zf, rfl⟩ : ∃ zf : T.Simplex 2 →₀ ZMod 2, ⇑zf = z :=
    ⟨Finsupp.equivFunOnFinite.symm z, rfl⟩
  have hzf : (constantSystem N.carrier).simplexBdry T 1 zf = 0 :=
    DFunLike.coe_injective ((simplexBdry_constantSystem zf).trans ((hZ _).1 hz.1))
  obtain ⟨u, hu, hdisc⟩ := exists_isLinkForm_disc hT hzf
  let b := linearCombination (ZMod 2) (cupTwo ξ η)
  let ε := u (ofSimplices T (ZMod 2) (ZMod 2) 2 zf)
  have hb1 : b (ofSimplices T (ZMod 2) (ZMod 2) 2 zf) = 1 :=
    (linearCombination_ofSimplices _ zf).trans h1
  have key : ∀ a ∈ twistedWithin (ZMod 2) (nearNhd T (cycleBody zf)) 2,
      chainBoundary N.carrier (ZMod 2) 1 a = 0 → u a = ε * b a := by
    intro a haV ha
    obtain ⟨c, hc, hcz, w, hw, rfl⟩ := exists_eq_ofSimplices_add ha haV
    rw [map_add, hu.boundary_eq_zero, add_zero, map_add, linearCombination_cupTwo_boundary hξ hη
      (Canon.twistedWithin_mono hO hw), add_zero]
    by_cases hc0 : ⇑c = 0
    · rw [show c = 0 from DFunLike.coe_injective hc0]
      simp
    · have : c = zf := DFunLike.coe_injective (hz.2.2 c ((hZ _).2
        ((simplexBdry_constantSystem c).symm.trans (by rw [hc]; rfl))) hc0
        fun s hs => (carrier_eq_of_subset (hcz s hs).choose_spec.1 (hcz s hs).choose_spec.2).2)
      rw [this, hb1, mul_one]
  let W := twistedWithin (ZMod 2) (nearNhd T (cycleBody zf)) 2
  obtain ⟨c, -, hc⟩ := exists_dual_comp (K := ZMod 2) (V := W)
    (C := TwistedChains N.carrier (ZMod 2) 1) ⊥
    (chainBoundary N.carrier (ZMod 2) 1 ∘ₗ W.subtype) ((u - ε • b) ∘ₗ W.subtype) fun v hv => by
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
      exact key v.1 v.2 ((Submodule.mem_bot _).1 hv)
  refine ⟨ε, fun γ => c (single γ 1), fun σ hσ => ?_, fun {E} _ _ {j} hj hjV hjP {p} hp => ?_⟩
  · have h2 : c (chainBoundary N.carrier (ZMod 2) 1 (single σ 1)) =
        u (single σ 1) - ε * b (single σ 1) :=
      hc ⟨single σ 1, single_mem_supported _ _ (hσ.trans sdiff_subset)⟩
    rw [hu.eq_zero_of_mem _ (single_mem_supported _ _ fun x hx => (hσ hx).2), zero_sub,
      linearCombination_single, one_smul, chainBoundary_single, Fin.sum_univ_three] at h2
    simp only [map_add, CharTwo.neg_eq, one_pow, one_mul] at h2
    rw [← sub_eq_zero] at h2 ⊢
    rw [← h2, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
    ring
  · have hd : range (disc j p) ⊆ nearNhd T (cycleBody zf) := (range_comp_subset_range _ j).trans hjV
    have h2 : c (chainBoundary N.carrier (ZMod 2) 1 (single (disc j p) 1)) =
        u (single (disc j p) 1) - ε * b (single (disc j p) 1) :=
      hc ⟨single (disc j p) 1, single_mem_supported _ _ hd⟩
    have h3 := hη (disc j p) (hd.trans (nearNhd_subset_closedStar.trans hO))
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      face_succ_disc, face_succ_disc, left_eq_add] at h3
    rw [chainBoundary_disc, hdisc hj hjP hp, linearCombination_single, one_smul, cupTwo, h3,
      Int.cast_zero, mul_zero, mul_zero, sub_zero] at h2
    exact h2

end HandleCalculus.Gompf
