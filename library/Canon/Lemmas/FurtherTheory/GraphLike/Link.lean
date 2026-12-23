/-
Graph-like elements with points, on a graph without points.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.Squeeze
import Canon.Lemmas.FurtherTheory.GraphLike.Upright
import Canon.Lemmas.Skein.CurveLink
import Canon.WRT.LollipopTree

/-!
# Graph-like elements with points, on a graph without points

For a lollipop tree without univalent vertices the relative skein module of its neighbourhood
maps to the skein algebra of the surface by forgetting the neighbourhood.  This map turns the
circle round a hole acting from above into the product with the loop coloured one, and a
graph-like element with no points into a graph-like element.

## Main results

* `FurtherTheory.isGraphLikeElement_of_isRelGraphLikeElement`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheory

open Skein WRT

/-- On at most one strand the idempotent is the one diagram, with coefficient one. -/
theorem repr_jonesWenzl_le_one (δ : ℂ) : ∀ {n : ℕ}, n ≤ 1 → ∀ D : TemperleyLiebB.Diagram n n,
    (TemperleyLiebB.TL.basis ℂ δ n).repr (TemperleyLiebB.jonesWenzl ℂ δ n) D = 1
  | 0, _, D => by
    have : Subsingleton (TemperleyLiebB.Diagram 0 0) :=
      Fintype.card_le_one_iff_subsingleton.1 (by decide)
    rw [Subsingleton.elim D (TemperleyLiebB.Diagram.id 0)]
    exact Finsupp.single_eq_same
  | 1, _, D => by
    have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
      Fintype.card_le_one_iff_subsingleton.1 (by decide)
    rw [Subsingleton.elim D (TemperleyLiebB.Diagram.id 1)]
    exact Finsupp.single_eq_same
  | n + 2, h, _ => absurd h (by omega)

/-- On at most one strand there is one diagram. -/
theorem subsingleton_diagram : ∀ {n : ℕ}, n ≤ 1 → Subsingleton (TemperleyLiebB.Diagram n n)
  | 0, _ => Fintype.card_le_one_iff_subsingleton.1 (by decide)
  | 1, _ => Fintype.card_le_one_iff_subsingleton.1 (by decide)
  | n + 2, h => absurd h (by omega)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
  {o : Manifold.Orientation (𝓡 2) F} {A : ℂˣ}

variable {ξ : Fin 0 → ℝ → F × ℝ}
  {Φ : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A →ₗ[ℂ]
    SkeinAlgebra o ℂ A}

/-- Without univalent vertices the circle round a hole acting from above becomes the product
with the loop coloured one. -/
theorem exists_isColouredSkein_of_isLoopAction (hv : ∀ v, (G.halfEdges v).card ≠ 1)
    (hΦ : IsAbsolute Φ) {i : Fin g}
    {T : Module.End ℂ (RelSkeinModule (thickenedOrientation o)
      (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A)}
    (hT : IsLoopAction G loop o A ξ i T) :
    ∃ z : SkeinAlgebra o ℂ A, G.IsColouredSkein o A (Pi.single (loop i) 1) z ∧
      ∀ w, Φ (T w) = z * Φ w := by
  obtain ⟨D, C, Z, hC, hZ, hZC, hT⟩ := hT
  obtain ⟨K, V, hK, hV, hiso⟩ := exists_upright_of_isRelFramingOf hZ hZC
  have hle : ∀ e, (Pi.single (loop i) 1 : Fin nE → ℕ) e ≤ 1 := fun e => by
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have := fun e => subsingleton_diagram (hle e)
  refine ⟨SkeinModule.mk (thickenedOrientation o) ℂ A V,
    ⟨fun _ => V, fun D' => ⟨C, (GraphPoints.isTangleState_iff_isState hv _ _ _).1
      (Subsingleton.elim D D' ▸ hC), hV⟩, ?_⟩,
    fun w => ?_⟩
  · rw [Fintype.sum_subsingleton _ D,
      Finset.prod_eq_one fun e _ => repr_jonesWenzl_le_one _ (hle e) (D e), one_smul]
  suffices Φ ∘ₗ T = (LinearMap.mulLeft ℂ (SkeinModule.mk (thickenedOrientation o) ℂ A V :
      SkeinAlgebra o ℂ A)) ∘ₗ Φ from LinearMap.congr_fun this w
  refine RelSkeinModule.hom_ext fun L hL => ?_
  obtain ⟨n, m, c, a, hc, rfl, -⟩ := hZC.2
  have := isEmpty_rectangles hc
  rw [union_arcSet_eq hc] at hZ hK hT
  obtain ⟨L', hL'⟩ := exists_framedLink_of_isRelLink hL
  have hhigh : ∀ x ∈ bandSet c, 1 / 4 < x.2 := fun x hx => by
    rw [show x.2 = 3 / 4 from (hZ hx).2]
    norm_num
  have hU := isRelLink_squeezeBeside (fun i => i.elim0) hc.1
    (fun x ⟨j, s, r, hr, he⟩ => he ▸ hc.2.1 j s r hr) hhigh hL
  obtain ⟨U, hU'⟩ := exists_framedLink_of_isRelLink hU
  obtain ⟨n', b', hb', hL''⟩ := L'.exists_bands
  let S : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨_, n', _, hb'.prodMap_id contDiff_div_four deriv_div_four_pos, rfl⟩
  have hS : (S : Set (F × ℝ)) = Prod.map id (fun r : ℝ => r / 4) '' (L' : Set (F × ℝ)) := by
    rw [show (L' : Set (F × ℝ)) = bandSet b' from hL'', ← bandSet_comp]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hT L hL]
  change Φ (RelSkeinModule.mk _ _ _ ℂ A (Prod.map id (fun r : ℝ => r / 4) '' L ∪ bandSet c)) = _
  rw [hΦ _ U hU hU', hΦ L L' hL hL', ← SkeinModule.mk_eq_of_isotopic _ _ _ hiso,
    ← SkeinModule.mk_eq_of_isotopic (thickenedOrientation o) ℂ A
      (L := S) (L' := L') (FramedLink.bandIsotopic_heightChange (L := L') contDiff_div_four
        deriv_div_four_pos contDiff_id Height.deriv_id_pos hS (by simp)).isotopic]
  refine (SkeinAlgebra.mk_mul_mk_of_above o ℂ A (U := U) (fun p hp q hq _ => ?_)
    (by rw [hU', hK, hS, hL', union_comm])).symm
  rw [hK] at hp
  rw [hS, hL'] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  obtain ⟨n'', m'', b'', a'', hb'', rfl⟩ := isRelLink_fin_zero_iff_directed.1 hL
  have : q'.2 ≤ 1 := (hb''.subset hq').2.2
  have := hhigh p hp
  simp only [Prod.map_snd]
  linarith

/-- A product of powers of the intertwined maps is intertwined with the product of the powers. -/
theorem apply_prod_pow {M : Type*} [AddCommGroup M] [Module ℂ M] {R : Type*} [Ring R]
    [Algebra ℂ R] (Φ : M →ₗ[ℂ] R) (S : Fin g → Module.End ℂ M) (v : Fin g → R)
    (h : ∀ i w, Φ (S i w) = v i * Φ w) (n : Fin g → ℕ) :
    ∀ (l : List (Fin g)) (w : M), Φ ((l.map fun i => S i ^ n i).prod w) =
      (l.map fun i => v i ^ n i).prod * Φ w := by
  have hpow : ∀ i (r : ℕ) w, Φ ((S i ^ r) w) = v i ^ r * Φ w := fun i r => by
    induction r with
    | zero => simp
    | succ r ih => intro w; rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', mul_assoc]
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro w
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hpow, ih, List.map_cons,
      List.prod_cons, mul_assoc]

/-- **Without univalent vertices the element with coloured points is the graph-like element**:
the map to absolute skeins carries the one to the other. -/
theorem isGraphLikeElement_of_isRelGraphLikeElement (hv : ∀ v, (G.halfEdges v).card ≠ 1)
    (hΦ : IsAbsolute Φ) {σ : Fin nE → ℕ}
    {x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : IsRelGraphLikeElement G loop o A σ ξ x) :
    IsGraphLikeElement G loop o A σ (Φ x) := by
  obtain ⟨hlol, T, y, hT, hy, rfl⟩ := hx
  choose z hz hTz using fun i => exists_isColouredSkein_of_isLoopAction hv hΦ (hT i)
  refine ⟨hlol, z, Φ y, hz, isColouredSkein_of_isColouredRelSkein hv hΦ hy, ?_⟩
  simp only [loopExponent]
  rw [map_smul, List.ofFn_eq_map, List.ofFn_eq_map,
    apply_prod_pow Φ _ (fun i => (1 - (A : ℂ) ^ 2)⁻¹ • (z i + 2)) (fun i w => ?_)
      (fun i => σ (loop i) - stickColour G loop σ i / 2)]
  · rw [lollipopFactor, relLollipopFactor, trunkHalf, if_neg (fun ⟨v, h⟩ => hv v h), Nat.sub_zero]
  · rw [loopFactor, LinearMap.smul_apply, map_smul, smul_mul_assoc, LinearMap.add_apply, map_add,
      hTz, add_mul, two_mul (Φ w)]
    congr 2
    rw [show (2 : Module.End ℂ (RelSkeinModule (thickenedOrientation o)
        (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A)) = 1 + 1 from one_add_one_eq_two.symm,
      LinearMap.add_apply, Module.End.one_apply, map_add]

end FurtherTheory

end
