/-
The product of a twisted surface and the circle as a marked manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.CirclePoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SlicedCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.RotationProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.EuclideanCharts

/-!
# The product of a twisted surface and the circle

The bundle over the product of a twisted surface and a torus, restricted to a slice, is dual to a
curve.  It is odd on the surface and on a torus over a handle.

## Main result

* `FurtherProofs.InstantonKnot.IsTwistedSurface.exists_marked`: the marked manifold.
-/

open scoped Manifold ContDiff
open Set Manifold Function Module InstantonFloer.Admissible
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A closed curve off an odd surface may be added to the given one. -/
theorem IsOddSurface.union {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {w v : Set N} {E : N → ℂ} {g n : ℕ}
    {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} (h : IsOddSurface w E g) (hc : IsCircles v c)
    (hd : Disjoint w v) (hE : ∀ y ∈ v, E y ≠ 1) : IsOddSurface (w ∪ v) E g where
  __ := h
  isTransverseCurve := isTransverseCurve_union h.isTransverseCurve
    ⟨n, c, hc.isEmbedding, hc.pairwise_disjoint, hc.eq_iUnion, fun k t => ⟨hc.mfderiv_ne_zero k t,
      fun h1 => absurd h1 (hE _ (hc.eq_iUnion.ge (mem_iUnion_of_mem k ⟨_, rfl⟩)))⟩⟩ hd
  odd_ncard := by
    rw [union_inter_distrib_right, (disjoint_left.2 hE : Disjoint v {y | E y = 1}).inter_eq,
      union_empty]
    exact h.odd_ncard

section Circles

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] {k n : ℕ}

/-- The product of a surface and the circle, with a curve which consists of an orbit and of circles
in the surface.  One of the circles crosses a torus of orbits. -/
theorem exists_isTwistedProduct_of_circles (hS : Surface.IsOfType S k 0 0)
    (Ψ : (Circle × S) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y) {c : Fin (n + 1) → Circle → S}
    {τ : Fin (n + 1) → S → Circle} (hc : ∀ i, ContMDiff (𝓡 1) (𝓡 2) ∞ (c i))
    (hτ : ∀ i, ContMDiff (𝓡 2) (𝓡 1) ∞ (τ i)) (h : ∀ i, LeftInverse (τ i) (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (h0 : ∀ i ≠ 0, ∀ ζ, τ 0 (c i ζ) ≠ 1) {x : S} (hx : ∀ i, x ∉ range (c i)) (hx0 : τ 0 x ≠ 1)
    (hcon : IsConnected {x | τ 0 x = 1})
    (hreg : ∀ x, τ 0 x = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (τ 0 x : ℂ)) x ≠ 0)
    (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ h : IsOddSurface {y | (Ψ.symm y).2 = x ∨ (∃ i, (Ψ.symm y).2 ∈ range (c i)) ∧
      (Ψ.symm y).1 = -1} (fun y => ((Ψ.symm y).1 : ℂ)) k, (h.marked o).IsTwistedProduct k := by
  have h1 := isTwistedRotation_of_diffeomorph hS Ψ (hτ 0) (hc 0) (h 0) (hx 0) hx0 hcon hreg
  have h2 : ContMDiff (𝓡 3) (𝓡 2) ∞ fun y => (Ψ.symm y).2 := contMDiff_snd.comp Ψ.symm.contMDiff
  let C (i : Fin n) : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯ :=
    ⟨fun ζ => Ψ (-1, c i.succ ζ), Ψ.contMDiff.comp (contMDiff_const.prodMk (hc i.succ))⟩
  have hl (i : Fin n) (ζ : Circle) : τ i.succ (Ψ.symm (C i ζ)).2 = ζ := by simp [C, h i.succ ζ]
  have hC : IsCircles (⋃ i, range (C i)) C := by
    refine ⟨fun i => LeftInverse.isEmbedding (f := fun y => τ i.succ (Ψ.symm y).2) (hl i)
        ((hτ _).comp h2).continuous (C i).contMDiff.continuous,
      fun i j hij => disjoint_range_iff.2 fun ζ ζ' e => ?_, rfl,
      fun i => mfderiv_circle_ne_zero (C i).contMDiff ((hτ _).comp h2) (hl i)⟩
    exact disjoint_range_iff.1 (hd ((Fin.succ_injective n).ne hij)) ζ ζ'
      (congrArg Prod.snd (Ψ.injective e))
  have hw : {y | (Ψ.symm y).2 = x ∨ (∃ i, (Ψ.symm y).2 ∈ range (c i)) ∧ (Ψ.symm y).1 = -1} =
      (range (fun ζ => Ψ (-1, c 0 ζ)) ∪ range fun b =>
        Ψ (b * (Ψ.symm (Ψ (1, x))).1, (Ψ.symm (Ψ (1, x))).2)) ∪ ⋃ i, range (C i) := by
    ext y
    obtain ⟨⟨b, q⟩, rfl⟩ := Ψ.surjective y
    simp only [C, ContMDiffMap.coeFn_mk, mem_ofPred_eq, mem_union, mem_iUnion, mem_range, mul_one,
      Diffeomorph.coe_toEquiv, Diffeomorph.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, exists_and_left, exists_eq_left', Fin.exists_fin_succ, eq_comm (b := b),
      eq_comm (b := x)]
    tauto
  have hD : Disjoint (range (fun ζ => Ψ (-1, c 0 ζ)) ∪ range fun b =>
        Ψ (b * (Ψ.symm (Ψ (1, x))).1, (Ψ.symm (Ψ (1, x))).2)) (⋃ i, range (C i)) := by
    refine disjoint_iUnion_right.2 fun i => disjoint_union_left.2
      ⟨disjoint_range_iff.2 fun ζ ζ' e => ?_, disjoint_range_iff.2 fun ζ ζ' e => ?_⟩
    · exact disjoint_range_iff.1 (hd (Fin.succ_ne_zero i).symm) ζ ζ'
        (congrArg Prod.snd (Ψ.injective e))
    · have h3 := congrArg Prod.snd (Ψ.injective e)
      rw [Ψ.symm_apply_apply] at h3
      exact hx i.succ ⟨ζ', h3.symm⟩
  have h3 := h1.isOddSurface_height.union hC hD fun y hy hy1 => by
    obtain ⟨i, ζ, rfl⟩ := mem_iUnion.1 hy
    have h3 : (Ψ.symm (Ψ (-1, c i.succ ζ))).1 = 1 := Circle.ext hy1
    rw [Ψ.symm_apply_apply] at h3
    exact neg_one_ne_one_circle h3
  have h4 := h1.isOddSurface_turn.union hC hD fun y hy hy1 => by
    obtain ⟨i, ζ, rfl⟩ := mem_iUnion.1 hy
    have h3 : τ 0 (Ψ.symm (Ψ (-1, c i.succ ζ))).2 = 1 := Circle.ext hy1
    rw [Ψ.symm_apply_apply] at h3
    exact h0 _ (Fin.succ_ne_zero i) _ h3
  rw [hw]
  exact ⟨h3, h3, _, ⟨h1.toIsFreeCircleAction, fun b y =>
    (congrArg ((↑) : Circle → ℂ) (h1.height_act b y)).trans (Circle.coe_mul _ _)⟩,
    _, h4, fun b y => congrArg _ (h1.turn_act b y)⟩

end Circles

variable {E H B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] [BoundarylessManifold I B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {z₀ : FlatTorus 2}
  {Q : B → Matrix (Fin 2) (Fin 2) ℂ} {f : B → FlatTorus 2} {k : ℕ}

/-- **The marked manifold**: the product of a twisted surface and the circle, with the curve that is
dual to the restriction of the line to a slice. -/
theorem IsTwistedSurface.exists_marked (h : IsTwistedSurface I Q f k) (hQ : IsLineField I Q)
    (hg : IsLineOf (𝓡 2) {z₀} g) (o : Manifold.Orientation (I.prod (𝓡 1)) (B × FlatTorus 1))
    (hE : finrank ℝ E = 2) :
    ∃ (A : Marked) (Φ : (B × FlatTorus 1) ≃ₘ^∞⟮I.prod (𝓡 1), 𝓡 3⟯ A.Y) (b : Circle)
      (t : AddCircle (1 : ℝ)) (P : A.Y → Matrix (Fin 2) (Fin 2) ℂ)
      (R : A.Y → Matrix (Fin (2 * 2)) (Fin 2) ℂ),
      A.IsTwistedProduct k ∧ o.Preserves A.orientation Φ ∧
      (∀ p, A.surface (Φ p) = (b * circlePoint p.2 : Circle)) ∧
      (∀ p, Φ p ∈ A.curve → Φ (p.1, fun _ => 2 • z₀ 0 - p.2 0) ∈ A.curve) ∧
      IsLineOf (𝓡 3) A.curve P ∧ (∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => R x a b) ∧
      ∀ x, MapsLine (R x) (P x) (slicedLine g Q f t (Φ.symm x)) := by
  obtain ⟨s, x₀, θ, n, β, φ, hs, hβ, hf, h0, hφ⟩ := h.exists_circles
  obtain ⟨P, R, hP, hR, hPR⟩ := hβ.exists_isLineOf hs h0 hf hQ hg
  obtain ⟨Y, _, _, _, ⟨Φ'⟩⟩ := PropertyP.exists_diffeomorph_euclidean
    𝓘(ℝ, E × EuclideanSpace ℝ (Fin 1)) (OverVectorSpace (I.prod (𝓡 1)) (B × FlatTorus 1)) (n := 3)
    (by simp [hE])
  let Φ := (OverVectorSpace.diffeomorph (I.prod (𝓡 1)) (B × FlatTorus 1) ∞).trans Φ'
  let oY := o.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp)) fun y =>
    (Φ.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)
  have hΦ : o.Preserves oY Φ := (o.preserves_comap Φ.symm _ _).diffeomorph_symm
  obtain ⟨S, _, _, _, ⟨e'⟩⟩ :=
    PropertyP.exists_diffeomorph_euclidean 𝓘(ℝ, E) (OverVectorSpace I B) hE
  let e : B ≃ₘ^∞⟮I, 𝓡 2⟯ S := (OverVectorSpace.diffeomorph I B ∞).trans e'
  obtain ⟨κ, hκ⟩ := exists_diffeomorph_circle
  have : T2Space S := e.toHomeomorph.t2Space
  have : CompactSpace S := e.toHomeomorph.compactSpace
  have : T2Space Y := Φ.toHomeomorph.t2Space
  have : CompactSpace Y := Φ.toHomeomorph.compactSpace
  have : ConnectedSpace (FlatTorus 1) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 1)))
  have : ConnectedSpace Y := Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  let a : AddCircle (1 : ℝ) := (1 / 2 : ℝ)
  let κ' := (FlatTorus.addDiffeo fun _ => a - z₀ 0).trans κ
  have hκ' (q : FlatTorus 1) : κ' q = AddCircle.toCircle (a - z₀ 0) * circlePoint q :=
    (hκ _).trans (AddCircle.toCircle_add _ _)
  have hκ1 (q : FlatTorus 1) : κ' q = -1 ↔ q 0 = z₀ 0 := by
    have h1 : AddCircle.toCircle a = -1 := by
      rw [AddCircle.toCircle_apply_mk, show 2 * Real.pi / 1 * (1 / 2) = Real.pi by ring]
      exact Circle.ext (by simp)
    rw [hκ', circlePoint, ← AddCircle.toCircle_add, ← h1,
      (AddCircle.injective_toCircle one_ne_zero).eq_iff, sub_add_eq_add_sub, sub_eq_iff_eq_add,
      add_right_inj]
  have hneg (ζ : Circle) : -1 * ζ = 1 ↔ ζ = -1 := by
    rw [← eq_inv_mul_iff_mul_eq]; simp
  have hcon : IsConnected {r | -1 * φ 0 (e.symm r) = 1} := by
    have h1 := (hβ.isConnected 0).image e e.continuous.continuousOn
    rwa [show e '' {x | φ 0 x = -1} = {r | -1 * φ 0 (e.symm r) = 1} from
      (e.toEquiv.image_eq_preimage_symm _).trans (ext fun r => (hneg _).symm)] at h1
  have hreg (r : S) (hr : -1 * φ 0 (e.symm r) = 1) :
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun r => ((-1 * φ 0 (e.symm r) : Circle) : ℂ)) r ≠ 0 := fun h1 => by
    have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun r => ((-1 * φ 0 (e.symm r) : Circle) : ℂ) :=
      Manifold.contMDiff_circle_coe.comp
        (contMDiff_const.mul ((hβ.contMDiff_turn 0).comp e.symm.contMDiff))
    have h3 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun r => ((-1 * φ 0 (e.symm r) : Circle) : ℂ))
        (e (e.symm r)) 0 := by
      rw [e.apply_symm_apply]
      exact h1 ▸ (h2.mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := (h3.comp (e.symm r) (e.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).neg
    rw [ContinuousLinearMap.zero_comp] at h4
    refine hβ.mfderiv_ne_zero ((hneg _).1 hr) (HasMFDerivAt.mfderiv
      (h4.congr_of_eventuallyEq (.of_forall fun x => ?_)) |>.trans neg_zero)
    simp
  let Ψ : (Circle × S) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y :=
    (Diffeomorph.prodComm _ _ _ _ _).trans ((e.symm.prodCongr κ'.symm).trans Φ)
  obtain ⟨h1, h2⟩ := exists_isTwistedProduct_of_circles (h.isOfType.of_homeomorph e.toHomeomorph) Ψ
    (c := fun i ζ => e (β i (-1 * ζ))) (τ := fun i r => -1 * φ i (e.symm r)) (x := e x₀)
    (fun i => e.contMDiff.comp ((hβ.contMDiff_circle i).comp (contMDiff_const.mul contMDiff_id)))
    (fun i => contMDiff_const.mul ((hβ.contMDiff_turn i).comp e.symm.contMDiff))
    (fun i ζ => by simp [hβ.turn_circle])
    (fun i j hij => disjoint_range_iff.2 fun ζ ζ' he =>
      disjoint_range_iff.1 (hβ.disjoint_range hij) _ _ (e.injective he))
    (fun i hi ζ => by simpa [hβ.turn_circle_of_ne hi.symm] using neg_one_ne_one_circle)
    (fun i ⟨ζ, hζ⟩ => hβ.notMem_range h0 i ⟨_, e.injective hζ⟩)
    (by simpa [hφ] using neg_one_ne_one_circle) hcon hreg oY
  have hw (y : Y) : y ∈ (h1.marked oY).curve ↔
      Φ.symm y ∈ {p | p.1 = x₀ ∨ (∃ k, p.1 ∈ range (β k)) ∧ p.2 0 = z₀ 0} :=
    or_congr e.injective.eq_iff (and_congr (exists_congr fun i =>
      ⟨fun ⟨ζ, hζ⟩ => ⟨_, e.injective hζ⟩, fun ⟨ζ, hζ⟩ =>
        ⟨-1 * ζ, congrArg e ((congrArg (β i) (by simp)).trans hζ)⟩⟩) (hκ1 _))
  refine ⟨h1.marked oY, Φ, AddCircle.toCircle (a - z₀ 0), z₀ 1 - (1 / 2 : ℝ),
    fun y => P (Φ.symm y), fun y => R (Φ.symm y), h2, hΦ, fun p => ?_, fun p => ?_, ?_,
    fun i j => (hR i j).comp Φ.symm.contMDiff, fun y => hPR _⟩
  · have h3 : (Ψ.symm (Φ p)).1 = κ' p.2 :=
      congrArg (fun p : B × FlatTorus 1 => κ' p.2) (Φ.symm_apply_apply p)
    exact congrArg ((↑) : Circle → ℂ) (h3.trans (hκ' _))
  · have h3 := hw (Φ p)
    have h4 := hw (Φ (p.1, fun _ => 2 • z₀ 0 - p.2 0))
    rw [Φ.symm_apply_apply] at h3 h4
    refine fun hp => h4.2 ((h3.1 hp).imp_right (And.imp_right fun h5 => ?_))
    rw [h5, two_nsmul, add_sub_cancel_right]
  · rw [show (h1.marked oY).curve = Φ.symm ⁻¹' {p | p.1 = x₀ ∨ (∃ k, p.1 ∈ range (β k)) ∧
      p.2 0 = z₀ 0} from ext hw]
    exact hP.comp Φ.symm.contMDiff fun y _ =>
      ((Φ.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)).surjective

end FurtherProofs.InstantonKnot
