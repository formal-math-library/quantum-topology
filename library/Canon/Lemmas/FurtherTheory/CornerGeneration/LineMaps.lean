/-
Straight lines under maps between strips.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Strip

/-!
# Straight lines under maps between strips

The oriented framed points of straight lines across a strip are described by the derivatives of the
two coordinates.  Hence they are kept by every map which acts on the first coordinate by a
function with positive derivative and on the second one by an injective function.

## Main results

* `FurtherTheory.CornerGeneration.mem_lineFrames_iff`: the oriented framed points of lines.
* `FurtherTheory.CornerGeneration.tangentPairMap_mem_lineFrames_iff`: maps between strips.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

/-- The line at another position. -/
def Line.move (f : ℝ → ℝ) (a : Line) : Line :=
  ⟨f a.pos, a.height, a.rightward⟩

/-- The sign of a direction is `1` or `-1`. -/
theorem Line.sign_mul_self (a : Line) : a.sign * a.sign = 1 := by
  unfold Line.sign
  cases a.rightward <;> simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']

/-- The derivative of a function on a surface along a tangent vector. -/
def slope (X : S → ℝ) (z : S) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) X z v

/-- The differential of the coordinates of the thickened surface. -/
theorem mfderiv_coord {X Y : S → ℝ} {p : S × ℝ} (hX : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) X p.1)
    (hY : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) Y p.1) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    @Eq (ℝ × ℝ × ℝ) (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) p v)
      (slope X p.1 v.1, slope Y p.1 v.1, v.2) := by
  have h1 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : S × ℝ => X q.1) p
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) X p.1).comp (ContinuousLinearMap.fst ℝ
        (TangentSpace (𝓡∂ 2) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))) :=
    hX.hasMFDerivAt.comp p (hasMFDerivAt_fst p)
  have h2 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : S × ℝ => Y q.1) p
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y p.1).comp (ContinuousLinearMap.fst ℝ
        (TangentSpace (𝓡∂ 2) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))) :=
    hY.hasMFDerivAt.comp p (hasMFDerivAt_fst p)
  have h3 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : S × ℝ => q.2) p
      (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡∂ 2) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2)) :=
    hasMFDerivAt_snd p
  have h : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) p
      (((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) X p.1).comp (ContinuousLinearMap.fst ℝ
        (TangentSpace (𝓡∂ 2) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))).prod
      (((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y p.1).comp (ContinuousLinearMap.fst ℝ
        (TangentSpace (𝓡∂ 2) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))).prod
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡∂ 2) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2)))) :=
    ⟨h1.1.prodMk (h2.1.prodMk h3.1), h1.2.prodMk (h2.2.prodMk h3.2)⟩
  rw [h.mfderiv]
  rfl

/-- The oriented framed points of lines in space, by coordinates. -/
theorem mem_spaceLines_iff {A : Set Line} {q v w : ℝ × ℝ × ℝ} :
    (⟨q, v, w⟩ : TangentPair 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) ∈ spaceLines A ↔
      ∃ a ∈ A, q.2.1 = a.pos ∧ q.2.2 = a.height ∧ 0 < a.sign * v.1 ∧ v.2.1 = 0 ∧ v.2.2 = 0 ∧
        w.2.1 = 0 ∧ 0 < w.2.2 := by
  constructor
  · rintro ⟨a, ha, s, r, b, c, hr, hb, h⟩
    obtain rfl : q = (s, a.pos, a.height) := congrArg Sigma.fst h
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    obtain rfl : v = (a.sign * r, 0, 0) := congrArg Prod.fst h2
    obtain rfl : w = (c, 0, b) := congrArg Prod.snd h2
    refine ⟨a, ha, rfl, rfl, ?_, rfl, rfl, rfl, hb⟩
    rw [← mul_assoc, a.sign_mul_self, one_mul]
    exact hr
  · obtain ⟨q1, q2, q3⟩ := q
    obtain ⟨v1, v2, v3⟩ := v
    obtain ⟨w1, w2, w3⟩ := w
    rintro ⟨a, ha, rfl, rfl, hv, rfl, rfl, rfl, hw⟩
    refine ⟨a, ha, q1, a.sign * v1, w3, w1, hv, hw, ?_⟩
    rw [← mul_assoc, a.sign_mul_self, one_mul]

/-- **The oriented framed points of lines across a strip**, by the derivatives of the two
coordinates. -/
theorem mem_lineFrames_iff {X Y : S → ℝ} {A : Set Line} {p : S × ℝ}
    (hX : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) X p.1) (hY : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) Y p.1)
    {v w : EuclideanSpace ℝ (Fin 2) × ℝ} :
    (⟨p, v, w⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ lineFrames X Y A ↔
      ∃ a ∈ A, Y p.1 = a.pos ∧ p.2 = a.height ∧ 0 < a.sign * slope X p.1 v.1 ∧
        slope Y p.1 v.1 = 0 ∧ v.2 = 0 ∧ slope Y p.1 w.1 = 0 ∧ 0 < w.2 := by
  have he : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (coord X Y)
      ⟨p, v, w⟩ = ⟨coord X Y p, ((slope X p.1 v.1, slope Y p.1 v.1, v.2) : ℝ × ℝ × ℝ),
        ((slope X p.1 w.1, slope Y p.1 w.1, w.2) : ℝ × ℝ × ℝ)⟩ :=
    tangentPair_ext rfl (mfderiv_coord hX hY v) (mfderiv_coord hX hY w)
  show tangentPairMap (coord X Y) _ ∈ spaceLines A ↔ _
  rw [he, mem_spaceLines_iff]
  rfl

/-- The derivative of a coordinate along the image of a vector. -/
theorem slope_comp {X : S → ℝ} {X' : S' → ℝ} {G : S → S'} {g : ℝ → ℝ} {z : S}
    (hX : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) X z)
    (hX' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) X' (G z))
    (hG : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) G z) {g' : ℝ} (hg : HasDerivAt g g' (X z))
    (h : ∀ᶠ y in 𝓝 z, X' (G y) = g (X y)) (v : EuclideanSpace ℝ (Fin 2)) :
    slope X' (G z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) G z v) = g' * slope X z v := by
  have h1 := (hX'.hasMFDerivAt.comp z hG.hasMFDerivAt)
  have h2 := (hg.hasFDerivAt.hasMFDerivAt.comp z hX.hasMFDerivAt)
  have h3 := h1.congr_of_eventuallyEq (f₁ := g ∘ X) (h.mono fun y hy => hy.symm)
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v)
    (hasMFDerivAt_unique h3 h2)
  refine h4.trans ?_
  show slope X z v • g' = _
  rw [smul_eq_mul, mul_comm]

/-- **Lines under maps between strips.**  Let a map act near a point on the first coordinate by a
function with positive derivative and on the second one by a function with non-zero derivative.
Then it carries the oriented framed points of lines to those of the moved lines, and no others. -/
theorem tangentPairMap_mem_lineFrames_iff {X Y : S → ℝ} {X' Y' : S' → ℝ} {G : S → S'}
    {g f : ℝ → ℝ} {A : Set Line} {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hX : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) X x.1.1)
    (hY : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x.1.1)
    (hX' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) X' (G x.1.1))
    (hY' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) Y' (G x.1.1))
    (hG : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) G x.1.1) {g' f' : ℝ}
    (hg : HasDerivAt g g' (X x.1.1)) (hg' : 0 < g') (hf : HasDerivAt f f' (Y x.1.1))
    (hf' : f' ≠ 0) (hfi : Injective f) (hXG : ∀ᶠ y in 𝓝 x.1.1, X' (G y) = g (X y))
    (hYG : ∀ᶠ y in 𝓝 x.1.1, Y' (G y) = f (Y y)) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map G (id : ℝ → ℝ)) x ∈
        lineFrames X' Y' (Line.move f '' A) ↔ x ∈ lineFrames X Y A := by
  obtain ⟨p, v, w⟩ := x
  change EuclideanSpace ℝ (Fin 2) × ℝ at v w
  have hmap : ∀ u : EuclideanSpace ℝ (Fin 2) × ℝ, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map G (id : ℝ → ℝ)) p u)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) G p.1 u.1, u.2) := fun u => by
    rw [mfderiv_prodMap hG mdifferentiableAt_id, mfderiv_id]
    rfl
  have he : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map G (id : ℝ → ℝ)) ⟨p, v, w⟩ = ⟨(G p.1, p.2),
        ((mfderiv (𝓡∂ 2) (𝓡∂ 2) G p.1 v.1, v.2) : EuclideanSpace ℝ (Fin 2) × ℝ),
        ((mfderiv (𝓡∂ 2) (𝓡∂ 2) G p.1 w.1, w.2) : EuclideanSpace ℝ (Fin 2) × ℝ)⟩ :=
    tangentPair_ext rfl (hmap v) (hmap w)
  rw [he]
  refine (mem_lineFrames_iff (p := (G p.1, p.2)) hX' hY').trans
    (Iff.trans ?_ (mem_lineFrames_iff hX hY).symm)
  have e1 := slope_comp hX hX' hG hg hXG v.1
  have e2 := slope_comp hY hY' hG hf hYG v.1
  have e3 := slope_comp hY hY' hG hf hYG w.1
  have e4 := hYG.self_of_nhds
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨a, ha, hfi (e4.symm.trans h1), h2, ?_, (mul_eq_zero.1 (e2.symm.trans h4)).resolve_left
      hf', h5, (mul_eq_zero.1 (e3.symm.trans h6)).resolve_left hf', h7⟩
    have h3' : 0 < g' * (a.sign * slope X p.1 v.1) := by
      refine h3.trans_eq ?_
      refine (congrArg (a.sign * ·) e1).trans ?_
      ring
    exact (mul_pos_iff_of_pos_left hg').1 h3'
  · rintro ⟨a, ha, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨_, ⟨a, ha, rfl⟩, e4.trans (congrArg f h1), h2, ?_, e2.trans (by rw [h4, mul_zero]), h5,
      e3.trans (by rw [h6, mul_zero]), h7⟩
    refine (mul_pos hg' h3).trans_eq ?_
    refine Eq.trans ?_ (congrArg (a.sign * ·) e1).symm
    ring

end FurtherTheory.CornerGeneration
