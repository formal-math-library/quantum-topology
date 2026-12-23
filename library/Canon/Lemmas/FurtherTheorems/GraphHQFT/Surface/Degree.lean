/-
Degrees of marked points.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface

/-!
# Degrees of marked points

The element of `G` of a track of a marked point depends only on the image of the track in the
target.  The elements of two tracks are conjugate.

## Main results

* `FurtherTheorems.GraphHQFT.TiledSurface.degree_eq_quot`: the degree in terms of the image.
* `FurtherTheorems.GraphHQFT.TiledSurface.degree_trans`: the degrees of two tracks are conjugate.
* `FurtherTheorems.GraphHQFT.TiledSurface.degree_eq_one`: if the map extends over the surface, all
  degrees are trivial.
-/

open FurtherTheory.GraphHQFT (quot quot_mul quot_self quot_inv quot_trans)

noncomputable section

namespace FurtherTheorems.GraphHQFT.TiledSurface

variable {X : Type*} [TopologicalSpace X] {x : X} {M : TiledSurface X x} {G : Type*} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The image in the target of a path from a base point. -/
def image {p : M.Point} {w : M.Off} (γ : Path.Homotopic.Quotient p.1 w) :
    Path.Homotopic.Quotient x (M.charMap.1 w) :=
  (γ.map M.charMap.1).cast (M.charMap.2 p.1 p.2).symm rfl

/-- The element of `G` of a path between base points. -/
def elem {p q : M.Point} (β : Path.Homotopic.Quotient p.1 q.1) : G :=
  φ (.op (FundamentalGroup.fromPath ((image β).cast rfl (M.charMap.2 q.1 q.2).symm)))

theorem image_trans {p : M.Point} {w w' : M.Off} (γ : Path.Homotopic.Quotient p.1 w)
    (δ : Path.Homotopic.Quotient w w') :
    image (p := p) (γ.trans δ) = (image γ).trans (δ.map M.charMap.1) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
  simp [Path.trans_apply]

theorem elem_mul_quot {p q : M.Point} {w : M.Off} (β : Path.Homotopic.Quotient p.1 q.1)
    (γ : Path.Homotopic.Quotient q.1 w) (τ : Path.Homotopic.Quotient x (M.charMap.1 w)) :
    elem φ β * quot φ (image γ) τ = quot φ (image (p := p) (β.trans γ)) τ := by
  have aux : ∀ {y z : X} (h : y = x) (α : Path.Homotopic.Quotient x y)
      (δ : Path.Homotopic.Quotient y z),
      (α.cast rfl h.symm).trans (δ.cast h.symm rfl) = α.trans δ := by
    rintro _ _ rfl α δ
    simp
  rw [elem, quot, quot, ← map_mul, image_trans]
  refine congrArg φ (congrArg MulOpposite.op ?_)
  change ((image β).cast _ _).trans ((image γ).trans τ.symm) = _
  rw [← Path.Homotopic.Quotient.trans_assoc]
  exact congrArg (fun p => Path.Homotopic.Quotient.trans p τ.symm)
    (aux (M.charMap.2 q.1 q.2) (image β) (γ.map M.charMap.1))

theorem degree_eq_elem {p : M.Point} {a : Fin M.marks} (γ : M.Track p a) :
    degree φ γ = elem φ (p := p) (q := p) ((γ.trans (.mk (M.loop a))).trans γ.symm) :=
  congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)))
    (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).symm

theorem trans_symm_trans {p q w : M.Off} (γ : Path.Homotopic.Quotient p w)
    (δ : Path.Homotopic.Quotient q w) : (γ.trans δ.symm).trans δ = γ := by
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- The degree in terms of the image of the track. -/
theorem degree_eq_quot {p : M.Point} {a : Fin M.marks} (γ : M.Track p a) :
    degree φ γ = quot φ ((image γ).trans ((Path.Homotopic.Quotient.mk (M.loop a)).map M.charMap.1))
      (image γ) := by
  have h := elem_mul_quot φ (p := p) (q := p) ((γ.trans (.mk (M.loop a))).trans γ.symm) γ (image γ)
  rw [quot_self, mul_one, trans_symm_trans] at h
  rw [degree_eq_elem, h, image_trans]

/-- **The degrees of two tracks are conjugate.** -/
theorem degree_trans {p q : M.Point} {a : Fin M.marks} (β : Path.Homotopic.Quotient p.1 q.1)
    (γ : M.Track q a) :
    degree φ (p := p) (a := a) (β.trans γ) = elem φ β * degree φ γ * (elem φ β)⁻¹ := by
  have h := elem_mul_quot φ β γ (image γ)
  rw [quot_self, mul_one] at h
  have h' := elem_mul_quot φ β (γ.trans (.mk (M.loop a))) (image γ)
  rw [image_trans] at h'
  rw [degree_eq_quot φ γ, h', h, quot_inv, quot_mul, degree_eq_quot, ← image_trans (p := p),
    Path.Homotopic.Quotient.trans_assoc]

/-- If the map to the target extends over the marked point, its degrees are trivial. -/
theorem degree_eq_one {p : M.Point} {a : Fin M.marks} (γ : M.Track p a) (f : C(M.M, X))
    (hf : ∀ w, M.charMap.1 w = f w) : degree φ γ = 1 := by
  let q : unitInterval → ℝ × ℝ := fun s =>
    (1 / 2 - Real.sin (2 * Real.pi * s) / 2, Real.cos (2 * Real.pi * s))
  have hq : ∀ s, q s ∈ unitTile := fun s => by
    have h := FurtherTheory.GraphHQFT.RibbonGraph.meridian_mem_box s
    exact ⟨h.1, h.2.2⟩
  have h₁ : ((1 / 2, 1) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  have hm : ∀ b : unitInterval × unitInterval,
      AffineMap.lineMap (q b.2) ((1 / 2, 1) : ℝ × ℝ) (b.1 : ℝ) ∈ unitTile := fun b =>
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).lineMap_mem (hq _) h₁ b.1.2
  have e : (Path.Homotopic.Quotient.mk (M.loop a)).map M.charMap.1 = .refl _ := by
    refine Quotient.sound ⟨⟨⟨⟨fun b =>
        f (M.tile a (AffineMap.lineMap (q b.2) (1 / 2, 1) (b.1 : ℝ))),
      f.continuous.comp ((M.continuousOn_tile a).comp_continuous ?_ hm)⟩, fun s => ?_, fun s => ?_⟩,
        fun t s hs => ?_⟩⟩
    · simp only [AffineMap.lineMap_apply, q]
      fun_prop
    · refine Eq.trans (congrArg (fun p => f (M.tile a p)) ?_) (hf (M.loop a s)).symm
      exact AffineMap.lineMap_apply_zero _ _
    · refine Eq.trans (congrArg (fun p => f (M.tile a p)) ?_) (hf (M.pushed a)).symm
      exact AffineMap.lineMap_apply_one _ _
    · have : q s = (1 / 2, 1) := by rcases hs with rfl | rfl <;> simp [q]
      refine Eq.trans ?_ (hf (M.loop a s)).symm
      change f (M.tile a (AffineMap.lineMap (q s) (1 / 2, 1) (t : ℝ))) = f (M.tile a (q s))
      rw [this, AffineMap.lineMap_same_apply]
  rw [degree_eq_quot, e, Path.Homotopic.Quotient.trans_refl, quot_self]

end FurtherTheorems.GraphHQFT.TiledSurface

end
