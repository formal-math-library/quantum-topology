/-
Coordinates of an end of a coloured G-graph near a marked point.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Boundary
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Face

/-!
# Coordinates near a marked point

Near a marked point a surface that is an end of a coloured `G`-graph has the coordinates of the box
of the arc that ends there.

## Main statements

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_coordinates`
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The velocity of the line along the framing through the end of an arc. -/
theorem velocity_face {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W} {e : Bool}
    (h : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (face f e) !₂[1 / 2, 0]) :
    velocity (fun z => f (1 / 2, level e, z)) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (face f e) !₂[1 / 2, 0] (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.toSpanSingleton ℝ !₂[0, 1]
  have hL : HasFDerivAt (fun z : ℝ => (!₂[1 / 2, z] : EuclideanSpace ℝ (Fin 2))) L 0 := by
    have e : (fun z : ℝ => (!₂[1 / 2, z] : EuclideanSpace ℝ (Fin 2))) =
        fun z => !₂[1 / 2, 0] + L z := by
      funext z
      ext i
      fin_cases i <;> simp [L]
    rw [e]
    exact L.hasFDerivAt.const_add _
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (face f e) !₂[1 / 2, 0]
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z : ℝ => face f e !₂[1 / 2, z]) 0 (J.comp L) :=
    HasMFDerivAt.comp (g := face f e) (0 : ℝ) h.hasMFDerivAt hL.hasMFDerivAt
  exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => A 1) h₁.mfderiv).trans
    (congrArg J (one_smul ℝ _))

/-- At a free end of an arc this velocity does not vanish. -/
theorem RibbonGraph.velocity_end_ne_zero {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    {a : Fin Γ.arcs × Bool} (ha : ∀ c top, a ∉ Γ.legs c top) :
    velocity (Γ.rise (.inl a.1) (1 / 2, level a.2)) ≠ 0 := fun h₀ => by
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  have hq : (q₀ 0, level a.2, q₀ 1) ∈ box :=
    ⟨by norm_num [q₀], RibbonGraph.level_mem _, by norm_num [q₀]⟩
  obtain ⟨hj, -, hs⟩ := isThick_face (Γ.isThick_arc a.1) ha hq
  have hv := (velocity_face (hj.mdifferentiableAt (by simp))).symm.trans h₀
  have := Bordism.HQFTBridge.injective_of_boundaryOrientationDet_ne_zero
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (GraphHQFT.face (Γ.arc a.1) a.2) q₀) (fun h₀ =>
      hs.ne' (by rw [h₀, mul_zero, mul_zero])) (hv.trans (map_zero _).symm)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)

theorem toFun_mark (a : M.marks) :
    r.toFun a = face (P.graph.arc (r.tip a).1) (r.tip a).2 !₂[1 / 2, 0] :=
  r.apply_mark a

/-- The end of an arc at a marked point is on no coupon. -/
theorem tip_notMem (a : M.marks) (c : Fin P.graph.coupons) (top : Bool) :
    r.tip a ∉ P.graph.legs c top := by
  obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_arc (r.tip a).1
  have hq : (1 / 2, level (r.tip a).2, 0) ∈ box :=
    ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩
  have hb : P.graph.arc (r.tip a).1 (1 / 2, level (r.tip a).2, 0) ∈
      (𝓡∂ (2 + 1)).boundary P.space.W := by
    have h := r.mem_boundary a
    rwa [r.toFun_mark] at h
  obtain ⟨e, he, h⟩ := (H _ ⟨hU hq, fun _ => hq.2.1.1, fun _ => hq.2.1.2⟩).2.1.1 hb
  obtain rfl : (r.tip a).2 = e := by
    cases h₁ : (r.tip a).2 <;> cases e <;> simp [h₁, level] at h ⊢
  exact he c top

/-- **Coordinates near a marked point**: the surface lies in the end of the box of the arc.  The
direction of the marked point is that of the framing, and by its sign the coordinates preserve or
reverse the orientation. -/
theorem exists_coordinates (a : M.marks) : ∃ χ : M.M → EuclideanSpace ℝ (Fin 2),
    MDifferentiableAt (𝓡 2) (𝓡 2) χ (a : M.M) ∧ χ a = !₂[1 / 2, 0] ∧
    (∀ᶠ m in 𝓝 (a : M.M), ContinuousAt χ m ∧
      r.toFun m = P.graph.arc (r.tip a).1 (χ m 0, level (r.tip a).2, χ m 1)) ∧
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) χ (a : M.M)
    SameRay ℝ (D (M.direction a).someVector) !₂[0, 1] ∧
      0 < (if M.sign a then -1 else 1) * ((M.orientation.sign a : ℤ) : ℝ) * D.det := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  have hq : (q₀ 0, level (r.tip a).2, q₀ 1) ∈ box :=
    ⟨by norm_num [q₀], RibbonGraph.level_mem _, by norm_num [q₀]⟩
  obtain ⟨hj, hjb, hs⟩ := isThick_face (P.graph.isThick_arc (r.tip a).1) (r.tip_notMem a) hq
  set b := (r.tip a).2
  set j := face (P.graph.arc (r.tip a).1) b
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) j q₀
  have hJ : Function.Injective J :=
    Bordism.HQFTBridge.injective_of_boundaryOrientationDet_ne_zero _ fun h₀ =>
      hs.ne' (by rw [h₀, mul_zero, mul_zero])
  obtain ⟨χ, hχ, hχa, h⟩ := exists_lift hj hjb hJ
    ((r.contMDiff (a : M.M)).mdifferentiableAt (by simp)) r.contMDiff.continuous
    (.of_forall r.mem_boundary) (r.toFun_mark a)
  refine ⟨χ, hχ, hχa, h.mono fun _ h => ⟨h.1, h.2.symm⟩, ?_⟩
  intro D
  have hJ₀ : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) j q₀ J := (hj.mdifferentiableAt (by simp)).hasMFDerivAt
  have hJD : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) r.toFun (a : M.M) (J.comp D) :=
    (HasMFDerivAt.comp (g := j) (a : M.M) (hχa.symm ▸ hJ₀) hχ.hasMFDerivAt).congr_of_eventuallyEq
      (h.mono fun _ h => h.2.symm)
  constructor
  · have hv := velocity_face (f := P.graph.arc (r.tip a).1) (e := b) hJ₀.mdifferentiableAt
    have h₁ := r.direction_eq a
    rw [show velocity (P.graph.rise (.inl (r.tip a).1) (1 / 2, level b)) = J !₂[0, 1] from hv] at h₁
    refine (hJ.sameRay_map_iff (R := ℝ)).1 ?_
    refine (congrArg (SameRay ℝ · (J !₂[0, 1])) ?_).mp h₁
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
      A (M.direction a).someVector) hJD.mfderiv
  · have h₁ := r.orientation_pos a
    have h₂ : HQFT.boundaryOrientationDet (J.comp D) = D.det * HQFT.boundaryOrientationDet J :=
      HQFT.boundaryOrientationDet_comp_right (fun v =>
        Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary (hj.mdifferentiableAt (by simp))
          hjb.self_of_nhds v) D
    have h₃ := r.sign_eq a
    rw [hJD.mfderiv, r.toFun_mark] at h₁
    change 0 < _ * (_ * HQFT.boundaryOrientationDet (J.comp D)) at h₁
    change 0 < cond b (-1) 1 * (_ * HQFT.boundaryOrientationDet J) at hs
    change 0 < _ * D.det
    rw [h₂] at h₁
    have key : ∀ (σ τ : ℤˣ) (o b : Bool) {d B : ℝ},
        0 < cond o 1 (-1) * ((((σ * τ : ℤˣ) : ℤ) : ℝ) * (d * B)) →
          0 < cond b (-1) 1 * (((σ : ℤ) : ℝ) * B) →
            0 < (if b == o then -1 else 1) * ((τ : ℤ) : ℝ) * d := by
      intro σ τ o b d B h h'
      have hσ := ManifoldOrientation.coe_sign_mul_self σ
      have e : (if b == o then -1 else 1 : ℝ) = cond o 1 (-1) * cond b (-1) 1 := by
        cases o <;> cases b <;> simp
      refine pos_of_mul_pos_left (b := B * B) (lt_of_lt_of_eq (mul_pos h h') ?_)
        (mul_self_nonneg B)
      rw [e, Units.val_mul, Int.cast_mul]
      linear_combination (cond o 1 (-1) * cond b (-1) 1 * ((τ : ℤ) : ℝ) * d * B * B) * hσ
    rw [h₃]
    exact key _ _ _ _ h₁ hs

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
