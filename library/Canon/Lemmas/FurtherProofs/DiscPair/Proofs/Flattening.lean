/-
Moving the heights of a sheet over the plane while a link stays where it is.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.OnePointFamily
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.SpherePosition

/-!
# Vertical isotopies

A sheet over a compact part of the plane is moved to another sheet over the same part by vertical
shears that fix everything over a closed set, if the two sheets agree there.

## Main results

* `FurtherProofs.DiscPair.exists_flattening`.
-/

noncomputable section

open Set Function Topology Diagram

namespace FurtherProofs.DiscPair

theorem continuous_overPoint {X : Type*} [TopologicalSpace X] {f : X → EuclideanSpace ℝ (Fin 2)}
    {a : X → ℝ} (hf : Continuous f) (ha : Continuous a) :
    Continuous fun x => overPoint (f x) (a x) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun k => ?_)
  fin_cases k
  exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hf,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hf, ha]

theorem continuous_height : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

/-- A point is given by its projection and its height. -/
theorem overPoint_vertProj (x : EuclideanSpace ℝ (Fin 3)) : overPoint (vertProj x) (x 2) = x :=
  eq_of_vertProj_eq_of_height_eq (vertProj_overPoint _ _) (overPoint_two _ _)

/-- The vertical shear by the function `r`. -/
def shear {r : EuclideanSpace ℝ (Fin 2) → ℝ} (hr : Continuous r) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := overPoint (vertProj x) (x 2 + r (vertProj x))
  invFun x := overPoint (vertProj x) (x 2 - r (vertProj x))
  left_inv x := eq_of_vertProj_eq_of_height_eq (by simp [vertProj_overPoint])
    (by simp [overPoint_two, vertProj_overPoint])
  right_inv x := eq_of_vertProj_eq_of_height_eq (by simp [vertProj_overPoint])
    (by simp [overPoint_two, vertProj_overPoint])
  continuous_toFun := continuous_overPoint continuous_vertProj
    (continuous_height.add (hr.comp continuous_vertProj))
  continuous_invFun := continuous_overPoint continuous_vertProj
    (continuous_height.sub (hr.comp continuous_vertProj))

theorem dist_overPoint (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    dist (overPoint x a) (overPoint x b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, overPoint, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- **Vertical isotopies.**  The sheet of heights `s` over the compact set `K` is moved to the sheet
of heights `t`, and no point over the closed set `D` moves. -/
theorem exists_flattening {K D : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hD : IsClosed D) {s t : EuclideanSpace ℝ (Fin 2) → ℝ} (hs : Continuous s) (ht : Continuous t)
    (h : ∀ x ∈ K, x ∈ D → s x = t x) :
    ∃ (V : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (C : ℝ),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => V p.1 p.2) ∧ (∀ x, V 0 x = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, dist (V u x) x ≤ C) ∧ (∀ u x, vertProj x ∈ D → V u x = x) ∧
      (∀ u x, vertProj (V u x) = vertProj x) ∧
      ∀ x ∈ K, V 1 (overPoint x (s x)) = overPoint x (t x) := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => if x ∈ K then t x - s x else 0
  have hfD : ∀ x ∈ D, f x = 0 := fun x hx => by
    by_cases hxK : x ∈ K
    · simp [f, hxK, h x hxK hx]
    · simp [f, hxK]
  have hf : ContinuousOn f (K ∪ D) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK.isClosed hD
    · exact (ht.sub hs).continuousOn.congr fun x hx => if_pos hx
    · exact continuousOn_const.congr hfD
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hK.isClosed.union hD)
    (⟨_, hf.domRestrict⟩ : C(↑(K ∪ D), ℝ))
  have hgf : ∀ x ∈ K ∪ D, g x = f x := fun x hx => congrArg (fun k => k ⟨x, hx⟩) hg
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (ht.sub hs).continuousOn
  set r : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => max (-|B|) (min |B| (g x)) with hr
  have hrc : Continuous r := by
    have := g.continuous
    fun_prop
  have hrB : ∀ x, |r x| ≤ |B| := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg B]) (min_le_left _ _)⟩
  have hrD : ∀ x ∈ D, r x = 0 := fun x hx => by
    rw [hr]
    simp only
    rw [hgf x (.inr hx), hfD x hx, min_eq_right (abs_nonneg B),
      max_eq_right (neg_nonpos.2 (abs_nonneg B))]
  have hrK : ∀ x ∈ K, r x = t x - s x := fun x hx => by
    have h1 : f x = t x - s x := if_pos hx
    have h2 : -|B| ≤ t x - s x ∧ t x - s x ≤ |B| :=
      abs_le.1 ((hB x hx).trans (le_abs_self B))
    rw [hr]
    simp only
    rw [hgf x (.inl hx), h1, min_eq_right h2.2, max_eq_right h2.1]
  have hV : ∀ u : ℝ, Continuous fun x => u * r x := fun u => continuous_const.mul hrc
  refine ⟨fun u => shear (hV u), |B|, ?_, fun x => ?_, fun u hu x => ?_, fun u x hx => ?_,
    fun u x => vertProj_overPoint _ _, fun x hx => ?_⟩
  · exact continuous_overPoint (continuous_vertProj.comp continuous_snd)
      ((continuous_height.comp continuous_snd).add
        (continuous_fst.mul (hrc.comp (continuous_vertProj.comp continuous_snd))))
  · change overPoint _ (x 2 + 0 * r _) = x
    rw [zero_mul, add_zero, overPoint_vertProj]
  · have h1 := dist_overPoint (vertProj x) (x 2 + u * r (vertProj x)) (x 2)
    rw [overPoint_vertProj, add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1] at h1
    refine h1.trans_le ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hrB _)
  · change overPoint _ (x 2 + u * r _) = x
    rw [hrD _ hx, mul_zero, add_zero, overPoint_vertProj]
  · change overPoint _ (_ + 1 * r _) = _
    rw [vertProj_overPoint, overPoint_two, hrK x hx, one_mul, add_sub_cancel]

end FurtherProofs.DiscPair

end
