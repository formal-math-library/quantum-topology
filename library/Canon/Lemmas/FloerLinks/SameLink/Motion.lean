/-
Piecewise linear motions of the plane.
-/
import Canon.Lemmas.FloerLinks.Picture.Chart
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Piecewise

/-!
# Piecewise linear motions of the plane

A push displaces every point by a map that is piecewise affine along every line and Lipschitz
with a constant below one; a motion is made of finitely many pushes, one after the other.  A
motion carries every segment onto a polygonal arc, and so a diagram onto a polygonal graph; where
it is straight at a point of a segment, this segment keeps a straight piece around the point.

## Main definitions

* `FloerLinks.SameLink.IsAffineOffBreaks`: a curve is affine between given parameters.
* `FloerLinks.SameLink.IsPLOnLines`: a map is piecewise affine along every line.
* `FloerLinks.SameLink.IsPush`, `FloerLinks.SameLink.motion`: pushes and their composites.
* `FloerLinks.SameLink.IsStraightAt`: a map keeps a line straight near one of its points.

## Main results

* `FloerLinks.SameLink.motion_append`: one motion after the other.
* `FloerLinks.SameLink.IsPush.injective`: a push is injective, and so is every fraction of it.
-/

open Set Filter Topology AffineMap

open scoped NNReal

namespace FloerLinks.SameLink

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The curve is affine on every interval with none of the parameters in `S` inside. -/
def IsAffineOffBreaks (c : ℝ → V) (S : Finset ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → (∀ z ∈ S, z ≤ x ∨ y ≤ z) → ∀ s ∈ Icc (0 : ℝ) 1,
    c (lineMap x y s) = lineMap (c x) (c y) s

/-- Along every line the map has finitely many breaks and is affine between them. -/
def IsPLOnLines (f : ℝ × ℝ → V) : Prop :=
  ∀ a b : ℝ × ℝ, ∃ S : Finset ℝ, IsAffineOffBreaks (fun r => f (lineMap a b r)) S

/-- A displacement of the points of the plane that is piecewise affine along every line and has a
Lipschitz constant below one. -/
def IsPush (d : ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsPLOnLines d ∧ ∃ K : ℝ≥0, K < 1 ∧ LipschitzWith K d

/-- The map made by the displacements, one after the other, the head of the list first. -/
def motion : List (ℝ × ℝ → ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ
  | [], x => x
  | d :: l, x => motion l (x + d x)

/-- Near the point at the parameter `s` the map carries the line through `a` and `b` affinely. -/
def IsStraightAt (f : ℝ × ℝ → ℝ × ℝ) (a b : ℝ × ℝ) (s : ℝ) : Prop :=
  ∃ v : ℝ × ℝ, ∀ᶠ r in 𝓝 s, f (lineMap a b r) = f (lineMap a b s) + (r - s) • v

@[simp]
theorem motion_nil (x : ℝ × ℝ) : motion [] x = x := rfl

@[simp]
theorem motion_cons (d : ℝ × ℝ → ℝ × ℝ) (l : List (ℝ × ℝ → ℝ × ℝ)) (x : ℝ × ℝ) :
    motion (d :: l) x = motion l (x + d x) := rfl

/-- One motion after the other. -/
theorem motion_append (l l' : List (ℝ × ℝ → ℝ × ℝ)) (x : ℝ × ℝ) :
    motion (l ++ l') x = motion l' (motion l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons d l ih => simp [ih]

/-- Adding breaks keeps a curve affine between the breaks. -/
theorem IsAffineOffBreaks.mono {c : ℝ → V} {S T : Finset ℝ} (h : IsAffineOffBreaks c S)
    (hST : S ⊆ T) : IsAffineOffBreaks c T :=
  fun x y hxy hz s hs => h x y hxy (fun z hzS => hz z (hST hzS)) s hs

/-- An affine map is piecewise affine along every line. -/
theorem isPLOnLines_affineMap (f : (ℝ × ℝ) →ᵃ[ℝ] V) : IsPLOnLines f := by
  intro a b
  refine ⟨∅, fun x y _ _ s _ => ?_⟩
  show f (lineMap a b (lineMap x y s)) = lineMap (f (lineMap a b x)) (f (lineMap a b y)) s
  rw [apply_lineMap, apply_lineMap, apply_lineMap, apply_lineMap]

/-- Linear maps after piecewise affine ones, and pairs of piecewise affine ones. -/
theorem IsPLOnLines.linear_comp₂ {f g : ℝ × ℝ → V} (hf : IsPLOnLines f) (hg : IsPLOnLines g)
    (L : V × V →ₗ[ℝ] W) : IsPLOnLines fun x => L (f x, g x) := by
  classical
  intro a b
  obtain ⟨S, hS⟩ := hf a b
  obtain ⟨T, hT⟩ := hg a b
  refine ⟨S ∪ T, fun x y hxy hz s hs => ?_⟩
  have hf' := hS.mono Finset.subset_union_left x y hxy hz s hs
  have hg' := hT.mono Finset.subset_union_right x y hxy hz s hs
  simp only [lineMap_apply_module] at hf' hg' ⊢
  rw [hf', hg']
  rw [← map_smul, ← map_smul, ← map_add]
  rfl

/-- Sums of piecewise affine maps. -/
theorem IsPLOnLines.add {f g : ℝ × ℝ → V} (hf : IsPLOnLines f) (hg : IsPLOnLines g) :
    IsPLOnLines fun x => f x + g x :=
  hf.linear_comp₂ hg (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V)

/-- Every fraction of a push is injective. -/
theorem IsPush.injective {d : ℝ × ℝ → ℝ × ℝ} (hd : IsPush d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective fun x => x + t • d x := by
  obtain ⟨-, K, hK, hL⟩ := hd
  intro x y hxy
  have h : x - y = t • (d y - d x) := by
    have h' : x + t • d x = y + t • d y := hxy
    rw [smul_sub, eq_sub_iff_add_eq, sub_add_eq_add_sub, h', add_sub_cancel_left]
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hle : ‖x - y‖ ≤ K * ‖x - y‖ := by
    calc ‖x - y‖ = |t| * ‖d y - d x‖ := by rw [h, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖d y - d x‖ := mul_le_mul_of_nonneg_right
          (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (norm_nonneg _)
      _ ≤ K * ‖x - y‖ := by
          rw [one_mul, norm_sub_rev, ← dist_eq_norm, ← dist_eq_norm]
          exact hL.dist_le_mul x y
  have hK1 : (K : ℝ) < 1 := hK
  nlinarith

/-- A motion made of pushes is injective. -/
theorem injective_motion {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d) :
    Function.Injective (motion l) := by
  induction l with
  | nil => exact fun x y h => h
  | cons d l ih =>
    intro x y h
    have h1 := ih (fun e he => hl e (List.mem_cons_of_mem d he)) h
    refine (hl d List.mem_cons_self).injective ⟨zero_le_one, le_rfl⟩ ?_
    simpa using h1

end FloerLinks.SameLink
