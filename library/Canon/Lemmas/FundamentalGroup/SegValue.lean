/-
Values of a homomorphism from a fundamental group to a commutative group on the segments of a
curve parametrised by the real line.
-/
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# Values of a homomorphism to a commutative group on the segments of a curve

Let `φ` be a homomorphism from the fundamental group of a space `S` at `x₀` to a commutative
group and let `η` be a choice of paths from `x₀` to every point.  For a curve `F : ℝ → S` and
real numbers `a` and `b`, `FundamentalGroup.segValue φ η F a b` is the value
(`FundamentalGroup.pathValue`) of `φ` on the path `t ↦ F (a + t (b - a))`, provided that `F` is
continuous on the segment between `a` and `b`, and `1` otherwise.

The values on segments satisfy the rule of Chasles, do not change under reparametrisation, and
satisfy the square relation.  The value on a segment along which the curve closes up is the
value of `φ` on the elements of the fundamental group representing the closed curve, and does
not change under a homotopy of closed curves.

## Main definitions and results

* `FundamentalGroup.segValue φ η F a b`: the value on the segment of `F` from `a` to `b`.
* `FundamentalGroup.segValue_mul_segValue`: the rule of Chasles.
* `FundamentalGroup.segValue_comp_eq_of_convex`: two curves in a convex set with the same end
  points have the same value after composition with a map continuous on the set.
* `FundamentalGroup.segValue_comp`: reparametrisation.
* `FundamentalGroup.segValue_add_period_eq`: the value on a period of a periodic curve does not
  depend on the starting point.
* `FundamentalGroup.segValue_square`: the square relation.
* `FundamentalGroup.segValue_eq_of_homotopy_loop`: the value on a closed curve does not change
  in a family of closed curves.
* `FundamentalGroup.segValue_circle`: the value on a closed curve given by a map of the circle.
-/

open Set unitInterval CategoryTheory

namespace FundamentalGroup

variable {S : Type*} [TopologicalSpace S] {A : Type*} [CommGroup A] {x₀ : S}
  (φ : FundamentalGroup S x₀ →* A) (η : ∀ y : S, Path x₀ y)

/-- The points `a + t (b - a)`, `0 ≤ t ≤ 1`, lie in the segment between `a` and `b`. -/
theorem add_mul_sub_mem_uIcc (a b : ℝ) (t : I) : a + (t : ℝ) * (b - a) ∈ uIcc a b := by
  have h0 := t.2.1
  have h1 := t.2.2
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

/-- The path `t ↦ F (a + t (b - a))` along a curve `F : ℝ → S` that is continuous on the segment
between `a` and `b`. -/
def segPath (F : ℝ → S) (a b : ℝ) (h : ContinuousOn F (uIcc a b)) : Path (F a) (F b) where
  toFun t := F (a + (t : ℝ) * (b - a))
  continuous_toFun := h.comp_continuous (by fun_prop) (add_mul_sub_mem_uIcc a b)
  source' := by simp
  target' := by simp

/-- The value of a homomorphism `φ` from the fundamental group to a commutative group on the
segment from `a` to `b` of a curve `F : ℝ → S`, relative to chosen paths `η y` from the base
point to every point: the value of `φ` on the path `t ↦ F (a + t (b - a))`, and `1` if `F` is not
continuous on the segment between `a` and `b`. -/
noncomputable def segValue (F : ℝ → S) (a b : ℝ) : A :=
  open Classical in
  if h : ContinuousOn F (uIcc a b) then pathValue φ η (segPath F a b h) else 1

variable {φ η}

/-- The value on a segment on which the curve is continuous is the value on its path. -/
theorem segValue_eq {F : ℝ → S} {a b : ℝ} (h : ContinuousOn F (uIcc a b)) :
    segValue φ η F a b = pathValue φ η (segPath F a b h) :=
  dif_pos h

/-- The value on a segment depends only on the curve on the segment. -/
theorem segValue_congr {F G : ℝ → S} {a b : ℝ} (h : EqOn F G (uIcc a b)) :
    segValue φ η F a b = segValue φ η G a b := by
  by_cases hF : ContinuousOn F (uIcc a b)
  · have hG : ContinuousOn G (uIcc a b) := hF.congr h.symm
    rw [segValue_eq hF, segValue_eq hG]
    exact pathValue_congr_fun φ η _ _ fun t => h (add_mul_sub_mem_uIcc a b t)
  · have hG : ¬ ContinuousOn G (uIcc a b) := fun hG => hF (hG.congr h)
    rw [segValue, segValue, dif_neg hF, dif_neg hG]

/-- The value on a segment reduced to a point is `1`. -/
@[simp]
theorem segValue_self (F : ℝ → S) (a : ℝ) : segValue φ η F a a = 1 := by
  have h : ContinuousOn F (uIcc a a) := by
    rw [uIcc_self]
    exact continuousOn_singleton F a
  rw [segValue_eq h]
  exact pathValue_of_forall_eq φ η _ fun t => by
    change F (a + (t : ℝ) * (a - a)) = F a
    rw [sub_self, mul_zero, add_zero]

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `g` be a map that is continuous on a convex set `K` of a normed space, and let `c` be a
curve that is continuous on the segment between `a` and `b` and takes its values in `K` there.
The value on the segment from `a` to `b` of the curve `g ∘ c` is the value on the image under
`g` of any path in `K` from `c a` to `c b`. -/
theorem segValue_comp_eq_pathValue_map {K : Set E} (hK : Convex ℝ K) {g : E → S}
    (hg : ContinuousOn g K) {c : ℝ → E} {a b : ℝ} (hc : ContinuousOn c (uIcc a b))
    (hm : MapsTo c (uIcc a b) K) {x y : ↥K} (P : Path x y) (hx : (x : E) = c a)
    (hy : (y : E) = c b) :
    segValue φ η (g ∘ c) a b =
      pathValue φ η (P.map (continuousOn_iff_continuous_domRestrict.1 hg)) := by
  have hne : K.Nonempty := ⟨x, x.2⟩
  have := hK.contractibleSpace hne
  obtain ⟨x, hxK⟩ := x
  obtain ⟨y, hyK⟩ := y
  simp only at hx hy
  subst hx hy
  let P₁ : Path (⟨c a, hxK⟩ : ↥K) ⟨c b, hyK⟩ :=
    { toFun := fun t => ⟨c (a + (t : ℝ) * (b - a)), hm (add_mul_sub_mem_uIcc a b t)⟩
      continuous_toFun := (hc.comp_continuous (by fun_prop)
        (add_mul_sub_mem_uIcc a b)).subtype_mk _
      source' := by simp
      target' := by simp }
  have hP : P.Homotopic P₁ := SimplyConnectedSpace.paths_homotopic P P₁
  have h1 : pathValue φ η (P.map (continuousOn_iff_continuous_domRestrict.1 hg)) =
      pathValue φ η (P₁.map (continuousOn_iff_continuous_domRestrict.1 hg)) :=
    pathValue_congr φ η
      (hP.map ⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩)
  rw [segValue_eq (hg.comp hc hm), h1]
  exact pathValue_congr_fun φ η _ _ fun t => rfl

/-- Two curves in a convex set `K` with the same end points have the same value after
composition with a map that is continuous on `K`. -/
theorem segValue_comp_eq_of_convex {K : Set E} (hK : Convex ℝ K) {g : E → S}
    (hg : ContinuousOn g K) {c₁ c₂ : ℝ → E} {a b a' b' : ℝ}
    (h₁ : ContinuousOn c₁ (uIcc a b)) (h₂ : ContinuousOn c₂ (uIcc a' b'))
    (m₁ : MapsTo c₁ (uIcc a b) K) (m₂ : MapsTo c₂ (uIcc a' b') K) (h0 : c₁ a = c₂ a')
    (h1 : c₁ b = c₂ b') :
    segValue φ η (g ∘ c₁) a b = segValue φ η (g ∘ c₂) a' b' := by
  have hxK : c₁ a ∈ K := m₁ left_mem_uIcc
  have hyK : c₁ b ∈ K := m₁ right_mem_uIcc
  have := hK.contractibleSpace ⟨_, hxK⟩
  let P : Path (⟨c₁ a, hxK⟩ : ↥K) ⟨c₁ b, hyK⟩ := PathConnectedSpace.somePath _ _
  rw [segValue_comp_eq_pathValue_map hK hg h₁ m₁ P rfl rfl,
    segValue_comp_eq_pathValue_map hK hg h₂ m₂ P h0 h1]

end Convex

section Line

variable {F : ℝ → S} {s : Set ℝ} {a b c : ℝ}

/-- The value on a segment of a curve is the value on the image of any path from `a` to `b` in
an interval on which the curve is continuous. -/
theorem segValue_eq_pathValue_map (hs : s.OrdConnected) (hF : ContinuousOn F s) {x y : ↥s}
    (P : Path x y) (hx : (x : ℝ) = a) (hy : (y : ℝ) = b) :
    segValue φ η F a b = pathValue φ η (P.map (continuousOn_iff_continuous_domRestrict.1 hF)) := by
  have hab : uIcc a b ⊆ s := hs.uIcc_subset (hx ▸ x.2) (hy ▸ y.2)
  exact segValue_comp_eq_pathValue_map (c := id) hs.convex hF continuousOn_id
    (fun t ht => hab ht) P hx hy

/-- **The rule of Chasles** for the values on the segments of a curve that is continuous on an
interval containing `a`, `b` and `c`. -/
theorem segValue_mul_segValue (hs : s.OrdConnected) (hF : ContinuousOn F s) (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) :
    segValue φ η F a b * segValue φ η F b c = segValue φ η F a c := by
  have := hs.convex.contractibleSpace ⟨a, ha⟩
  let P : Path (⟨a, ha⟩ : ↥s) ⟨b, hb⟩ := PathConnectedSpace.somePath _ _
  let Q : Path (⟨b, hb⟩ : ↥s) ⟨c, hc⟩ := PathConnectedSpace.somePath _ _
  rw [segValue_eq_pathValue_map hs hF P rfl rfl, segValue_eq_pathValue_map hs hF Q rfl rfl,
    segValue_eq_pathValue_map hs hF (P.trans Q) rfl rfl, Path.map_trans, pathValue_trans]

/-- The value on a segment run backwards is the inverse of the value on the segment. -/
theorem segValue_symm (F : ℝ → S) (a b : ℝ) :
    segValue φ η F b a = (segValue φ η F a b)⁻¹ := by
  by_cases hF : ContinuousOn F (uIcc a b)
  · have h := segValue_mul_segValue (φ := φ) (η := η) ordConnected_uIcc hF
      (left_mem_uIcc (a := a) (b := b)) right_mem_uIcc left_mem_uIcc
    rw [segValue_self] at h
    exact eq_inv_of_mul_eq_one_right h
  · have hF' : ¬ ContinuousOn F (uIcc b a) := by rwa [uIcc_comm]
    rw [segValue, segValue, dif_neg hF, dif_neg hF', inv_one]

/-- **Reparametrisation.**  Let `F` be continuous on an interval `s`, and let `θ` be continuous
on the segment between `a` and `b` with values in `s` there.  The value on the segment from `a`
to `b` of `F ∘ θ` is the value on the segment from `θ a` to `θ b` of `F`. -/
theorem segValue_comp (hs : s.OrdConnected) (hF : ContinuousOn F s) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (uIcc a b)) (hm : MapsTo θ (uIcc a b) s) :
    segValue φ η (F ∘ θ) a b = segValue φ η F (θ a) (θ b) := by
  have hab : uIcc (θ a) (θ b) ⊆ s := hs.uIcc_subset (hm left_mem_uIcc) (hm right_mem_uIcc)
  exact segValue_comp_eq_of_convex (c₂ := id) hs.convex hF hθ continuousOn_id hm
    (fun t ht => hab ht) rfl rfl

/-- The values on the segments of a continuous periodic curve do not change when the segment is
moved by a period. -/
theorem segValue_add_period (hF : Continuous F) {T : ℝ} (hT : ∀ t, F (t + T) = F t) (a b : ℝ) :
    segValue φ η F (a + T) (b + T) = segValue φ η F a b := by
  have h := segValue_comp (φ := φ) (η := η) (a := a) (b := b) (s := univ) ordConnected_univ
    hF.continuousOn (θ := fun t => t + T) (by fun_prop) (mapsTo_univ _ _)
  rw [← h]
  exact segValue_congr fun t _ => hT t

/-- The value on a period of a continuous periodic curve does not depend on the starting
point. -/
theorem segValue_add_period_eq (hF : Continuous F) {T : ℝ} (hT : ∀ t, F (t + T) = F t) (a : ℝ) :
    segValue φ η F a (a + T) = segValue φ η F 0 T := by
  have hc := hF.continuousOn (s := univ)
  have h1 := segValue_mul_segValue (φ := φ) (η := η) ordConnected_univ hc (mem_univ a)
    (mem_univ (0 : ℝ)) (mem_univ T)
  have h2 := segValue_mul_segValue (φ := φ) (η := η) ordConnected_univ hc (mem_univ a)
    (mem_univ T) (mem_univ (a + T))
  have h3 := segValue_add_period (φ := φ) (η := η) hF hT 0 a
  rw [zero_add] at h3
  rw [← h2, ← h1, h3, segValue_symm F 0 a, mul_right_comm, inv_mul_cancel, one_mul]

end Line

section Square

variable {G : ℝ × ℝ → S} {a b c d : ℝ}

/-- **Square relation.**  Let `G` be continuous on the rectangle with corners `(a, c)` and
`(b, d)`.  The values on its lower and right edge multiply to the same element as the values on
its left and upper edge. -/
theorem segValue_square (hG : ContinuousOn G (uIcc a b ×ˢ uIcc c d)) :
    segValue φ η (fun t => G (t, c)) a b * segValue φ η (fun u => G (b, u)) c d =
      segValue φ η (fun u => G (a, u)) c d * segValue φ η (fun t => G (t, d)) a b := by
  have hbot : ContinuousOn (fun t => G (t, c)) (uIcc a b) :=
    hG.comp (by fun_prop) fun t ht => ⟨ht, left_mem_uIcc⟩
  have htop : ContinuousOn (fun t => G (t, d)) (uIcc a b) :=
    hG.comp (by fun_prop) fun t ht => ⟨ht, right_mem_uIcc⟩
  have hleft : ContinuousOn (fun u => G (a, u)) (uIcc c d) :=
    hG.comp (by fun_prop) fun t ht => ⟨left_mem_uIcc, ht⟩
  have hright : ContinuousOn (fun u => G (b, u)) (uIcc c d) :=
    hG.comp (by fun_prop) fun t ht => ⟨right_mem_uIcc, ht⟩
  let G' : C(I × I, S) :=
    ⟨fun p => G (a + (p.1 : ℝ) * (b - a), c + (p.2 : ℝ) * (d - c)),
      hG.comp_continuous (by fun_prop)
        fun p => ⟨add_mul_sub_mem_uIcc a b p.1, add_mul_sub_mem_uIcc c d p.2⟩⟩
  rw [segValue_eq hbot, segValue_eq htop, segValue_eq hleft, segValue_eq hright]
  refine pathValue_square φ η G' _ _ _ _ (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_)
  · change G (a + (s : ℝ) * (b - a), c) = G (a + (s : ℝ) * (b - a), c + ((0 : I) : ℝ) * (d - c))
    simp
  · change G (b, c + (s : ℝ) * (d - c)) = G (a + ((1 : I) : ℝ) * (b - a), c + (s : ℝ) * (d - c))
    simp
  · change G (a, c + (s : ℝ) * (d - c)) = G (a + ((0 : I) : ℝ) * (b - a), c + (s : ℝ) * (d - c))
    simp
  · change G (a + (s : ℝ) * (b - a), d) = G (a + (s : ℝ) * (b - a), c + ((1 : I) : ℝ) * (d - c))
    simp

/-- The value on a segment does not change in a family of curves with fixed end points. -/
theorem segValue_eq_of_homotopy (hG : ContinuousOn G (uIcc a b ×ˢ uIcc c d))
    (ha : ∀ u ∈ uIcc c d, G (a, u) = G (a, c)) (hb : ∀ u ∈ uIcc c d, G (b, u) = G (b, c)) :
    segValue φ η (fun t => G (t, c)) a b = segValue φ η (fun t => G (t, d)) a b := by
  have h := segValue_square (φ := φ) (η := η) hG
  have h1 : segValue φ η (fun u => G (b, u)) c d = 1 := by
    rw [segValue_congr (G := fun _ => G (b, c)) hb, ← segValue_self (φ := φ) (η := η)
      (fun _ => G (b, c)) c]
    exact segValue_comp_eq_of_convex (c₁ := fun _ => (0 : ℝ)) (c₂ := fun _ => (0 : ℝ))
      (g := fun _ => G (b, c)) convex_univ continuousOn_const continuousOn_const
      continuousOn_const (mapsTo_univ _ _) (mapsTo_univ _ _) rfl rfl
  have h2 : segValue φ η (fun u => G (a, u)) c d = 1 := by
    rw [segValue_congr (G := fun _ => G (a, c)) ha, ← segValue_self (φ := φ) (η := η)
      (fun _ => G (a, c)) c]
    exact segValue_comp_eq_of_convex (c₁ := fun _ => (0 : ℝ)) (c₂ := fun _ => (0 : ℝ))
      (g := fun _ => G (a, c)) convex_univ continuousOn_const continuousOn_const
      continuousOn_const (mapsTo_univ _ _) (mapsTo_univ _ _) rfl rfl
  rwa [h1, h2, mul_one, one_mul] at h

/-- The value on a closed curve does not change in a family of closed curves: if
`G (a, u) = G (b, u)` for all `u`, then the values on the segments from `a` to `b` of the curves
`G (·, c)` and `G (·, d)` are equal. -/
theorem segValue_eq_of_homotopy_loop (hG : ContinuousOn G (uIcc a b ×ˢ uIcc c d))
    (hab : ∀ u ∈ uIcc c d, G (a, u) = G (b, u)) :
    segValue φ η (fun t => G (t, c)) a b = segValue φ η (fun t => G (t, d)) a b := by
  have h := segValue_square (φ := φ) (η := η) hG
  rw [segValue_congr (F := fun u => G (a, u)) (G := fun u => G (b, u)) hab, mul_comm] at h
  exact mul_left_cancel h

end Square

/-- The value on the closed curve `t ↦ γ (exp (2πit))`, `0 ≤ t ≤ 1`, of a map `γ` of the circle
is the value of the homomorphism on every element of the fundamental group that represents
`γ`. -/
theorem segValue_circle (γ : C(Circle, S)) {g : FundamentalGroup S x₀}
    (hg : RepresentsLoop g γ) :
    segValue φ η (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) 0 1 = φ g := by
  have hc : ContinuousOn (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (uIcc 0 1) := by
    fun_prop
  rw [segValue_eq hc]
  have h1 : pathValue φ η (segPath (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) 0 1 hc) =
      pathValue φ η (circleLoop γ) :=
    pathValue_congr_fun φ η _ _ fun t => by
      change γ (Circle.exp (2 * Real.pi * (0 + (t : ℝ) * (1 - 0)))) =
        γ (Circle.exp (2 * Real.pi * t))
      simp
  rw [h1, pathValue]
  refine RepresentsLoop.map_eq φ ?_ hg
  have h2 := representsLoop_symm_circleClass (η (γ 1))
  have h3 : fromPath (Path.Homotopic.Quotient.mk
      ((η (γ 1)).trans ((circleLoop γ).trans (η (γ 1)).symm))) =
      (fundamentalGroupMulEquivOfPath (η (γ 1))).symm (circleClass γ) := by
    rw [MulEquiv.eq_symm_apply, fundamentalGroupMulEquivOfPath_eq_comp]
    have key : toArrow (fromPath (Path.Homotopic.Quotient.mk
        ((η (γ 1)).trans ((circleLoop γ).trans (η (γ 1)).symm)))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (η (γ 1))) ≫
          toArrow (circleClass γ) ≫
          Groupoid.inv
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (η (γ 1)))) := rfl
    rw [key]
    show _ = toArrow (circleClass γ)
    simp
  rw [h3]
  exact h2

end FundamentalGroup
