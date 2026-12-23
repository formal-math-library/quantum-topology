/-
The non-bounding circle and the stabilised unit circle lie in one component.
-/
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.StabilisedCircle

/-!
# The non-bounding circle is a stabilised circle

The non-bounding circle with its framing of dimension 3 is an annulus of the plane, times a line,
with the framing that is invariant under rotations.  The annulus turns over in space and becomes the
cylinder over the unit circle, with the framing by the speed along the circle and the directions of
the other factors.  The intervals move from one position around the annulus to the other.

## Main results

* `FurtherProofs.TVRT.π₀_mk_nonBoundingCircle`: the two framed circles lie in one path component
  of the 1-morphisms.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherBord HigherBord.Torus
open HigherFusion
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TVRT

/-- The graph of the turning annulus at a parameter. -/
theorem mem_graph_turnModel_iff {k : Fin 3 → ℕ} (I : ∀ i : Fin 3, IntSimplex (k i) 0) {p : ℝ}
    (hp : ∀ _ : Fin (0 + 1) → ℝ, p ∈ Icc (0 : ℝ) 1) (z : GraphInf (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0) :
    z ∈ turnModel.graph I (fun _ => p) hp ↔ ∃ v u : RoundSpace (ℝ × ℝ),
      v.1 0 0 ^ 2 + v.1 0 1 ^ 2 = 1 ∧ v.1 0 0 * u.1 0 0 + v.1 0 1 * u.1 0 1 = 0 ∧
        ((turnMap (v, p)).2, ExtSimplex.vertex 0) ∈ boxFamily I ∧
          z = (((extendZero 2 (turnMap (v, p)).1, (turnMap (v, p)).2, ExtSimplex.vertex 0),
            (extendZero 2 (turnDeriv v u p).1, (turnDeriv v u p).2)),
              ⟨PUnit.unit, WithLp.toLp 2 ![v.1 0 1 * u.1 0 0 - v.1 0 0 * u.1 0 1,
                128 * Real.exp (2 * v.2.1) * u.2.1, u.2.2]⟩) := by
  have key : ∀ v u : RoundSpace (ℝ × ℝ),
      fderiv ℝ (fun w => turnModel.map (w, p)) v u = turnDeriv v u p :=
    fun v u => fderiv_turnMap v u p
  constructor
  · rintro ⟨v, s, u, hs, rfl⟩
    rw [ExtSimplex.eq_vertex_zero s] at hs ⊢
    refine ⟨v, u, mem_roundSet.1 v.2, (mem_tangentSpace_roundSet v.2).1 u.2, hs, ?_⟩
    rw [key]
    rfl
  · rintro ⟨v, u, hv, hu, hs, rfl⟩
    refine ⟨⟨v, mem_roundSet.2 hv⟩, ExtSimplex.vertex 0,
      ⟨u, (mem_tangentSpace_roundSet (mem_roundSet.2 hv)).2 hu⟩, hs, ?_⟩
    rw [key]
    rfl

/-- A point of the plane on the first axis, as a point of the line. -/
theorem extendZero_two (x : ℝ) : extendZero 2 ![x, 0] = extendZero 1 fun _ => x := by
  funext i
  rcases i with _ | _ | i
  · simp [extendZero]
  · simp [extendZero]
  · simp [extendZero]

/-- The points of the tuple lie over its box. -/
theorem mem_box_of_mem_graph {X F : Type} {E : X → Type} {n d m l : ℕ} {k : Fin d → ℕ}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] (p : StableStrTuple F E n d m k l) {β : Fin m}
    {z : GraphInf F E d l} (hz : z ∈ p.1.2 β) : z.1.1.2 ∈ boxFamily p.1.1 := by
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := h β
  rw [← hG] at hz
  obtain ⟨q, rfl⟩ := hz
  rw [← hI]
  exact σ.subset_box _ q.2.1

/-- At the parameter `1` the turning annulus is the circle times a plane. -/
theorem graph_turnModel_one (h : ∀ _ : Fin (0 + 1) → ℝ, (1 : ℝ) ∈ Icc (0 : ℝ) 1) :
    turnModel.graph lieCircle.1.1 (fun _ => 1) h = lieCircle.1.2 0 := by
  have hR : ∀ v, turnRadius v 1 = 1 := fun v => by simp [turnRadius]
  have hmap : ∀ v : RoundSpace (ℝ × ℝ), turnMap (v, 1) =
      (![-v.1 0 0, 0], ![v.1 0 1, 64 * Real.exp (2 * v.2.1) - 1 / 2, v.2.2]) := fun v => by
    simp [turnMap, hR]
  have hder : ∀ v u : RoundSpace (ℝ × ℝ), turnDeriv v u 1 =
      (![-u.1 0 0, 0], ![u.1 0 1, 128 * Real.exp (2 * v.2.1) * u.2.1, u.2.2]) := fun v u => by
    simp [turnDeriv, hR]
  ext z
  rw [mem_graph_turnModel_iff, mem_lieCircle_iff]
  constructor
  · rintro ⟨v, u, hv, hu, hbox, rfl⟩
    rw [hmap] at hbox
    obtain ⟨-, h1, h1', h2, h2'⟩ := intervals_lieCircle (ExtSimplex.vertex 0)
    have k1 := hbox 1
    have k2 := hbox 2
    rw [h1, h1'] at k1
    rw [h2, h2'] at k2
    refine ⟨-v.1 0 0, v.1 0 1, -u.1 0 0, u.1 0 1, by linear_combination hv,
      by linear_combination hu, 64 * Real.exp (2 * v.2.1) - 1 / 2, k1, v.2.2, k2,
      128 * Real.exp (2 * v.2.1) * u.2.1, u.2.2, ?_⟩
    rw [hmap, hder, extendZero_two, extendZero_two]
    refine Prod.ext rfl (congrArg (fun w => (⟨PUnit.unit, WithLp.toLp 2 ![w,
      128 * Real.exp (2 * v.2.1) * u.2.1, u.2.2]⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ?_)
    ring
  · rintro ⟨x, t, x', t', hx, hx', t₁, ht₁, t₂, ht₂, τ₁, τ₂, rfl⟩
    have hpos : 0 < (t₁ + 1 / 2) / 64 := by
      have := ht₁.1
      positivity
    have hexp : 64 * Real.exp (2 * (Real.log ((t₁ + 1 / 2) / 64) / 2)) = t₁ + 1 / 2 := by
      rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hpos]
      ring
    let v : RoundSpace (ℝ × ℝ) := (fun _ => ![-x, t], (Real.log ((t₁ + 1 / 2) / 64) / 2, t₂))
    let u : RoundSpace (ℝ × ℝ) := (fun _ => ![-x', t'], (τ₁ / (128 * Real.exp (2 * v.2.1)), τ₂))
    have hτ : 128 * Real.exp (2 * v.2.1) * u.2.1 = τ₁ := mul_div_cancel₀ _ (by positivity)
    have e : turnMap (v, 1) = (![x, 0], ![t, t₁, t₂]) := by
      rw [hmap]
      refine Prod.ext (congrArg (fun w => ![w, 0]) (neg_neg x))
        (congrArg (fun w => ![t, w, t₂]) ?_)
      show 64 * Real.exp (2 * (Real.log ((t₁ + 1 / 2) / 64) / 2)) - 1 / 2 = t₁
      rw [hexp]
      ring
    have e' : turnDeriv v u 1 = (![x', 0], ![t', τ₁, τ₂]) := by
      rw [hder, hτ]
      exact Prod.ext (congrArg (fun w => ![w, 0]) (neg_neg x')) rfl
    refine ⟨v, u, ?_, ?_, ?_, ?_⟩
    · show (-x) ^ 2 + t ^ 2 = 1
      linear_combination hx
    · show -x * -x' + t * t' = 0
      linear_combination hx'
    · rw [e]
      exact mem_box_of_mem_graph lieCircle (β := 0)
        ((mem_lieCircle_iff _).2 ⟨x, t, x', t', hx, hx', t₁, ht₁, t₂, ht₂, τ₁, τ₂, rfl⟩)
    · rw [e, e', hτ, extendZero_two, extendZero_two]
      refine Prod.ext rfl (congrArg (fun w => (⟨PUnit.unit, WithLp.toLp 2 ![w, τ₁, τ₂]⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ?_)
      show x * t' - t * x' = t * -x' - -x * t'
      ring

/-- A tangent vector of a circle of radius `r`, in the coordinates of the unit circle. -/
theorem scaled_tangent {x y x' y' s r : ℝ} (hr : r ≠ 0)
    (h : x * x' + y * y' = (x ^ 2 + y ^ 2) * s) :
    x / r * (x' / r - s * (x / r)) + y / r * (y' / r - s * (y / r)) = 0 := by
  field_simp
  linear_combination h

/-- The angular speed on a circle of radius `r`, in the coordinates of the unit circle. -/
theorem scaled_speed {x y x' y' s r : ℝ} (hr : r ≠ 0) :
    (y * x' - x * y') / r ^ 2 =
      y / r * (x' / r - s * (x / r)) - x / r * (y' / r - s * (y / r)) := by
  field_simp
  ring

/-- The annulus with the Lie framing is the graph of the non-bounding circle. -/
theorem graph_turnModel_zero (h : ∀ _ : Fin (0 + 1) → ℝ, (0 : ℝ) ∈ Icc (0 : ℝ) 1) :
    turnModel.graph circleIntervals (fun _ => 0) h = nonBoundingCircle.1.2 0 := by
  have hR : ∀ v, turnRadius v 0 = Real.exp v.2.1 := fun v => by simp [turnRadius]
  have hmap : ∀ v : RoundSpace (ℝ × ℝ), turnMap (v, 0) = (![Real.exp v.2.1 * v.1 0 0, 0],
      ![1 / 2 + Real.exp v.2.1 * v.1 0 1, 64 * Real.exp (2 * v.2.1) - 1 / 2, v.2.2]) := fun v => by
    simp [turnMap, hR]
  have hder : ∀ v u : RoundSpace (ℝ × ℝ), turnDeriv v u 0 =
      (![Real.exp v.2.1 * (u.2.1 * v.1 0 0 + u.1 0 0), 0],
        ![Real.exp v.2.1 * (u.2.1 * v.1 0 1 + u.1 0 1), 128 * Real.exp (2 * v.2.1) * u.2.1,
          u.2.2]) := fun v u => by
    simp [turnDeriv, hR, mul_add, mul_assoc]
  have hsq : ∀ σ : ℝ, Real.exp (2 * σ) = Real.exp σ ^ 2 := fun σ => by
    rw [← Real.exp_nat_mul]
    norm_num
  ext z
  refine (mem_graph_turnModel_iff circleIntervals h z).trans (Iff.trans ?_
    (mem_graphInf_planarStrSimplex isGraphBordism_circle (fun x => lieForm (x.1.1 0, x.1.2.1 0))
      (fun x _ hu h => eq_zero_of_lieForm x.2 hu h) continuous_lieForm z).symm)
  constructor
  · rintro ⟨v, u, hv, hu, hbox, rfl⟩
    rw [hmap] at hbox
    have hρ := Real.exp_pos v.2.1
    let x : HigherBord.Total 1 3 0 := (fun _ => Real.exp v.2.1 * v.1 0 0,
      ![1 / 2 + Real.exp v.2.1 * v.1 0 1, 64 * Real.exp (2 * v.2.1) - 1 / 2, v.2.2],
        ExtSimplex.vertex 0)
    refine ⟨x, (fun _ => Real.exp v.2.1 * (u.2.1 * v.1 0 0 + u.1 0 0),
      ![Real.exp v.2.1 * (u.2.1 * v.1 0 1 + u.1 0 1), 128 * Real.exp (2 * v.2.1) * u.2.1, u.2.2]),
        ⟨?_, hbox⟩, ?_, ?_⟩
    · show 64 * ((Real.exp v.2.1 * v.1 0 0) ^ 2 +
        (1 / 2 + Real.exp v.2.1 * v.1 0 1 - 1 / 2) ^ 2) - 1 / 2 = 64 * Real.exp (2 * v.2.1) - 1 / 2
      rw [hsq]
      linear_combination 64 * Real.exp v.2.1 ^ 2 * hv
    · rw [fderiv_circleHeight]
      show 128 * (Real.exp v.2.1 * v.1 0 0 * (Real.exp v.2.1 * (u.2.1 * v.1 0 0 + u.1 0 0)) +
        (1 / 2 + Real.exp v.2.1 * v.1 0 1 - 1 / 2) *
          (Real.exp v.2.1 * (u.2.1 * v.1 0 1 + u.1 0 1))) = 128 * Real.exp (2 * v.2.1) * u.2.1
      rw [hsq]
      linear_combination 128 * Real.exp v.2.1 ^ 2 * (u.2.1 * hv + hu)
    · rw [hmap, hder, extendZero_two, extendZero_two]
      refine Prod.ext rfl (congrArg (fun w => (⟨PUnit.unit, WithLp.toLp 2 ![w,
        128 * Real.exp (2 * v.2.1) * u.2.1, u.2.2]⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ?_)
      show v.1 0 1 * u.1 0 0 - v.1 0 0 * u.1 0 1 =
        ((1 / 2 + Real.exp v.2.1 * v.1 0 1 - 1 / 2) *
          (Real.exp v.2.1 * (u.2.1 * v.1 0 0 + u.1 0 0)) - Real.exp v.2.1 * v.1 0 0 *
            (Real.exp v.2.1 * (u.2.1 * v.1 0 1 + u.1 0 1))) /
          ((Real.exp v.2.1 * v.1 0 0) ^ 2 + (1 / 2 + Real.exp v.2.1 * v.1 0 1 - 1 / 2) ^ 2)
      have e : (Real.exp v.2.1 * v.1 0 0) ^ 2 + (1 / 2 + Real.exp v.2.1 * v.1 0 1 - 1 / 2) ^ 2 =
          Real.exp v.2.1 ^ 2 := by linear_combination Real.exp v.2.1 ^ 2 * hv
      rw [e, eq_div_iff (by positivity)]
      ring
  · rintro ⟨x, u, hx, hu, rfl⟩
    rw [fderiv_circleHeight] at hu
    change 128 * (x.1 0 * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0) = u.2 1 at hu
    have hh : 64 * (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) - 1 / 2 = x.2.1 1 := hx.1
    have hq : 0 < x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 :=
      lt_of_le_of_ne (by positivity) (radius_ne_zero hx).symm
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, Real.exp σ ^ 2 = x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 :=
      ⟨Real.log (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) / 2, by
        rw [← hsq, mul_div_cancel₀ _ two_ne_zero, Real.exp_log hq]⟩
    have hρ := Real.exp_pos σ
    let v : RoundSpace (ℝ × ℝ) :=
      (fun _ => ![x.1 0 / Real.exp σ, (x.2.1 0 - 1 / 2) / Real.exp σ], (σ, x.2.1 2))
    let s : ℝ := u.2 1 / (128 * Real.exp (2 * σ))
    let w : RoundSpace (ℝ × ℝ) := (fun _ => ![u.1 0 / Real.exp σ - s * (x.1 0 / Real.exp σ),
      u.2 0 / Real.exp σ - s * ((x.2.1 0 - 1 / 2) / Real.exp σ)], (s, u.2 2))
    have hs : 128 * Real.exp (2 * σ) * s = u.2 1 := mul_div_cancel₀ _ (by positivity)
    have e : turnMap (v, 0) = (![x.1 0, 0], x.2.1) := by
      rw [hmap]
      refine Prod.ext (congrArg (fun y => ![y, 0]) (mul_div_cancel₀ _ hρ.ne')) (funext fun i => ?_)
      fin_cases i
      · show 1 / 2 + Real.exp σ * ((x.2.1 0 - 1 / 2) / Real.exp σ) = x.2.1 0
        rw [mul_div_cancel₀ _ hρ.ne']
        ring
      · show 64 * Real.exp (2 * σ) - 1 / 2 = x.2.1 1
        rw [hsq, hσ, hh]
      · rfl
    have e' : turnDeriv v w 0 = (![u.1 0, 0], u.2) := by
      rw [hder]
      refine Prod.ext (congrArg (fun y => ![y, 0]) ?_) (funext fun i => ?_)
      · show Real.exp σ * (s * (x.1 0 / Real.exp σ) +
          (u.1 0 / Real.exp σ - s * (x.1 0 / Real.exp σ))) = u.1 0
        rw [add_sub_cancel, mul_div_cancel₀ _ hρ.ne']
      · fin_cases i
        · show Real.exp σ * (s * ((x.2.1 0 - 1 / 2) / Real.exp σ) +
            (u.2 0 / Real.exp σ - s * ((x.2.1 0 - 1 / 2) / Real.exp σ))) = u.2 0
          rw [add_sub_cancel, mul_div_cancel₀ _ hρ.ne']
        · exact hs
        · rfl
    refine ⟨v, w, ?_, ?_, ?_, ?_⟩
    · show (x.1 0 / Real.exp σ) ^ 2 + ((x.2.1 0 - 1 / 2) / Real.exp σ) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, hσ, div_self hq.ne']
    · show x.1 0 / Real.exp σ * (u.1 0 / Real.exp σ - s * (x.1 0 / Real.exp σ)) +
        (x.2.1 0 - 1 / 2) / Real.exp σ *
          (u.2 0 / Real.exp σ - s * ((x.2.1 0 - 1 / 2) / Real.exp σ)) = 0
      refine scaled_tangent hρ.ne' ?_
      rw [← hσ, ← hsq]
      linear_combination hu / 128 - hs / 128
    · rw [e, ← ExtSimplex.eq_vertex_zero x.2.2]
      exact hx.2
    · rw [e, e', extendZero_two, extendZero_two]
      refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext rfl (ExtSimplex.eq_vertex_zero _)))
        (Prod.ext ?_ rfl)) ?_
      · exact congrArg (extendZero 1) (funext fun i => congrArg x.1 (Subsingleton.elim i 0))
      · exact congrArg (extendZero 1) (funext fun i => congrArg u.1 (Subsingleton.elim i 0))
      · refine congrArg (fun y => (⟨PUnit.unit, WithLp.toLp 2 y⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) (funext fun i => ?_)
        fin_cases i
        · show ((x.2.1 0 - 1 / 2) * u.1 0 - x.1 0 * u.2 0) /
            (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) = (x.2.1 0 - 1 / 2) / Real.exp σ *
              (u.1 0 / Real.exp σ - s * (x.1 0 / Real.exp σ)) - x.1 0 / Real.exp σ *
                (u.2 0 / Real.exp σ - s * ((x.2.1 0 - 1 / 2) / Real.exp σ))
          rw [← hσ]
          exact scaled_speed hρ.ne'
        · exact hs.symm
        · rfl

/-- The first interval of the circle times a plane is below the circle and the second above. -/
theorem intervals_lieCircle_zero (s : ExtSimplex 0) :
    (lieCircle.1.1 0).b 0 s = -2 ∧ (lieCircle.1.1 0).a (Fin.last _) s = 2 := by
  rw [ExtSimplex.eq_vertex_zero s]
  have hmem : ∀ t : ℝ, t ^ 2 = 1 → (lieCircle.1.1 0).a 0 (ExtSimplex.vertex 0) < t ∧
      t < (lieCircle.1.1 0).b (Fin.last _) (ExtSimplex.vertex 0) := fun t ht =>
    mem_box_of_mem_graph lieCircle (β := 0) ((mem_lieCircle_iff _).2 ⟨0, t, 0, 0,
      by linear_combination ht, by ring, 1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2,
      ⟨by norm_num, by norm_num⟩, 0, 0, rfl⟩) 0
  obtain ⟨h, -⟩ := intervals_lieCircle (ExtSimplex.vertex 0)
  constructor
  · exact (h 0).resolve_right fun h0 => by linarith [(hmem 1 (by norm_num)).1]
  · exact (h (Fin.last _)).resolve_left fun h0 => by linarith [(hmem (-1) (by norm_num)).2]

/-- **The non-bounding circle is the circle times a plane**: the two lie in one component of the
1-morphisms of the framed bordisms. -/
theorem π₀_mk_nonBoundingCircle : SSet.π₀.mk nonBoundingCircle = SSet.π₀.mk lieCircle := by
  have h0 : ∀ _ : Fin (0 + 1) → ℝ, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have h1 : ∀ _ : Fin (0 + 1) → ℝ, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have around : ∀ {l : ℕ} {I : ∀ i : Fin 3, IntSimplex (arrowLevel i).len l}
      {μ : (Fin (l + 1) → ℝ) → ℝ}, (∀ s : ExtSimplex l,
        (I 0).b 0 s = (1 - μ s.1) / 4 - 2 * μ s.1 ∧
          (I 0).a (Fin.last _) s = (1 - μ s.1) * (3 / 4) + 2 * μ s.1 ∧
        (I 1).a 0 s = 0 ∧ (I 1).b (Fin.last _) s = 1 ∧ (I 2).a 0 s = 0 ∧
          (I 2).b (Fin.last _) s = 1) → IsAround I μ := fun {l I μ} h s => by
    obtain ⟨h₁, h₂, h₃⟩ := h s
    refine ⟨fun j => ?_, h₃⟩
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    · exact Or.inl h₁
    · exact Or.inr h₂
  have e₀ : nonBoundingCircle = turnModel.single circleIntervals (fun _ => 0) contDiff_const h0
      (fits_turnModel h0 (around fun s => by
        refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
        · show (1 : ℝ) / 4 = _
          norm_num
        · show (3 : ℝ) / 4 = _
          norm_num)) :=
    Subtype.ext (Prod.ext rfl (funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (graph_turnModel_zero h0).symm))
  have e₁ : lieCircle = turnModel.single lieCircle.1.1 (fun _ => 1) contDiff_const h1
      (fits_turnModel h1 (around fun s => by
        obtain ⟨k₁, k₂⟩ := intervals_lieCircle_zero s
        exact ⟨k₁.trans (by norm_num), k₂.trans (by norm_num), (intervals_lieCircle s).2⟩)) :=
    Subtype.ext (Prod.ext rfl (funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (graph_turnModel_one h1).symm))
  rw [e₀, e₁]
  refine turnModel.π₀_mk_single_eq (fits_turnModel Model.stepParam_mem (around fun s => ?_)) _ _
    h0 h1
  obtain ⟨k₁, k₂⟩ := intervals_lieCircle_zero (ExtSimplex.vertex 0)
  obtain ⟨-, k₃, k₄, k₅, k₆⟩ := intervals_lieCircle (ExtSimplex.vertex 0)
  let φ := Real.smoothTransition (s.1 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (1 - φ) * (1 / 4) + φ * (lieCircle.1.1 0).b 0 (ExtSimplex.vertex 0) =
      (1 - φ) / 4 - 2 * φ
    rw [k₁]
    ring
  · show (1 - φ) * (3 / 4) + φ * (lieCircle.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0) =
      (1 - φ) * (3 / 4) + 2 * φ
    rw [k₂]
    ring
  · show (1 - φ) * 0 + φ * (lieCircle.1.1 1).a 0 (ExtSimplex.vertex 0) = 0
    rw [k₃]
    ring
  · show (1 - φ) * 1 + φ * (lieCircle.1.1 1).b (Fin.last _) (ExtSimplex.vertex 0) = 1
    rw [k₄]
    ring
  · show (1 - φ) * 0 + φ * (lieCircle.1.1 2).a 0 (ExtSimplex.vertex 0) = 0
    rw [k₅]
    ring
  · show (1 - φ) * 1 + φ * (lieCircle.1.1 2).b (Fin.last _) (ExtSimplex.vertex 0) = 1
    rw [k₆]
    ring

end FurtherProofs.TVRT
