import Canon.Lemmas.Links2.Proofs.Hyperbolic.HalfSpace
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.RegularIdealTetrahedron

/-!
# The isosceles ideal tetrahedra

The proofs compute the volume of the open tetrahedron
`Canon.UpperHalfSpace3.isoscelesIdealTetrahedron θ` above the triangle with the vertices `-1` and
`exp (± 2θ i)`, and of the regular one, `Canon.UpperHalfSpace3.regularIdealTetrahedron`. These are
the interiors of official ideal tetrahedra, with these vertices and `∞`.

## Main results

* `Published2.Links.IdealTetrahedron.interior_isosceles`
* `Published2.Links.IdealTetrahedron.isoscelesIdealTetrahedron_eq_empty`
* `Published2.Links.IdealTetrahedron.interior_regular`
-/

noncomputable section

open Matrix Set Real Topology
open scoped OnePoint

namespace Published2.Links.IdealTetrahedron

open Canon.UpperHalfSpace3 (isoscelesIdealTetrahedron regularIdealTetrahedron)
open UpperHalfSpace (idealPointMatrix hermitianMatrix)
open HalfSpace (point)

variable {a b : ℝ}

/-- The vertices `∞`, `-1` and `a ± b i` of an isosceles ideal tetrahedron. -/
def isoscelesVertex (a b : ℝ) : Fin 4 → OnePoint ℂ :=
  ![∞, ((-1 : ℂ) : OnePoint ℂ), ((⟨a, b⟩ : ℂ) : OnePoint ℂ), ((⟨a, -b⟩ : ℂ) : OnePoint ℂ)]

/-- A combination of the null matrices of the vertices, when these lie on the unit circle. -/
theorem sum_isoscelesVertex (h : a * a + b * b = 1) (c : Fin 4 → ℝ) :
    ∑ i, c i • idealPointMatrix (isoscelesVertex a b i) =
      !![((c 0 + c 1 + c 2 + c 3 : ℝ) : ℂ), ⟨-c 1 + (c 2 + c 3) * a, (c 2 - c 3) * b⟩;
        ⟨-c 1 + (c 2 + c 3) * a, -((c 2 - c 3) * b)⟩, ((c 1 + c 2 + c 3 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, isoscelesVertex, idealPointMatrix, Complex.ext_iff,
      Complex.normSq_apply]
  · linear_combination (c 2 + c 3) * h
  all_goals exact ⟨by ring, by ring⟩

/-- The null matrices of the vertices are independent when the triangle is not degenerate. -/
theorem linearIndependent_isoscelesVertex (h : a * a + b * b = 1) (ha : -1 < a) (hb : b ≠ 0) :
    LinearIndependent ℝ fun i => idealPointMatrix (isoscelesVertex a b i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [sum_isoscelesVertex h] at hc
  have e0 : c 0 + c 1 + c 2 + c 3 = 0 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
  have e1 : -c 1 + (c 2 + c 3) * a = 0 := congrArg Complex.re (congrFun (congrFun hc 0) 1)
  have e2 : (c 2 - c 3) * b = 0 := congrArg Complex.im (congrFun (congrFun hc 0) 1)
  have e3 : c 1 + c 2 + c 3 = 0 := congrArg Complex.re (congrFun (congrFun hc 1) 1)
  have e4 : c 2 - c 3 = 0 := (mul_eq_zero.1 e2).resolve_right hb
  have e5 : c 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : c 1 * (1 + a) = 0)).resolve_right (by linarith)
    linear_combination a * e3 - e1
  intro i
  fin_cases i <;> simp <;> linarith

/-- The isosceles ideal tetrahedron with the vertices `∞`, `-1` and `a ± b i`. -/
def isoscelesTetrahedron (h : a * a + b * b = 1) (ha : -1 < a) (hb : b ≠ 0) :
    UpperHalfSpace.IdealTetrahedron where
  vertex := isoscelesVertex a b
  linearIndependent := linearIndependent_isoscelesVertex h ha hb

/-- The points of the isosceles ideal tetrahedron by the coefficients of their matrices. -/
theorem mem_isoscelesTetrahedron_iff_exists (h : a * a + b * b = 1) (ha : -1 < a) (hb : b ≠ 0)
    (p : UpperHalfSpace) : p ∈ (isoscelesTetrahedron h ha hb).toSet ↔ ∃ c : Fin 4 → ℝ,
      (∀ i, 0 ≤ c i) ∧ (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 2 = c 0 + c 1 + c 2 + c 3 ∧
        p.1 0 / p.1 2 = -c 1 + (c 2 + c 3) * a ∧ p.1 1 / p.1 2 = (c 2 - c 3) * b ∧
          1 / p.1 2 = c 1 + c 2 + c 3 := by
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [show (isoscelesTetrahedron h ha hb).vertex = isoscelesVertex a b from rfl,
    sum_isoscelesVertex h]
  constructor
  · intro hp
    exact ⟨congrArg Complex.re (congrFun (congrFun hp 0) 0),
      congrArg Complex.re (congrFun (congrFun hp 0) 1),
      congrArg Complex.im (congrFun (congrFun hp 0) 1),
      congrArg Complex.re (congrFun (congrFun hp 1) 1)⟩
  · rintro ⟨e0, e1, e2, e3⟩
    rw [hermitianMatrix, e0, e1, e2, e3]

/-- The points of the isosceles ideal tetrahedron are those above the unit sphere over the
triangle. -/
theorem mem_isoscelesTetrahedron_iff (h : a * a + b * b = 1) (ha : -1 < a) (hb : 0 < b)
    (p : UpperHalfSpace) : p ∈ (isoscelesTetrahedron h ha hb.ne').toSet ↔
      p.1 0 ≤ a ∧ |p.1 1| * (a + 1) ≤ (p.1 0 + 1) * b ∧ 1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
  have ht := p.height_pos
  rw [mem_isoscelesTetrahedron_iff_exists]
  generalize p.1 0 = x, p.1 1 = y, p.1 2 = t at ht ⊢
  constructor
  · rintro ⟨c, hc, e0, e1, e2, e3⟩
    rw [div_eq_iff ht.ne'] at e0 e1 e2 e3
    have h0 := mul_nonneg (hc 0) ht.le
    have h1 := mul_nonneg (hc 1) ht.le
    have h2 := mul_nonneg (hc 2) ht.le
    have h3 := mul_nonneg (hc 3) ht.le
    refine ⟨?_, ?_, by linarith⟩
    · have : 0 ≤ (c 1 * t) * (a + 1) := mul_nonneg h1 (by linarith)
      nlinarith
    · have hab : 0 ≤ (a + 1) * b := mul_nonneg (by linarith) hb.le
      rw [e2, show x + 1 = (c 2 + c 3) * t * (a + 1) by linear_combination e1 + e3]
      rcases abs_cases ((c 2 - c 3) * b * t) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4]
      · linarith [mul_nonneg h3 hab]
      · linarith [mul_nonneg h2 hab]
  · rintro ⟨h1, h2, h3⟩
    have ha' : 0 < a + 1 := by linarith
    obtain ⟨h4, h5⟩ := abs_le.1 ((le_div_iff₀ ha').2 h2)
    refine ⟨![(x ^ 2 + y ^ 2 + t ^ 2 - 1) / t, (a - x) / (a + 1) / t,
      ((x + 1) * b / (a + 1) + y) / (2 * b) / t, ((x + 1) * b / (a + 1) - y) / (2 * b) / t],
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact div_nonneg (by linarith) ht.le
      · exact div_nonneg (div_nonneg (by linarith) ha'.le) ht.le
      · exact div_nonneg (div_nonneg (by linarith) (by linarith)) ht.le
      · exact div_nonneg (div_nonneg (by linarith) (by linarith)) ht.le
    all_goals simp only [cons_val]
    all_goals field_simp
    all_goals ring

/-- A point from which a path leaves a set at once is no interior point of the set. -/
theorem notMem_interior_of_path {X : Type*} [TopologicalSpace X] {T : Set X} {q : X} (γ : ℝ → X)
    (hγ : Continuous γ) (h0 : γ 0 = q) (h : ∀ s > 0, γ s ∉ T) : q ∉ interior T := fun hq => by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ interior T :=
    (hγ.continuousAt.eventually_mem (isOpen_interior.mem_nhds (h0.symm ▸ hq))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact h s hs0 (interior_subset hs)

/-- The interior of the isosceles ideal tetrahedron. -/
theorem mem_interior_isoscelesTetrahedron_iff (h : a * a + b * b = 1) (ha : -1 < a) (hb : 0 < b)
    (q : Canon.UpperHalfSpace3) :
    q ∈ interior (point '' (isoscelesTetrahedron h ha hb.ne').toSet) ↔
      q.base.re < a ∧ |q.base.im| * (a + 1) < (q.base.re + 1) * b ∧
        1 < q.base.re ^ 2 + q.base.im ^ 2 + q.height ^ 2 := by
  have hT : point '' (isoscelesTetrahedron h ha hb.ne').toSet = {q | q.base.re ≤ a ∧
      |q.base.im| * (a + 1) ≤ (q.base.re + 1) * b ∧
        1 ≤ q.base.re ^ 2 + q.base.im ^ 2 + q.height ^ 2} := by
    ext q
    obtain ⟨p, rfl⟩ := point.surjective q
    rw [point.injective.mem_set_image, mem_isoscelesTetrahedron_iff h ha hb]
    rfl
  have hc : ∀ f : ℝ → ℂ, Continuous f → ∀ g : ℝ → ℝ, Continuous g → ∀ hg : ∀ s, 0 < g s,
      Continuous fun s => (⟨f s, g s, hg s⟩ : Canon.UpperHalfSpace3) := fun f hf g hg' hg => by
    refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    exacts [Complex.continuous_re.comp hf, Complex.continuous_im.comp hf, hg']
  constructor
  · intro hq
    obtain ⟨h1, h2, h3⟩ := hT.subset (interior_subset hq)
    refine ⟨h1.lt_of_ne fun e => notMem_interior_of_path
        (fun s => ⟨q.base + (s : ℝ), q.height, q.height_pos⟩) (hc _ (by fun_prop) _ (by fun_prop) _)
        (by simp) (fun s hs hm => ?_) hq,
      h2.lt_of_ne fun e => notMem_interior_of_path
        (fun s => ⟨q.base - (s : ℝ), q.height, q.height_pos⟩) (hc _ (by fun_prop) _ (by fun_prop) _)
        (by simp) (fun s hs hm => ?_) hq,
      h3.lt_of_ne fun e => notMem_interior_of_path
        (fun s => ⟨q.base, q.height * exp (-s), mul_pos q.height_pos (exp_pos _)⟩)
        (hc _ (by fun_prop) _ (by fun_prop) _) (by simp) (fun s hs hm => ?_) hq⟩
    · have := (hT.subset hm).1
      simp at this
      linarith
    · have := (hT.subset hm).2.1
      simp at this
      nlinarith
    · have h4 : 1 ≤ q.base.re ^ 2 + q.base.im ^ 2 + (q.height * exp (-s)) ^ 2 := (hT.subset hm).2.2
      have h5 : q.height * exp (-s) < q.height :=
        mul_lt_of_lt_one_right q.height_pos (exp_lt_one_iff.2 (neg_lt_zero.2 hs))
      nlinarith [mul_pos q.height_pos (exp_pos (-s)), q.height_pos]
  · intro hq
    have hr : Continuous fun q : Canon.UpperHalfSpace3 => q.base.re :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp Canon.UpperHalfSpace3.continuous_toEuclidean
    have hi : Continuous fun q : Canon.UpperHalfSpace3 => q.base.im :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp Canon.UpperHalfSpace3.continuous_toEuclidean
    have hh : Continuous fun q : Canon.UpperHalfSpace3 => q.height :=
      Canon.UpperHalfSpace3.continuous_height
    refine mem_interior.2 ⟨{q | q.base.re < a ∧ |q.base.im| * (a + 1) < (q.base.re + 1) * b ∧
        1 < q.base.re ^ 2 + q.base.im ^ 2 + q.height ^ 2},
      fun q hq => hT.superset ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩, ?_, hq⟩
    exact (isOpen_lt hr continuous_const).inter ((isOpen_lt (hi.abs.mul continuous_const)
      ((hr.add continuous_const).mul continuous_const)).inter
        (isOpen_lt continuous_const (((hr.pow 2).add (hi.pow 2)).add (hh.pow 2))))

/-- **Isosceles ideal tetrahedra**: for an angle `θ` with positive tangent the open tetrahedron of
the proofs is the interior of the official ideal tetrahedron with the vertices `∞`, `-1` and
`cos 2θ ± i sin 2θ`. -/
theorem interior_isosceles {θ : ℝ} (hθ : 0 < tan θ) :
    ∃ T : UpperHalfSpace.IdealTetrahedron, T.vertex = isoscelesVertex (cos (2 * θ)) (sin (2 * θ)) ∧
      interior (point '' T.toSet) = isoscelesIdealTetrahedron θ := by
  have h1 : cos (2 * θ) * cos (2 * θ) + sin (2 * θ) * sin (2 * θ) = 1 := by
    linarith [sin_sq_add_cos_sq (2 * θ)]
  have hc : cos θ ≠ 0 := fun h => by simp [tan_eq_sin_div_cos, h] at hθ
  have ha : -1 < cos (2 * θ) := by
    rw [cos_two_mul]
    linarith [sq_pos_of_ne_zero hc]
  have hs : sin (2 * θ) = tan θ * (cos (2 * θ) + 1) := by
    rw [tan_eq_sin_div_cos, sin_two_mul, cos_two_mul]
    field_simp
    ring
  have hb : 0 < sin (2 * θ) := hs ▸ mul_pos hθ (by linarith)
  refine ⟨isoscelesTetrahedron h1 ha hb.ne', rfl, ?_⟩
  ext q
  rw [mem_interior_isoscelesTetrahedron_iff h1 ha hb, hs, ← mul_assoc,
    mul_lt_mul_iff_left₀ (by linarith), abs_lt]
  refine ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  nlinarith [h.2.1.1, h.2.1.2]

/-- For the other angles the open tetrahedron of the proofs is empty. -/
theorem isoscelesIdealTetrahedron_eq_empty {θ : ℝ} (hθ : tan θ ≤ 0) :
    isoscelesIdealTetrahedron θ = ∅ :=
  eq_empty_of_forall_notMem fun q hq => by
    have h := mul_nonpos_of_nonpos_of_nonneg hθ (by linarith [hq.1.1] : 0 ≤ q.base.re + 1)
    linarith [hq.2.1.1, hq.2.1.2]

/-- **The regular ideal tetrahedron** of the proofs is the interior of the official ideal
tetrahedron with the vertices `∞`, `-1` and `1 / 2 ± i √3 / 2`. -/
theorem interior_regular :
    ∃ T : UpperHalfSpace.IdealTetrahedron, T.vertex = isoscelesVertex (1 / 2) (√3 / 2) ∧
      interior (point '' T.toSet) = regularIdealTetrahedron := by
  have h := interior_isosceles (θ := π / 6) (by rw [tan_pi_div_six]; positivity)
  rwa [show 2 * (π / 6) = π / 3 by ring, cos_pi_div_three, sin_pi_div_three,
    ← Canon.UpperHalfSpace3.regularIdealTetrahedron_eq] at h

end Published2.Links.IdealTetrahedron
