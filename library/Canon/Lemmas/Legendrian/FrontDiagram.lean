import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Legendrian.FrontBranches

/-!
# The diagram of a generic front

A Legendrian link of the standard contact space with a generic front has a plane diagram with the
same `x`-coordinate along every component, whose crossings are the double points of the front and
have their signs: at a crossing the branch with the smaller `y`, that is with the more negative
slope, passes over, and the crossing is positive when the two branches move the same way in `x`.

## Main results

* `Knot.Link.exists_frontDiagram`: the diagram of a generic front.
-/

open scoped Manifold ContDiff Topology
open Diagram (SameParam planeDet vertProj)
open Filter Set

noncomputable section

namespace Knot.Link

variable {n : ℕ}

/-- The curve `(x, z + ε x' y', -y)`. -/
def frontLift (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n) (ε : ℝ) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[L i t 0, L.frontHeight ε i t, -L i t 1]

/-- The lifted pushed front depends smoothly on `ε` and the parameter. -/
theorem contDiff_frontLift (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => L.frontLift q.1 i q.2 := by
  rw [contDiff_euclidean]
  intro c
  fin_cases c
  · exact (L.contDiff_apply i 0).comp contDiff_snd
  · exact ((L.contDiff_apply i 2).comp contDiff_snd).add (contDiff_fst.mul
      (((L.contDiff_deriv_apply i 0).comp contDiff_snd).mul
        ((L.contDiff_deriv_apply i 1).comp contDiff_snd)))
  · exact ((L.contDiff_apply i 1).comp contDiff_snd).neg

/-- The vertical projection of the lifted pushed front is the pushed front. -/
theorem vertProj_frontLift (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n) (ε : ℝ) (i : Fin n) (t : ℝ) :
    vertProj (L.frontLift ε i t) = L.frontPoint ε i t := by
  simp [vertProj, frontLift, frontPoint]

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
variable (hleg : ∀ i t, deriv (L i) t 2 = L i t 1 * deriv (L i) t 0)
variable (hcusp : ∀ i t, deriv (L i) t 0 = 0 → deriv (fun u => deriv (L i) u 0) t ≠ 0)
variable (hdouble : ∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ SameParam i j s t →
  deriv (L i) s 0 ≠ 0)
variable (htriple : ∀ i j k s t u, L i s 0 = L j t 0 → L i s 2 = L j t 2 → L j t 0 = L k u 0 →
  L j t 2 = L k u 2 → SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u)

include hleg

/-- The velocity of the lifted pushed front. -/
theorem hasDerivAt_frontLift (ε : ℝ) (i : Fin n) (t : ℝ) :
    deriv (L.frontLift ε i) t =
      !₂[deriv (L i) t 0, L.frontHeightDeriv ε i t, -deriv (L i) t 1] := by
  have hd : ContDiff ℝ ∞ (L.frontLift ε i) :=
    (L.contDiff_frontLift i).comp (f := fun u : ℝ => (ε, u)) (contDiff_const.prodMk contDiff_id)
  ext c
  rw [deriv_euclidean_apply (hd.differentiable (by simp) t)]
  fin_cases c
  · exact (L.hasDerivAt_apply i 0 t).deriv
  · exact (hasDerivAt_frontHeight hleg ε i t).deriv
  · exact (L.hasDerivAt_apply i 1 t).neg.deriv

include hcusp hdouble htriple

/-- **The diagram of a generic front.**  A Legendrian link with a generic front has a plane
diagram with its `x`-coordinates in which every crossing has `x' ≠ 0` on both branches, the over
branch leaves to the lower right, and the crossings correspond to the double points of the front,
with the same signs. -/
theorem exists_frontDiagram :
    ∃ (D : Diagram.PlaneDiagram n) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      D.IsDiagramOf L ∧ (∀ i t, D i t 0 = L i t 0) ∧
      (∀ i t, deriv (D i) t 0 = deriv (L i) t 0) ∧
      (∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        deriv (L i) s 0 ≠ 0 ∧ (D.IsOver i s →
          0 < deriv (L i) s 0 * deriv (L j) t 0 * planeDet (deriv (D i) s) (deriv (D j) t))) ∧
      BijOn f {p | ∃ i j s t, !₂[L i s 0, L i s 2] = p ∧ !₂[L j t 0, L j t 2] = p ∧
        ¬ SameParam i j s t} D.crossings ∧
      ∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ SameParam i j s t →
        D.localWrithe (f !₂[L i s 0, L i s 2]) =
          if 0 < deriv (L i) s 0 * deriv (L j) t 0 then 1 else -1 := by
  have hev := (eventually_frontDet_pos hleg hcusp hdouble).and
    ((eventually_sameParam_of_triple hleg hcusp htriple).and
      (eventually_exists_bijOn_frontDoublePoints hleg hcusp hdouble htriple))
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hε : ∀ u ∈ Icc (0 : ℝ) 1, u * (δ / 2) ∈ Metric.ball (0 : ℝ) δ ∧ 0 ≤ u * (δ / 2) := by
    intro u hu
    refine ⟨?_, mul_nonneg hu.1 (div_nonneg hδ.le zero_le_two)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> nlinarith [hu.1, hu.2]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      L.frontLift (u * (δ / 2)) i s = L.frontLift (u * (δ / 2)) j t → SameParam i j s t := by
    intro u hu i j s t h
    by_contra hne
    have h0 : L i s 0 = L j t 0 := by
      simpa [frontLift] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : L.frontHeight (u * (δ / 2)) i s = L.frontHeight (u * (δ / 2)) j t := by
      simpa [frontLift] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 : L i s 1 = L j t 1 := by
      simpa [frontLift] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have := (hgood _ (hε u hu).1).1 (hε u hu).2 i j s t hne h0 h1
    simp [h2] at this
  have hper : ∀ (e : ℝ) i, Function.Periodic (L.frontLift e i) (2 * Real.pi) := fun e i t => by
    simp [frontLift, L.periodic i t, L.periodic_frontHeight e i t]
  have hne : ∀ (e : ℝ) i t, deriv (L.frontLift e i) t ≠ 0 := by
    intro e i t h
    rw [hasDerivAt_frontLift hleg] at h
    have h0 : deriv (L i) t 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : deriv (L i) t 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    exact deriv_apply_one_ne_zero hleg h0 h1
  obtain ⟨ε, hεe⟩ : ∃ ε : ℝ, ε = 1 * (δ / 2) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hεe]; exact mul_pos zero_lt_one (div_pos hδ zero_lt_two)
  have hεball : ε ∈ Metric.ball (0 : ℝ) δ := hεe ▸ (hε 1 (by simp)).1
  obtain ⟨hdet, htri, hbij⟩ := hgood ε hεball
  obtain ⟨f, hf, hfsign⟩ := hbij hεpos.le
  obtain ⟨L', hL'⟩ : ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) n, ∀ i, L' i = L.frontLift ε i :=
    ⟨Knot.Link.ofContDiff (L.frontLift ε)
      (fun i => (L.contDiff_frontLift i).comp (f := fun u : ℝ => (ε, u))
        (contDiff_const.prodMk contDiff_id)) (hper ε) (hne ε)
      (fun i j s t h => hinj 1 (by simp) i j s t (hεe ▸ h)), fun _ => rfl⟩
  have hiso : L.IsotopicB L' := by
    refine (L.isotopic_mapEquiv_rotX (-(Real.pi / 2))).trans
      (isotopic_of_curveFamily _ L' (fun u i t => L.frontLift (u * (δ / 2)) i t) ?_
        (fun u _ i => hper _ i) (fun u _ i t => hne _ i t) hinj ?_ ?_)
    · exact fun i => (L.contDiff_frontLift i).comp
        (f := fun p : ℝ × ℝ => (p.1 * (δ / 2), p.2))
        ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
    · intro i t
      ext c
      fin_cases c <;> simp [frontLift]
    · intro i t
      rw [hL', hεe]
  have hproj : ∀ i t, vertProj (L' i t) = L.frontPoint ε i t := fun i t => by
    rw [hL', vertProj_frontLift]
  have hvel : ∀ i t, vertProj (deriv (L' i) t) =
      !₂[deriv (L i) t 0, L.frontHeightDeriv ε i t] := fun i t => by
    rw [hL', hasDerivAt_frontLift hleg]
    simp [vertProj]
  have hcross : ∀ i j s t, vertProj (L' i s) = vertProj (L' j t) → ¬ SameParam i j s t →
      0 < L.frontDet ε i j s t *
        (deriv (L i) s 0 * deriv (L j) t 0 * (L j t 1 - L i s 1)) := by
    intro i j s t h hsp
    rw [hproj, hproj, frontPoint_eq_iff] at h
    exact hdet hεpos.le i j s t hsp h.1 h.2
  obtain ⟨D, hDproj, hDapply⟩ : ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf L' ∧
      ∀ i, D i = fun t => vertProj (L' i t) := by
    refine ⟨Diagram.PlaneDiagram.ofLink L' (fun i t h => ?_) (fun i j s t h hsp => ?_)
      (fun i j k s t u h h' => ?_), Diagram.PlaneDiagram.isProjectionOf_ofLink _ _ _ _,
      fun _ => rfl⟩
    · rw [hvel] at h
      have h0 : deriv (L i) t 0 = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      exact frontHeightDeriv_ne_zero hleg hcusp hεpos.ne' h0
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)
    · have hpos := left_ne_zero_of_mul (hcross i j s t h hsp).ne'
      rw [hvel, hvel, LinearIndependent.pair_iff]
      intro a b hab
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
      simp at e0 e1
      unfold frontDet at hpos
      have ha : a * (deriv (L i) s 0 * L.frontHeightDeriv ε j t -
          L.frontHeightDeriv ε i s * deriv (L j) t 0) = 0 := by
        linear_combination L.frontHeightDeriv ε j t * e0 - deriv (L j) t 0 * e1
      have hb : b * (deriv (L i) s 0 * L.frontHeightDeriv ε j t -
          L.frontHeightDeriv ε i s * deriv (L j) t 0) = 0 := by
        linear_combination deriv (L i) s 0 * e1 - L.frontHeightDeriv ε i s * e0
      exact ⟨(mul_eq_zero.1 ha).resolve_right hpos, (mul_eq_zero.1 hb).resolve_right hpos⟩
    · rw [hproj, hproj, frontPoint_eq_iff] at h h'
      exact htri hεpos.le i j k s t u h.1 h.2 h'.1 h'.2
  have hDv : ∀ i t, deriv (D i) t = !₂[deriv (L i) t 0, L.frontHeightDeriv ε i t] := fun i t => by
    rw [hDapply, Diagram.deriv_vertProj_comp ((L'.contDiff i).differentiable (by simp) t), hvel]
  have hover : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D.IsOver i s ↔ L i s 1 < L j t 1) := by
    intro i j s t h hsp
    rw [hDproj.2 i j s t h hsp, hL', hL']
    simp [frontLift]
  have hsign : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      0 < planeDet (deriv (D i) s) (deriv (D j) t) *
        (deriv (L i) s 0 * deriv (L j) t 0 * (L j t 1 - L i s 1)) := by
    intro i j s t h hsp
    have := hcross i j s t (by simpa [hDapply] using h) hsp
    simpa [hDv, planeDet, frontDet] using this
  have hC : D.crossings = L.frontDoublePoints ε := by
    ext p
    simp [Diagram.PlaneDiagram.crossings, frontDoublePoints, hDapply, hproj]
  have hS : {p | ∃ i j s t, !₂[L i s 0, L i s 2] = p ∧ !₂[L j t 0, L j t 2] = p ∧
      ¬ SameParam i j s t} = L.frontDoublePoints 0 := by
    simp [frontDoublePoints, frontPoint]
  refine ⟨D, f, ⟨L', hiso, hDproj⟩, fun i t => ?_, fun i t => by rw [hDv]; simp,
    fun i j s t h hsp => ?_, by rw [hC, hS]; exact hf, fun i j s t hx hz hsp => ?_⟩
  · rw [hDapply]
    simp only [hproj]
    simp [frontPoint]
  · have h1 := hsign i j s t h hsp
    refine ⟨fun h0 => by simp [h0] at h1, fun ho => ?_⟩
    have hy := sub_pos.2 ((hover i j s t h hsp).1 ho)
    refine pos_of_mul_pos_left (b := L j t 1 - L i s 1) ?_ hy.le
    linarith
  · obtain ⟨I, J, S, T, S', T', hS, hT, hST, hS', hT', hST', hsx, hsy⟩ :=
      hfsign !₂[L i s 0, L i s 2] ⟨i, j, s, t, by simp [frontPoint],
        by simp [frontPoint, hx, hz], hsp⟩
    have hI : L.frontPoint 0 I S = L.frontPoint 0 i s := by rw [hS]; simp [frontPoint]
    have hJ : L.frontPoint 0 J T = L.frontPoint 0 i s := by rw [hT]; simp [frontPoint]
    -- the horizontal directions of the two branches at the double point of the front
    have hval : ∀ (k l : Fin n) (u v : ℝ), SameParam k l u v →
        deriv (L k) u 0 = deriv (L l) v 0 := by
      rintro k l u v ⟨rfl, m, hm⟩
      rw [show u = v + m * (2 * Real.pi) from le_antisymm (sub_le_iff_le_add'.1 hm.le)
          (le_sub_iff_add_le'.1 hm.ge),
        show deriv (L k) (v + m * (2 * Real.pi)) = deriv (L k) v from
          (L.periodic_deriv k).int_mul m v]
    have hprod : deriv (L I) S 0 * deriv (L J) T 0 = deriv (L i) s 0 * deriv (L j) t 0 := by
      obtain ⟨a1, a2⟩ := L.frontPoint_zero_eq_iff.1 hI
      obtain ⟨b1, b2⟩ := L.frontPoint_zero_eq_iff.1 hJ
      rcases htriple I i j S s t a1 a2 hx hz with h | h | h
      · rcases htriple J i j T s t b1 b2 hx hz with h' | h' | h'
        · exact absurd (h.trans h'.symm) hST
        · exact absurd h' hsp
        · rw [hval _ _ _ _ h, hval _ _ _ _ h']
      · exact absurd h hsp
      · rcases htriple J i j T s t b1 b2 hx hz with h' | h' | h'
        · rw [hval _ _ _ _ h, hval _ _ _ _ h', mul_comm]
        · exact absurd h' hsp
        · exact absurd (h.trans h'.symm) hST
    rw [hprod] at hsx
    have hD1 : D I S' = f !₂[L i s 0, L i s 2] := by rw [hDapply]; simpa [hproj] using hS'
    have hD2 : D J T' = f !₂[L i s 0, L i s 2] := by rw [hDapply]; simpa [hproj] using hT'
    rw [← hD1]
    have he := hD1.trans hD2.symm
    have h1 := hsign I J S' T' he hST'
    have h2 := hsign J I T' S' he.symm fun h => hST' h.symm
    by_cases ho : D.IsOver I S'
    · rw [D.localWrithe_of_over he hST' ho]
      have hy := sub_pos.2 ((hover I J S' T' he hST').1 ho)
      have h3 : 0 < planeDet (deriv (D I) S') (deriv (D J) T') *
          (deriv (L I) S' 0 * deriv (L J) T' 0) :=
        pos_of_mul_pos_left (b := L J T' 1 - L I S' 1) (by linarith) hy.le
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · exact pos_of_mul_pos_left (b := deriv (L I) S' 0 * deriv (L J) T' 0) hsx
          (pos_of_mul_pos_right h3 h.le).le
      · exact pos_of_mul_pos_left (b := deriv (L I) S' 0 * deriv (L J) T' 0) h3
          (pos_of_mul_pos_right hsx h.le).le
    · have ho' : D.IsOver J T' := by
        by_contra h'
        exact ho ((D.isOver_xor he hST').2 h')
      rw [he, D.localWrithe_of_over he.symm (fun h => hST' h.symm) ho']
      have hy := sub_pos.2 ((hover J I T' S' he.symm fun h => hST' h.symm).1 ho')
      have h3 : 0 < planeDet (deriv (D J) T') (deriv (D I) S') *
          (deriv (L I) S' 0 * deriv (L J) T' 0) :=
        pos_of_mul_pos_left (b := L I S' 1 - L J T' 1) (by linarith) hy.le
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · exact pos_of_mul_pos_left (b := deriv (L I) S' 0 * deriv (L J) T' 0) hsx
          (pos_of_mul_pos_right h3 h.le).le
      · exact pos_of_mul_pos_left (b := deriv (L I) S' 0 * deriv (L J) T' 0) h3
          (pos_of_mul_pos_right hsx h.le).le

end Knot.Link
