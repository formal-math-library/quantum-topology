import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Choice
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Links2.CrossingDisc
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.Basic
import Canon.Published2.DescendingTangle

/-!
# Descending diagrams and crossing circles

The proofs on branched coverings use a structure that consists of a descending diagram, given by
closed curves in `ℂ × ℝ`, and of small ellipses around the two strands of some of its crossings.
Officially, a link has a plane diagram and crossing circles, and it is totally descending if its
strands, each from its base point, meet every crossing first on the upper branch.  The structure of
the proofs is the special case where every base point is the point of its component that is furthest
to the right.  It counts the components from below, while officially the first component is the
uppermost one.

## Main results

* `Published2.Links.BranchedCover.exists_isProjectionOf`: the components of a diagram of the proofs
  are an official link with an official diagram.
* `Published2.Links.BranchedCover.exists_descendingDiagram_iff`: which curves and ellipses are those
  of a diagram of the proofs.
-/

open Diagram Filter Function Real Set Topology
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace Published2.Links.BranchedCover

open _root_.BranchedCover (DescendingDiagram SameVisit pairPoint)

/-- Euclidean space as the product of the complex plane and the line. -/
def pairEquiv : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := pairPoint
      invFun := fun x => (⟨x 0, x 1⟩, x 2)
      map_add' := fun q q' => by ext k; fin_cases k <;> simp [pairPoint]
      map_smul' := fun a q => by ext k; fin_cases k <;> simp [pairPoint]
      left_inv := fun q => by simp [pairPoint]
      right_inv := fun x => by ext k; fin_cases k <;> simp [pairPoint] }

/-- The complex plane as the Euclidean plane. -/
def planeEquiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The first coordinate is the real part. -/
@[simp] theorem planeEquiv_apply_zero (z : ℂ) : planeEquiv z 0 = z.re := by
  simp [planeEquiv]

/-- The second coordinate is the imaginary part. -/
@[simp] theorem planeEquiv_apply_one (z : ℂ) : planeEquiv z 1 = z.im := by
  simp [planeEquiv]

/-- The vertical projection forgets the height. -/
theorem vertProj_pairPoint (q : ℂ × ℝ) : vertProj (pairPoint q) = planeEquiv q.1 := by
  ext k
  fin_cases k <;> simp [vertProj, pairPoint]

/-- The determinant of two vectors of the plane, in complex numbers. -/
theorem im_mul_conj (a b : ℂ) : (a * conj b).im = planeDet (planeEquiv b) (planeEquiv a) := by
  simp [planeDet, Complex.mul_im]
  ring

/-- Points of the circles with period one and with period `2π`. -/
theorem sameVisit_iff {n : ℕ} {i j : Fin n} {s t : ℝ} :
    SameVisit (i, s) (j, t) ↔ SameParam i j (2 * π * s) (2 * π * t) :=
  PlaneDiagram.sameParam_iff

/-- The components of a descending diagram of the proofs neither meet nor cross themselves. -/
theorem sameVisit_of_curve_eq (D : DescendingDiagram) {p q : Fin D.numComponents × ℝ}
    (h : D.curve p.1 p.2 = D.curve q.1 q.2) : SameVisit p q := by
  obtain ⟨j, s⟩ := p
  obtain ⟨k, t⟩ := q
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact absurd (congrArg Prod.snd h) (D.lt_of_lt_component j k hjk s t (congrArg Prod.fst h)).ne
  · have key {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
        (h : D.curve j s = D.curve j t) : t ≤ s := by
      by_contra! hst
      rcases hs.1.eq_or_lt with rfl | hs0
      · obtain ⟨-, k, hk⟩ := D.base_simple j (j, t) (congrArg Prod.fst h)
        obtain rfl : t = k := by simpa using hk
        have h1 : 0 < k := by exact_mod_cast hst
        have h2 : k < 1 := by exact_mod_cast ht.2
        omega
      · exact absurd (congrArg Prod.snd h)
          (D.descending j s ⟨hs0, hs.2⟩ t ⟨hs0.trans hst, ht.2⟩ hst (congrArg Prod.fst h)).ne'
    have hf (s : ℝ) : D.curve j s = D.curve j (Int.fract s) :=
      D.curve_eq_of_sameVisit (p := (j, Int.fract s)) (q := (j, s))
        ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩
    have hm (s : ℝ) : Int.fract s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    rw [hf s, hf t] at h
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1
      ((key (hm s) (hm t) h).antisymm (key (hm t) (hm s) h.symm))
    exact ⟨rfl, k, by linarith⟩
  · exact absurd (congrArg Prod.snd h)
      (D.lt_of_lt_component k j hjk t s (congrArg Prod.fst h).symm).ne'

/-- The components of a descending diagram of the proofs, in reverse order, are an official link
that has an official diagram. -/
theorem exists_isProjectionOf (D : DescendingDiagram) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.numComponents)
      (P : PlaneDiagram D.numComponents), P.IsProjectionOf L ∧
        ∀ i t, L i (2 * π * t) = pairPoint (D.curve i.rev t) := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have hq (t : ℝ) : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ hπ t
  have hsame {i j : Fin D.numComponents} {s t : ℝ}
      (h : SameVisit (i.rev, (2 * π)⁻¹ * s) (j.rev, (2 * π)⁻¹ * t)) : SameParam i j s t := by
    rw [sameVisit_iff, hq, hq] at h
    exact ⟨Fin.rev_injective h.1, h.2⟩
  have hsame' {i j : Fin D.numComponents} {s t : ℝ} (h : SameParam i j s t) :
      SameVisit (i.rev, (2 * π)⁻¹ * s) (j.rev, (2 * π)⁻¹ * t) := by
    rw [sameVisit_iff, hq, hq]
    exact ⟨congrArg _ h.1, h.2⟩
  have hv (i : Fin D.numComponents) (t : ℝ) :
      deriv (fun u => planeEquiv (D.curve i.rev ((2 * π)⁻¹ * u)).1) t =
        (2 * π)⁻¹ • planeEquiv (deriv (fun u => (D.curve i.rev u).1) ((2 * π)⁻¹ * t)) := by
    rw [← map_smul, ← deriv_comp_mul_left (2 * π)⁻¹ (fun u => (D.curve i.rev u).1) t]
    exact PlaneDiagram.deriv_equiv_comp planeEquiv _ t
  let γ : Fin D.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
    pairPoint (D.curve i.rev ((2 * π)⁻¹ * t))
  have hγ (i) : ContDiff ℝ ∞ (γ i) :=
    pairEquiv.contDiff.comp ((D.contDiff_curve _).comp (contDiff_const.mul contDiff_id))
  have hp (i t) : vertProj (deriv (γ i) t) =
      (2 * π)⁻¹ • planeEquiv (deriv (fun u => (D.curve i.rev u).1) ((2 * π)⁻¹ * t)) := by
    rw [← deriv_vertProj_comp ((hγ i).differentiable (by simp) t), ← hv]
    simp only [γ, vertProj_pairPoint]
  have hp0 (i t) : vertProj (deriv (γ i) t) ≠ 0 := by
    rw [hp]
    exact smul_ne_zero (inv_ne_zero hπ)
      (planeEquiv.map_eq_zero_iff.not.2 (D.deriv_shadow_ne_zero _ _))
  let L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.numComponents :=
    Knot.Link.ofContDiff γ hγ
      (fun i t => by
        simp only [γ, mul_add, inv_mul_cancel₀ hπ]
        rw [D.periodic_curve])
      (fun i t h => hp0 i t (by simp [h, vertProj]))
      fun i j s t h => hsame (sameVisit_of_curve_eq D (pairEquiv.injective h))
  have hL {i j s t} (h : vertProj (L i s) = vertProj (L j t)) :
      (D.curve i.rev ((2 * π)⁻¹ * s)).1 = (D.curve j.rev ((2 * π)⁻¹ * t)).1 := by
    change vertProj (pairPoint _) = vertProj (pairPoint _) at h
    rw [vertProj_pairPoint, vertProj_pairPoint] at h
    exact planeEquiv.injective h
  refine ⟨L, .ofLink L hp0 (fun i j s t h hne => ?_) fun i j k s t u h h' => ?_,
    PlaneDiagram.isProjectionOf_ofLink _ _ _ _, fun i t => ?_⟩
  · change LinearIndependent ℝ ![vertProj (deriv (γ i) s), vertProj (deriv (γ j) t)]
    have := D.transverse (i.rev, _) (j.rev, _) (fun h' => hne (hsame h')) (hL h)
    rw [im_mul_conj, planeDet_swap, neg_ne_zero] at this
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [hp, hp, PlaneDiagram.planeDet_smul_smul]
    exact mul_ne_zero (by positivity) this
  · rcases D.double (i.rev, _) (j.rev, _) (k.rev, _) (hL h) (hL (h.trans h')) with h1 | h1 | h1
    exacts [.inl (hsame h1), .inr (.inr (hsame h1)), .inr (.inl (hsame h1))]
  · change pairPoint (D.curve i.rev ((2 * π)⁻¹ * (2 * π * t))) = _
    rw [inv_mul_cancel_left₀ hπ]

/-- The circle of the width `ε` at a site, for all `ε`, determines the data of the site. -/
theorem siteCircle_eq_vertDisc_iff (D : DescendingDiagram) (j : Fin D.numSites)
    {p u : EuclideanSpace ℝ (Fin 2)} {c r : ℝ} :
    (∀ ε t, pairPoint (D.siteCircle ε j t) = vertDisc p (ε • u) c r (Circle.exp (2 * π * t))) ↔
      planeEquiv (D.sitePoint j) = p ∧ planeEquiv (D.direction j) = u ∧ D.middle j = c ∧
        D.halfHeight j = r := by
  have hre (t : ℝ) : (Circle.exp t : ℂ).re = cos t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him (t : ℝ) : (Circle.exp t : ℂ).im = sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  constructor
  · intro h
    have h0 := h 0 (1 / 4)
    have h1 := h 1 0
    have hp : planeEquiv (D.sitePoint j) = p := by
      have := congrArg vertProj h0
      rwa [vertProj_pairPoint, vertProj_vertDisc, zero_smul, smul_zero, add_zero,
        DescendingDiagram.siteCircle, zero_mul, Complex.ofReal_zero, zero_mul, add_zero] at this
    have hc : D.middle j = c := by
      have := congrArg (fun x => x 2) h1
      simpa [pairPoint, vertDisc_apply_two, DescendingDiagram.siteCircle] using this
    refine ⟨hp, ?_, hc, ?_⟩
    · have := congrArg vertProj h1
      rw [vertProj_pairPoint, vertProj_vertDisc] at this
      simpa [DescendingDiagram.siteCircle, hp] using this
    · have := congrArg (fun x => x 2) h0
      have e : 2 * π * 4⁻¹ = π / 2 := by ring
      simpa [pairPoint, vertDisc_apply_two, him, DescendingDiagram.siteCircle, hc, e] using this
  · rintro ⟨rfl, rfl, rfl, rfl⟩ ε t
    refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
    · rw [vertProj_pairPoint, vertProj_vertDisc, DescendingDiagram.siteCircle, map_add,
        ← Complex.real_smul, map_smul, smul_smul, mul_comm ε, hre]
    · rw [vertDisc_apply_two, him]
      simp [pairPoint, DescendingDiagram.siteCircle, mul_comm]

/-- **Descending diagrams with crossing circles.**  Closed curves `K i` and ellipses over points
`p j`, of variable width, are the components, from above to below, and the circles of a descending
diagram of the proofs exactly when the following holds: the curves are a totally descending link
with a diagram, each of them run through from its point that is furthest to the right and on no
crossing; the points `p j` are different; and the flat disc inside of every ellipse is a crossing
disc of the link as soon as it is thin. -/
theorem exists_descendingDiagram_iff {n m : ℕ} {K : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p u : Fin m → EuclideanSpace ℝ (Fin 2)} {c r : Fin m → ℝ} (hr : ∀ j, 0 < r j) :
    (∃ (D : DescendingDiagram) (hn : n = D.numComponents) (hm : m = D.numSites),
        (∀ i t, pairPoint (D.curve (i.rev.cast hn) t) = K i t) ∧
          ∀ j ε t, pairPoint (D.siteCircle ε (j.cast hm) t) =
            vertDisc (p j) (ε • u j) (c j) (r j) (Circle.exp (2 * π * t))) ↔
      ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (P : PlaneDiagram n), (∀ i t, L i (2 * π * t) = K i t) ∧ P.IsProjectionOf L ∧
          DescendingTangle.IsTotallyDescending (fun _ => Ico 0 (2 * π)) (fun i t => L i t) ∧
          (∀ i, ∀ t ∈ Ioo 0 (2 * π), P i t 0 < P i 0 0) ∧ (∀ i, P i 0 ∉ P.crossings) ∧
          Injective p ∧
          ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCrossingDisc L (vertDisc (p j) (ε • u j) (c j) (r j)) := by
  have hπ : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨D, rfl, rfl, hK, hE⟩
    obtain ⟨L, P, hP, hL⟩ := exists_isProjectionOf D
    have hPD (i t) : P i (2 * π * t) = planeEquiv (D.curve i.rev t).1 := by
      rw [hP.1, hL, vertProj_pairPoint]
    have hz (i t) : L i (2 * π * t) 2 = (D.curve i.rev t).2 := by
      rw [hL]
      simp [pairPoint]
    have hs (t : ℝ) : ∃ t', 2 * π * t' = t := ⟨(2 * π)⁻¹ * t, mul_inv_cancel_left₀ hπ.ne' t⟩
    have hbase (i : Fin D.numComponents) {j t} (h : P i 0 = P j t) : SameParam i j 0 t := by
      obtain ⟨t, rfl⟩ := hs t
      rw [← mul_zero (2 * π), hPD, hPD] at h
      have := D.base_simple i.rev (j.rev, t) (planeEquiv.injective h)
      rw [sameVisit_iff, mul_zero] at this
      exact ⟨Fin.rev_injective this.1, this.2⟩
    have hv (i t) : planeEquiv (deriv (fun u => (D.curve i.rev u).1) t) =
        (2 * π) • deriv (P i) (2 * π * t) := by
      rw [← deriv_comp_mul_left (2 * π) (P i) t, funext (hPD i)]
      exact (PlaneDiagram.deriv_equiv_comp planeEquiv _ t).symm
    refine ⟨L, P, fun i t => (hL i t).trans (hK i t), hP, ?_, ?_, ?_, ?_, fun j => ?_⟩
    · rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hs', ht, -, hst⟩ hlt
      obtain ⟨s, rfl⟩ := hs s
      obtain ⟨t, rfl⟩ := hs t
      have he : (D.curve i.rev s).1 = (D.curve j.rev t).1 := by
        simpa [hL, pairPoint, Complex.ext_iff] using hst
      simp only [hz]
      rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨h, h'⟩
      · exact D.lt_of_lt_component j.rev i.rev (Fin.rev_lt_rev.2 h) t s he.symm
      · obtain rfl : i = j := h
        have hst' : s < t := lt_of_mul_lt_mul_left h' hπ.le
        have ht1 : t < 1 := by simpa [hπ] using ht.2
        have hs0 : 0 < s := (nonneg_of_mul_nonneg_right hs'.1 hπ).lt_of_ne fun h0 => by
          have := D.re_lt_base i.rev t ⟨h0 ▸ hst', ht1⟩
          rw [h0, he] at this
          exact lt_irrefl _ this
        exact D.descending i.rev s ⟨hs0, hst'.trans ht1⟩ t ⟨hs0.trans hst', ht1⟩ hst' he
    · intro i t ht
      obtain ⟨t, rfl⟩ := hs t
      rw [← mul_zero (2 * π), hPD, hPD, planeEquiv_apply_zero, planeEquiv_apply_zero]
      exact D.re_lt_base _ t ⟨by simpa [hπ] using ht.1, by simpa [hπ] using ht.2⟩
    · rintro i ⟨j, k, s, t, hj, hk, hne⟩
      exact hne ((hbase i hj.symm).symm.trans (hbase i hk.symm))
    · intro j k hjk
      refine D.site_injective (planeEquiv.injective ?_)
      have h1 := ((siteCircle_eq_vertDisc_iff D j).1 (hE j)).1
      have h2 := ((siteCircle_eq_vertDisc_iff D k).1 (hE k)).1
      exact h1.trans (hjk.trans h2.symm)
    · obtain ⟨hp, hu, hc, hr'⟩ := (siteCircle_eq_vertDisc_iff D j).1 (hE j)
      change planeEquiv (D.sitePoint j) = p j at hp
      change planeEquiv (D.direction j) = u j at hu
      change D.middle j = c j at hc
      change D.halfHeight j = r j at hr'
      have hvis (q : Fin D.numComponents × ℝ) (hq : (D.curve q.1 q.2).1 = D.sitePoint j)
          (hd : (D.direction j * conj (deriv (fun u => (D.curve q.1 u).1) q.2)).im ≠ 0)
          (hh : |(D.curve q.1 q.2).2 - D.middle j| < D.halfHeight j) :
          P q.1.rev (2 * π * q.2) = p j ∧ planeDet (deriv (P q.1.rev) (2 * π * q.2)) (u j) ≠ 0 ∧
            |L q.1.rev (2 * π * q.2) 2 - c j| < r j := by
        rw [im_mul_conj, ← Fin.rev_rev q.1, hv, hu, ← one_smul ℝ (u j),
          PlaneDiagram.planeDet_smul_smul] at hd
        rw [hPD, hz, Fin.rev_rev, hq, ← hc, ← hr']
        exact ⟨hp, right_ne_zero_of_mul hd, hh⟩
      have h1 := hvis _ rfl (D.direction_transverse j).1 (D.encircles j).1
      have h2 := hvis _ (D.visit_shadow j).symm (D.direction_transverse j).2 (D.encircles j).2
      have hne : ¬ SameParam _ _ _ _ := fun h =>
        D.visit_ne j (sameVisit_iff.2 ⟨Fin.rev_injective h.1, h.2⟩)
      have key {i' s' i t} (h : SameParam i' i s' t)
          (h' : P i' s' = p j ∧ planeDet (deriv (P i') s') (u j) ≠ 0 ∧ |L i' s' 2 - c j| < r j) :
          planeDet (deriv (P i) t) (u j) ≠ 0 ∧ |L i t 2 - c j| < r j :=
        P.deriv_eq_of_sameParam h ▸ PlaneDiagram.link_apply_eq_of_sameParam L h ▸ h'.2
      refine (eventually_isCrossingDisc_iff hP (hr j)).2
        ⟨⟨_, _, _, _, h1.1, h2.1, hne⟩, fun i t hit => ?_⟩
      rcases P.no_triple (h1.1.trans h2.1.symm) (h2.1.trans hit.symm) with h | h | h
      exacts [(hne h).elim, key h h2, key h h1]
  · rintro ⟨L, P, hLK, hP, hdesc, hright, hbase, hinj, hcirc⟩
    have hcirc' (j) := (eventually_isCrossingDisc_iff hP (hr j)).1 (hcirc j)
    choose i₁ i₂ s₁ s₂ h₁ h₂ hne using fun j => (hcirc' j).1
    let z : Fin n → ℝ → ℂ × ℝ := fun k t => pairEquiv.symm (L k.rev (2 * π * t))
    have hz1 (k t) : planeEquiv (z k t).1 = P k.rev (2 * π * t) := by
      rw [← vertProj_pairPoint, hP.1]
      exact congrArg vertProj (pairEquiv.apply_symm_apply _)
    have hz2 (k t) : (z k t).2 = L k.rev (2 * π * t) 2 := rfl
    have hzd (k t) : planeEquiv (deriv (fun u => (z k u).1) t) =
        (2 * π) • deriv (P k.rev) (2 * π * t) := by
      rw [← deriv_comp_mul_left (2 * π) (P k.rev) t, ← funext (hz1 k)]
      exact (PlaneDiagram.deriv_equiv_comp planeEquiv _ t).symm
    have hsh {k l s t} (h : (z k s).1 = (z l t).1) :
        P k.rev (2 * π * s) = P l.rev (2 * π * t) := by
      rw [← hz1, ← hz1, h]
    have hsv {k l : Fin n} {s t : ℝ} :
        SameVisit (k, s) (l, t) ↔ SameParam k.rev l.rev (2 * π * s) (2 * π * t) :=
      sameVisit_iff.trans (and_congr_left fun _ => Fin.rev_injective.eq_iff.symm)
    have hper (k) : Periodic (z k) 1 := fun t => by
      simp only [z, mul_add, mul_one]
      rw [L.periodic]
    have hfr (k t) : z k (Int.fract t) = z k t := by
      rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ), (hper k).sub_int_mul_eq]
    have hm (t : ℝ) : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hm' {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 2 * π * t ∈ Ico 0 (2 * π) :=
      ⟨mul_nonneg hπ.le ht.1, mul_lt_of_lt_one_right hπ ht.2⟩
    have hlt {j k s t} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
        (h : (z j s).1 = (z k t).1) (hjk : j < k ∨ k = j ∧ t < s) : (z j s).2 < (z k t).2 := by
      have hlex : toLex (k.rev, 2 * π * t) < toLex (j.rev, 2 * π * s) :=
        Prod.Lex.toLex_lt_toLex.2 (hjk.imp Fin.rev_lt_rev.2 fun h =>
          ⟨congrArg Fin.rev h.1, mul_lt_mul_of_pos_left h.2 hπ⟩)
      exact hdesc (k.rev, 2 * π * t) (j.rev, 2 * π * s) ⟨hm' ht, hm' hs, fun h => hlex.ne
        (congrArg toLex h), Prod.ext (congrArg Complex.re h).symm (congrArg Complex.im h).symm⟩ hlex
    have hq (t : ℝ) : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ hπ.ne' t
    have hv1 (j) : planeEquiv (z (i₁ j).rev ((2 * π)⁻¹ * s₁ j)).1 = p j := by
      rw [hz1, Fin.rev_rev, hq, h₁]
    have hv2 (j) : planeEquiv (z (i₂ j).rev ((2 * π)⁻¹ * s₂ j)).1 = p j := by
      rw [hz1, Fin.rev_rev, hq, h₂]
    have hdir {j i s} (h : P i s = p j) : (planeEquiv.symm (u j) *
        conj (deriv (fun t => (z i.rev t).1) ((2 * π)⁻¹ * s))).im ≠ 0 := by
      rw [im_mul_conj, hzd, planeEquiv.apply_symm_apply, ← one_smul ℝ (u j),
        PlaneDiagram.planeDet_smul_smul, Fin.rev_rev, hq, mul_one]
      exact mul_ne_zero hπ.ne' ((hcirc' j).2 i s h).1
    have henc {j i s} (h : P i s = p j) : |(z i.rev ((2 * π)⁻¹ * s)).2 - c j| < r j := by
      rw [hz2, Fin.rev_rev, hq]
      exact ((hcirc' j).2 i s h).2
    let D : DescendingDiagram :=
      { numComponents := n
        curve := z
        contDiff_curve := fun k => pairEquiv.symm.contDiff.comp
          ((L.contDiff _).comp (contDiff_const.mul contDiff_id))
        periodic_curve := hper
        deriv_shadow_ne_zero := fun k t h => by
          have := hzd k t
          rw [h, map_zero, eq_comm, smul_eq_zero] at this
          exact P.deriv_ne_zero _ _ (this.resolve_left hπ.ne')
        finite_crossings := by
          refine (P.finite_crossingParams.image fun x => (x.1.rev, (2 * π)⁻¹ * x.2)).subset ?_
          rintro ⟨k, s⟩ ⟨hs, q, hne, h⟩
          exact ⟨(k.rev, 2 * π * s), ⟨by simpa using hm' hs, _, _, hsh h, fun h' => hne (hsv.2 h')⟩,
            Prod.ext (Fin.rev_rev k) (inv_mul_cancel_left₀ hπ.ne' s)⟩
        double := fun p q r h h' => by
          rcases P.no_triple (hsh h) ((hsh h).symm.trans (hsh h')) with h1 | h1 | h1
          exacts [.inl (hsv.2 h1), .inr (.inr (hsv.2 h1)), .inr (.inl (hsv.2 h1))]
        transverse := fun p q hne h => by
          rw [im_mul_conj, hzd, hzd, PlaneDiagram.planeDet_smul_smul, planeDet_swap]
          exact mul_ne_zero (by positivity) (neg_ne_zero.2 (planeDet_ne_zero_of_linearIndependent
            (P.transversal (hsh h) fun h' => hne (hsv.2 h'))))
        re_lt_base := fun k t ht => by
          rw [← planeEquiv_apply_zero, ← planeEquiv_apply_zero, hz1, hz1, mul_zero]
          exact hright _ _ ⟨mul_pos hπ ht.1, mul_lt_of_lt_one_right hπ ht.2⟩
        base_simple := fun k q h => by
          by_contra hne
          have := hsh h
          rw [mul_zero] at this
          exact hbase k.rev ⟨_, _, _, _, rfl, this.symm, fun h' => hne (hsv.2 (by rwa [mul_zero]))⟩
        lt_of_lt_component := fun j k hjk s t h => by
          rw [← hfr j s, ← hfr k t] at h ⊢
          exact hlt (hm s) (hm t) h (.inl hjk)
        descending := fun k s hs t ht hst h =>
          hlt ⟨ht.1.le, ht.2⟩ ⟨hs.1.le, hs.2⟩ h.symm (.inr ⟨rfl, hst⟩)
        numSites := m
        visit := fun j => (((i₁ j).rev, (2 * π)⁻¹ * s₁ j), ((i₂ j).rev, (2 * π)⁻¹ * s₂ j))
        direction := fun j => planeEquiv.symm (u j)
        middle := c
        halfHeight := r
        visit_ne := fun j h => by
          have := hsv.1 h
          rw [Fin.rev_rev, Fin.rev_rev, hq, hq] at this
          exact hne j this
        visit_shadow := fun j => planeEquiv.injective ((hv1 j).trans (hv2 j).symm)
        site_injective := fun j k h =>
          hinj ((hv1 j).symm.trans ((congrArg planeEquiv h).trans (hv1 k)))
        direction_transverse := fun j => ⟨hdir (h₁ j), hdir (h₂ j)⟩
        encircles := fun j => ⟨henc (h₁ j), henc (h₂ j)⟩ }
    refine ⟨D, rfl, rfl, fun i t => ?_, fun j => (siteCircle_eq_vertDisc_iff D j).2
      ⟨hv1 j, planeEquiv.apply_symm_apply _, rfl, rfl⟩⟩
    rw [← hLK]
    exact (pairEquiv.apply_symm_apply _).trans (congrArg (L · (2 * π * t)) (Fin.rev_rev i))

end Published2.Links.BranchedCover
