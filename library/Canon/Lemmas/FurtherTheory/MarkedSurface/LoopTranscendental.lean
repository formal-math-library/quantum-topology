/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.PunctureLoop
import Canon.Lemmas.FurtherTheory.MarkedSurface.BandPole
import Canon.Lemmas.FurtherTheory.MarkedSurface.MatchingSums
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart
import Canon.Lemmas.MarkedSurface.TaggedArc.CuspPuncture
import Canon.MarkedSurface.BandGraph.LoopElement
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The element of a loop is transcendental

On a surface without punctures the element of a closed loop that does not contract satisfies no
polynomial equation over the coefficients. The loop turns to both sides, so its element has a pole
where the variable of some arc vanishes.

## Main results

* `FurtherTheory.transcendental_of_isLoopElement`
-/

open Polynomial FareySet
open scoped Classical Manifold

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G C E ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {U : IdealTriangulation G p cusp ι} {m : ℕ}
  {T₀ : Surface.IdealTriangulation S (Fin m) ι} {π : C × C × C → Fin m × Fin 3}

/-- Two lifted faces over one face are translates. -/
theorem IsLiftedFace.exists_smul_eq (hπ : IsCornerMap G U.label T₀.side π) {f : Fin m}
    {c c' : Fin 3 → C} (hc : U.IsLiftedFace π f c) (hc' : U.IsLiftedFace π f c') :
    ∃ h : G, ∀ k, c' k = h • c k := by
  obtain ⟨h, hh⟩ := (hπ.eq_iff _ _ _ _ _ _ (hc 0).1 (hc' 0).1).1 ((hc 0).2.trans (hc' 0).2.symm)
  simp only [Prod.smul_mk, Prod.mk.injEq] at hh
  refine ⟨h, fun k => ?_⟩
  fin_cases k
  exacts [hh.1.symm, hh.2.1.symm, hh.2.2.symm]

/-- Without punctures two sides of a face are not glued to each other. -/
theorem side_ne_side_add_one (hπ : IsCornerMap G U.label T₀.side π)
    (hp : ∀ c : C, ¬ IsPunctureCusp G c) (f : Fin m) (k : Fin 3) :
    T₀.side f k ≠ T₀.side f (k + 1) := by
  intro h
  obtain ⟨c, hc⟩ := exists_isLiftedFace hπ f
  obtain ⟨c', hc', h₀, h₁⟩ := exists_adjacent_liftedFace hπ
    (fun e => by simpa using congrArg Prod.snd e) h hc
  obtain ⟨g, hg⟩ := hc.exists_smul_eq hπ hc'
  refine hp (c (k + 1)) ⟨g, ?_, (hg _).symm.trans h₀⟩
  rintro rfl
  refine hc.ne (k + 2) ?_
  rw [← one_smul G (c (k + 2)), ← hg, show k + 2 = k + 1 + 1 by rw [add_assoc]; rfl, h₁]
  congr 1
  fin_cases k <;> rfl

/-- Without punctures the two sides at an end of an edge are not glued to each other. -/
theorem side_add_one_ne_side_add_two (hπ : IsCornerMap G U.label T₀.side π)
    (hp : ∀ c : C, ¬ IsPunctureCusp G c) {f f' : Fin m} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (h : T₀.side f k = T₀.side f' l) : T₀.side f (k + 1) ≠ T₀.side f' (l + 2) := by
  intro h'
  obtain ⟨c, hc⟩ := exists_isLiftedFace hπ f
  obtain ⟨c', hc', h₀, h₁⟩ := exists_adjacent_liftedFace hπ hne h hc
  have hne' : (f', l + 2) ≠ (f, k + 1) := fun e => by
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain rfl : k = l + 1 := (by decide : ∀ k l : Fin 3, l + 2 = k + 1 → k = l + 1) k l e'
    exact side_ne_side_add_one hπ hp f' l h.symm
  obtain ⟨c'', hc'', h₂, h₃⟩ := exists_adjacent_liftedFace hπ hne' h'.symm hc'
  obtain ⟨g, hg⟩ := hc.exists_smul_eq hπ hc''
  refine hp (c (k + 1)) ⟨g, ?_, ?_⟩
  · rintro rfl
    have e : c' (l + 2) = c (k + 2) := by
      rw [← h₃, hg, one_smul, add_assoc]
      rfl
    have h' := (hc' l).1.1
    rw [h₀, h₁, e] at h'
    exact sbtw_asymm (hc k).1.1 h'.cyclic_left.cyclic_left
  · rw [← hg, h₂, ← h₀]
    congr 1
    fin_cases l <;> rfl

end FareySet.IdealTriangulation

namespace FurtherTheory

/-- A quotient `p / q` of polynomials in algebraically independent elements is transcendental if
some substitution makes `p` divisible by a lower power of the variable than `q`. -/
theorem transcendental_of_aeval_mul_eq {A F ι : Type*} [CommRing A] [Field F] [Algebra A F]
    {x : ι → F} (hx : AlgebraicIndependent A x) {p q : MvPolynomial ι A} {z : F}
    (h : MvPolynomial.aeval x q * z = MvPolynomial.aeval x p) (ψ : MvPolynomial ι A →ₐ[A] A[X])
    {e : ℕ} {r t : A[X]} (hp : ψ p = X ^ e * r) (hr : r.coeff 0 ≠ 0)
    (hq : ψ q = X ^ (e + 1) * t) : Transcendental A z := by
  have : IsDomain A := hx.algebraMap_injective.isDomain (algebraMap A F)
  rintro ⟨f, hf, hz⟩
  have hle : ∀ i ∈ Finset.range (f.natDegree + 1), i ≤ f.natDegree := fun i hi =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  let g : MvPolynomial ι A := ∑ i ∈ Finset.range (f.natDegree + 1),
    MvPolynomial.C (f.coeff i) * p ^ i * q ^ (f.natDegree - i)
  have h₁ : MvPolynomial.aeval x g = MvPolynomial.aeval x q ^ f.natDegree * aeval z f := by
    rw [aeval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← h, MvPolynomial.aeval_C, Algebra.smul_def,
      ← pow_mul_pow_sub _ (hle i hi)]
    ring
  have hg : g = 0 := hx (show MvPolynomial.aeval x g = MvPolynomial.aeval x 0 by
    rw [h₁, hz, mul_zero, map_zero])
  have h₂ : (X ^ e) ^ f.natDegree * ∑ i ∈ Finset.range (f.natDegree + 1),
      C (f.coeff i) * r ^ i * t ^ (f.natDegree - i) * X ^ (f.natDegree - i) = 0 := by
    rw [← map_zero ψ, ← hg, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hp, hq, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, algebraMap_eq, ← pow_mul_pow_sub _ (hle i hi)]
    ring
  have h₃ := congrArg (fun P => P.coeff 0)
    ((mul_eq_zero.1 h₂).resolve_left (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)))
  simp only [finsetSum_coeff, coeff_zero] at h₃
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_] at h₃
  · simp only [Nat.sub_self, pow_zero, mul_one, zero_add, mul_coeff_zero, coeff_C_zero] at h₃
    refine mul_ne_zero (leadingCoeff_ne_zero.2 hf) (pow_ne_zero f.natDegree hr) ?_
    rwa [coeff_zero_eq_eval_zero, ← eval_pow, ← coeff_zero_eq_eval_zero]
  · rw [coeff_mul_X_pow', if_neg]
    have := Finset.mem_range.1 hi
    omega

open MarkedSurface Cluster ClusterAlgebra FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- **The element of a closed loop that does not contract is transcendental** over the coefficients,
on a surface without punctures. -/
theorem transcendental_of_isLoopElement {R : Realisation o T} {S₀ : SemifieldSeed P F ι}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ¬ ζ.Nullhomotopic) {z : F}
    (hz : IsLoopElement R S₀ ζ 0 z) : Transcendental (MonoidAlgebra ℤ P) z := by
  obtain ⟨hbd, ⟨hn, -⟩ | ⟨d, c, Pmin, J, s, hc, -, -, -, he⟩⟩ := hz
  · exact absurd hn hζ
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -⟩ := R.exists_lift_arcsAt
  have := L.isFareyAction
  have := L.isQuotientCoveringMap.toContinuousConstSMul
  have hp : ∀ c : C, ¬ IsPunctureCusp G c := fun c hc => by
    have hq := (isPuncture_markedPoint_iff L (CuspOrbit.mk c)).2 ⟨c, rfl, hc⟩
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hq.2 (hbd _ hq.1)
  have hcl := hc.isClosed
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hcl.1.ne'
  -- the deck transformation of the loop has no fixed point
  obtain ⟨η, hη, hf⟩ := hc.1
  obtain ⟨g, cl, ⟨K, hK, hKp, hKg⟩, -, hlink, hg⟩ := hf.exists_isLoopDeck hη hπ hL
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact hζ (Circle.nullhomotopic_of_lift L.isQuotientCoveringMap.isCoveringMap.continuous
      (fun (a : G) e => L.isQuotientCoveringMap.map_smul a) (g := (1 : G)) (fun e => one_smul G e)
      hK (by simpa using hKg 0) ζ fun t _ => hKp t)
  obtain ⟨j, h₁, h₂⟩ := c.exists_exit_eq_exit_ne hcl hlink hg fun x hx => hp x ⟨g, hg1, hx⟩
  -- the next arc occurs in some good matching less often than the loop crosses it
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (ι ⊕ Fin R.segmentCount) := R.triangulation
  have hs : Surface.SideLeTwo T₀.side := T₀.side_le_two
  have hface : c.face j.succ = c.face (j + 1).castSucc := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hcl.2.1.symm
    · congr 1
      exact Fin.ext (by simp)
  have ha : R.triangulation.side (c.face j.succ) (c.entry j + 2) = Sum.inl (c.label (j + 1)) := by
    rw [hface, ← c.side_exit (j + 1)]
    congr 1
    refine (by decide : ∀ a b : Fin 3, b ≠ a → a ≠ b + 1 → b + 2 = a) _ _ ?_ h₂
    simpa using c.entry_sub_one_ne_exit hcl (j + 1)
  set a := c.label (j + 1)
  obtain ⟨Q₀, hQ₀, hlt⟩ := c.exists_edgeCount_lt hcl a fun t ht => by
    let v : ι ⊕ Fin R.segmentCount → ℝ := Sum.elim (fun i => if i = a then -t else 0) fun _ => 0
    have hv₀ : ∀ l, l ≠ Sum.inl a → v l = 0 := by
      rintro (i | i) hi
      exacts [if_neg fun e => hi (congrArg _ e), rfl]
    have hv₁ : v (Sum.inl a) = -t := if_pos rfl
    have hv₂ : ∀ l, v l ≤ 0 := fun l => by
      by_cases hl : l = Sum.inl a
      · rw [hl, hv₁]
        exact neg_nonpos.2 ht
      · exact (hv₀ l hl).le
    have hexp : (fun l => Real.exp (v l)) =
        Sum.elim (fun i => if i = a then Real.exp (-t) else 1) fun _ => 1 := by
      funext l
      rcases l with i | i
      · simp only [v, Sum.elim_inl, apply_ite Real.exp, Real.exp_zero]
      · exact Real.exp_zero
    have h := c.exp_le_bandValue_sq hcl (glue := Farey.partner T₀.side)
      (fun j => Farey.partner_eq_of_glued hs
        ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩)
      (Farey.partner_partner hs) v
      (fun a => congrArg v (Farey.side_partner (side := T₀.side) a)) h₁ h₂
    rw [hexp] at h
    refine (Real.exp_le_exp.2 ?_).trans h
    rw [hv₀ _ fun e => side_add_one_ne_side_add_two (T₀ := T₀) hπ hp (c.exit_ne_entry j)
        ((c.side_exit j).trans (c.side_entry j).symm) (e.trans ha.symm),
      hv₀ _ fun e => side_ne_side_add_one (T₀ := T₀) hπ hp (c.face j.succ) (c.entry j + 1)
        (e.trans (ha.symm.trans (by rw [add_assoc]; rfl))), ha, hv₁]
    linarith [hv₂ (R.triangulation.side (c.face j.castSucc) (c.exit j + 2))]
  -- so the element has a pole where the variable of this arc vanishes
  obtain ⟨Q₁, hQ₁, hmin⟩ := c.goodMatchings.exists_min_image (c.edgeCount hcl a) ⟨Q₀, hQ₀⟩
  have hN : c.edgeCount hcl a Q₁ + 1 ≤ c.labelCount a := (hmin Q₀ hQ₀).trans_lt hlt
  let y : Finset c.SnakeEdge → MonoidAlgebra ℤ P := fun Q =>
    MonoidAlgebra.of ℤ P (∏ j ∈ J Q, S₀.y (c.label j))
  refine transcendental_of_aeval_mul_eq S₀.algebraicIndependent
    (p := ∑ Q ∈ c.goodMatchings, MvPolynomial.C (y Q) * c.goodWeight hcl MvPolynomial.X Q)
    (q := MvPolynomial.C (MonoidAlgebra.of ℤ P s) * ∏ j, MvPolynomial.X (c.label j)) ?_
    (MvPolynomial.aeval fun i => if i = a then X else 1) (e := c.edgeCount hcl a Q₁)
    (r := ∑ Q ∈ c.goodMatchings,
      Polynomial.C (y Q) * X ^ (c.edgeCount hcl a Q - c.edgeCount hcl a Q₁))
    (t := Polynomial.C (MonoidAlgebra.of ℤ P s) *
      X ^ (c.labelCount a - (c.edgeCount hcl a Q₁ + 1))) ?_ ?_ ?_
  · have hmap : ∀ Q, MvPolynomial.aeval S₀.x (c.goodWeight hcl
        (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q) =
          c.goodWeight hcl S₀.x Q := fun Q => by
      simpa using map_goodWeight c hcl (MvPolynomial.aeval S₀.x).toRingHom.toMonoidHom
        (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q
    rw [pow_zero, one_mul] at he
    simp only [map_mul, map_prod, map_sum, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hmap]
    exact he
  · have hmap : ∀ Q, MvPolynomial.aeval (fun i => if i = a then X else 1) (c.goodWeight hcl
        (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q) =
          (X : (MonoidAlgebra ℤ P)[X]) ^ c.edgeCount hcl a Q := fun Q => by
      rw [← c.goodWeight_ite hcl]
      simpa using map_goodWeight c hcl (MvPolynomial.aeval fun i =>
          if i = a then (X : (MonoidAlgebra ℤ P)[X]) else 1).toRingHom.toMonoidHom
        (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q
    simp only [map_sum, map_mul, hmap, MvPolynomial.aeval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (hmin Q hQ)]
    rfl
  · intro h
    have h' := congrArg (MonoidAlgebra.lift ℤ ℤ P 1) h
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, map_sum, map_mul, map_zero, y,
      MonoidAlgebra.lift_of, MonoidHom.one_apply, one_mul, apply_ite (MonoidAlgebra.lift ℤ ℤ P 1),
      map_one] at h'
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg fun Q _ => by split_ifs <;> simp).1 h' Q₁ hQ₁
    simp at h₀
  · rw [map_mul, map_prod, MvPolynomial.aeval_C]
    simp only [MvPolynomial.aeval_X, c.prod_label_ite]
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hN]
    rfl

end FurtherTheory
