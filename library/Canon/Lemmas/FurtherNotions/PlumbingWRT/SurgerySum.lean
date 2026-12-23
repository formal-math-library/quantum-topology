/-
The coloured sum of the framed link of a plumbing tree is the sum over the colourings of the tree.
-/
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Chain
import Canon.Lemmas.FurtherNotions.PlumbingWRT.RootValues
import Canon.Lemmas.WRT.LinkSumUnique

/-!
# The coloured sum of the framed link of a tree

The framed link of a plumbing tree is the chained link of the tree, each component framed by the
weight of its vertex.  Its Kauffman bracket in the Kirby colour is a sum over the colourings of
the vertices, and at the root of unity of the quantum invariant this is the surgery sum of the tree.

## Main results

* `FurtherNotions.PlumbingWRT.multiBracketAt_mul_prod_of_isChainedLink`: the bracket of one colouring.
* `FurtherNotions.PlumbingWRT.colouredSum_wittenRoot_eq_surgerySum`: the sum over the colourings.
-/

open scoped Manifold ContDiff
open Metric Polynomial LaurentPolynomial Skein Diagram

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {n : ℕ} {P : PD} {o : P.Orientation}

/-- **The coloured bracket of a framed diagram** is the sum over the colourings of the components
of the framed link. -/
theorem colouredSum_eq_sum {R : Type*} [CommRing R] (A : Rˣ) (s : Finset ℕ) {w : Fin n → ℤ}
    {f : P.Component → ℤ} (e : P.Component ≃ Fin n) (hf : ∀ c, f c = w (e c)) :
    WRT.colouredSum A s P o f = ∑ j ∈ Fintype.piFinset fun _ : Fin n => s,
      (∏ i, unknotValue A (j i)) *
        ((∏ i, ((WRT.twistFactor A (j i) ^ (w i - P.linking o (e.symm i) (e.symm i)) : Rˣ) : R)) *
          LinkPoly.multiBracketAt A P fun c => Chebyshev.S R (j (e c))) := by
  classical
  unfold WRT.colouredSum WRT.twistedColor
  rw [LinkPoly.multiBracketAt_sum_C_mul]
  refine Finset.sum_equiv (Equiv.arrowCongr e (Equiv.refl ℕ)) (fun j => ?_) fun j _ => ?_
  · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply]
    exact ⟨fun hj i => hj _, fun hj c => by simpa using hj (e c)⟩
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
    Equiv.symm_apply_apply]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv e _ _ fun c => by simp only [hf, Equiv.symm_apply_apply, unknotValue]

/-- The value of the unknot over another ring. -/
theorem map_unknotValue {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (A : Rˣ) (a : ℕ) :
    φ (unknotValue A a) = unknotValue (Units.map (φ : R →* R') A) a := by
  rw [unknotValue, unknotValue, ← Polynomial.eval_map_apply, Chebyshev.map_S]
  simp

/-- The value of a ring around a strand over another ring. -/
theorem map_ringValue {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (A : Rˣ)
    (a b : ℕ) : φ (ringValue A a b) = ringValue (Units.map (φ : R →* R') A) a b := by
  rw [ringValue, ringValue, ← Polynomial.eval_map_apply, Chebyshev.map_S]
  simp

open Classical in
/-- **The coloured bracket of a diagram of the framed link of a tree**, at a unit of a commutative
ring. -/
theorem multiBracketAt_mul_prod_of_isChainedLink {R : Type*} [CommRing R] (A : Rˣ)
    {G : SimpleGraph (Fin n)} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Plumbing.IsChainedLink G L) {D : PlaneDiagram n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    {e : P.Component ≃ Fin n} (hK : L.IsotopicB K.toSphere) (hD : D.IsProjectionOf K)
    (hM : P.IsMarking o D comp par) (he : ∀ d, e (P.componentOf d) = comp d) (w : Fin n → ℤ)
    (j : Fin n → ℕ) :
    (∏ i, ((WRT.twistFactor A (j i) ^ (w i - P.linking o (e.symm i) (e.symm i)) : Rˣ) : R)) *
        LinkPoly.multiBracketAt A P (fun c => Chebyshev.S R (j (e c))) *
        ∏ v, unknotValue A (j v) ^ (G.neighborSet v).ncard =
      (∏ v, ((WRT.twistFactor A (j v) ^ w v : Rˣ) : R)) * ((∏ v, unknotValue A (j v)) *
        ∏ u, ∏ v, if u < v ∧ G.Adj u v then unknotValue A (j u) * ringValue A (j u) (j v)
          else 1) := by
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℤ[T;T⁻¹]ˣ, A₀ = (isUnit_T (R := ℤ) 1).unit := ⟨_, rfl⟩
  obtain ⟨F, hF, hw, v, hv, hb, hbr⟩ := WRT.exists_framedLink_of_framedDiagram
    (L := (⟨L, w⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n))
    hA₀ hM he hD
  have hFw : HasSelfLinking F w := hw
  have hF0 : HasSelfLinking (F.twist (-w)) 0 := by simpa using hFw.twist (-w)
  obtain ⟨v', hv', hfam⟩ := (F.twist (-w)).exists_pos_isBandFamily
  have hiso : F.toLink.IsotopicB (F.twist (-w)).toLink := Knot.Link.IsotopicB.refl _
  have h1 := bracket_thread_mul_prod_of_isChainedLink hA₀ hL (F.twist (-w))
    (by rw [Knot.FramedLink.twist_toLink, hF]; exact hK.symm) hF0 hv' (hfam v' hv' le_rfl) j
  have h2 := bracket_thread_eq_prod_twistFactor_mul hA₀ hiso hFw hF0 hv hb hv'
    (hfam v' hv' le_rfl) j
  rw [hbr] at h2
  have h3 := (congrArg (· * ∏ v, unknotValue A₀ (j v) ^ (G.neighborSet v).ncard) h2).trans
    ((mul_assoc _ _ _).trans (congrArg _ h1))
  set φ : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A with hφ
  have hA : Units.map (φ : ℤ[T;T⁻¹] →* R) A₀ = A := by
    rw [hA₀]
    refine Units.ext ?_
    rw [Units.coe_map, IsUnit.unit_spec]
    simp [hφ]
  have hμ : ∀ (m : ℕ) (z : ℤ), φ ((WRT.twistFactor A₀ m ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((WRT.twistFactor A m ^ z : Rˣ) : R) := fun m z => by
    change ((Units.map (φ : ℤ[T;T⁻¹] →* R) (WRT.twistFactor A₀ m ^ z) : Rˣ) : R) = _
    have hneg : Units.map (φ : ℤ[T;T⁻¹] →* R) (-1) = -1 := Units.ext (by simp)
    simp [WRT.twistFactor, map_zpow, map_mul, map_pow, hA, hneg]
  have h4 := congrArg φ h3
  simp only [map_mul, Units.coe_prod, map_prod, hμ, LinkPoly.map_multiBracketAt, hA,
    Chebyshev.map_S, map_pow, map_unknotValue, map_ringValue, apply_ite φ, map_one,
    Pi.zero_apply, sub_zero] at h4
  exact h4

/-- **The coloured sum of the framed link of a tree** at the root of unity is the sum over the
colourings of the vertices. -/
theorem colouredSum_wittenRoot_eq_surgerySum {s : ℕ} (Γ : Plumbing.Graph s)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s}
    (hL : Plumbing.IsChainedLink Γ.graph L) {k : ℕ} (hk : 2 ≤ k)
    {f : P.Component → ℤ} (h : P.IsFramedDiagramOfSphere o f ⟨L, Γ.weight⟩) :
    WRT.colouredSum (WRT.wittenRoot k) (Finset.range (k - 1)) P o f = Γ.surgerySum k := by
  classical
  obtain ⟨K, D, comp, par, e, hK, hD, hM, he, hf⟩ := h
  rw [colouredSum_eq_sum _ _ e hf, Plumbing.Graph.surgerySum]
  have hcol : ∀ j ∈ Fintype.piFinset fun _ : Fin s => Finset.range (k - 1), ∀ v, j v + 1 < k :=
    fun j hj v => by
      have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hj v)
      omega
  refine Finset.sum_bij' (fun j _ v => j v + 1) (fun n _ v => n v - 1) (fun j hj => ?_)
    (fun n hn => ?_) (fun j _ => rfl) (fun n hn => ?_) fun j hj => ?_
  · exact Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ⟨by omega, by
      have := hcol j hj v
      omega⟩
  · refine Fintype.mem_piFinset.2 fun v => Finset.mem_range.2 ?_
    have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hn v)
    omega
  · funext v
    have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hn v)
    simp only []
    omega
  · have h1 := multiBracketAt_mul_prod_of_isChainedLink (WRT.wittenRoot k) hL hK hD hM he
      Γ.weight j
    have hq : ∀ v, Plumbing.qNumber k (j v + 1 : ℕ) ≠ 0 := fun v =>
      qNumber_ne_zero (by omega) (hcol j hj v)
    have hU : ∀ v, unknotValue (WRT.wittenRoot k) (j v) =
        (-1) ^ j v * Plumbing.qNumber k (j v + 1 : ℕ) := fun v => by
      rw [unknotValue_wittenRoot hk]
      push_cast
      rfl
    have hU0 : ∏ v, unknotValue (WRT.wittenRoot k) (j v) ^ (Γ.graph.neighborSet v).ncard ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (by
        rw [hU]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hq v))
    refine mul_right_cancel₀ hU0 ((mul_assoc _ _ _).trans ((congrArg _ h1).trans ?_))
    have hE : (∏ u, ∏ v, if u < v ∧ Γ.graph.Adj u v then
        unknotValue (WRT.wittenRoot k) (j u) * ringValue (WRT.wittenRoot k) (j u) (j v) else 1) =
          (∏ v, ((-1 : ℂ) ^ j v) ^ (Γ.graph.neighborSet v).ncard) *
            ∏ u, ∏ v, if u < v ∧ Γ.graph.Adj u v then
              Plumbing.qNumber k ((j u + 1 : ℕ) * (j v + 1 : ℕ)) else 1 := by
      rw [prod_pow_ncard_neighborSet, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      split_ifs
      · exact unknotValue_mul_ringValue_wittenRoot hk _ _
      · rw [one_mul]
    rw [hE]
    have hV : ∀ v, unknotValue (WRT.wittenRoot k) (j v) *
        ((WRT.twistFactor (WRT.wittenRoot k) (j v) ^ Γ.weight v : ℂˣ) : ℂ) *
          unknotValue (WRT.wittenRoot k) (j v) * ((-1 : ℂ) ^ j v) ^ (Γ.graph.neighborSet v).ncard =
        Plumbing.qNumber k (j v + 1 : ℕ) ^ (2 - (Γ.degree v : ℤ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (Γ.weight v * (((j v + 1 : ℕ) : ℤ) ^ 2 - 1) : ℤ) / (4 * k)) *
          unknotValue (WRT.wittenRoot k) (j v) ^ (Γ.graph.neighborSet v).ncard := fun v => by
      have hs : ((-1 : ℂ) ^ j v) * (-1) ^ j v = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [twistFactor_wittenRoot_zpow, hU, Plumbing.Graph.degree, zpow_sub₀ (hq v), zpow_natCast,
        zpow_ofNat, mul_pow]
      have h0 := pow_ne_zero (Γ.graph.neighborSet v).ncard (hq v)
      field_simp
      linear_combination Plumbing.qNumber k (j v + 1 : ℕ) ^ 2 * hs
    have hP := Finset.prod_congr (s₁ := Finset.univ) rfl fun v _ => hV v
    simp only [Finset.prod_mul_distrib] at hP ⊢
    linear_combination (∏ u, ∏ v, if u < v ∧ Γ.graph.Adj u v then
      Plumbing.qNumber k ((j u + 1 : ℕ) * (j v + 1 : ℕ)) else 1) * hP

end FurtherNotions.PlumbingWRT
