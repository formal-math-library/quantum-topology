/-
The sign of the term of the effective action in two boundary fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.FieldTheory.BVBFV.State.MasterEquation
import Canon.Lemmas.FurtherNotions.BVBFV.BoundaryForms
import Canon.Lemmas.FurtherNotions.BVBFV.GivenRepresentatives

/-!
# The sign of the kernel term

The exponential of the effective action solves the master equation.  If the sign of its term in two
boundary fields is reversed it does not, as soon as the derivative of the action along the boundary
operator is not zero; and there are gauge fixings with this property whenever residual fields of
fitting degree exist and the two parts of the boundary carry forms that are not closed.

## Main results

* `FurtherNotions.BVBFV.quantumOperator_exp_ne_zero_of_reversed`
* `FurtherNotions.BVBFV.exists_derivation_effectiveAction_ne_zero`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

/-- The exponential of a quadratic function at two entries. -/
theorem exp_pair_of_quadratic {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]
    {f : List W.Point → R} (h : ∀ l, l.length ≠ 2 → f l = 0) (x y : W.Point) :
    exp f [x, y] = f [x, y] := by
  simp [exp, pow, mul, one, splits, Finset.sum_range_succ, h]

/-- At four entries, the first two of which do not pair, the exponential of a quadratic function
does not see the value at the last two. -/
theorem exp_four_congr {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]
    {f f' : List W.Point → R} (h : ∀ l, l.length ≠ 2 → f l = 0) (h' : ∀ l, l.length ≠ 2 → f' l = 0)
    {w v x y : W.Point} (hwv : f [w, v] = 0) (hwv' : f' [w, v] = 0) (hwx : f [w, x] = f' [w, x])
    (hwy : f [w, y] = f' [w, y]) (hvx : f [v, x] = f' [v, x]) (hvy : f [v, y] = f' [v, y]) :
    exp f [w, v, x, y] = exp f' [w, v, x, y] := by
  simp [exp, pow, mul, one, splits, Finset.sum_range_succ, h, h', hwv, hwv', hwx, hwy, hvx, hvy]

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- The images of a boundary field under the boundary derivative are boundary fields. -/
theorem exists_of_mem_apply_boundaryDerivative {i : (boundaryFields P).Index}
    {v : (boundaryFields P).space i} {z : (stateFields P).Point}
    (hz : z ∈ (boundaryDerivative P).apply (⟨Sum.inr i, v⟩ : (stateFields P).Point)) :
    ∃ (k : (boundaryFields P).Index) (u : (boundaryFields P).space k), z = ⟨Sum.inr k, u⟩ := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
  rcases i with q | q
  · obtain rfl := List.mem_singleton.1 hc
    exact ⟨Sum.inl (q + 1), _, rfl⟩
  · obtain rfl := List.mem_singleton.1 hc
    exact ⟨Sum.inr (q + 1), _, rfl⟩

/-- **The sign of the term in two boundary fields is forced** where the boundary derivative of the
action does not vanish: with the other sign the exponential does not solve the master equation. -/
theorem quantumOperator_exp_ne_zero_of_reversed (hb : IsResidualPairing P b) {ħ : ℝ} (hħ : ħ ≠ 0)
    {i j : (boundaryFields P).Index} (v : (boundaryFields P).space i)
    (w : (boundaryFields P).space j)
    (hne : derivation (boundaryDerivative P) (effectiveAction G)
      [⟨Sum.inr i, v⟩, ⟨Sum.inr j, w⟩] ≠ 0)
    {S : List (stateFields P).Point → ℝ} (hS : ∀ l, l.length ≠ 2 → S l = 0)
    (hres : ∀ (g : ℤ) (u : ResidualFields P g) x,
      S [leftPoint (boundaryFields P) u, x] = effectiveAction G [leftPoint (boundaryFields P) u, x])
    (hbdry : ∀ (i j : (boundaryFields P).Index) (v : (boundaryFields P).space i)
      (w : (boundaryFields P).space j),
      S [⟨Sum.inr i, v⟩, ⟨Sum.inr j, w⟩] = -effectiveAction G [⟨Sum.inr i, v⟩, ⟨Sum.inr j, w⟩]) :
    quantumOperator b ħ (exp fun l => Complex.I / ħ * S l) ≠ 0 := by
  intro h
  set x : (stateFields P).Point := ⟨Sum.inr i, v⟩
  set y : (stateFields P).Point := ⟨Sum.inr j, w⟩
  set c : ℂ := Complex.I / ħ with hc
  have hc0 : c ≠ 0 := div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have hq : ∀ l : List (stateFields P).Point, l.length ≠ 2 → c * (effectiveAction G l : ℂ) = 0 :=
    fun l hl => by rw [effectiveAction_of_length G hl, Complex.ofReal_zero, mul_zero]
  have hq' : ∀ l : List (stateFields P).Point, l.length ≠ 2 → c * (S l : ℂ) = 0 :=
    fun l hl => by rw [hS l hl, Complex.ofReal_zero, mul_zero]
  have h0 : quantumOperator b ħ (exp fun l => c * (effectiveAction G l : ℂ)) [x, y] = 0 :=
    congrFun (actionExponential_eq G ħ ▸ quantumOperator_actionExponential G hb hħ) [x, y]
  have h1 := congrFun h [x, y]
  have hΔ : laplacian b (exp fun l => c * (S l : ℂ)) [x, y] =
      laplacian b (exp fun l => c * (effectiveAction G l : ℂ)) [x, y] := by
    simp only [laplacian]
    refine congrArg _ (finsum_congr fun g => finsum_congr fun a => ?_)
    refine exp_four_congr hq' hq ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [hres, effectiveAction_residual_residual, Complex.ofReal_zero, mul_zero]
  have hd : ∀ (F : List (stateFields P).Point → ℂ) (r : ℂ),
      (∀ (k l : (boundaryFields P).Index) (u : (boundaryFields P).space k)
        (u' : (boundaryFields P).space l), F [⟨Sum.inr k, u⟩, ⟨Sum.inr l, u'⟩] =
          r * (effectiveAction G [⟨Sum.inr k, u⟩, ⟨Sum.inr l, u'⟩] : ℂ)) →
      (boundaryVectorField P).derivation F [x, y] =
        r * ((derivation (boundaryDerivative P) (effectiveAction G) [x, y] : ℝ) : ℂ) := by
    intro F r hF
    have h0 (k l : (boundaryFields P).Index) (u : (boundaryFields P).space l) :
        F [⟨Sum.inr k, (0 : (boundaryFields P).space k)⟩, ⟨Sum.inr l, u⟩] = 0 ∧
          F [⟨Sum.inr l, u⟩, ⟨Sum.inr k, (0 : (boundaryFields P).space k)⟩] = 0 := by
      have h (pre post) : complexAction G (pre ++
          ⟨Sum.inr k, (0 : (boundaryFields P).space k)⟩ :: post) = 0 :=
        (congrArg (fun v : (boundaryFields P).space k => complexAction G (pre ++
          ⟨Sum.inr k, v⟩ :: post)) (zero_smul ℝ (0 : (boundaryFields P).space k)).symm).trans
            (((complexAction_mem G).2.1 pre post (Sum.inr k) 0 (0 : (boundaryFields P).space k)).trans
              (zero_smul ℝ _))
      exact ⟨(hF _ _ _ _).trans (mul_eq_zero_of_right r (h [] [⟨Sum.inr l, u⟩])),
        (hF _ _ _ _).trans (mul_eq_zero_of_right r (h [⟨Sum.inr l, u⟩] []))⟩
    have he : (boundaryVectorField P).derivation F [x, y] =
        derivation (boundaryDerivative P) F [x, y] := by
      rw [derivation_pair, ← sumImage_boundaryVectorField P (fun k => (h0 k j w).1) x,
        ← sumImage_boundaryVectorField P (fun k => (h0 k i v).2) y]
      exact congrArg (fun z => _ + _ * (_ + z)) (mul_zero _) |>.trans (by rw [add_zero])
    rw [he]
    have hsum : ∀ (l : List (stateFields P).Point) (f : (stateFields P).Point → ℂ)
        (f' : (stateFields P).Point → ℝ), (∀ z ∈ l, f z = r * (f' z : ℂ)) →
        (l.map f).sum = r * (((l.map f').sum : ℝ) : ℂ) := by
      intro l f f' hf
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hf a List.mem_cons_self,
          ih fun z hz => hf z (List.mem_cons_of_mem _ hz), Complex.ofReal_add, mul_add]
    rw [derivation_pair, derivation_pair,
      hsum _ _ (fun z => effectiveAction G [z, y]) fun z hz => ?_,
      hsum _ _ (fun z => effectiveAction G [x, z]) fun z hz => ?_]
    · simp only [koszulSign]
      push_cast
      ring
    · obtain ⟨k, u, rfl⟩ := exists_of_mem_apply_boundaryDerivative hz
      exact hF _ _ _ _
    · obtain ⟨k, u, rfl⟩ := exists_of_mem_apply_boundaryDerivative hz
      exact hF _ _ _ _
  have hd0 := hd (exp fun l => c * (effectiveAction G l : ℂ)) c fun k l u u' => exp_pair_of_quadratic hq _ _
  have hd1 := hd (exp fun l => c * (S l : ℂ)) (-c) fun k l u u' => by
    rw [exp_pair_of_quadratic hq', hbdry, Complex.ofReal_neg]
    ring
  simp only [quantumOperator, abelianBoundaryOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h0 h1
  rw [hd0] at h0
  rw [hΔ, hd1] at h1
  have h2 : Complex.I * ħ * (-1) ^ (n + 1) * (c *
      ((derivation (boundaryDerivative P) (effectiveAction G) [x, y] : ℝ) : ℂ)) = 0 := by
    linear_combination (1 / 2 : ℂ) * h0 - (1 / 2 : ℂ) * h1
  simp [hc0, hħ, hne, Complex.I_ne_zero] at h2

/-- **A linear section may be given prescribed values under a functional** that does not vanish on
the kernel. -/
theorem exists_section_of_functional {Z H : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup H]
    [Module ℝ H] (cl : Z →ₗ[ℝ] H) {K : Z → Prop} (hK : ∀ z w (c : ℝ), K z → K w → K (z + c • w))
    {rep : H →ₗ[ℝ] Z} (hrep : ∀ x, cl (rep x) = x) (hrepK : ∀ x, K (rep x)) {φ : Z} (hφ : cl φ = 0)
    (hφK : K φ) (L : Z →ₗ[ℝ] ℝ) (hL : L φ ≠ 0) (ℓ : H →ₗ[ℝ] ℝ) :
    ∃ rep' : H →ₗ[ℝ] Z, (∀ x, cl (rep' x) = x) ∧ (∀ x, K (rep' x)) ∧ ∀ x, L (rep' x) = ℓ x := by
  refine ⟨rep + ((L φ)⁻¹ • (ℓ - L ∘ₗ rep)).smulRight φ, fun x => ?_,
    fun x => hK _ _ _ (hrepK x) hφK, fun x => ?_⟩
  · rw [LinearMap.add_apply, map_add, hrep, LinearMap.smulRight_apply, map_smul, hφ, smul_zero,
      add_zero]
  · rw [LinearMap.add_apply, map_add, LinearMap.smulRight_apply, map_smul]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, smul_eq_mul]
    field_simp
    ring

variable {n : ℕ} {P : PolarisedManifold n}

/-- A family of representatives with prescribed values of a functional in one degree. -/
theorem exists_representatives_of_functional {s : Set P.N} (hs : IsClopen s) {j : ℕ}
    {φ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s j)}
    (hφ : P.dirichletClass ⟨s, hs.isOpen⟩ j φ = 0)
    (hφ0 : ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, φ.1.1 y = 0)
    (L : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s j) →ₗ[ℝ] ℝ)
    (hL : L φ ≠ 0) (ℓ : P.dirichletCohomology ⟨s, hs.isOpen⟩ j →ₗ[ℝ] ℝ) :
    ∃ rep : ∀ p, P.dirichletCohomology ⟨s, hs.isOpen⟩ p →ₗ[ℝ]
        LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s p),
      (∀ p x, P.dirichletClass ⟨s, hs.isOpen⟩ p (rep p x) = x) ∧
        (∀ p x, ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, (rep p x).1.1 y = 0) ∧
        ∀ x, L (rep j x) = ℓ x := by
  choose rep hrep hrep0 using P.exists_representatives hs
  obtain ⟨g, hg, hg0, hgL⟩ := exists_section_of_functional
    (P.dirichletClass ⟨s, hs.isOpen⟩ j)
    (K := fun θ => ∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, θ.1.1 y = 0)
    (fun a b c ha hb z hz => by
      filter_upwards [ha z hz, hb z hz] with y h1 h2
      show a.1.1 y + c • b.1.1 y = 0
      rw [h1, h2, smul_zero, add_zero]) (hrep j) (hrep0 j) hφ hφ0 L hL ℓ
  refine ⟨Function.update rep j g,
    (Function.forall_update_iff rep (p := fun p r => ∀ x,
      P.dirichletClass ⟨s, hs.isOpen⟩ p (r x) = x)).2 ⟨hg, fun p _ => hrep p⟩,
    (Function.forall_update_iff rep (p := fun p r => ∀ x, ∀ z ∈ P.incl '' s,
      ∀ᶠ y in 𝓝 z, (r x).1.1 y = 0)).2 ⟨hg0, fun p _ => hrep0 p⟩, ?_⟩
  rw [Function.update_self]
  exact hgL

/-- The integral over the boundary of a form against the restriction of a closed relative form, as a
linear function. -/
def integralAgainst {s : Set P.N} {p j : ℕ} {β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 n) β) :
    LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s j) →ₗ[ℝ] ℝ where
  toFun θ := boundaryWedgeIntegral β (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl θ.1.1)
  map_add' θ θ' := (congrArg (boundaryWedgeIntegral β)
    (Manifold.pullback_add P.incl θ.1.1 θ'.1.1)).trans
      (integral_wedgeForms_add_right _ hβ (θ.1.2.1.pullback P.smooth_incl)
        (θ'.1.2.1.pullback P.smooth_incl))
  map_smul' c θ := (congrArg (boundaryWedgeIntegral β)
    (Manifold.pullback_smul P.incl c θ.1.1)).trans (integral_wedgeForms_smul_right _ c _ _)

/-- The boundary derivative of the action does not vanish on two fields which see exact forms, for
some gauge fixing. -/
theorem exists_derivation_ne_zero_of_exact {p q j k : ℕ} (hj : j = q + 1) (hk : k = p + 1)
    (hpq : p + q + 1 = n) [Nontrivial (P.cohomologyA j)] (β : formsOn P P.bPart p)
    (α : formsOn P P.aPart q) {φ : P.closedA j} (hφ : P.classA j φ = 0)
    (hφ0 : ∀ z ∈ P.incl '' P.aPart, ∀ᶠ y in 𝓝 z, φ.1.1 y = 0)
    (hβ : boundaryWedgeIntegral β.1 (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl φ.1.1) ≠ 0)
    {ψ : P.closedB k} (hψ : P.classB k ψ = 0)
    (hψ0 : ∀ z ∈ P.incl '' P.bPart, ∀ᶠ y in 𝓝 z, ψ.1.1 y = 0)
    (hα : boundaryWedgeIntegral α.1 (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl ψ.1.1) ≠ 0) :
    ∃ G : GaugeFixing P, derivation (boundaryDerivative P) (effectiveAction G)
      [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing j k
  obtain ⟨r, eA, eB, hdual⟩ : ∃ (r : ℕ) (eA : Basis (Fin r) ℝ (P.cohomologyA j))
      (eB : Basis (Fin r) ℝ (P.cohomologyB k)),
        ∀ i l, Φ (eB i) (eA l) = if i = l then 1 else 0 := by
    choose repA hA hA0 using P.exists_representatives P.isClopen_aPart
    choose repB hB hB0 using P.exists_representatives (s := P.bPart) P.isClopen_aPart.compl
    obtain ⟨r, eA, eB, hdual⟩ := P.exists_dualBases hA hB
    obtain rfl : k = n + 1 - j := by omega
    refine ⟨_, eA ⟨j, by omega⟩, eB ⟨j, by omega⟩, fun i l => ?_⟩
    refine Eq.trans ?_ ((hΦ _ _).trans (hdual ⟨j, by omega⟩ i l))
    exact congrArg₂ (fun y x => Φ y x) (hB _ _).symm (hA _ _).symm
  obtain ⟨i₀⟩ := eA.index_nonempty
  obtain ⟨repA, hA, hA0, hAL⟩ := exists_representatives_of_functional P.isClopen_aPart hφ hφ0
    (integralAgainst β.2.1) hβ (eA.coord i₀)
  obtain ⟨repB, hB, hB0, hBL⟩ := exists_representatives_of_functional (s := P.bPart)
    P.isClopen_aPart.compl hψ hψ0 (integralAgainst α.2.1) hα (eB.coord i₀)
  obtain ⟨G, rfl, rfl⟩ := exists_gaugeFixing_of_representatives P repA hA hA0 repB hB hB0
  obtain ⟨b, hb, -⟩ := exists_unique_isResidualPairing P
  refine ⟨G, ?_⟩
  rw [derivation_effectiveAction_inr_inl G hb hpq,
    residualContraction_inr_inl_degree G hb hj hk hpq β α eA eB fun i l =>
      ((hΦ _ _).symm.trans (congrArg₂ (fun y x => Φ y x) (hB _ _) (hA _ _))).trans (hdual i l),
    Finset.sum_eq_single i₀]
  · rw [boundaryWedgeIntegral_comm (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
        (G.repB k (eB i₀)).1.1),
      show boundaryWedgeIntegral β.1 (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
        (G.repA j (eA i₀)).1.1) = 1 from (hAL _).trans (by simp),
      show boundaryWedgeIntegral α.1 (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
        (G.repB k (eB i₀)).1.1) = 1 from (hBL _).trans (by simp)]
    simp
  · intro i _ hi
    rw [show boundaryWedgeIntegral β.1 (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
        (G.repA j (eA i)).1.1) = 0 from (hAL _).trans (by simp [hi]), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The boundary derivative of the action does not vanish for some gauge fixing**, if residual
fields of fitting degree exist and the two parts of the boundary carry forms that are not closed. -/
theorem exists_derivation_effectiveAction_ne_zero {p q : ℕ} (hpq : p + q + 1 = n)
    [Nontrivial (P.cohomologyA (q + 1))] (θ : formsOn P P.aPart p)
    (hθ : Manifold.extDeriv (𝓡 n) θ.1 ≠ 0) (κ : formsOn P P.bPart q)
    (hκ : Manifold.extDeriv (𝓡 n) κ.1 ≠ 0) :
    ∃ (G : GaugeFixing P) (β : formsOn P P.bPart p) (α : formsOn P P.aPart q),
      derivation (boundaryDerivative P) (effectiveAction G)
        [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] ≠ 0 := by
  obtain ⟨φ, hφ, hφ0, hφκ⟩ := exists_exact_of_boundary_form P.isClopen_aPart κ.2.1
    (formsOn_bPart_apply κ)
  obtain ⟨ψ, hψ, hψ0, hψθ⟩ := exists_exact_of_boundary_form (s := P.bPart) P.isClopen_aPart.compl
    θ.2.1 θ.2.2
  obtain ⟨β, hβ⟩ := exists_boundaryWedgeIntegral_extDeriv_ne_zero (t := P.bPart)
    P.isClopen_aPart.compl (p := p) (by omega) κ hκ
  obtain ⟨α, hα⟩ := exists_boundaryWedgeIntegral_extDeriv_ne_zero P.isClopen_aPart (p := q)
    (by omega) θ hθ
  rw [← hφκ] at hβ
  rw [← hψθ] at hα
  obtain ⟨G, hG⟩ := exists_derivation_ne_zero_of_exact rfl rfl hpq β α hφ hφ0 hβ hψ hψ0 hα
  exact ⟨G, β, α, hG⟩

end FurtherNotions.BVBFV
