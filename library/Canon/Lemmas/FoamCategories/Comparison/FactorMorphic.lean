/-
The factors of webs and crossings.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingRows
import Canon.Lemmas.FoamCategories.ColouredKR.KoszulLift
import Canon.Lemmas.FoamCategories.Comparison.ExpandLinear
import Canon.Lemmas.FoamCategories.Comparison.MarkedWebRows
import Canon.Lemmas.FoamCategories.Comparison.TotalPotential

/-!
# The factors of webs and crossings

* `FoamCat.ColouredKR.Factor.isMorphic_ofWeb`: the factor of a web with a potential of the
  boundary.
* `FoamCat.ColouredKR.Factor.isMorphic_ofCrossing`: the factor of a crossing with maps that are
  morphisms at its steps.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

section

variable {k : Type} [CommRing k] {B P : Type} {col : B → ℕ} {colP : P → ℕ}
  {W W' : MarkedWeb B col} {φ : B → P} {hφ : ∀ b, colP (φ b) = col b}

/-- The differential is linear over the boundary. -/
theorem isBoundaryLinear_differential (N : ℕ) :
    MarkedWeb.IsBoundaryLinear ((W.differential k N).restrictScalars k) :=
  fun _ x => map_smul (W.differential k N) _ x

/-- A basis element is homogeneous. -/
theorem basisElement_mem_piece (N : ℕ) (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) :
    basisElement k W g ∈ W.piece k N (g.1.card : ZMod 2) (basisDegree W N g) := by
  classical
  refine MarkedWeb.single_mem_piece rfl ?_
  rw [basisDegree, add_sub_cancel_left, MarkedWeb.innerMonomial]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ d hd
  obtain rfl : g.2 = u := by
    by_contra e
    rw [coeff_monomial, if_neg e] at hu
    exact hu rfl
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun v _ => rfl

/-- The square of the differential in expanded form. -/
theorem linearCombination_expand_differential {N : ℕ} {w : MvPolynomial W.BoundaryVar k}
    (hw : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w)
    (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) :
    Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k)
        (fun h => expand W φ hφ (W.differential k N (basisElement k W h)))
        (expand W φ hφ (W.differential k N (basisElement k W g))) =
      Finsupp.single g (boundaryAt k φ hφ w) := by
  refine (linearCombination_expand (isBoundaryLinear_differential N) _).trans ?_
  rw [LinearMap.restrictScalars_apply,
    show W.differential k N (W.differential k N (basisElement k W g)) =
      W.boundaryInclusion k w • basisElement k W g by
      rw [← hw]
      exact Koszul.linearCombination_linearCombination _ _ _,
    expand_smul_basisElement]

/-- The expansion of the differential of a basis element is homogeneous. -/
theorem expand_differential_mem (N : ℕ) (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) :
    expand W φ hφ (W.differential k N (basisElement k W g)) ∈ gradedPiece MarkedWeb.varDegree
      (fun h : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ) => (h.1.card : ZMod 2))
      (basisDegree W N) ((g.1.card : ZMod 2) + 1) (basisDegree W N g + ((N : ℤ) + 1)) :=
  expand_mem_gradedPiece
    (MarkedWeb.isHomogeneous_differential (W := W) (k := k) N _ _ _ (basisElement_mem_piece N g))

/-- The factor of a web with a potential of its boundary. -/
theorem Factor.isMorphic_ofWeb {N : ℕ} {w : MvPolynomial W.BoundaryVar k}
    (hw : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w) :
    (Factor.ofWeb k N W φ hφ).IsMorphic MarkedWeb.varDegree ((N : ℤ) + 1)
      (boundaryAt k φ hφ w) where
  sq := linearCombination_expand_differential hw
  comm g := by
    have h0 : (Factor.ofWeb k N W φ hφ).δ = fun _ => 0 := rfl
    rw [h0]
    simp [Finsupp.linearCombination_apply]
  d_mem g h := by
    obtain ⟨h₁, h₂⟩ := expand_differential_mem (k := k) (φ := φ) (hφ := hφ) N g h
    exact ⟨fun hne => h₁ fun e => hne (Prod.ext e rfl), h₂⟩
  δ_label g h hne := absurd rfl hne

end

section

variable {k : Type} [CommRing k] {P : Type} {colP : P → ℕ} {N a b : ℕ} {positive : Bool}
  {χ : ∀ t t' : CrossingState a b,
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
  {φ : Fin 4 → P} {hφ : ∀ i, colP (φ i) = cornerColour a b i}

/-- The factor of a crossing with maps that are morphisms at its steps. -/
theorem Factor.isMorphic_ofCrossing
    {w : MvPolynomial (Σ i, Fin (cornerColour a b i)) k}
    (hw : ∀ t, ∑ r, (crossingWeb a b t).rowLeft k N r * (crossingWeb a b t).rowRight k r =
      (crossingWeb a b t).boundaryInclusion k w)
    (hχ : ∀ t t', CrossingStep positive t t' → MarkedWeb.IsMorphism N (χ t t') 1) :
    (Factor.ofCrossing N a b positive χ φ hφ).IsMorphic MarkedWeb.varDegree ((N : ℤ) + 1)
      (boundaryAt k φ hφ w) := by
  classical
  set Γ := Σ t : CrossingState a b,
    Finset (Fin (crossingWeb a b t).numRows) × ((crossingWeb a b t).InnerVar →₀ ℕ)
  let d : Γ → Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k := fun g =>
    (expand (crossingWeb a b g.1) φ hφ ((crossingWeb a b g.1).differential k N
      (basisElement k (crossingWeb a b g.1) g.2))).mapDomain (Sigma.mk g.1)
  let δ : Γ → Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k := fun g =>
    ∑ t', if CrossingStep positive g.1 t' then
      (expand (crossingWeb a b t') φ hφ
        (χ g.1 t' (basisElement k (crossingWeb a b g.1) g.2))).mapDomain (Sigma.mk t')
    else 0
  have hd : ∀ (t : CrossingState a b) (y : _ →₀ MvPolynomial (Σ p, Fin (colP p)) k),
      Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k) d
          (y.mapDomain (Sigma.mk t)) =
        (Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k)
          (fun g => expand (crossingWeb a b t) φ hφ ((crossingWeb a b t).differential k N
            (basisElement k (crossingWeb a b t) g))) y).mapDomain (Sigma.mk t) := fun t y => by
    rw [Finsupp.linearCombination_mapDomain]
    exact (Finsupp.apply_linearCombination _
      (Finsupp.lmapDomain _ (MvPolynomial (Σ p, Fin (colP p)) k) (Sigma.mk t)) _ y).symm
  have hδ : ∀ (t : CrossingState a b) (y : _ →₀ MvPolynomial (Σ p, Fin (colP p)) k),
      Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k) δ
          (y.mapDomain (Sigma.mk t)) =
        ∑ t', if CrossingStep positive t t' then
          (Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k)
            (fun g => expand (crossingWeb a b t') φ hφ
              (χ t t' (basisElement k (crossingWeb a b t) g))) y).mapDomain (Sigma.mk t')
        else 0 := fun t y => by
    rw [Finsupp.linearCombination_mapDomain]
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, hy, hz, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t' _ => ?_
      split_ifs <;> simp [Finsupp.mapDomain_add]
    | single g p =>
      simp only [Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Function.comp_apply]
      rw [show δ ⟨t, g⟩ = _ from rfl, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t' _ => by split_ifs <;> simp
  have hsq : ∀ t g, Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k) d
      (d ⟨t, g⟩) = Finsupp.single ⟨t, g⟩ (boundaryAt k φ hφ w) := fun t g => by
    rw [show d ⟨t, g⟩ = _ from rfl, hd, linearCombination_expand_differential (hw t),
      Finsupp.mapDomain_single]
  have hcomm : ∀ t g, Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k) δ
      (d ⟨t, g⟩) = Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k) d
      (δ ⟨t, g⟩) := fun t g => by
    rw [show d ⟨t, g⟩ = _ from rfl, show δ ⟨t, g⟩ = _ from rfl, hδ, map_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [apply_ite (Finsupp.linearCombination _ d), map_zero, hd]
    refine ite_congr rfl (fun hstep => congrArg _ ?_) fun _ => rfl
    rw [linearCombination_expand (hχ t t' hstep).1]
    refine (congrArg (expand (crossingWeb a b t') φ hφ)
      (LinearMap.congr_fun (hχ t t' hstep).2.2 (basisElement k _ g))).trans ?_
    exact (linearCombination_expand (isBoundaryLinear_differential N) _).symm
  refine ⟨fun ⟨t, g⟩ => hsq t g, fun ⟨t, g⟩ => hcomm t g, fun ⟨t, g⟩ => ?_,
    fun ⟨t, g⟩ h hne => ?_⟩
  · intro h
    change (_ → Finsupp.mapDomain (Sigma.mk t) _ h = 0) ∧
      IsWeightedHomogeneous _ (Finsupp.mapDomain (Sigma.mk t) _ h) _
    obtain ⟨t', g'⟩ := h
    by_cases ht : t = t'
    · subst ht
      rw [Finsupp.mapDomain_apply sigma_mk_injective]
      obtain ⟨h₁, h₂⟩ := expand_differential_mem (k := k) (φ := φ) (hφ := hφ) N g g'
      refine ⟨fun hne => h₁ fun e => hne (Prod.ext ?_ rfl), ?_⟩
      · change (g'.1.card : ZMod 2) + _ = (g.1.card : ZMod 2) + _ + 1
        simp only at e
        rw [e, add_right_comm]
      · convert h₂ using 1
        simp only [Factor.qDegree, Factor.ofCrossing]
        ring
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => ht (congrArg Sigma.fst hx)]
      exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k _ _⟩
  · obtain ⟨t'', g'⟩ := h
    have hne' : δ ⟨t, g⟩ ⟨t'', g'⟩ ≠ 0 := hne
    simp only [δ, Finsupp.finsetSum_apply] at hne'
    obtain ⟨t', -, ht'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    split_ifs at ht' with hstep
    swap; · simp at ht'
    by_cases ht : t' = t''
    · subst ht
      rw [Finsupp.mapDomain_apply sigma_mk_injective] at ht'
      have hp := expand_mem_gradedPiece (φ := φ) (hφ := hφ)
        ((hχ t t' hstep).2.1 _ _ _ (basisElement_mem_piece N g)) g'
      have hpar : (g'.1.card : ZMod 2) = (g.1.card : ZMod 2) + 0 :=
        not_imp_comm.1 hp.1 ht'
      refine ⟨?_, ?_⟩
      · change (g'.1.card : ZMod 2) + _ = (g.1.card : ZMod 2) + _
        rw [hpar, add_zero]
      · simp only [Factor.homDegree, Factor.ofCrossing]
        cases positive <;> simp only [CrossingStep, signOf, Bool.false_eq_true, if_false,
          if_true] at hstep ⊢ <;> omega
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => ht (congrArg Sigma.fst hx)] at ht'
      exact absurd rfl ht'

end

section

variable {K : Type} [Field K] [CharZero K] {P : Type} {colP : P → ℕ}

omit [CharZero K] in
/-- The power sum of a segment at its mark. -/
theorem boundaryAt_boundaryPower {B : Type} {col : B → ℕ} (φ : B → P)
    (hφ : ∀ b, colP (φ b) = col b) (N : ℕ) (b : B) :
    boundaryAt K φ hφ (boundaryPower K col N b) = boundaryPower K colP N (φ b) := by
  rw [boundaryPower, boundaryPower, boundaryAt, ← AlgHom.comp_apply, comp_aeval]
  suffices H : ∀ (c : ℕ) (hc : colP (φ b) = c),
      aeval (fun j : Fin c => (X ⟨φ b, Fin.cast hc.symm j⟩ : MvPolynomial (Σ p, Fin (colP p)) K))
          (powerSumInElementary K c N) =
        aeval (fun j : Fin (colP (φ b)) => X ⟨φ b, j⟩)
          (powerSumInElementary K (colP (φ b)) N) by
    simpa only [rename_X] using H (col b) (hφ b)
  rintro c rfl
  rfl

/-- The factor of an arc. -/
theorem Arc.isMorphic_factor (N : ℕ) (A : Arc colP) :
    (A.factor K N).IsMorphic MarkedWeb.varDegree ((N : ℤ) + 1)
      (boundaryPower K colP N A.1.1 - boundaryPower K colP N A.1.2) := by
  have hw : ∑ r, (arcWeb (colP A.1.1)).rowLeft K N r * (arcWeb (colP A.1.1)).rowRight K r =
      (arcWeb (colP A.1.1)).boundaryInclusion K
        (boundaryPower K (fun _ : Fin 2 => colP A.1.1) N 0 -
          boundaryPower K (fun _ : Fin 2 => colP A.1.1) N 1) := by
    rw [MarkedWeb.sum_rowLeft_mul_rowRight_eq_flatten, map_sub,
      MarkedWeb.boundaryInclusion_boundaryPower, MarkedWeb.boundaryInclusion_boundaryPower]
    exact congrArg₂ (· - ·) List.sum_singleton List.sum_singleton
  have h := Factor.isMorphic_ofWeb (φ := ![A.1.1, A.1.2])
    (hφ := fun b => by fin_cases b <;> first | rfl | exact A.2.symm) hw
  rw [map_sub, boundaryAt_boundaryPower, boundaryAt_boundaryPower] at h
  exact h

/-- The factor of a crossing with maps that are morphisms at its steps. -/
theorem Corners.isMorphic_factor (N : ℕ) (C : Corners colP)
    {χ : ∀ t t' : CrossingState C.1 C.2.1,
      (crossingWeb C.1 C.2.1 t).Space K →ₗ[K] (crossingWeb C.1 C.2.1 t').Space K}
    (hχ : ∀ t t', CrossingStep C.2.2.1 t t' → MarkedWeb.IsMorphism N (χ t t') 1) :
    (Factor.ofCrossing N C.1 C.2.1 C.2.2.1 χ C.2.2.2.1 C.2.2.2.2).IsMorphic MarkedWeb.varDegree
      ((N : ℤ) + 1)
      (boundaryPower K colP N (C.2.2.2.1 2) + boundaryPower K colP N (C.2.2.2.1 3) -
        (boundaryPower K colP N (C.2.2.2.1 0) + boundaryPower K colP N (C.2.2.2.1 1))) := by
  have h := Factor.isMorphic_ofCrossing (φ := C.2.2.2.1) (hφ := C.2.2.2.2)
    (fun t => sum_rowLeft_mul_rowRight_crossingWeb (K := K) N t) hχ
  have e : ∀ i, boundaryAt K C.2.2.2.1 C.2.2.2.2 (cornerPower C.1 C.2.1 K N i) =
      boundaryPower K colP N (C.2.2.2.1 i) := fun i => boundaryAt_boundaryPower _ _ N i
  simp only [cornerPotential, map_sub, map_add, e] at h
  exact h

end

end FoamCat.ColouredKR
