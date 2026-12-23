/-
Families of differentials at the crossings that agree up to homotopy and scalars.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramComplex
import Canon.Lemmas.FoamCategories.Comparison.HomotopicFactors

/-!
# Families of maps at the crossings

At every crossing the maps of the steps matter only up to homotopy and non-zero scalars: the
states form a chain, so the scalars are absorbed in the bases.

* `FoamCat.ColouredKR.isHomotopyRescaling_ofCrossing`: one crossing.
* `FoamCat.ColouredKR.nonempty_totalHomology_factors_equiv`: the homology of a diagram.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

/-- Units on a chain of states with prescribed quotients at the steps. -/
theorem exists_stateUnits {G : Type*} [CommGroup G] {a b : ℕ} (positive : Bool)
    (c : CrossingState a b → CrossingState a b → G) :
    ∃ μ : CrossingState a b → G, ∀ t t', CrossingStep positive t t' → μ t' = c t t' * μ t := by
  classical
  let step : ℕ → G := fun s =>
    ∏ p ∈ Finset.univ.filter (fun p : CrossingState a b × CrossingState a b =>
      CrossingStep positive p.1 p.2 ∧ (p.1.1 : ℕ) = s), c p.1 p.2
  have hstep : ∀ t t', CrossingStep positive t t' → step t.1 = c t t' := by
    intro t t' h
    refine Finset.prod_eq_single_of_mem (t, t') (by simp [h]) fun p hp hne => absurd ?_ hne
    obtain ⟨-, hp₁, hp₂⟩ := Finset.mem_filter.1 hp
    have e₁ : p.1 = t := Subtype.ext (Fin.ext hp₂)
    refine Prod.ext e₁ (Subtype.ext (Fin.ext ?_))
    rw [e₁] at hp₁
    unfold CrossingStep at h hp₁
    show (p.2.1 : ℕ) = t'.1
    cases positive <;> simp only [Bool.false_eq_true, if_false, if_true] at h hp₁ <;> omega
  refine ⟨fun t => if positive then ∏ s ∈ Finset.Ioc (t.1 : ℕ) b, step s
    else ∏ s ∈ Finset.range t.1, step s, fun t t' h => ?_⟩
  have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  rw [← hstep t t' h]
  unfold CrossingStep at h
  cases positive <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
  · rw [← h, Finset.prod_range_succ, mul_comm]
  · rw [← h, show Finset.Ioc (t'.1 : ℕ) b = insert ((t'.1 : ℕ) + 1) (Finset.Ioc ((t'.1 : ℕ) + 1) b)
      by ext s; simp; omega, Finset.prod_insert (by simp)]

section

variable {k : Type} [CommRing k] {B P : Type} {col : B → ℕ} {colP : P → ℕ}
  {W : MarkedWeb B col} {φ : B → P} {hφ : ∀ b, colP (φ b) = col b}

/-- Expansion takes multiples. -/
theorem expand_smul (c : k) (x : W.Space k) :
    expand W φ hφ (c • x) = c • expand W φ hφ x := by
  induction x using boundary_induction with
  | zero => simp [expand]
  | add x y hx hy => rw [smul_add, expand_add, hx, hy, expand_add, smul_add]
  | basis νb c' g =>
    rw [← smul_assoc, ← map_smul, expand_smul_basisElement, expand_smul_basisElement, map_smul,
      Finsupp.smul_single]

/-- Expansion takes differences. -/
theorem expand_sub (x y : W.Space k) :
    expand W φ hφ (x - y) = expand W φ hφ x - expand W φ hφ y := by
  rw [eq_sub_iff_add_eq, ← expand_add, sub_add_cancel]

end

variable {k : Type} [CommRing k]

/-- **Maps at the steps of one crossing that agree up to homotopy and units.** -/
theorem isHomotopyRescaling_ofCrossing {P : Type} {colP : P → ℕ} {N a b : ℕ} {positive : Bool}
    {χ χ' : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    {φ : Fin 4 → P} {hφ : ∀ i, colP (φ i) = cornerColour a b i}
    (h : ∀ t t', CrossingStep positive t t' →
      ∃ c : kˣ, MarkedWeb.IsNullHomotopic N (χ' t t' - (c : k) • χ t t') 1) :
    (Factor.ofCrossing N a b positive χ φ hφ).IsHomotopyRescaling
      (Factor.ofCrossing N a b positive χ' φ hφ) := by
  classical
  choose c hnull using h
  choose η hlin hhom heq using hnull
  obtain ⟨μ, hμ⟩ := exists_stateUnits positive
    fun t t' => if hs : CrossingStep positive t t' then c t t' hs else (1 : kˣ)
  let F := Factor.ofCrossing N a b positive χ φ hφ
  set Γ := Σ t : CrossingState a b,
    Finset (Fin (crossingWeb a b t).numRows) × ((crossingWeb a b t).InnerVar →₀ ℕ)
  let d : Γ → Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k := fun g =>
    (expand (crossingWeb a b g.1) φ hφ ((crossingWeb a b g.1).differential k N
      (basisElement k (crossingWeb a b g.1) g.2))).mapDomain (Sigma.mk g.1)
  let e : Γ → Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k := fun g =>
    ∑ t', if hs : CrossingStep positive g.1 t' then
      (expand (crossingWeb a b t') φ hφ
        (η g.1 t' hs (basisElement k (crossingWeb a b g.1) g.2))).mapDomain (Sigma.mk t')
    else 0
  refine ⟨fun g => μ g.1, (Factor.ofCrossing N a b positive χ' φ hφ).δ, e, rfl,
    fun g g' hne => ?_, fun g g' hne => ?_, fun g => ?_⟩
  · by_contra hc
    refine hne (Finsupp.mapDomain_of_notMem_range _ _ ?_)
    rintro ⟨x, hx⟩
    exact hc (congrArg μ (congrArg Sigma.fst hx).symm)
  · obtain ⟨t'', u⟩ := g'
    have hne' : e g ⟨t'', u⟩ ≠ 0 := hne
    simp only [e, Finsupp.finsetSum_apply] at hne'
    obtain ⟨t', -, ht'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    split_ifs at ht' with hs
    swap; · simp at ht'
    by_cases ht : t' = t''
    · subst ht
      rw [Finsupp.mapDomain_apply sigma_mk_injective] at ht'
      have hp := expand_mem_gradedPiece (φ := φ) (hφ := hφ)
        (hhom g.1 t' hs _ _ _ (basisElement_mem_piece N g.2)) u
      have hpar : (u.1.card : ZMod 2) = (g.2.1.card : ZMod 2) + 1 := not_imp_comm.1 hp.1 ht'
      refine ⟨?_, ?_⟩
      · change (u.1.card : ZMod 2) + _ = (g.2.1.card : ZMod 2) + _ + 1
        rw [hpar, add_right_comm]
      · simp only [Factor.homDegree, Factor.ofCrossing]
        cases positive <;> simp only [CrossingStep, signOf, Bool.false_eq_true, if_false,
          if_true] at hs ⊢ <;> omega
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => ht (congrArg Sigma.fst hx)] at ht'
      exact absurd rfl ht'
  · obtain ⟨t, u⟩ := g
    have hd : ∀ (t : CrossingState a b) (y : _ →₀ MvPolynomial (Σ p, Fin (colP p)) k),
        Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k) d
            (y.mapDomain (Sigma.mk t)) =
          (Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k)
            (fun u => expand (crossingWeb a b t) φ hφ ((crossingWeb a b t).differential k N
              (basisElement k (crossingWeb a b t) u))) y).mapDomain (Sigma.mk t) := fun t y => by
      rw [Finsupp.linearCombination_mapDomain]
      exact (Finsupp.apply_linearCombination _
        (Finsupp.lmapDomain _ (MvPolynomial (Σ p, Fin (colP p)) k) (Sigma.mk t)) _ y).symm
    have he : ∀ y, Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k) e
          (Finsupp.mapDomain (Sigma.mk t) y) =
        ∑ t', if hs : CrossingStep positive t t' then
          (Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k)
            (fun u => expand (crossingWeb a b t') φ hφ
              (η t t' hs (basisElement k (crossingWeb a b t) u))) y).mapDomain (Sigma.mk t')
        else 0 := fun y => by
      rw [Finsupp.linearCombination_mapDomain]
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz =>
        rw [map_add, hy, hz, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t' _ => ?_
        split_ifs <;> simp [Finsupp.mapDomain_add]
      | single v p =>
        simp only [Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Function.comp_apply]
        rw [show e ⟨t, v⟩ = _ from rfl, Finset.smul_sum]
        exact Finset.sum_congr rfl fun t' _ => by split_ifs <;> simp
    let L : (Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k) →ₗ[MvPolynomial (Σ p, Fin (colP p)) k]
        (Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k) :=
      Finsupp.linearCombination _ fun g => Finsupp.single g (C (μ g.1 : k))
    show @HSub.hSub (Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k)
        (Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k) (Γ →₀ MvPolynomial (Σ p, Fin (colP p)) k) _
        (∑ t', if CrossingStep positive t t' then
          (expand (crossingWeb a b t') φ hφ
            (χ' t t' (basisElement k (crossingWeb a b t) u))).mapDomain (Sigma.mk t')
          else 0)
        (((μ t)⁻¹ : kˣ).val • L
          (∑ t', if CrossingStep positive t t' then
            (expand (crossingWeb a b t') φ hφ
              (χ t t' (basisElement k (crossingWeb a b t) u))).mapDomain (Sigma.mk t')
            else 0)) =
      Finsupp.linearCombination _ e (d ⟨t, u⟩) + Finsupp.linearCombination _ d (e ⟨t, u⟩)
    rw [show d ⟨t, u⟩ = _ from rfl, he, show e ⟨t, u⟩ = _ from rfl, map_sum, map_sum,
      Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t' _ => ?_
    by_cases hs : CrossingStep positive t t'
    swap; · simp [hs]
    simp only [hs, if_true, dif_pos]
    rw [hd, linearCombination_expand (hlin t t' hs), ← Finsupp.mapDomain_add,
      show Finsupp.linearCombination _ (fun v => expand (crossingWeb a b t') φ hφ
          ((crossingWeb a b t').differential k N (basisElement k (crossingWeb a b t') v)))
          (expand (crossingWeb a b t') φ hφ (η t t' hs (basisElement k (crossingWeb a b t) u))) = _
        from linearCombination_expand (isBoundaryLinear_differential N) _, ← expand_add]
    have hr : ∀ y : _ →₀ MvPolynomial (Σ p, Fin (colP p)) k,
        L (y.mapDomain (Sigma.mk t')) = (μ t' : k) • y.mapDomain (Sigma.mk t') := fun y => by
      refine Finsupp.ext fun g => ?_
      rw [totalScale_apply, Finsupp.smul_apply, MvPolynomial.smul_eq_C_mul]
      by_cases ht : g.1 = t'
      · rw [ht]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => ht (congrArg Sigma.fst hx).symm,
          mul_zero, mul_zero]
    have hone : ((μ t)⁻¹ : kˣ).val * (μ t' : k) = (c t t' hs : k) := by
      rw [← Units.val_mul, hμ t t' hs, dif_pos hs, mul_comm, mul_inv_cancel_right]
    rw [hr, smul_smul, hone, ← Finsupp.mapDomain_smul, ← expand_smul, ← Finsupp.mapDomain_sub,
      ← expand_sub]
    exact congrArg (fun x => (expand (crossingWeb a b t') φ hφ x).mapDomain
        (Sigma.mk t' : _ → Γ))
      (LinearMap.congr_fun (heq t t' hs) _)

/-- Two lists of factors built alike from factors that are rescalings of each other have the same
homology. -/
theorem nonempty_totalHomology_lists_equiv {σ α β : Type} {wt : σ → ℤ} {γ : ℤ} (as : List α)
    (cs : List β) (A : α → Factor k σ) (u : α → MvPolynomial σ k) (B B' : β → Factor k σ)
    (v : β → MvPolynomial σ k)
    (hT : IsTotalComplex (fun f : Fin (as.map A ++ cs.map B).length =>
      (as.map A ++ cs.map B)[(f : ℕ)]) wt γ)
    (hA : ∀ a, (A a).IsMorphic wt γ (u a)) (hB : ∀ c, (B c).IsMorphic wt γ (v c))
    (hB' : ∀ c, (B c).IsHomotopyRescaling (B' c)) (ε : ZMod 2) (i j : ℤ) :
    Nonempty (totalHomology (fun f : Fin (as.map A ++ cs.map B).length =>
        (as.map A ++ cs.map B)[(f : ℕ)]) wt ε i j ≃ₗ[k]
      totalHomology (fun f : Fin (as.map A ++ cs.map B').length =>
        (as.map A ++ cs.map B')[(f : ℕ)]) wt ε i j) := by
  have hlen : (as.map A ++ cs.map B).length = (as.map u ++ cs.map v).length := by simp
  refine nonempty_totalHomology_equiv_of_rescaling
    (w := fun i => (as.map u ++ cs.map v)[(i : ℕ)]'(hlen ▸ i.isLt)) hT
    (fun l => forall_getElem_map_append (fun (F : Factor k σ) w => F.IsMorphic wt γ w)
      as cs hA hB l _ _)
    (by simp) (fun l => ?_) ε i j
  exact forall_getElem_map_append (fun F F' : Factor k σ => F.IsHomotopyRescaling F') as cs
    (fun a => Factor.IsHomotopyRescaling.refl (A a)) hB' l _ _

variable {n : ℕ}

/-- **The homology of a diagram sees the maps at the steps of its crossings only up to homotopy
and non-zero scalars.** -/
theorem nonempty_totalHomology_factors_equiv {k : Type} [Field k] [CharZero k] (D : LinkDiagram n)
    (χ χ' : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1)
    (h : ∀ a b positive t t', CrossingStep positive t t' → ∃ c : kˣ,
      MarkedWeb.IsNullHomotopic n (χ' a b positive t t' - (c : k) • χ a b positive t t') 1)
    (ε : ZMod 2) (i j : ℤ) :
    Nonempty (totalHomology (fun f : Fin (factors k D χ).length => (factors k D χ)[(f : ℕ)])
        MarkedWeb.varDegree ε i j ≃ₗ[k]
      totalHomology (fun f : Fin (factors k D χ').length => (factors k D χ')[(f : ℕ)])
        MarkedWeb.varDegree ε i j) :=
  nonempty_totalHomology_lists_equiv _ _ _ _ _ _ _ (isTotalComplex_factors D χ hχ)
    (fun A => Arc.isMorphic_factor n A) (fun C => Corners.isMorphic_factor n C (hχ _ _ _))
    (fun C => isHomotopyRescaling_ofCrossing (h C.1 C.2.1 C.2.2.1)) ε i j

end FoamCat.ColouredKR
