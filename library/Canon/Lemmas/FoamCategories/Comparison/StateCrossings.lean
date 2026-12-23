/-
The states of the crossings in a tensor product of factors.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramComplex
import Canon.Lemmas.FoamCategories.Comparison.StateComplex

/-!
# The differential of the complex between tuples of states

When the state of a basis element of a factor gives its homological degree, `δ` between two tuples
of states acts at the one factor that changes, with the sign of the degrees before it.

* `FoamCat.ColouredKR.totalDelta_mem_totalPiece`: `δ` has degree `(1, 0)`.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ : Type} [CommRing k] {m : ℕ} {F : Fin m → Factor k σ} {wt : σ → ℤ}

/-- The differential of the complex of a factor keeps the parity and the quantum degree and
raises the homological degree by one. -/
def Factor.IsDeltaGraded (G : Factor k σ) (wt : σ → ℤ) : Prop :=
  ∀ g, G.δ g ∈ gradedPiece wt (fun h => (G.parity h, G.homDegree h)) G.qDegree
    (G.parity g, G.homDegree g + 1) (G.qDegree g)

/-- The factor of a crossing with morphisms of degree one is graded. -/
theorem Factor.isDeltaGraded_ofCrossing {P : Type} {colP : P → ℕ} {N a b : ℕ} {positive : Bool}
    {χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hχ : ∀ t t', CrossingStep positive t t' → MarkedWeb.IsMorphism N (χ t t') 1)
    (φ : Fin 4 → P) (hφ : ∀ i, colP (φ i) = cornerColour a b i) :
    (Factor.ofCrossing N a b positive χ φ hφ).IsDeltaGraded MarkedWeb.varDegree := by
  classical
  rintro ⟨t, g⟩
  dsimp only [Factor.δ, Factor.ofCrossing]
  refine Submodule.sum_mem _ fun t' _ => ?_
  split_ifs with hstep
  swap; · exact zero_mem _
  have hp := expand_mem_gradedPiece (φ := φ) (hφ := hφ)
    ((hχ t t' hstep).2.1 _ _ _ (basisElement_mem_piece N g))
  rintro ⟨t'', g'⟩
  by_cases ht : t' = t''
  · subst ht
    rw [Finsupp.mapDomain_apply sigma_mk_injective]
    obtain ⟨h₁, h₂⟩ := hp g'
    refine ⟨fun hne => h₁ fun e => hne ?_, ?_⟩
    · refine Prod.ext ?_ ?_
      · change (g'.1.card : ZMod 2) + _ = (g.1.card : ZMod 2) + _
        simp only at e
        rw [e, add_zero]
      · simp only [Factor.homDegree]
        cases positive <;> simp only [CrossingStep, signOf, Bool.false_eq_true, if_false,
          if_true] at hstep ⊢ <;> omega
    · convert h₂ using 1
      simp only [Factor.qDegree]
      cases positive <;> simp only [CrossingStep, signOf, Bool.false_eq_true, if_false,
        if_true] at hstep ⊢ <;> omega
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => ht (congrArg Sigma.fst hx)]
    exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k _ _⟩

/-- The value of a family at one place of a tuple, as a linear map. -/
def slotMap (c : ∀ i, (F i).Gen → (F i).Gen →₀ MvPolynomial σ k) (i : Fin m) :
    Total F →ₗ[MvPolynomial σ k] Total F :=
  Finsupp.linearCombination (MvPolynomial σ k) fun g => (c i (g i)).mapDomain (Function.update g i)

/-- `δ` of a tensor product on a basis element. -/
theorem totalDelta_single (g : ∀ i, (F i).Gen) (p : MvPolynomial σ k) :
    totalDelta F (Finsupp.single g p) = ∑ i, ((homDegreeBefore F g i).negOnePow : ℤ) •
      slotMap (fun l => (F l).δ) i (Finsupp.single g p) := by
  simp only [totalDelta, slotMap, Finsupp.linearCombination_single, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- **`δ` has degree `(1, 0)`.** -/
theorem totalDelta_mem_totalPiece (hG : ∀ l, (F l).IsDeltaGraded wt) {ε : ZMod 2} {i j : ℤ}
    {x : Total F} (hx : x ∈ totalPiece F wt ε i j) :
    totalDelta F x ∈ totalPiece F wt ε (i + 1) j := by
  classical
  rw [totalPiece_eq] at hx ⊢
  rw [← add_zero j]
  refine map_mem_gradedPiece (f := fun a : ZMod 2 × ℤ => (a.1, a.2 + 1)) (γ := 0)
    (φ := RingHom.id _) (fun _ _ h => h) (fun g => ?_) hx
  rw [totalDelta_single]
  refine sum_mem fun l _ => zsmul_mem ?_ _
  rw [slotMap, Finsupp.linearCombination_single, one_smul,
    ← Finsupp.sum_single ((F l).δ (g l)), Finsupp.sum, Finsupp.mapDomain_finsetSum]
  refine sum_mem fun u hu => ?_
  obtain ⟨hp, hh⟩ := Prod.ext_iff.1 (not_imp_comm.1 ((hG l (g l)) u).1
    (Finsupp.mem_support_iff.1 hu))
  simp only at hp hh
  rw [Finsupp.mapDomain_single, ← mul_one ((F l).δ (g l) u), ← smul_eq_mul, ← Finsupp.smul_single,
    show ((totalLabel F g).1, (totalLabel F g).2 + 1) = totalLabel F (Function.update g l u) by
      simp only [totalLabel, sum_update (fun l x => (F l).parity x) g l u,
        sum_update (fun l x => (F l).homDegree x) g l u, Finset.mem_univ, if_true, hp, hh,
        sub_self, add_zero, add_sub_cancel_left],
    show totalDegree F g + 0 = ((F l).qDegree (g l) - (F l).qDegree u) +
        totalDegree F (Function.update g l u) by
      simp only [totalDegree, sum_update (fun l x => (F l).qDegree x) g l u, Finset.mem_univ,
        if_true]
      ring]
  exact smul_mem_gradedPiece ((hG l (g l)) u).2 (single_one_mem_gradedPiece _)

/-- `δ` takes cycles to cycles one degree higher. -/
theorem totalDelta_mem_cyclePart {γ : ℤ} (hT : IsTotalComplex F wt γ)
    (hG : ∀ l, (F l).IsDeltaGraded wt) {ε : ZMod 2} {i j : ℤ} {x : Total F}
    (hx : x ∈ cyclePart F wt ε i j) : totalDelta F x ∈ cyclePart F wt ε (i + 1) j :=
  ⟨totalDelta_mem_totalPiece hG hx.1, LinearMap.mem_ker.2 (hT.cycle x hx.2)⟩

section States

variable {S : Fin m → Type} {st : ∀ i, (F i).Gen → S i} {deg : ∀ i, S i → ℤ}

/-- Tuples that do not differ at exactly one factor are not joined. -/
theorem stateProj_totalDelta_stateIncl_eq_zero
    (hdeg : ∀ i g, (F i).homDegree g = deg i (st i g))
    (hδ : ∀ i g h, (F i).δ g h ≠ 0 → (F i).homDegree h = (F i).homDegree g + 1)
    {s s' : ∀ i, S i} (h : ¬ ∃ i, (∀ l ≠ i, s' l = s l) ∧ deg i (s' i) = deg i (s i) + 1)
    (x : Total (stateFamily F st s)) :
    stateProj F st s' (totalDelta F (stateIncl F st s x)) = 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | single g p =>
    rw [stateIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, totalDelta_single, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_zsmul, slotMap, Finsupp.linearCombination_single, map_smul]
    refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
    ext1 g'
    refine Finsupp.notMem_support_iff.1 fun hg' => ?_
    have hm : stateGen F st s' g' ∈
        (((F l).δ ((g l).1)).mapDomain
          (Function.update (stateGen F st s g) l)).support :=
      Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hg' h0
    obtain ⟨u, hu, e⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
    refine h ⟨l, fun l' hl' => ?_, ?_⟩
    · have e₁ := congrArg (st l') (congrFun e l')
      rw [Function.update_of_ne hl'] at e₁
      exact (g' l').2.symm.trans (e₁.symm.trans (g l').2)
    · have e₁ := congrArg (F l).homDegree (congrFun e l)
      rw [Function.update_self, hδ l _ u (Finsupp.mem_support_iff.1 hu)] at e₁
      have e₂ : (F l).homDegree (stateGen F st s' g' l) = deg l (s' l) :=
        (hdeg l _).trans (congrArg (deg l) (g' l).2)
      have e₃ : (F l).homDegree (g l).1 = deg l (s l) :=
        (hdeg l _).trans (congrArg (deg l) (g l).2)
      omega

end States

end FoamCat.ColouredKR

end
