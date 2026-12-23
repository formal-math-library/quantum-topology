/-
Direct sums of operators on half planes with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Fredholm

/-!
# Direct sums

A complex linear map that is real acts on the sections with real boundary values.  So a term of
order zero that splits off one variable gives an operator that is a direct sum.

## Main results

* `ScaledHalfPlane.exists_constMap`: the action of constant maps.
* `ScaledHalfPlane.isFredholm_index_split`: direct sums are bijective, or Fredholm, if the summands
  are so, and the indices add.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d e : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}
  {F' : ℝ → Submodule ℝ (Fin e → ℂ)}

/-- **Constant maps.**  A complex linear map that carries boundary values to boundary values acts on
sections, and it intertwines the operators whose terms it intertwines. -/
theorem exists_constMap (hX : IsMarking X) (hw : IsWeight X C w) (m : (Fin d → ℂ) →L[ℝ] Fin e → ℂ)
    (hmI : ∀ v, m (Complex.I • v) = Complex.I • m v) (hm : ∀ s : ℝ, ∀ x ∈ F s, m x ∈ F' s) :
    ∃ M : sections X w F →L[ℝ] sections X w F',
      (∀ ξ, (M ξ).1 = (m.prodMap (m.prodMap m)).compLp ξ.1) ∧
      ∀ B B', IsTerm X B → IsTerm X B' → (∀ z ∈ upperHalf \ X, ∀ v, B' z (m v) = m (B z v)) →
        ∀ ξ, operator X w F' B' (M ξ) = m.compLp (operator X w F B ξ) := by
  have hc : 1 ≤ max 1 ‖m‖ := le_max_left _ _
  have hc' (z : ℂ) : scale X z ≤ max 1 ‖m‖ * scale X z :=
    le_mul_of_one_le_left (scale_nonneg X z) hc
  have h0 (z : ℂ) : fderivWithin ℝ (fun _ : ℂ => m) upperHalf z = 0 := fderivWithin_const_apply _
  have h1 : IsMultiplier X w F X w F' (max 1 ‖m‖) fun _ => m :=
    { one_le := hc
      contDiffOn := contDiffOn_const
      boundary := fun s _ => hm s
      norm_le := fun z hz => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hw.pos z (by simpa using hz)).le
      norm_fderiv_le := fun z hz => by
        have := (hw.pos z (by simpa using hz)).le
        have h2 : ‖fderivWithin ℝ (fun _ : ℂ => m) upperHalf z‖ = 0 :=
          (congrArg norm (h0 z)).trans ContinuousLinearMap.opNorm_zero
        rw [h2, mul_zero, mul_zero]
        positivity
      comparable := fun z _ => .inr ⟨hc' z, hc' z⟩ }
  obtain ⟨M, -, hM⟩ := h1.exists_map hX hX hw hw
  have hM' (ξ : sections X w F) : (M ξ).1 = (m.prodMap (m.prodMap m)).compLp ξ.1 := by
    refine Lp.ext ((ae_area_iff hX hw).2 ?_)
    filter_upwards [hM ξ, (ae_area_iff hX hw).1 ((m.prodMap (m.prodMap m)).coeFn_compLp ξ.1),
      ae_restrict_mem_diff X] with z h h' hz
    rw [h, h']
    simp [productRule, h0, (scale_pos hX.1 hz.2).ne', Prod.map]
  refine ⟨M, hM', fun B B' hB hB' h ξ => Lp.ext ((ae_area_iff hX hw).2 ?_)⟩
  filter_upwards [hM ξ, (ae_area_iff hX hw).1 (m.coeFn_compLp (operator X w F B ξ)),
    hB.operator_ae_eq hX hw ξ, hB'.operator_ae_eq hX hw (M ξ), ae_restrict_mem_diff X] with
    z h1 h2 h3 h4 hz
  rw [h4, h1, h2, h3, symbol_productRule (fun v => hmI v) hz.2 hX.1 B B' _, h0, h z hz,
    div_self (scale_pos hX.1 hz.2).ne', one_smul]
  simp

section Split

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {μ : Measure ℂ}

theorem compLp_compLp (A : E →L[ℝ] E') (A' : E' →L[ℝ] E'') (f : Lp E 4 μ) :
    A'.compLp (A.compLp f) = (A'.comp A).compLp f := by
  refine Lp.ext ?_
  filter_upwards [A'.coeFn_compLp (A.compLp f), A.coeFn_compLp f, (A'.comp A).coeFn_compLp f] with
    z h h' h''
  rw [h, h', h'']
  rfl

theorem compLp_eq_self {A : E →L[ℝ] E} (hA : ∀ v, A v = v) (f : Lp E 4 μ) : A.compLp f = f := by
  refine Lp.ext ?_
  filter_upwards [A.coeFn_compLp f] with z h
  rw [h, hA]

theorem compLp_eq_zero {A : E →L[ℝ] E'} (hA : ∀ v, A v = 0) (f : Lp E 4 μ) : A.compLp f = 0 := by
  refine Lp.ext ?_
  filter_upwards [A.coeFn_compLp f, Lp.coeFn_zero E' 4 μ] with z h h'
  rw [h, hA, h']
  rfl

end Split

section Abstract

variable {V V₀ V₁ W W₀ W₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]

omit [CompleteSpace V₀] [CompleteSpace V₁] in
/-- The isomorphism to a direct sum given by projections and inclusions. -/
theorem exists_sumEquiv {P : V →L[ℝ] V₀} {Q : V →L[ℝ] V₁} {I : V₀ →L[ℝ] V} {J : V₁ →L[ℝ] V}
    (hPI : ∀ v, P (I v) = v) (hQJ : ∀ v, Q (J v) = v) (hPJ : ∀ v, P (J v) = 0)
    (hQI : ∀ v, Q (I v) = 0) (hIJ : ∀ v, I (P v) + J (Q v) = v) :
    ∃ e : V ≃L[ℝ] V₀ × V₁, ∀ v, e v = (P v, Q v) :=
  ⟨.equivOfInverse (P.prod Q) (I.coprod J) hIJ fun v => by
    change (P (I v.1 + J v.2), Q (I v.1 + J v.2)) = v
    rw [map_add, map_add, hPI, hQJ, hPJ, hQI, add_zero, zero_add], fun _ => rfl⟩

/-- Direct sums of isomorphisms and of Fredholm operators. -/
theorem isFredholm_of_split {u : V →L[ℝ] W} {u₀ : V₀ →L[ℝ] W₀} {u₁ : V₁ →L[ℝ] W₁}
    (e : V ≃L[ℝ] V₀ × V₁) (f : W ≃L[ℝ] W₀ × W₁)
    (h : ∀ v, f (u v) = (u₀ (e v).1, u₁ (e v).2)) :
    (Function.Bijective u₀ → Function.Bijective u₁ → Function.Bijective u) ∧
      (u₀.IsFredholm → u₁.IsFredholm → u.IsFredholm ∧
        u.toLinearMap.index = u₀.toLinearMap.index + u₁.toLinearMap.index) := by
  have h1 : u = (f.symm : _ →L[ℝ] W) ∘L (u₀.prodMap u₁) ∘L (e : V →L[ℝ] _) := by
    ext1 v
    exact f.eq_symm_apply.2 (h v)
  refine ⟨fun h₀ h₁ => ?_, fun h₀ h₁ => ?_⟩
  · rw [h1]
    exact f.symm.bijective.comp ((h₀.prodMap h₁).comp e.bijective)
  · have h2 := isFredholm_prodMap h₀ h₁
    have h3 := isFredholm_equiv_comp h2.1 e f.symm
    rw [h1]
    exact ⟨h3.1, h3.2.trans h2.2⟩

end Abstract

/-- The projections and inclusions of a direct sum. -/
theorem exists_splitMaps (d : ℕ) :
    ∃ (p : (Fin (d + 1) → ℂ) →L[ℝ] Fin 1 → ℂ) (q : (Fin (d + 1) → ℂ) →L[ℝ] Fin d → ℂ)
      (i : (Fin 1 → ℂ) →L[ℝ] Fin (d + 1) → ℂ) (j : (Fin d → ℂ) →L[ℝ] Fin (d + 1) → ℂ),
      (∀ v, p v = fun _ => v 0) ∧ (∀ v, q v = fun k => v k.succ) ∧
      (∀ v, i v = Fin.cons (v 0) 0) ∧ ∀ v, j v = Fin.cons 0 v :=
  ⟨.pi fun _ => .proj 0, .pi fun k => .proj k.succ,
    .pi (Fin.cons (α := fun _ => (Fin 1 → ℂ) →L[ℝ] ℂ) (.proj 0) fun _ => 0),
    .pi (Fin.cons (α := fun _ => (Fin d → ℂ) →L[ℝ] ℂ) 0 fun k => .proj k), fun _ => rfl,
    fun _ => rfl, fun _ => funext fun k => by refine Fin.cases ?_ (fun k => ?_) k <;> rfl,
    fun _ => funext fun k => by refine Fin.cases ?_ (fun k => ?_) k <;> rfl⟩

section Maps

variable {p : (Fin (d + 1) → ℂ) →L[ℝ] Fin 1 → ℂ} {q : (Fin (d + 1) → ℂ) →L[ℝ] Fin d → ℂ}
  {i : (Fin 1 → ℂ) →L[ℝ] Fin (d + 1) → ℂ} {j : (Fin d → ℂ) →L[ℝ] Fin (d + 1) → ℂ}

/-- The decomposition of sections. -/
theorem exists_splitEquiv (hX : IsMarking X) (hw : IsWeight X C w) (hp : ∀ v, p v = fun _ => v 0)
    (hq : ∀ v, q v = fun k => v k.succ) (hi : ∀ v, i v = Fin.cons (v 0) 0)
    (hj : ∀ v, j v = Fin.cons 0 v) (hpi : ∀ v, p (i v) = v) (hqj : ∀ v, q (j v) = v)
    (hpj : ∀ v, p (j v) = 0) (hqi : ∀ v, q (i v) = 0) (hij : ∀ v, i (p v) + j (q v) = v) :
    ∃ e : sections X w (realBoundary (d + 1)) ≃L[ℝ]
        sections X w (realBoundary 1) × sections X w (realBoundary d),
      (∀ B B', IsTerm X B → IsTerm X B' → (∀ z ∈ upperHalf \ X, ∀ v, B' z (p v) = p (B z v)) →
        ∀ ξ, operator X w (realBoundary 1) B' (e ξ).1 =
          p.compLp (operator X w (realBoundary (d + 1)) B ξ)) ∧
      ∀ B B', IsTerm X B → IsTerm X B' → (∀ z ∈ upperHalf \ X, ∀ v, B' z (q v) = q (B z v)) →
        ∀ ξ, operator X w (realBoundary d) B' (e ξ).2 =
          q.compLp (operator X w (realBoundary (d + 1)) B ξ) := by
  refine (exists_constMap (F := realBoundary (d + 1)) (F' := realBoundary 1) hX hw p
    (fun v => by rw [hp, hp]; rfl) fun s v hv k => by
      rw [hp]; exact hv 0).elim fun P hP => ?_
  refine (exists_constMap (F := realBoundary (d + 1)) (F' := realBoundary d) hX hw q
    (fun v => by rw [hq, hq]; rfl) fun s v hv k => by
      rw [hq]; exact hv k.succ).elim fun Q hQ => ?_
  refine (exists_constMap (F := realBoundary 1) (F' := realBoundary (d + 1)) hX hw i
    (fun v => by
      rw [hi, hi]
      exact funext fun k => Fin.cases rfl (fun k => (mul_zero Complex.I).symm) k) fun s v hv k => by
        rw [hi]
        exact Fin.cases (hv 0) (fun k => rfl) k).elim fun I hI => ?_
  refine (exists_constMap (F := realBoundary d) (F' := realBoundary (d + 1)) hX hw j
    (fun v => by
      rw [hj, hj]
      exact funext fun k => Fin.cases (mul_zero Complex.I).symm (fun k => rfl) k) fun s v hv k => by
        rw [hj]
        exact Fin.cases rfl (fun k => hv k) k).elim fun J hJ => ?_
  refine (exists_sumEquiv (P := P) (Q := Q) (I := I) (J := J)
    (fun ξ => Subtype.ext ?_) (fun ξ => Subtype.ext ?_) (fun ξ => Subtype.ext ?_)
    (fun ξ => Subtype.ext ?_) (fun ξ => Subtype.ext ?_)).elim fun e he =>
      ⟨e, fun B B' hB hB' h ξ => he ξ ▸ hP.2 B B' hB hB' h ξ,
        fun B B' hB hB' h ξ => he ξ ▸ hQ.2 B B' hB hB' h ξ⟩
  · rw [hP.1, hI.1, compLp_compLp]
    exact compLp_eq_self (fun v => Prod.ext (hpi _) (Prod.ext (hpi _) (hpi _))) _
  · rw [hQ.1, hJ.1, compLp_compLp]
    exact compLp_eq_self (fun v => Prod.ext (hqj _) (Prod.ext (hqj _) (hqj _))) _
  · rw [hP.1, hJ.1, compLp_compLp]
    exact compLp_eq_zero (fun v => Prod.ext (hpj _) (Prod.ext (hpj _) (hpj _))) _
  · rw [hQ.1, hI.1, compLp_compLp]
    exact compLp_eq_zero (fun v => Prod.ext (hqi _) (Prod.ext (hqi _) (hqi _))) _
  · change (I (P ξ)).1 + (J (Q ξ)).1 = ξ.1
    rw [hI.1, hP.1, hJ.1, hQ.1, compLp_compLp, compLp_compLp, ← ContinuousLinearMap.add_compLp]
    exact compLp_eq_self (fun v => Prod.ext (hij _) (Prod.ext (hij _) (hij _))) _

end Maps

/-- **Direct sums.**  A decomposition of the fibres, real on the boundary, decomposes the operators
whose terms it decomposes. -/
theorem isFredholm_index_split (hX : IsMarking X) (hw : IsWeight X C w)
    {B : ℂ → (Fin (d + 1) → ℂ) →L[ℝ] Fin (d + 1) → ℂ} {B₀ : ℂ → (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ}
    {B₁ : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hB : IsTerm X B) (hB₀ : IsTerm X B₀)
    (hB₁ : IsTerm X B₁) (h₀ : ∀ z ∈ upperHalf \ X, ∀ v, B z v 0 = B₀ z (fun _ => v 0) 0)
    (h₁ : ∀ z ∈ upperHalf \ X, ∀ v k, B z v (Fin.succ k) = B₁ z (fun k => v k.succ) k) :
    (Function.Bijective (operator X w (realBoundary 1) B₀) →
        Function.Bijective (operator X w (realBoundary d) B₁) →
        Function.Bijective (operator X w (realBoundary (d + 1)) B)) ∧
      ((operator X w (realBoundary 1) B₀).IsFredholm →
        (operator X w (realBoundary d) B₁).IsFredholm →
        (operator X w (realBoundary (d + 1)) B).IsFredholm ∧
        (operator X w (realBoundary (d + 1)) B).toLinearMap.index =
          (operator X w (realBoundary 1) B₀).toLinearMap.index +
          (operator X w (realBoundary d) B₁).toLinearMap.index) := by
  obtain ⟨p, q, i, j, hp, hq, hi, hj⟩ := exists_splitMaps d
  have hpi (v) : p (i v) = v := by
    rw [hp, hi]
    exact funext fun k => congrArg v (Subsingleton.elim 0 k)
  have hqj (v) : q (j v) = v := by
    rw [hq, hj]
    rfl
  have hpj (v) : p (j v) = 0 := by
    rw [hp, hj]
    rfl
  have hqi (v) : q (i v) = 0 := by
    rw [hq, hi]
    rfl
  have hij (v) : i (p v) + j (q v) = v := by
    rw [hp, hq, hi, hj]
    refine funext fun k => ?_
    refine Fin.cases (add_zero _) (fun k => zero_add _) k
  refine (exists_splitEquiv hX hw hp hq hi hj hpi hqj hpj hqi hij).elim fun e he => ?_
  refine (exists_sumEquiv (P := p.compLpL 4 (area X w)) (Q := q.compLpL 4 (area X w))
    (I := i.compLpL 4 (area X w)) (J := j.compLpL 4 (area X w))
    (fun f => (compLp_compLp i p f).trans (compLp_eq_self hpi f))
    (fun f => (compLp_compLp j q f).trans (compLp_eq_self hqj f))
    (fun f => (compLp_compLp j p f).trans (compLp_eq_zero hpj f))
    (fun f => (compLp_compLp i q f).trans (compLp_eq_zero hqi f))
    (fun f => ?_)).elim fun f hf => ?_
  · change i.compLp (p.compLp f) + j.compLp (q.compLp f) = f
    rw [compLp_compLp, compLp_compLp, ← ContinuousLinearMap.add_compLp]
    exact compLp_eq_self hij f
  refine isFredholm_of_split e f fun ξ => ?_
  rw [hf]
  refine Prod.ext (he.1 B B₀ hB hB₀ (fun z hz v => ?_) ξ).symm
    (he.2 B B₁ hB hB₁ (fun z hz v => ?_) ξ).symm
  · rw [hp, hp, h₀ z hz]
    exact funext fun k => congrArg _ (Subsingleton.elim k 0)
  · rw [hq, hq]
    exact funext fun k => (h₁ z hz v k).symm

end ScaledHalfPlane

end
