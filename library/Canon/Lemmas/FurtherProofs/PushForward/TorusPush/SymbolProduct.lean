/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LinesInjective
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Determinant
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Frames

/-!
# Linear symbols with trivial representations

A map from a space to the compactification of a sum of lines on which the group acts trivially
pulls the class of a linear symbol back to the product of the pull-backs of the Bott elements of
the lines, up to a sign.

## Main definitions

* `KTheory.SpaceK.pullFixed`: the pull-back along a map to a compactification.

## Main results

* `KTheory.SpaceK.exists_pullFixed_symbolClass`: the product of the Bott elements.
-/

noncomputable section

open Matrix Topology
open scoped OnePoint

namespace KTheory

variable {K : Type*} [Group K] [TopologicalSpace K]

namespace SpaceK

section Fixed

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] [MulAction K V]
  [ContinuousConstSMul K V] (hV : ∀ (k : K) (v : V), k • v = v)

include hV in
omit [TopologicalSpace K] in
/-- Functions on the compactification of a fixed space are fixed. -/
theorem onePointAction_of_fixed (g : K) (F : C(OnePoint V, ℂ)) :
    onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F = F := by
  refine ContinuousMap.ext fun z => ?_
  change F (onePointTranslation _ g⁻¹ z) = F z
  induction z using OnePoint.rec with
  | infty => rw [onePointTranslation_infty]
  | coe w => rw [onePointTranslation_coe, hV]

/-- The pull-back along a map to the compactification of a fixed space. -/
def pullFixed (c : C(X, OnePoint V)) :
    equivariantK0 (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) →+
      SpaceK K X :=
  equivariantK0.map (ContinuousMap.compRightAlgHom ℂ ℂ c) fun g F => by
    rw [onePointAction_of_fixed hV]
    rfl

/-- The pull-back of the class of a symbol between trivial representations. -/
theorem pullFixed_symbolClass {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : K →* Matrix ι ι ℂ} {π : K →* Matrix κ κ ℂ} {c : V → Matrix κ ι ℂ} {q : V → ℝ}
    (hc : IsProperSymbol ρ π c q) (hρ : Continuous ρ) (hπ : Continuous π) (hρ1 : ρ = 1)
    (hπ1 : π = 1) (C : C(X, OnePoint V)) :
    pullFixed hV C (hc.symbolClass hρ hπ) =
      ofIdem (hc.graphProjection.map (ContinuousMap.compRightAlgHom ℂ ℂ C))
        (isIdempotentElem_map_algHom hc.isIdempotentElem_graphProjection _) -
      ofIdem (1 : Matrix κ κ C(X, ℂ)) IsIdempotentElem.one := by
  subst hρ1 hπ1
  refine (map_sub (pullFixed hV C) _ _).trans (congrArg₂ (· - ·) ((map_idemClass _ _ _ _ _).trans
    (idemClass_eq_ofIdem (MonoidHom.ext fun g => fromBlocks_one) _ _ _))
    ((map_idemClass _ _ _ _ _).trans (idemClass_of_eq _ _ _ _ _ ?_)))
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The line of the trivial character is fixed. -/
theorem smul_line (k : K) (v : WeightLine (1 : K →ₜ* Circle)) : k • v = v :=
  (WeightLine.toComplex _).injective (by simp [WeightLine.toComplex_smul])

variable [T2Space V] [LocallyCompactSpace V]

omit [MulAction K V] [ContinuousConstSMul K V] in
/-- The values of functions of two variables along two maps. -/
def evalPair {Y : Type*} [TopologicalSpace Y] (a : C(X, Y)) (b : C(X, OnePoint V)) :
    C(Y, C(OnePoint V, ℂ)) →ₐ[ℂ] C(X, ℂ) where
  toFun F := ⟨fun x => F (a x) (b x), by fun_prop⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

include hV in
/-- Functions of two variables are fixed. -/
theorem evalPair_onePointAction (a : C(X, OnePoint (WeightLine (1 : K →ₜ* Circle))))
    (b : C(X, OnePoint V)) (g : K)
    (F : C(OnePoint (WeightLine (1 : K →ₜ* Circle)), C(OnePoint V, ℂ))) :
    evalPair a b (lineValuesAction 1 (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ))
      fun _ => continuous_id) (continuous_onePointAction V _ _) g F) =
        (1 : K →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ))) g (evalPair a b F) := by
  refine ContinuousMap.ext fun x => ?_
  change onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g
    (F (onePointTranslation _ g⁻¹ (a x))) (b x) = F (a x) (b x)
  rw [onePointAction_of_fixed hV]
  congr 2
  induction a x using OnePoint.rec with
  | infty => rw [onePointTranslation_infty]
  | coe w => rw [onePointTranslation_coe, smul_line]

/-- The pull-back of a product with the Bott element of a line. -/
theorem map_evalPair_bottMul (a : C(X, OnePoint (WeightLine (1 : K →ₜ* Circle))))
    (b : C(X, OnePoint V))
    (m : equivariantK0 (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)) :
    equivariantK0.map (evalPair a b) (evalPair_onePointAction hV a b)
      (bottMul 1 (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (continuous_onePointAction V _ _) m) =
      pullFixed smul_line a (bottElement 1) * pullFixed hV b m := by
  have h := isCommutingPair_line (1 : K →ₜ* Circle) (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ))
    fun _ => continuous_id) (continuous_onePointAction V _ _)
  have h' : IsCommutingPair (lineFunctionAction (1 : K →ₜ* Circle))
      (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (1 : K →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ)))
      ((evalPair a b).comp (scalarFun C(OnePoint V, ℂ) (WeightLine (1 : K →ₜ* Circle))))
      ((evalPair a b).comp (constAlgHom (X := WeightLine (1 : K →ₜ* Circle)))) :=
    ⟨fun _ _ => Commute.all _ _, fun g F => (congrArg _ (h.equivariant_left g F)).trans
      (evalPair_onePointAction hV a b g _), fun g F => (congrArg _ (h.equivariant_right g F)).trans
      (evalPair_onePointAction hV a b g _)⟩
  refine (map_k0Product h _ (evalPair_onePointAction hV a b) h' _ m).trans ?_
  exact (k0Product_map (isCommutingPair_id K X) (ContinuousMap.compRightAlgHom ℂ ℂ a) _
    (ContinuousMap.compRightAlgHom ℂ ℂ b) _ h' _ m).symm

end Fixed

section Lines

variable {X : Type*} [TopologicalSpace X]

/-- The sum of `n` lines with trivial action. -/
abbrev FixedLines (K : Type*) [Group K] [TopologicalSpace K] (n : ℕ) : Type :=
  LinesSpace fun _ : Fin n => (1 : K →ₜ* Circle)

/-- The map `C` collapses the product of the compactified lines, with coordinates `c`. -/
def IsCollapse {n : ℕ} (c : Fin n → C(X, OnePoint (WeightLine (1 : K →ₜ* Circle))))
    (C : C(X, OnePoint (FixedLines K n))) : Prop :=
  ∀ x, (∀ v : FixedLines K n, (∀ i, c i x = v i) → C x = v) ∧ ∀ i, c i x = ∞ → C x = ∞

/-- The collapse is unique. -/
theorem IsCollapse.eq {n : ℕ} {c : Fin n → C(X, OnePoint (WeightLine (1 : K →ₜ* Circle)))}
    {C C' : C(X, OnePoint (FixedLines K n))} (h : IsCollapse c C) (h' : IsCollapse c C') :
    C = C' := by
  ext x
  by_cases hx : ∃ i, c i x = ∞
  · obtain ⟨i, hi⟩ := hx
    rw [(h x).2 i hi, (h' x).2 i hi]
  · choose v hv using fun i => OnePoint.ne_infty_iff_exists.1 (not_exists.1 hx i)
    rw [(h x).1 v fun i => (hv i).symm, (h' x).1 v fun i => (hv i).symm]

/-- The collapse of one more line. -/
def collapseCons {n : ℕ} (c : C(X, OnePoint (WeightLine (1 : K →ₜ* Circle))))
    (C : C(X, OnePoint (FixedLines K n))) : C(X, OnePoint (FixedLines K (n + 1))) :=
  ((linesConsHomeomorph fun _ : Fin (n + 1) => (1 : K →ₜ* Circle)).onePointCongr :
    C(_, _)).comp ((onePointCollapse _ _).comp (c.prodMk C))

/-- It is the collapse of all lines. -/
theorem IsCollapse.cons {n : ℕ} {c : Fin (n + 1) → C(X, OnePoint (WeightLine (1 : K →ₜ* Circle)))}
    {C : C(X, OnePoint (FixedLines K n))} (h : IsCollapse (fun i => c i.succ) C) :
    IsCollapse c (collapseCons (c 0) C) := fun x => by
  have h1 (a b) (ha : c 0 x = a) (hb : C x = b) : collapseCons (c 0) C x =
      (linesConsHomeomorph fun _ : Fin (n + 1) => (1 : K →ₜ* Circle)).onePointCongr
        (onePointCollapse _ _ (a, b)) := by
    rw [← ha, ← hb]
    rfl
  refine ⟨fun v hv => ?_, fun i => Fin.cases (fun h0 => ?_) (fun i hi => ?_) i⟩
  · rw [h1 _ _ (hv 0) ((h x).1 (fun i => v i.succ) fun i => hv i.succ)]
    exact congrArg _ (funext fun i => Fin.cases rfl (fun _ => rfl) i)
  · rw [h1 _ _ h0 rfl]
    rfl
  · rw [h1 _ _ rfl ((h x).2 i hi), onePointCollapse_infty_right]
    rfl

/-- The collapse exists. -/
theorem exists_isCollapse : ∀ {n : ℕ}
    (c : Fin n → C(X, OnePoint (WeightLine (1 : K →ₜ* Circle)))),
    ∃ C : C(X, OnePoint (FixedLines K n)), IsCollapse c C
  | 0, _ => ⟨.const X ((fun i => i.elim0 : FixedLines K 0) : OnePoint (FixedLines K 0)), fun x =>
      ⟨fun v _ => congrArg OnePoint.some (Subsingleton.elim _ v), fun i => i.elim0⟩⟩
  | n + 1, c => by
    obtain ⟨C, hC⟩ := exists_isCollapse fun i => c i.succ
    exact ⟨_, hC.cons⟩

/-- Sums of lines of the trivial character are fixed. -/
theorem smul_lines {n : ℕ} (k : K) (v : FixedLines K n) : k • v = v :=
  funext fun i => smul_line k (v i)

/-- The class of a trivial line. -/
theorem ofIdem_one_of_card {m : Type*} [Fintype m] [DecidableEq m] (hm : Fintype.card m = 1) :
    ofIdem (1 : Matrix m m C(X, ℂ)) IsIdempotentElem.one = (1 : SpaceK K X) := by
  let e : m ≃ Fin 1 := Fintype.equivFinOfCardEq hm
  refine (idemClass_congr continuous_const continuous_const IsIdempotentElem.one
    IsIdempotentElem.one intertwines_one intertwines_one ?_).symm
  have h := idemEquiv_submatrix (σ := (1 : K →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ)))) e
    IsIdempotentElem.one (intertwines_one (ρ := (1 : K →* Matrix (Fin 1) (Fin 1) ℂ)))
  simp only [MonoidHom.one_apply, submatrix_one_equiv] at h
  exact h

/-- The class of the zero bundle. -/
theorem ofIdem_of_isEmpty {m : Type*} [Fintype m] [DecidableEq m] [IsEmpty m]
    (e : Matrix m m C(X, ℂ)) (he : IsIdempotentElem e) : ofIdem e he = (0 : SpaceK K X) :=
  (idemClass_of_eq _ _ IsIdempotentElem.zero _ intertwines_zero (Subsingleton.elim _ _)).trans
    (idemClass_zero continuous_const)

/-- A zero block can be dropped. -/
theorem ofIdem_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {E : Matrix (m ⊕ n) (m ⊕ n) C(X, ℂ)} (hE : IsIdempotentElem E) {e : Matrix m m C(X, ℂ)}
    (he : IsIdempotentElem e) (h : E = fromBlocks e 0 0 0) :
    ofIdem E hE = (ofIdem e he : SpaceK K X) := by
  subst h
  have hq := intertwines_trivial (G := K) e
  exact (idemClass_eq_ofIdem (MonoidHom.ext fun g => fromBlocks_one) (continuous_blockRep
    continuous_const continuous_const) hE (hq.fromBlocks intertwines_zero intertwines_zero
      intertwines_zero)).symm.trans (idemClass_congr _ _ _ _ _ _
        (idemEquiv_fromBlocks_zero (π := (1 : K →* Matrix n n ℂ)) he hq))

universe v w

/-- **The class of a linear symbol with trivial representations is the product of the Bott
elements** of the lines, up to a sign. -/
theorem exists_pullFixed_symbolClass : ∀ {n : ℕ} {ι κ : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ : K →* Matrix ι ι ℂ} {π : K →* Matrix κ κ ℂ}
    {L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ}
    (h : IsLinearSymbol (fun _ => (1 : K →ₜ* Circle)) ρ π L), ρ = 1 → π = 1 →
    Fintype.card ι + Fintype.card κ = 2 ^ n →
    ∃ ε : ℤˣ, ∀ {X : Type w} [TopologicalSpace X]
      (c : Fin n → C(X, OnePoint (WeightLine (1 : K →ₜ* Circle))))
      (C : C(X, OnePoint (FixedLines K n))), IsCollapse c C →
        pullFixed smul_lines C
          (h.isProperSymbol.symbolClass h.continuous_source h.continuous_target) =
        (ε : ℤ) • ∏ i, pullFixed smul_line (c i) (bottElement 1) := by
  intro n
  induction n with
  | zero =>
    intro ι κ _ _ _ _ ρ π L h hρ hπ hcard
    let x₀ : FixedLines K 0 := fun i => i.elim0
    have hval : IsProperSymbol.graphValue (fun x : FixedLines K 0 => L (linesCoord x))
        (fun x => linesNorm (linesCoord x)) x₀ = fromBlocks 1 0 0 0 := by
      have h0 : linesCoord x₀ = 0 := Subsingleton.elim _ _
      simp only [IsProperSymbol.graphValue, h0, map_zero]
      simp [linesNorm]
    have key {X : Type w} [TopologicalSpace X]
        (c : Fin 0 → C(X, OnePoint (WeightLine (1 : K →ₜ* Circle))))
        (C : C(X, OnePoint (FixedLines K 0))) (hC : IsCollapse c C) :
        pullFixed smul_lines C
          (h.isProperSymbol.symbolClass h.continuous_source h.continuous_target) =
        ofIdem (1 : Matrix ι ι C(X, ℂ)) IsIdempotentElem.one -
          ofIdem (1 : Matrix κ κ C(X, ℂ)) IsIdempotentElem.one := by
      obtain rfl : C = .const X (x₀ : OnePoint (FixedLines K 0)) :=
        ContinuousMap.ext fun x => (hC x).1 _ fun i => i.elim0
      rw [pullFixed_symbolClass _ _ _ _ hρ hπ, sub_left_inj]
      have h0 : h.isProperSymbol.graphProjection.map (ContinuousMap.compRightAlgHom ℂ ℂ
          (.const X (x₀ : OnePoint (FixedLines K 0)))) =
          fromBlocks (1 : Matrix ι ι C(X, ℂ)) 0 0 0 := by
        refine Matrix.ext fun a b => ContinuousMap.ext fun x =>
          (congrFun (congrFun hval a) b).trans ?_
        rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply]
        split_ifs <;> rfl
      exact ofIdem_fromBlocks_zero _ _ h0
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with hk | hk
    · have := Fintype.card_eq_zero_iff.1 hk
      refine ⟨1, fun {X} _ c C hc => ?_⟩
      rw [key c C hc, ofIdem_of_isEmpty (m := κ), ofIdem_one_of_card (m := ι) (by omega)]
      simp
    · have := Fintype.card_eq_zero_iff.1 (show Fintype.card ι = 0 by omega)
      refine ⟨-1, fun {X} _ c C hc => ?_⟩
      rw [key c C hc, ofIdem_of_isEmpty (m := ι), ofIdem_one_of_card (m := κ) (by omega)]
      simp
  | succ n ih =>
    intro ι κ _ _ _ _ ρ π L h hρ hπ hcard
    obtain ⟨p, hp, ρ', π', M, U, W, hM, hU, hU', hW, hW', hρU, hπW, hLU⟩ := h.exists_splitting
    have hblock (g : K) : blockRep ρ' (charTwist 1 π') g = 1 := by
      have h1 := congrArg (Uᴴ * ·) (hρU g)
      simp only [hρ, MonoidHom.one_apply, Matrix.one_mul, ← Matrix.mul_assoc, hU] at h1
      exact h1.symm
    have hρ' : ρ' = 1 := MonoidHom.ext fun g => by
      have h1 := congrArg toBlocks₁₁ (hblock g)
      simpa [← fromBlocks_one] using h1
    have hπ' : π' = 1 := MonoidHom.ext fun g => by
      have h1 := congrArg toBlocks₂₂ (hblock g)
      simpa [← fromBlocks_one] using h1
    have hcard' : Fintype.card {i // p i} + Fintype.card {i // ¬p i} = 2 ^ n := by
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl p)]
      rw [← h.card_eq, pow_succ] at hcard
      omega
    obtain ⟨ε, hε⟩ := ih hM hρ' hπ' hcard'
    refine ⟨ε, fun {X} _ c C hC => ?_⟩
    obtain ⟨C', hC'⟩ := exists_isCollapse fun i => c i.succ
    obtain rfl := hC.eq hC'.cons
    let χ (_ : Fin (n + 1)) : K →ₜ* Circle := 1
    have h₁ := continuous_blockRep hM.continuous_source
      (continuous_charTwist 1 hM.continuous_target)
    have h₂ := continuous_blockRep (continuous_charTwist 1 hM.continuous_source)
      hM.continuous_target
    have hclass : (hM.isProperSymbol.lineSymbol 1).symbolClass h₁ h₂ =
        (h.isProperSymbol.comp_homeomorph (linesConsHomeomorph χ)
          (linesConsHomeomorph_smul χ)).symbolClass h.continuous_source h.continuous_target := by
      suffices ∀ q, q = lineNorm 1 (fun x : FixedLines K n => linesNorm (linesCoord x)) →
          ∀ hs : IsProperSymbol ρ π (fun x => L (linesCoord (linesConsHomeomorph χ x))) q,
            (hM.isProperSymbol.lineSymbol 1).symbolClass h₁ h₂ =
              hs.symbolClass h.continuous_source h.continuous_target from
        this _ (funext fun x => by rw [linesCoord_linesConsHomeomorph, linesNorm_cons]; rfl) _
      rintro q rfl hs
      exact hs.symbolClass_conj (hM.isProperSymbol.lineSymbol 1) U W hU hU' hW hW' hρU hπW
        (fun x => by rw [linesCoord_linesConsHomeomorph]; exact hLU _ _) _ _ _ _
    rw [Fin.prod_univ_succ, ← mul_smul_comm, ← hε _ _ hC', ← map_evalPair_bottMul,
      ← hM.isProperSymbol.map_symbolClass_lineSymbol, hclass,
      ← h.isProperSymbol.map_symbolClass_comp (linesConsHomeomorph χ) (linesConsHomeomorph_smul χ)]
    refine Eq.symm ((k0_map_map_eq _ _ _ _ (ContinuousMap.compRightAlgHom ℂ ℂ
      ((onePointCollapse _ _).comp ((c 0).prodMk C'))) (fun g F => ?_) (fun _ => rfl) _).trans
      (k0_map_map_eq _ _ _ _ _ _ (fun _ => rfl) _))
    rw [onePointAction_of_fixed fun k v => Prod.ext (smul_line k v.1) (smul_lines k v.2)]
    rfl

end Lines

end SpaceK

end KTheory
