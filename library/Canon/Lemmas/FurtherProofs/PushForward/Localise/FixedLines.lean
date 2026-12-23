/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CharacterTwist
import Canon.Lemmas.KTheory.FHT.ThomRestrict
import Canon.Lemmas.KTheory.Spinors.ThomPullback
import Canon.Lemmas.FurtherProofs.PushForward.RepUnits
import Canon.Lemmas.FurtherProofs.PushForward.ThomImage

/-!
# The Thom class on the fixed vectors of an element

An element `t` of a connected commutative group fixes some of the lines of a representation with
spinors.  Over these the Thom class is the class of a linear symbol times the product of the
differences `1 - χ` for the characters `χ` of the other lines, whose character at `t` is not zero.

## Main results

* `KTheory.IsLinearSymbol.exists_fixed`: the restriction of a linear symbol to the fixed lines.
* `KTheory.SpinorModule.exists_fixedLines`: what the restricted Thom class kills.
-/

noncomputable section

open Matrix

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The class of an idempotent times a character. -/
theorem twistClass_idemClass {R ι : Type*} [Semiring R] [Algebra ℂ R] [Fintype ι] [DecidableEq ι]
    {σ : G →* (R →ₐ[ℂ] R)} {ν : G →* ℂ} (hν : Continuous ν) {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {e : Matrix ι ι R} (he : IsIdempotentElem e) (heq : Intertwines σ ρ ρ e) :
    twistClass hν (idemClass σ ρ hρ e he heq) =
      idemClass σ (scalarTwistRep ν ρ) (hν.smul hρ) e he (heq.scalarTwist ν) :=
  twistClass_of hν _

/-- A class of representations times a character acts as the product. -/
theorem repAct_twistClass {R : Type*} [Semiring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)} {ν : G →* ℂ}
    (hν : Continuous ν) (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (z : equivariantK0 σ) :
    repAct (twistClass hν r) z = twistClass hν (repAct r z) := by
  have h := isCommutingPair_numbers σ
  have h' : IsCommutingPair σ (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σ (AlgHom.id ℂ R) (Algebra.ofId ℂ R) :=
    ⟨fun a b => (h.commute b a).symm, h.equivariant_right, h.equivariant_left⟩
  exact (k0Product_comm h h' _ z).symm.trans ((k0Product_twistClass hν h' z r).trans
    (congrArg _ (k0Product_comm h h' r z)))

section symbol

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ} {q : X → ℝ}

omit [TopologicalSpace G] [ContinuousConstSMul G X] in
/-- A symbol between representations times a character. -/
theorem IsProperSymbol.twist (hc : IsProperSymbol ρ π c q) (ν : G →* ℂ) :
    IsProperSymbol (scalarTwistRep ν ρ) (scalarTwistRep ν π) c q where
  continuous_symbol := hc.continuous_symbol
  continuous_norm := hc.continuous_norm
  nonneg := hc.nonneg
  tendsto := hc.tendsto
  conjTranspose_mul := hc.conjTranspose_mul
  mul_conjTranspose := hc.mul_conjTranspose
  equivariant g x := by
    rw [scalarTwistRep_apply, scalarTwistRep_apply, Matrix.smul_mul, Matrix.mul_smul,
      hc.equivariant]
  invariant := hc.invariant

/-- Its class. -/
theorem IsProperSymbol.symbolClass_twist (hc : IsProperSymbol ρ π c q) (hρ : Continuous ρ)
    (hπ : Continuous π) {ν : G →* ℂ} (hν : Continuous ν) :
    (hc.twist ν).symbolClass (hν.smul hρ) (hν.smul hπ) = twistClass hν (hc.symbolClass hρ hπ) := by
  have h : scalarTwistRep ν (blockRep ρ π) = blockRep (scalarTwistRep ν ρ) (scalarTwistRep ν π) :=
    MonoidHom.ext fun g => by simp [scalarTwistRep_apply, fromBlocks_smul]
  simp only [IsProperSymbol.symbolClass, map_sub, twistClass_idemClass, h]
  rfl

/-- **A symbol that exchanges the two parts.**  In suitable bases it is a smaller symbol and its
adjoint, which is multiplied with a character. -/
theorem IsProperSymbol.symbolClass_exchange {ι' κ' : Type*} [Fintype ι'] [DecidableEq ι']
    [Fintype κ'] [DecidableEq κ'] {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ}
    {c' : X → Matrix κ' ι' ℂ} (hc' : IsProperSymbol ρ' π' c' q) (hc : IsProperSymbol ρ π c q)
    (hρ' : Continuous ρ') (hπ' : Continuous π') (hρ : Continuous ρ) (hπ : Continuous π)
    {ν : G →* ℂ} (hν : Continuous ν) {U : Matrix ι' (ι ⊕ κ) ℂ} {W : Matrix κ' (ι ⊕ κ) ℂ}
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (hρU : ∀ g, ρ' g * U = U * blockRep ρ (scalarTwistRep ν π) g)
    (hπW : ∀ g, π' g * W = W * blockRep (scalarTwistRep ν ρ) π g)
    (hcc : ∀ x, c' x * U = W * Matrix.fromBlocks 0 (-(c x)ᴴ) (c x) 0) :
    hc'.symbolClass hρ' hπ' = hc.symbolClass hρ hπ - twistClass hν (hc.symbolClass hρ hπ) := by
  have hρν : Continuous (scalarTwistRep ν ρ) := hν.smul hρ
  have hπν : Continuous (scalarTwistRep ν π) := hν.smul hπ
  let E : Matrix (ι ⊕ κ) (κ ⊕ ι) ℂ := Matrix.fromBlocks 0 (-1) 1 0
  have hE : Eᴴ * E = 1 := by simp [E, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hE' : E * Eᴴ = 1 := by simp [E, fromBlocks_conjTranspose, fromBlocks_multiply]
  refine (hc'.symbolClass_conj (hc.fromBlocks (hc.twist ν).adjoint) U (W * E) hU hU' ?_ ?_ hρU
    (fun g => ?_) (fun x => ?_) hρ' hπ' (continuous_blockRep hρ hπν)
    (continuous_blockRep hπ hρν)).symm.trans
      ((hc.symbolClass_fromBlocks (hc.twist ν).adjoint hρ hπ hπν hρν).trans
        ((congrArg _ (((hc.twist ν).symbolClass_adjoint hρν hπν).trans
          (congrArg _ (hc.symbolClass_twist hρ hπ hν)))).trans (sub_eq_add_neg _ _).symm))
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hE]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, hE', Matrix.one_mul, hW']
  · rw [← Matrix.mul_assoc, hπW, Matrix.mul_assoc, Matrix.mul_assoc]
    simp [E, fromBlocks_multiply]
  · rw [hcc, Matrix.mul_assoc]
    simp [E, fromBlocks_multiply]

end symbol

namespace IsLinearSymbol

universe v

variable {n : ℕ} {χ : Fin n → (G →ₜ* Circle)} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
  {L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ}

/-- A linear symbol along an equivariant isometry. -/
theorem comp (h : IsLinearSymbol χ ρ π L) {m : ℕ} {χ' : Fin m → (G →ₜ* Circle)}
    (s : (Fin m → ℂ) →ₗ[ℝ] (Fin n → ℂ))
    (hs : ∀ g w i, s (fun j => (χ' j g : ℂ) * w j) i = χ i g * s w i)
    (hn : ∀ w, linesNorm (s w) = linesNorm w) : IsLinearSymbol χ' ρ π (L ∘ₗ s) where
  conjTranspose_mul v := (h.conjTranspose_mul _).trans (by rw [hn])
  mul_conjTranspose v := (h.mul_conjTranspose _).trans (by rw [hn])
  equivariant g v := (h.equivariant g _).trans
    (congrArg (fun w => L w * ρ g) (funext fun i => (hs g v i).symm))
  continuous_source := h.continuous_source
  continuous_target := h.continuous_target

/-- **The restriction of a linear symbol to the lines that `t` fixes** has the class of a linear
symbol there times a class of representations whose character does not vanish at `t`. -/
theorem exists_fixed (t : G) : ∀ {n : ℕ} {χ : Fin n → (G →ₜ* Circle)} {ι κ : Type v} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    {L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ} (h : IsLinearSymbol χ ρ π L),
    Fintype.card ι + Fintype.card κ = 2 ^ n →
    ∃ (m : ℕ) (χ' : Fin m → (G →ₜ* Circle)) (ι' κ' : Type v) (_ : Fintype ι') (_ : DecidableEq ι')
      (_ : Fintype κ') (_ : DecidableEq κ') (ρ' : G →* Matrix ι' ι' ℂ) (π' : G →* Matrix κ' κ' ℂ)
      (M : (Fin m → ℂ) →ₗ[ℝ] Matrix κ' ι' ℂ) (hM : IsLinearSymbol χ' ρ' π' M)
      (s : (Fin m → ℂ) →ₗ[ℝ] (Fin n → ℂ)) (c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))),
      Fintype.card ι' + Fintype.card κ' = 2 ^ m ∧ (∀ i, χ' i t = 1) ∧
      (∀ g w i, s (fun j => (χ' j g : ℂ) * w j) i = χ i g * s w i) ∧
      (∀ w, linesNorm (s w) = linesNorm w) ∧ equivariantK0.character t c ≠ 0 ∧
      ∀ hs : IsLinearSymbol χ' ρ π (L ∘ₗ s),
        hs.isProperSymbol.symbolClass h.continuous_source h.continuous_target =
          repAct c (hM.isProperSymbol.symbolClass hM.continuous_source hM.continuous_target) := by
  intro n
  induction n with
  | zero =>
    intro χ ι κ _ _ _ _ ρ π L h hcard
    exact ⟨0, χ, ι, κ, _, _, _, _, ρ, π, L, h, LinearMap.id, repOne G, hcard, fun i => i.elim0,
      fun _ _ _ => rfl, fun _ => rfl, by rw [character_repOne]; exact one_ne_zero,
      fun hs => (repAct_repOne _).symm⟩
  | succ n ih =>
    intro χ ι κ _ _ _ _ ρ π L h hcard
    by_cases hall : ∀ i, χ i t = 1
    · exact ⟨n + 1, χ, ι, κ, _, _, _, _, ρ, π, L, h, LinearMap.id, repOne G, hcard, hall,
        fun _ _ _ => rfl, fun _ => rfl, by rw [character_repOne]; exact one_ne_zero,
        fun hs => (repAct_repOne _).symm⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      let σ := Equiv.swap 0 i
      let r : (Fin (n + 1) → ℂ) →ₗ[ℝ] (Fin (n + 1) → ℂ) := LinearMap.funLeft ℝ ℂ σ
      have hr : ∀ v j, r v j = v (σ j) := fun _ _ => rfl
      have hσ : ∀ j, σ (σ j) = j := fun j => Equiv.swap_apply_self _ _ j
      have hrs : ∀ g w j, r (fun j => (χ (σ j) g : ℂ) * w j) j = χ j g * r w j := fun g w j => by
        rw [hr, hr, hσ]
      have hrn : ∀ w, linesNorm (r w) = linesNorm w := fun w => Equiv.sum_comp σ fun i => ‖w i‖ ^ 2
      obtain ⟨p, _, ρ₁, π₁, M₁, U, W, hM₁, hU, hU', hW, hW', hρU, hπW, hLU⟩ :=
        (h.comp (χ' := fun j => χ (σ j)) r hrs hrn).exists_splitting
      have hcard₁ : Fintype.card {i // p i} + Fintype.card {i // ¬p i} = 2 ^ n := by
        rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl p)]
        rw [← h.card_eq, pow_succ] at hcard
        omega
      obtain ⟨m, χ', ι', κ', _, _, _, _, ρ', π', M, hM, s, c, hcard', hχ', hs, hsn, hc, hclass⟩ :=
        ih hM₁ hcard₁
      let z : (Fin n → ℂ) →ₗ[ℝ] (Fin (n + 1) → ℂ) :=
        LinearMap.pi (Fin.cons 0 fun i => LinearMap.proj i)
      have hz : ∀ v, z v = Fin.cons 0 v := fun v => funext fun j => by
        refine Fin.cases rfl (fun _ => rfl) j
      let ν : G →* ℂ := Circle.coeHom.comp (χ i).toMonoidHom
      have hν : Continuous ν := continuous_subtype_val.comp (χ i).continuous
      refine ⟨m, χ', ι', κ', _, _, _, _, ρ', π', M, hM, r ∘ₗ z ∘ₗ s, c - twistClass hν c, hcard',
        hχ', fun g w j => ?_, fun w => ?_, ?_, fun hs' => ?_⟩
      · have hw : z (s fun j => (χ' j g : ℂ) * w j) = fun j => (χ (σ j) g : ℂ) * z (s w) j := by
          rw [hz, hz]
          funext j
          refine Fin.cases (by simp) (fun k => ?_) j
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hs g w k
        show r (z (s fun j => (χ' j g : ℂ) * w j)) j = _
        rw [hw]
        exact hrs g (z (s w)) j
      · show linesNorm (r (z (s w))) = _
        rw [hrn, hz, linesNorm_cons, hsn]
        simp
      · rw [map_sub, character_twistClass]
        have h1 : ν t ≠ 1 := fun h1 => hi (Subtype.ext h1)
        intro h0
        have h2 : (1 - ν t) * equivariantK0.character t c = 0 := by rw [← h0]; ring
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h1 (sub_eq_zero.mp h3).symm
        · exact hc h3
      · have hσ0 : χ (σ 0) = χ i := congrArg χ (Equiv.swap_apply_left 0 i)
        have hs₁ := hM₁.comp s hs hsn
        refine (hs'.isProperSymbol.symbolClass_exchange hs₁.isProperSymbol h.continuous_source
          h.continuous_target hM₁.continuous_source hM₁.continuous_target hν hU hU' hW hW'
          (fun g => ?_) (fun g => ?_) fun x => ?_).trans ?_
        · rw [hρU g, hσ0]
          rfl
        · rw [hπW g, hσ0]
          rfl
        · have := hLU 0 (s (linesCoord x))
          rw [zero_smul, map_zero, zero_smul] at this
          exact (congrArg (fun y => L (r y) * U) (hz _)).trans this
        · rw [hclass hs₁, ← repAct_twistClass, map_sub, AddMonoidHom.sub_apply]

end IsLinearSymbol

/-- The exterior product is linear over the representation ring in the functions. -/
theorem exteriorMul_repAct {X R : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [NormedRing R] [NormedAlgebra ℂ R] (σ : G →* (R →ₐ[ℂ] R))
    (hσ : ∀ g, Continuous (σ g)) (c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)))
    (b : equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id))
    (y : equivariantK0 σ) :
    exteriorMul X σ hσ (repAct c b) y = exteriorMul X σ hσ b (repAct c y) :=
  (k0Product_assoc (isCommutingPair_numbers _) (isCommutingPair_scalarFun X σ hσ)
    (isCommutingPair_scalarFun X σ hσ) (isCommutingPair_numbers _)
    (fun _ => AlgHom.commutes _ _) (fun _ => rfl) (fun _ => rfl) c b y).trans
      (k0Product_scalars_left _ _ _ c b y)

namespace SpinorModule

variable {K V : Type*} [Group K] [IsMulCommutative K] [TopologicalSpace K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q) (φ : K →ₜ* G) (t : K)

/-- **The Thom class on fixed vectors** of an element of a connected commutative group.  They are a
sum of lines, and what the restricted class kills is killed by a class of representations whose
character does not vanish at the element. -/
theorem exists_fixedLines : ∃ (m : ℕ) (χ : Fin m → (K →ₜ* Circle)) (v : LinesSpace χ → V)
    (hv : IsProperMap v) (hvg : ∀ (k : K) w, v (k • w) = φ.toMonoidHom k • v w)
    (c : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))), (∀ w : LinesSpace χ, t • w = w) ∧
      equivariantK0.character t c ≠ 0 ∧ ∀ {R : Type} [NormedRing R] [NormedAlgebra ℂ R]
        [CompleteSpace R] (σ : K →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) (y : equivariantK0 σ),
        exteriorMul (LinesSpace χ) σ hσ (equivariantK0.map (scalarValues K (LinesSpace χ))
          scalarValues_action (scalarPull (map_continuous φ) hv hvg S.thomClass)) y = 0 →
            repAct c y = 0 := by
  have hS := S.isClosedEmbedding_clifford
  have := hS.isInducing.topologicalAddGroup S.clifford
  have := hS.isInducing.continuousSMul continuous_id fun {c v} => map_smul S.clifford c v
  let _ : CommGroup K := { ‹Group K› with mul_comm := mul_comm' }
  let _ : MulAction K V := MulAction.compHom V φ.toMonoidHom
  have : ContinuousSMul K V :=
    ⟨((map_continuous φ).comp continuous_fst).smul continuous_snd⟩
  let S' : SpinorModule K V q := S.comap φ.toMonoidHom (map_continuous φ) fun _ _ => rfl
  obtain ⟨n, χ, e, he, hq⟩ := S'.exists_lines
  obtain ⟨m, χ', ι, κ, _, _, _, _, ρ, π, M, hM, s, c, hcard, hχ', hs, hsn, hc, hclass⟩ :=
    (S'.isLinearSymbol e he hq).exists_fixed t (S'.card_parts e)
  have hs0 : Function.Injective s := (injective_iff_map_eq_zero s).2 fun w hw => by
    have h := hsn w
    rw [hw] at h
    have h' : ∑ i, ‖w i‖ ^ 2 = 0 := h.symm.trans (by simp [linesNorm])
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h'
    exact funext fun i => by simpa using h' i (Finset.mem_univ i)
  let v : LinesSpace χ' → V := fun w => e.symm (s (linesCoord w))
  have hv : IsProperMap v := (e.symm.toHomeomorph.isClosedEmbedding.comp
    ((LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hs0)).comp
      (Homeomorph.piCongrRight fun i => WeightLine.toComplex (χ' i)).isClosedEmbedding)).isProperMap
  have hvg : ∀ (k : K) w, v (k • w) = φ.toMonoidHom k • v w := fun k w => e.injective <| by
    refine (e.apply_symm_apply _).trans (funext fun i => ?_)
    refine (hs k (linesCoord w) i).trans (Eq.trans ?_ (he k (v w) i).symm)
    rw [e.apply_symm_apply]
  have hL := (S'.isLinearSymbol e he hq).comp s hs hsn
  have hqv : (fun w => q (v w)) = fun w => linesNorm (linesCoord w) := funext fun w => by
    rw [hq, e.apply_symm_apply, hsn]
  have hclass' : ∀ (q' : LinesSpace χ' → ℝ) (hq' : q' = fun w => linesNorm (linesCoord w)),
      ∃ h : IsProperSymbol (S.evenRep.comp φ.toMonoidHom) (S.oddRep.comp φ.toMonoidHom)
        (fun w => S.halfClifford (v w)) q',
        h.symbolClass (S.continuous_evenRep.comp (map_continuous φ))
          (S.continuous_oddRep.comp (map_continuous φ)) =
            repAct c (hM.isProperSymbol.symbolClass hM.continuous_source hM.continuous_target) := by
    rintro _ rfl
    exact ⟨hL.isProperSymbol, hclass hL⟩
  obtain ⟨hsym, hsymc⟩ := hclass' _ hqv
  refine ⟨m, χ', v, hv, hvg, c, fun w => funext fun i => (WeightLine.toComplex (χ' i)).injective ?_,
    hc, fun σ hσ y hy => ?_⟩
  · rw [Pi.smul_apply, WeightLine.toComplex_smul, hχ', Circle.coe_one, one_mul]
  · have h := (S.map_scalarValues_restrictMap_thomClass (map_continuous φ) hv hvg hsym).trans hsymc
    refine hM.exteriorMul_injective σ hσ hcard ?_
    rw [map_zero, ← exteriorMul_repAct, ← h]
    exact hy

end SpinorModule

end KTheory
