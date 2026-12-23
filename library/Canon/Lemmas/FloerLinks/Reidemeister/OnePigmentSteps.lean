/-
Cycle steps with one pigment.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMirror
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstBlocks
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturality
import Canon.Lemmas.LinkPoly.FoamEvaluation.ValueGlOne

/-!
# Cycle steps with one pigment

With one pigment a web has one colouring or none, and a flow of the pigment is the flow of the
web.  So the map of a step of thickness one has one entry, and that of the step followed by the
step back has the sign of the Euler characteristic of the one surface, which is read off from the
flows of the first web along the cycle.

* `FloerLinks.OnePigment.pigmentFlow_eq_netFlow`: the flow of the pigment.
* `FloerLinks.OnePigment.map_symm_comp_map`: the step and the step back.
* `FloerLinks.OnePigment.map_mem_part`, `FloerLinks.OnePigment.map_symm_mem_part`: the
  steps keep degrees.
-/

open GlFoam

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {Γ Γ' : PlaneWeb}

/-- A web has at most one colouring. -/
theorem subsingleton_colourings : Subsingleton {γ // γ ∈ Γ.colourings 1} := by
  classical
  refine ⟨fun γ γ' => Subtype.ext (funext fun e => ?_)⟩
  have key : ∀ δ : {γ // γ ∈ Γ.colourings 1}, δ.1 e = Finset.univ := fun δ => by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [(Finset.mem_filter.1 δ.2).2.1 e, Fintype.card_fin]
    exact Γ.thickness_pos e
  rw [key γ, key γ']

/-- The flow of the pigment is the flow of the web. -/
theorem pigmentFlow_eq_netFlow {γ : Fin Γ.numEdges → Finset (Fin 1)} (hγ : Γ.IsColouring γ)
    (i : Fin 1) (p q : ℝ × ℝ) : Γ.pigmentFlow γ i p q = Γ.netFlow p q := by
  rw [← Γ.sum_pigmentFlow γ hγ.1 p q, Fin.sum_univ_one, Subsingleton.elim i 0]

/-- A web with segments of thickness one has a colouring. -/
theorem colourings_nonempty (h : ∀ e, Γ.thickness e = 1) : (Γ.colourings 1).Nonempty := by
  refine Finset.nonempty_iff_ne_empty.2 fun h0 => ?_
  have := Γ.moyEvaluation_one_of_thickness_eq_one h
  rw [PlaneWeb.moyEvaluation, h0, Finset.sum_empty] at this
  exact zero_ne_one this

variable {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} {a : Bool}

/-- If the first web runs backwards or rests along the cycle, its colouring steps to one of the
second web. -/
theorem exists_colourings_step (h : IsCycleStep Γ Γ' 1 P a) (hne : (Γ.colourings 1).Nonempty)
    (hle : ∀ k, Γ.netFlow (P k) (P (k + 1)) ≤ 0) : (Γ'.colourings 1).Nonempty := by
  classical
  obtain ⟨γ, hγ⟩ := hne
  obtain ⟨c, -, -⟩ := h.exists_colouring_of_mem (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
    (Finset.mem_filter.1 hγ).2 (S := Finset.univ) (by simp) hle fun _ i _ => Finset.mem_univ i
  exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h.slab 1).isColouring_topPigments c⟩⟩

open Classical in
/-- **A step of one pigment and the step back.**  Where the first web runs backwards or rests
along the cycle and the flow changes at a multiple of four corners, the step and the step back
make minus one, either way round. -/
theorem map_symm_comp_map (h : IsCycleStep Γ Γ' 1 P a) (hΓ : IsDualWeb 1 Γ)
    (hΓ' : IsDualWeb 1 Γ') (hne : (Γ.colourings 1).Nonempty)
    (hle : ∀ k, Γ.netFlow (P k) (P (k + 1)) ≤ 0)
    (hlegs : 4 ∣ (Finset.univ.filter fun k =>
      Γ.netFlow (P (k - 1)) (P k) ≠ Γ.netFlow (P k) (P (k + 1))).card) :
    ((h.symm.slab 1).map hΓ' hΓ).comp ((h.slab 1).map hΓ hΓ') = -LinearMap.id ∧
      ((h.slab 1).map hΓ hΓ').comp ((h.symm.slab 1).map hΓ' hΓ) = -LinearMap.id := by
  have hne' := exists_colourings_step h hne hle
  obtain ⟨γ₀, hγ₀⟩ := hne
  obtain ⟨γ₁, hγ₁⟩ := hne'
  have := subsingleton_colourings (Γ := Γ)
  have := subsingleton_colourings (Γ := Γ')
  obtain ⟨c, hb, -⟩ := h.exists_colouring_of_mem (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
    (Finset.mem_filter.1 hγ₀).2 (S := Finset.univ) (by simp) hle fun _ i _ => Finset.mem_univ i
  have hbc := (h.slab 1).isColouring_bottomPigments c
  have htc := (h.slab 1).isColouring_topPigments c
  have hfb := hΓ.isFillable _ hbc
  have hft := hΓ'.isFillable _ htc
  have hS : c.1 h.membraneFacet = {0} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (c.1 h.membraneFacet).card by
        rw [h.card_membrane c]; exact one_pos)
      rwa [Subsingleton.elim x 0] at hx, fun x _ => Subsingleton.elim x 0⟩
  have hstep : IsPigmentStep ((h.slab 1).bottomPigments c) ((h.slab 1).topPigments c) {0} P :=
    hS ▸ h.isPigmentStep 1 c
  obtain ⟨y, yb, yt, yS, e₁⟩ := h.exists_colourMatrix_eq hbc htc hfb hft hstep
  obtain ⟨y', yb', yt', -, e₂⟩ := h.symm.exists_colourMatrix_eq htc hbc hft hfb hstep.rev
  let L : ∀ {Δ : PlaneWeb}, (Fin Δ.numEdges → Finset (Fin 1)) → LevelData 1 := fun {Δ} δ =>
    ⟨fun _ _ => ∅, fun i => Δ.circlesOf (Finset.univ.filter fun e => i ∈ δ e), 0⟩
  have fits : ∀ {Δ : PlaneWeb} (δ : Fin Δ.numEdges → Finset (Fin 1)), (L δ).Fits δ := fun δ =>
    ⟨fun i j hij => absurd hij (by omega), fun i => ⟨_, rfl⟩, fun i j hij => absurd hij (by omega)⟩
  have hempty : pigmentPairs 1 = ∅ := by decide
  have hw := h.transferWeight_mul_symm_of_fits 1 1 y y' (yb'.trans yt.symm) (yt'.trans yb.symm)
    (yb ▸ hfb) (yt ▸ hft) (fits _) (fits _) (by simp [hempty])
  simp only [hempty, Finset.sum_empty, Finset.prod_empty, add_zero, div_one, Fin.sum_univ_one,
    Fin.val_zero, Nat.cast_zero, zero_add, one_mul] at hw
  have hχ := h.two_mul_eulerChar_monochrome 1 y 0
  rw [yS, if_pos (Finset.mem_singleton_self _), yb] at hχ
  obtain ⟨t, ht⟩ := hlegs
  have hodd : Odd (eulerChar (h.slab 1).vertex (y.monochrome 0)) := by
    refine ⟨-(t : ℤ), ?_⟩
    rw [show (Finset.univ.filter fun k => turnFlow Γ ((h.slab 1).bottomPigments c) P 0 k ≠ 0) =
      Finset.univ.filter fun k => Γ.netFlow (P (k - 1)) (P k) ≠ Γ.netFlow (P k) (P (k + 1)) from
        Finset.filter_congr fun k _ => by
          rw [turnFlow, pigmentFlow_eq_netFlow hbc, pigmentFlow_eq_netFlow hbc, sub_ne_zero],
      ht] at hχ
    push_cast at hχ
    omega
  rw [hodd.neg_one_zpow] at hw
  set A := colourBlock (Γ := Γ) (Γ' := Γ') (SlabFoam.colourMatrix 1 (h.slab 1))
  set B := colourBlock (Γ := Γ') (Γ' := Γ) (SlabFoam.colourMatrix 1 (h.symm.slab 1))
  let g₀ : {γ // γ ∈ Γ.colourings 1} := ⟨γ₀, hγ₀⟩
  let g₁ : {γ // γ ∈ Γ'.colourings 1} := ⟨γ₁, hγ₁⟩
  have hAB : ∀ g g', A g g' * B g' g = -1 := fun g g' => by
    have k₀ : g = ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbc⟩⟩ := Subsingleton.elim _ _
    have k₁ : g' = ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, htc⟩⟩ := Subsingleton.elim _ _
    subst k₀ k₁
    simp only [A, B, colourBlock, Matrix.submatrix_apply, e₁, e₂, OneMemClass.coe_one, map_one,
      one_mul]
    exact hw
  have prod₀ : A * B = -1 := by
    ext g g'
    obtain rfl := Subsingleton.elim g g'
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ g₁, hAB, Matrix.neg_apply,
      Matrix.one_apply_eq]
  have prod₁ : B * A = -1 := by
    ext g g'
    obtain rfl := Subsingleton.elim g g'
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ g₀, mul_comm, hAB, Matrix.neg_apply,
      Matrix.one_apply_eq]
  have neg : ∀ {Δ : PlaneWeb}, HasColourBlock
      (-LinearMap.id : StateSpace 1 ℤ Δ →ₗ[SymPoly 1 ℤ] StateSpace 1 ℤ Δ) (-1) := fun {Δ} => by
    simpa using (HasColourBlock.zero (N := 1) (Γ := Δ) (Γ' := Δ)).sub HasColourBlock.id
  exact ⟨((SlabFoam.hasColourBlock_map _ hΓ hΓ').comp
      (SlabFoam.hasColourBlock_map _ hΓ' hΓ)).unique (by rw [prod₀]; exact neg),
    ((SlabFoam.hasColourBlock_map _ hΓ' hΓ).comp
      (SlabFoam.hasColourBlock_map _ hΓ hΓ')).unique (by rw [prod₁]; exact neg)⟩

/-- A step of one pigment along which the first web runs backwards or rests keeps degrees. -/
theorem map_mem_part (h : IsCycleStep Γ Γ' 1 P a) (hΓ : IsDualWeb 1 Γ) (hΓ' : IsDualWeb 1 Γ')
    (hflow : ∀ k, Γ.netFlow (P k) (P (k + 1)) = 0 ∨ Γ.netFlow (P k) (P (k + 1)) = -1)
    {j : ℤ} {x : StateSpace 1 ℤ Γ} (hx : x ∈ StateSpace.part 1 ℤ Γ j) :
    (h.slab 1).map hΓ hΓ' x ∈ StateSpace.part 1 ℤ Γ' j := by
  have := h.map_mem_part hΓ hΓ' (D := 1) (e := 0)
    (by simpa using MvPolynomial.isHomogeneous_one (Fin 1) ℤ) (d := 0) ?_ hx
  · simpa using this
  rw [Finset.sum_eq_zero fun i _ => ?_]
  · simp
  have h' := hflow (i - 1)
  rw [sub_add_cancel] at h'
  rcases h' with e | e <;> rcases hflow i with e' | e' <;> rw [e, e'] <;> decide

/-- So does the step back. -/
theorem map_symm_mem_part (h : IsCycleStep Γ Γ' 1 P a) (hΓ : IsDualWeb 1 Γ)
    (hΓ' : IsDualWeb 1 Γ')
    (hflow : ∀ k, Γ.netFlow (P k) (P (k + 1)) = 0 ∨ Γ.netFlow (P k) (P (k + 1)) = -1)
    {j : ℤ} {x : StateSpace 1 ℤ Γ'} (hx : x ∈ StateSpace.part 1 ℤ Γ' j) :
    (h.symm.slab 1).map hΓ' hΓ x ∈ StateSpace.part 1 ℤ Γ j := by
  refine map_mem_part h.symm hΓ' hΓ (fun k => ?_) hx
  have e : Γ'.netFlow ((P ∘ Fin.rev) k) ((P ∘ Fin.rev) (k + 1)) =
      -Γ'.netFlow (P (k + 1).rev) (P ((k + 1).rev + 1)) := by
    rw [rev_add_one_add_one]
    simp [PlaneWeb.netFlow]
  rw [e, h.netFlow_side]
  rcases hflow (k + 1).rev with e' | e' <;> rw [e'] <;> simp

end FloerLinks.OnePigment
