/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Polygon
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Representation

/-!
# The polygon of the model representation of a closed surface group

For a symmetric model on the projective line, the group of the symmetric word of
`B, g₀, …, g_(n-1)` acts so that the steps `4 k + 3` are the vertices of the cut open surface and
the steps `4 k + 1` the other ends of the axes at the vertices.  Both are endpoints of closed
geodesics, the letters act as side pairings and `B` carries the axis at `0` to the axis at `n`,
turned.

## Main statements

* `CircleModel.exists_polygon`: the statement.
-/

open FockGoncharov Set
open scoped MatrixGroups Pointwise LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

namespace CircleModel

variable {n : ℕ} (M : CircleModel PSL(2, ℝ) (ℙ ℝ (Fin 2 → ℝ)) n)

/-- The letters and their inverses give all side pairings. -/
theorem exists_eq_gen {Γ : Type*} [Group Γ] (ψ : Γ →* PSL(2, ℝ)) (g : Fin n → Γ)
    (hψ : ∀ i : Fin n, ψ (g i) = M.gen (((i : ℕ) : ZMod (2 * n)) * (n + 1)))
    (k : ZMod (2 * n)) : ∃ γ, ψ γ = M.gen k := by
  have := M.neZero
  have hn : 0 < n := by have := M.three_le; omega
  have heven : ∀ j : ℕ, Even j → ∃ γ, ψ γ = M.gen (j : ZMod (2 * n)) := by
    intro j hj
    exact ⟨g ⟨j % n, Nat.mod_lt _ hn⟩, by rw [hψ, M.natCast_mod_mul_succ, if_pos hj, add_zero]⟩
  rcases Nat.even_or_odd k.val with hk | hk
  · obtain ⟨γ, hγ⟩ := heven _ hk
    exact ⟨γ, by rwa [ZMod.natCast_zmod_val] at hγ⟩
  · obtain ⟨γ, hγ⟩ := heven _ (hk.add_odd M.odd)
    refine ⟨γ⁻¹, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val, gen_add_half] at hγ
    rw [map_inv, hγ, inv_inv]

/-- **The polygon of the model representation.** -/
theorem exists_polygon (hrot : ∀ t, M.rot • quarterPoint n t = quarterPoint n (t + 4))
    (hband : M.band = openArc n 1 3)
    (hfix : ∀ a : ℝ, a = 1 ∨ a = 3 → M.hyp • quarterPoint n a = quarterPoint n a)
    (hflip₁ : M.flip • quarterPoint n 1 = quarterPoint n 3)
    (hflip₃ : M.flip • quarterPoint n 3 = quarterPoint n 1)
    (hflip : ∀ t ∈ Ioo (3 : ℝ) (8 * n + 1), M.flip • quarterPoint n t ∈ openArc n 1 3)
    (H : SL(2, ℝ)) (hH : (H : PSL(2, ℝ)) = M.hyp) (lam : ℝ) (hlam : 1 < |lam|)
    (h₃ : (H : Matrix (Fin 2) (Fin 2) ℝ).mulVec (quarterVec n 3) = lam • quarterVec n 3)
    (h₁ : ((H⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec (quarterVec n 1) =
      lam • quarterVec n 1) :
    ∃ ψ : PresentedGroup {symmetricWord (FreeGroup.of : Fin (n + 1) → _)} →* PSL(2, ℝ),
      (∀ γ, (∀ j, ψ γ • M.turn j • M.mid ∈ M.bandAt j) → γ = 1) ∧
      (∀ k : ℕ, quarterPoint n (1 + 4 * k) ∈ geodesicEndpoints ψ ∧
        quarterPoint n (3 + 4 * k) ∈ geodesicEndpoints ψ) ∧
      (IsAttracting ψ (List.ofFn fun i : Fin n => PresentedGroup.of i.succ).prod
          (quarterPoint n 3) ∧
        IsAttracting ψ (List.ofFn fun i : Fin n => PresentedGroup.of i.succ).prod⁻¹
          (quarterPoint n 1) ∧
        IsAttracting ψ (List.ofFn fun i : Fin n => (PresentedGroup.of i.succ)⁻¹).prod
          (quarterPoint n (3 + 4 * n)) ∧
        IsAttracting ψ (List.ofFn fun i : Fin n => (PresentedGroup.of i.succ)⁻¹).prod⁻¹
          (quarterPoint n (1 + 4 * n))) ∧
      (∀ i : Fin n,
        ψ (PresentedGroup.of i.succ) = M.gen (((i : ℕ) : ZMod (2 * n)) * (n + 1))) ∧
      (ψ (PresentedGroup.of 0) • quarterPoint n 3 = quarterPoint n (1 + 4 * n) ∧
        ψ (PresentedGroup.of 0) • quarterPoint n 1 = quarterPoint n (3 + 4 * n) ∧
        ∀ j : ℕ, ¬ 2 * n ∣ j →
          ψ (PresentedGroup.of 0) • quarterPoint n (3 + 4 * j) ∈
            openArc n (1 + 4 * n) (3 + 4 * n)) := by
  have hn : 0 < n := by have := M.three_le; omega
  have : NeZero n := ⟨hn.ne'⟩
  have := M.neZero
  obtain ⟨ψ, hψs, hψ0, hmid⟩ := M.exists_hom
  -- the boundary elements
  have hA : ψ (List.ofFn fun i : Fin n => PresentedGroup.of i.succ).prod = M.hyp ^ n := by
    rw [map_list_prod, List.map_ofFn, ← M.toFree_boundaryWord,
      boundaryWord, map_list_prod,
      List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, hψs, M.toFree_chainLetter]
  have hrel : PresentedGroup.of 0 * (List.ofFn fun i : Fin n => PresentedGroup.of i.succ).prod *
      (PresentedGroup.of 0)⁻¹ * (List.ofFn fun i : Fin n => (PresentedGroup.of i.succ)⁻¹).prod =
      (1 : PresentedGroup {symmetricWord (FreeGroup.of : Fin (n + 1) → _)}) :=
    (symmetricWord_succ _).symm.trans symmetricWord_of_eq_one
  have hlamn : 1 < |lam ^ n| := by rw [abs_pow]; exact one_lt_pow₀ hlam hn.ne'
  have hpow : ∀ {N : SL(2, ℝ)} {v : Fin 2 → ℝ} (q : ℕ),
      (N : Matrix (Fin 2) (Fin 2) ℝ).mulVec v = lam • v →
      ((N ^ q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec v = lam ^ q • v := fun {N v} q hv => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
  set A := (List.ofFn fun i : Fin n =>
    (PresentedGroup.of i.succ :
      PresentedGroup {symmetricWord (FreeGroup.of : Fin (n + 1) → _)})).prod
  have hA₁ : IsAttracting ψ A (quarterPoint n 3) :=
    ⟨H ^ n, lam ^ n, _, quarterVec_ne_zero 3, by rw [hA, ← hH]; rfl, hlamn, hpow n h₃, rfl⟩
  have hA₂ : IsAttracting ψ A⁻¹ (quarterPoint n 1) :=
    ⟨H⁻¹ ^ n, lam ^ n, _, quarterVec_ne_zero 1,
      by rw [map_inv, hA, ← hH, ← inv_pow]; rfl, hlamn, hpow n h₁, rfl⟩
  -- the letter `B`
  obtain ⟨N, hN⟩ := QuotientGroup.mk_surjective (ψ (PresentedGroup.of 0))
  have hturn : ∀ (k : ℕ) (t : ℝ),
      M.turn (k : ZMod (2 * n)) • quarterPoint n t = quarterPoint n (t + 4 * k) :=
    M.turn_natCast_smul hrot
  have hB₃ : ψ (PresentedGroup.of 0) • quarterPoint n 3 = quarterPoint n (1 + 4 * n) := by
    rw [hψ0, mul_smul, mul_smul, hflip₃, hfix 1 (Or.inl rfl), hturn]
  have hB₁ : ψ (PresentedGroup.of 0) • quarterPoint n 1 = quarterPoint n (3 + 4 * n) := by
    rw [hψ0, mul_smul, mul_smul, hflip₁, hfix 3 (Or.inr rfl), hturn]
  have hA' : (List.ofFn fun i : Fin n => (PresentedGroup.of i.succ :
      PresentedGroup {symmetricWord (FreeGroup.of : Fin (n + 1) → _)})⁻¹).prod =
      PresentedGroup.of 0 * A⁻¹ * (PresentedGroup.of 0)⁻¹ := by
    rw [eq_inv_of_mul_eq_one_right hrel]
    group
  have hA₃ := hA₂.conj hN
  have hA₄ := hA₁.conj hN
  rw [← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, hN, hB₁] at hA₃
  rw [← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, hN, hB₃] at hA₄
  -- all the vertices
  choose γ hγ using M.exists_eq_gen ψ (fun i => PresentedGroup.of i.succ) hψs
  have hend : ∀ a : ℝ, a = 1 ∨ a = 3 → quarterPoint n a ∈ geodesicEndpoints ψ →
      quarterPoint n (a + 4 * n) ∈ geodesicEndpoints ψ →
      ∀ k : ℕ, quarterPoint n (a + 4 * k) ∈ geodesicEndpoints ψ := by
    intro a ha h0 hn' k
    rw [← hturn]
    have hP : ∀ j, ψ (γ j) • M.turn (j + n + 1) • quarterPoint n a =
        M.turn j • quarterPoint n a := fun j => by
      rw [hγ, M.gen_smul_turn_smul_succ (hfix a ha)]
    refine forall_mem_geodesicEndpoints (n := n) (ρ := ψ) γ (fun j => M.turn j • quarterPoint n a)
      hP (by simpa using h0) ?_ k
    have h := M.gen_smul_turn_smul (hfix a ha) 0
    rw [zero_add, zero_add, hturn, ← hγ] at h
    exact h ▸ map_smul_mem_geodesicEndpoints _ hn'
  have hmem : ∀ {δ x}, IsAttracting ψ δ x → x ∈ geodesicEndpoints ψ := fun hx =>
    mem_geodesicEndpoints_iff.2 ⟨_, hx.ne_one, hx⟩
  refine ⟨ψ, hmid, fun k => ⟨hend 1 (Or.inl rfl) (hmem hA₂) ?_ k,
    hend 3 (Or.inr rfl) (hmem hA₁) (hmem hA₃) k⟩, ⟨hA₁, hA₂, hA' ▸ hA₃, ?_⟩,
    hψs, hB₃, hB₁, fun j hj => ?_⟩
  · exact hmem hA₄
  · rw [hA']
    simpa [mul_assoc] using hA₄
  · have hr0 : 0 < j % (2 * n) := Nat.pos_of_ne_zero fun h => hj (Nat.dvd_of_mod_eq_zero h)
    have hr1 : j % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
    have hj' : quarterPoint n (3 + 4 * j) = quarterPoint n (3 + 4 * (j % (2 * n) : ℕ)) := by
      rw [← hturn, ← hturn, ZMod.natCast_mod]
    have h1 : (1 : ℝ) ≤ (j % (2 * n) : ℕ) := by exact_mod_cast hr0
    have h2 : ((j % (2 * n) : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hr1
    obtain ⟨t, ht, hft⟩ := hflip _ (show (3 + 4 * (j % (2 * n) : ℕ) : ℝ) ∈ Ioo (3 : ℝ) (8 * n + 1)
      from ⟨by linarith, by linarith⟩)
    have hh : M.hyp • quarterPoint n t ∈ openArc n 1 3 := by
      rw [← hband, ← M.hyp_smul_band, hband]
      exact Set.smul_mem_smul_set (mem_image_of_mem _ ht)
    obtain ⟨u, hu, hu'⟩ := hh
    rw [hψ0, mul_smul, mul_smul, hj', ← hft, ← hu', hturn]
    exact mem_image_of_mem _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

end CircleModel

end GarsideBaxter.HigherTeichmuller
