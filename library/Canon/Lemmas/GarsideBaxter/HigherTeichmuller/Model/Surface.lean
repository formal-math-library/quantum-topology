/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Discrete
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Elements
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Exists

/-!
# A hyperbolic structure of the closed surface with its polygon

Throughout the genus is `r + 2`.  A group isomorphic to that of the symmetric word has a discrete
faithful representation in `PSL₂(ℝ)` for which the polygon of the surface cut along a curve has
its `4 r + 6` vertices at endpoints of closed geodesics, placed in the order of their indices at
the steps `3 + 4 j`.  The letter of the vertex `j` carries the side at `j` to the opposite one, and
every other vertex between the ends of that side.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.polygonLetter`: the letter of a vertex.
* `GarsideBaxter.HigherTeichmuller.polygonVertex`, `axisSource`: the vertices and the other ends.
* `GarsideBaxter.HigherTeichmuller.exists_surfaceModel`: the representation.
-/

open FockGoncharov Set GarsideBaxter.Anosov
open scoped MatrixGroups Pointwise LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

/-- The letter of the vertex `j`: the generator of its residue, inverted for an even vertex. -/
def polygonLetter (r : ℕ) (j : Fin (4 * r + 6)) :
    PresentedGroup {symmetricWord (FreeGroup.of : Fin (2 * r + 3 + 1) → _)} :=
  if Even (j : ℕ) then (PresentedGroup.of (Fin.succ ⟨j % (2 * r + 3), Nat.mod_lt _ (by omega)⟩))⁻¹
  else PresentedGroup.of (Fin.succ ⟨j % (2 * r + 3), Nat.mod_lt _ (by omega)⟩)

/-- The vertices of the polygon. -/
def polygonVertex (r : ℕ) (j : Fin (4 * r + 6)) : ℙ ℝ (Fin 2 → ℝ) :=
  quarterPoint (2 * r + 3) (3 + 4 * (j : ℕ))

/-- The other ends of the axes of the monodromies at the vertices. -/
def axisSource (r : ℕ) (j : Fin (4 * r + 6)) : ℙ ℝ (Fin 2 → ℝ) :=
  quarterPoint (2 * r + 3) (1 + 4 * (j : ℕ))

/-- A point strictly inside an arc between steps, followed by the end and a later step. -/
theorem isInPositiveOrder_of_mem_openArc {n : ℕ} [NeZero n] {a b c : ℝ}
    {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ openArc n a b) (hbc : b < c) (hca : c < a + 8 * n) :
    IsInPositiveOrder ![quarterPoint n a, x, quarterPoint n b, quarterPoint n c] := by
  obtain ⟨t, ht, rfl⟩ := hx
  have h := isInPositiveOrder_quarterPoint (n := n) (t := ![a, t, b, c])
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp <;> linarith [ht.1, ht.2])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;>
        first | exact NeZero.pos n | linarith [ht.1, ht.2])
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- Steps that differ by whole turns give one point. -/
theorem quarterPoint_congr_mod {n : ℕ} [NeZero n] (a : ℝ) {k k' : ℕ}
    (h : k ≡ k' [MOD 2 * n]) : quarterPoint n (a + 4 * k) = quarterPoint n (a + 4 * k') := by
  obtain ⟨m, hm⟩ := Nat.modEq_iff_dvd.1 h
  refine quarterPoint_eq_iff.2 ⟨m, ?_⟩
  have : (k' : ℝ) - k = (2 * n : ℕ) * m := by exact_mod_cast hm
  push_cast at this
  linarith

/-- The model as a representation of the symmetric word, with indices in `ℕ`. -/
theorem exists_model_natIndex {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) {Γ : Type*} [Group Γ]
    (e : Γ ≃* PresentedGroup {symmetricWord (FreeGroup.of : Fin (n + 1) → _)}) :
    ∃ ρ : Γ →* PSL(2, ℝ), IsDiscreteFaithful ρ ∧
      (∀ k : ℕ, quarterPoint n (1 + 4 * k) ∈ geodesicEndpoints ρ ∧
        quarterPoint n (3 + 4 * k) ∈ geodesicEndpoints ρ) ∧
      (IsAttracting ρ (e.symm (List.ofFn fun i : Fin n => PresentedGroup.of i.succ).prod)
          (quarterPoint n 3) ∧
        IsAttracting ρ (e.symm (List.ofFn fun i : Fin n => PresentedGroup.of i.succ).prod)⁻¹
          (quarterPoint n 1) ∧
        IsAttracting ρ (e.symm (List.ofFn fun i : Fin n => (PresentedGroup.of i.succ)⁻¹).prod)
          (quarterPoint n (3 + 4 * n)) ∧
        IsAttracting ρ (e.symm (List.ofFn fun i : Fin n => (PresentedGroup.of i.succ)⁻¹).prod)⁻¹
          (quarterPoint n (1 + 4 * n))) ∧
      (∀ (j : ℕ) (i : Fin n), (i : ℕ) = j % n →
        ∀ L, L = (if Even j then (PresentedGroup.of i.succ)⁻¹ else PresentedGroup.of i.succ) →
        ρ (e.symm L) • quarterPoint n (3 + 4 * j) = quarterPoint n (3 + 4 * (j + n + 1 : ℕ)) ∧
          ρ (e.symm L) • quarterPoint n (3 + 4 * (j + 1 : ℕ)) =
            quarterPoint n (3 + 4 * (j + n : ℕ)) ∧
          ∀ k : ℕ, ¬ k ≡ j [MOD 2 * n] → ¬ k ≡ j + 1 [MOD 2 * n] →
            ρ (e.symm L) • quarterPoint n (3 + 4 * k) ∈
              openArc n (3 + 4 * (j + n : ℕ)) (3 + 4 * (j + n + 1 : ℕ))) ∧
      (ρ (e.symm (PresentedGroup.of 0)) • quarterPoint n 3 = quarterPoint n (1 + 4 * n) ∧
        ρ (e.symm (PresentedGroup.of 0)) • quarterPoint n 1 = quarterPoint n (3 + 4 * n) ∧
        ∀ k : ℕ, ¬ 2 * n ∣ k → ρ (e.symm (PresentedGroup.of 0)) • quarterPoint n (3 + 4 * k) ∈
          openArc n (1 + 4 * n) (3 + 4 * n)) := by
  have : NeZero n := ⟨by omega⟩
  set M := quarterModel n hodd h3 with hM
  have hrot : ∀ t, M.rot • quarterPoint n t = quarterPoint n (t + 4) := turn_smul 4
  have hfix : ∀ a : ℝ, a = 1 ∨ a = 3 → M.hyp • quarterPoint n a = quarterPoint n a := by
    rintro a (rfl | rfl)
    · exact smul_circlePoint_eq _ axisShift_mulVec_one
    · exact smul_circlePoint_eq _ axisShift_mulVec_three
  have hflip₁ : M.flip • quarterPoint n 1 = quarterPoint n 3 :=
    smul_circlePoint_eq (-1) (axisFlip_mulVec_one.trans (neg_one_smul ℝ _).symm)
  have hflip₃ : M.flip • quarterPoint n 3 = quarterPoint n 1 :=
    smul_circlePoint_eq 1 (axisFlip_mulVec_three.trans (one_smul ℝ _).symm)
  have hflip : ∀ t ∈ Ioo (3 : ℝ) (8 * n + 1), M.flip • quarterPoint n t ∈ openArc n 1 3 :=
    fun t ht => axisFlip_smul_quarterPoint_mem ht
  have h₁ : (((axisShift n)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec (quarterVec n 1) =
      axisFactor n • quarterVec n 1 := by
    have hpos : axisFactor n ≠ 0 := (zero_lt_one.trans (one_lt_axisFactor (by omega))).ne'
    have h := congrArg (((axisShift n)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      (axisShift_mulVec_one (n := n))
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h
    conv_rhs => rw [h, smul_inv_smul₀ hpos]
  obtain ⟨ψ, hmid, hend, hattr, hgen, hB₃, hB₁, hB⟩ :=
    M.exists_polygon hrot rfl hfix hflip₁ hflip₃ hflip (axisShift n) rfl (axisFactor n)
      ((one_lt_axisFactor (by omega)).trans_le (le_abs_self _)) axisShift_mulVec_three h₁
  have hval : ∀ a : ℝ, ∀ k : ℕ, M.turn (k : ZMod (2 * n)) • quarterPoint n a =
      quarterPoint n (a + 4 * k) := fun a k => M.turn_natCast_smul hrot k a
  have hcongr : ∀ (a : ℝ) (k k' : ℕ), (k : ZMod (2 * n)) = k' →
      quarterPoint n (a + 4 * k) = quarterPoint n (a + 4 * k') := fun a k k' h => by
    rw [← hval, ← hval, h]
  set ρ := ψ.comp e.toMonoidHom with hρ
  have hρe : ∀ δ, ρ (e.symm δ) = ψ δ := fun δ => by simp [ρ]
  have hattr' : ∀ {δ x}, IsAttracting ψ δ x → IsAttracting ρ (e.symm δ) x :=
    fun ⟨N, lam, v, hv, hN, h⟩ => ⟨N, lam, v, hv, hN.trans (hρe _).symm, h⟩
  have hgeo : geodesicEndpoints ψ ⊆ geodesicEndpoints ρ := fun x ⟨γ, hγ, N, lam, v, hv, hN, h⟩ =>
    ⟨e.symm γ, by simpa using hγ, N, lam, v, hv, hN.trans (hρe _).symm, h⟩
  have : NeZero (2 * n) := M.neZero
  have hNN : (n : ZMod (2 * n)) + n = 0 := by rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  refine ⟨ρ, ?_, fun k => ⟨hgeo (hend k).1, hgeo (hend k).2⟩, ⟨hattr' hattr.1,
    by simpa using hattr' hattr.2.1, hattr' hattr.2.2.1, by simpa using hattr' hattr.2.2.2⟩,
    fun j i hi L hL => ?_, by rw [hρe]; exact ⟨hB₃, hB₁, hB⟩⟩
  · refine isDiscreteFaithful_of_forall_mem (n := n) ρ (fun j : ZMod (2 * n) => 2 + 4 * (j.val : ℝ))
      (fun j => 1 + 4 * (j.val : ℝ)) (fun j => 3 + 4 * (j.val : ℝ))
      (fun j => ⟨by linarith, by linarith⟩) fun γ hγ => ?_
    refine e.injective ((hmid (e γ) fun j => ?_).trans (map_one e).symm)
    obtain ⟨t, ht, htx⟩ := hγ j
    have hmidj : M.turn j • M.mid = quarterPoint n (2 + 4 * (j.val : ℝ)) := by
      rw [← hval 2 j.val, ZMod.natCast_zmod_val]
      rfl
    rw [hmidj]
    refine ⟨quarterPoint n (t - 4 * (j.val : ℝ)),
      ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, ?_⟩
    have h := hval (t - 4 * (j.val : ℝ)) j.val
    rw [ZMod.natCast_zmod_val, sub_add_cancel] at h
    exact h.trans htx
  have hletter : ψ L = M.gen ((j + n : ℕ) : ZMod (2 * n)) := by
    have h := M.natCast_mod_mul_succ j
    rw [← hi] at h
    rw [Nat.cast_add, hL]
    split_ifs with hj
    · rw [map_inv, hgen, ← M.gen_add_half, h, if_pos hj, add_zero]
    · rw [hgen, h, if_neg hj]
  rw [hρe, hletter]
  refine ⟨?_, ?_, fun k hk hk' => ?_⟩
  · have h := M.gen_smul_quarterPoint hrot (hfix 3 (Or.inr rfl)) (j + n)
    rwa [hcongr 3 (j + n + n) j (by push_cast; rw [add_assoc, hNN, add_zero])] at h
  · have h := M.gen_smul_quarterPoint_succ hrot (hfix 3 (Or.inr rfl)) (j + n)
    rwa [hcongr 3 (j + n + n + 1) (j + 1) (by push_cast; linear_combination hNN)] at h
  · refine M.gen_smul_quarterPoint_mem hrot (hfix 3 (Or.inr rfl))
      (show M.side = quarterPoint n '' Ico (3 : ℝ) (3 + 4) by norm_num; rfl) (j + n) k
      (fun h => hk ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_))
      (fun h => hk' ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_))
    · rw [h]; push_cast; linear_combination hNN
    · rw [h]; push_cast; linear_combination hNN

/-- **The surface with its polygon.**  The vertices and two other ends are endpoints, attracting
for the two boundary products and their inverses; the letters pair the sides; the element of the
first letter carries the axis at the vertex `0` to that at the opposite vertex, turned. -/
theorem exists_surfaceModel (r : ℕ) {Γ : Type*} [Group Γ]
    (e : Γ ≃* PresentedGroup {symmetricWord (FreeGroup.of : Fin (2 * r + 3 + 1) → _)}) :
    ∃ ρ : Γ →* PSL(2, ℝ), IsDiscreteFaithful ρ ∧
      (∀ j, polygonVertex r j ∈ geodesicEndpoints ρ ∧ axisSource r j ∈ geodesicEndpoints ρ) ∧
      (IsAttracting ρ (e.symm (List.ofFn fun i : Fin (2 * r + 3) =>
            PresentedGroup.of i.succ).prod) (polygonVertex r 0) ∧
        IsAttracting ρ (e.symm (List.ofFn fun i : Fin (2 * r + 3) =>
            PresentedGroup.of i.succ).prod)⁻¹ (axisSource r 0) ∧
        IsAttracting ρ (e.symm (List.ofFn fun i : Fin (2 * r + 3) =>
            (PresentedGroup.of i.succ)⁻¹).prod) (polygonVertex r ⟨2 * r + 3, by omega⟩) ∧
        IsAttracting ρ (e.symm (List.ofFn fun i : Fin (2 * r + 3) =>
            (PresentedGroup.of i.succ)⁻¹).prod)⁻¹ (axisSource r ⟨2 * r + 3, by omega⟩)) ∧
      (∀ j, ρ (e.symm (polygonLetter r j)) • polygonVertex r j =
            polygonVertex r (j + ⟨2 * r + 3, by omega⟩ + 1) ∧
          ρ (e.symm (polygonLetter r j)) • polygonVertex r (j + 1) =
            polygonVertex r (j + ⟨2 * r + 3, by omega⟩) ∧
          ∀ k l, k ≠ j → k ≠ j + 1 → l ≠ j + ⟨2 * r + 3, by omega⟩ →
            l ≠ j + ⟨2 * r + 3, by omega⟩ + 1 →
            IsInPositiveOrder ![polygonVertex r (j + ⟨2 * r + 3, by omega⟩),
              ρ (e.symm (polygonLetter r j)) • polygonVertex r k,
              polygonVertex r (j + ⟨2 * r + 3, by omega⟩ + 1), polygonVertex r l]) ∧
      (ρ (e.symm (PresentedGroup.of 0)) • polygonVertex r 0 =
          axisSource r ⟨2 * r + 3, by omega⟩ ∧
        ρ (e.symm (PresentedGroup.of 0)) • axisSource r 0 =
          polygonVertex r ⟨2 * r + 3, by omega⟩ ∧
        ∀ k l, k ≠ 0 → l ≠ ⟨2 * r + 3, by omega⟩ →
          IsInPositiveOrder ![axisSource r ⟨2 * r + 3, by omega⟩,
            ρ (e.symm (PresentedGroup.of 0)) • polygonVertex r k,
            polygonVertex r ⟨2 * r + 3, by omega⟩, polygonVertex r l]) := by
  obtain ⟨ρ, hDF, hend, hattr, hpair, hB₃, hB₁, hB⟩ :=
    exists_model_natIndex (n := 2 * r + 3) ⟨r + 1, by omega⟩ (by omega) e
  have hmod : ∀ a : ℕ, a % (4 * r + 6) ≡ a [MOD 2 * (2 * r + 3)] := fun a => by
    rw [show 4 * r + 6 = 2 * (2 * r + 3) by ring]
    exact Nat.mod_modEq _ _
  have hne : ∀ (a : Fin (4 * r + 6)) (b : ℕ) (c : Fin (4 * r + 6)), a ≠ c →
      (c : ℕ) ≡ b [MOD 2 * (2 * r + 3)] → ¬ (a : ℕ) ≡ b [MOD 2 * (2 * r + 3)] :=
    fun a b c hac hc h =>
    hac (Fin.ext ((h.trans hc.symm).eq_of_lt_of_lt (by omega) (by omega)))
  have hlater : ∀ (s : ℕ) (l : Fin (4 * r + 6)), ¬ (l : ℕ) ≡ s [MOD 2 * (2 * r + 3)] →
      ∃ d : ℕ, 1 ≤ d ∧ d + 1 ≤ 2 * (2 * r + 3) ∧
        s + d ≡ (l : ℕ) [MOD 2 * (2 * r + 3)] := fun s l hl => by
    have hs : s % (2 * (2 * r + 3)) < 2 * (2 * r + 3) := Nat.mod_lt _ (by omega)
    have hl' : s % (2 * (2 * r + 3)) ≠ (l : ℕ) := fun h => hl (h ▸ Nat.mod_modEq _ _)
    rcases Nat.lt_or_ge (s % (2 * (2 * r + 3))) l with h | h
    · refine ⟨l - s % (2 * (2 * r + 3)), by omega, by omega,
        ((Nat.mod_modEq s _).symm.add_right _).trans ?_⟩
      rw [Nat.add_sub_cancel' h.le]
    · refine ⟨2 * (2 * r + 3) - s % (2 * (2 * r + 3)) + l, by omega, by omega,
        ((Nat.mod_modEq s _).symm.add_right _).trans ?_⟩
      rw [← add_assoc, Nat.add_sub_cancel' hs.le]
      exact Nat.add_modEq_left
  refine ⟨ρ, hDF, fun j => ⟨(hend j).2, (hend j).1⟩,
    by simpa [polygonVertex, axisSource] using hattr,
    fun j => ?_, ?_⟩
  · obtain ⟨h0, h1, hmem⟩ := hpair j ⟨(j : ℕ) % (2 * r + 3), Nat.mod_lt _ (by omega)⟩ rfl
      (polygonLetter r j) rfl
    have hN : ((j + ⟨2 * r + 3, by omega⟩ : Fin (4 * r + 6)) : ℕ) ≡ (j : ℕ) + (2 * r + 3)
        [MOD 2 * (2 * r + 3)] := by
      rw [Fin.val_add]
      exact hmod _
    have hone : ((1 : Fin (4 * r + 6)) : ℕ) = 1 := rfl
    have hN1 : ((j + ⟨2 * r + 3, by omega⟩ + 1 : Fin (4 * r + 6)) : ℕ) ≡
        (j : ℕ) + (2 * r + 3) + 1 [MOD 2 * (2 * r + 3)] := by
      rw [Fin.val_add, hone]
      exact (hmod _).trans (hN.add_right 1)
    have hj1 : ((j + 1 : Fin (4 * r + 6)) : ℕ) ≡ (j : ℕ) + 1 [MOD 2 * (2 * r + 3)] := by
      rw [Fin.val_add, hone]
      exact hmod _
    simp only [polygonVertex]
    rw [quarterPoint_congr_mod 3 hN, quarterPoint_congr_mod 3 hN1, quarterPoint_congr_mod 3 hj1]
    refine ⟨h0, h1, fun k l hk hk' hl hl' => ?_⟩
    obtain ⟨d, hd1, hd2, hd⟩ := hlater _ l (hne l _ _ hl' hN1)
    have hd3 : d + 1 ≠ 2 * (2 * r + 3) := fun h => hne l _ _ hl hN <| hd.symm.trans <| by
      rw [show (j : ℕ) + (2 * r + 3) + 1 + d = (j : ℕ) + (2 * r + 3) + 2 * (2 * r + 3) by omega]
      exact Nat.add_modEq_right
    have h : ((d : ℕ) : ℝ) + 2 ≤ ((2 * (2 * r + 3) : ℕ) : ℝ) := by
      exact_mod_cast (show d + 2 ≤ 2 * (2 * r + 3) by omega)
    have h' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    rw [← quarterPoint_congr_mod 3 hd]
    exact isInPositiveOrder_of_mem_openArc (hmem k (hne k _ _ hk rfl) (hne k _ _ hk' hj1))
      (by push_cast; linarith) (by push_cast at h ⊢; linarith)
  · refine ⟨by simpa [polygonVertex, axisSource] using hB₃,
      by simpa [polygonVertex, axisSource] using hB₁, fun k l hk hl => ?_⟩
    have hk' : ¬ 2 * (2 * r + 3) ∣ (k : ℕ) := fun h => hk <| Fin.ext <|
      Nat.eq_zero_of_dvd_of_lt h (by omega)
    obtain ⟨d, hd1, hd2, hd⟩ := hlater (2 * r + 3) l
      (hne l _ ⟨2 * r + 3, by omega⟩ hl rfl)
    have h : ((d : ℕ) : ℝ) + 1 ≤ ((2 * (2 * r + 3) : ℕ) : ℝ) := by exact_mod_cast hd2
    have h' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    simp only [polygonVertex, axisSource]
    rw [← quarterPoint_congr_mod 3 hd]
    exact isInPositiveOrder_of_mem_openArc (hB k hk')
      (by push_cast; linarith) (by push_cast at h ⊢; linarith)

end GarsideBaxter.HigherTeichmuller
