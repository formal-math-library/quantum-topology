/-
Symmetries of the triangulation of a bent surface.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellPiece
import Canon.Lemmas.Kleinian.Gluing.Pairing.Equivariance
import Canon.Lemmas.Kleinian.Gluing.Pairing.FlagMaps
import Canon.Lemmas.Kleinian.Gluing.Pairing.Corners
import Canon.Lemmas.Kleinian.Gluing.Pairing.Midpoints

/-!
# Symmetries of the triangulation

An isometry permuting the planes of a bent surface and its centres moves corners to corners and
their vectors to their vectors, the one of three orthogonal planes being unique.  So it permutes
the subdivided triangles with their vertices.

## Main results

* `Kleinian.Gluing.Pairing.cornerVector_image`: the vectors of corners move along.
* `Kleinian.Gluing.Pairing.isComplexSymmetry_midCells`: the symmetry of the subdivision.
-/

open Set
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι : Type*} {P : RightAngledWalls ι} {A : Set ι} {C : ι → Fin 4 → ℝ}

/-- **The point of three orthogonal planes is unique.** -/
theorem eq_of_isOrth_three {n a b : ι} (hna : IsOrth P n a) (hab : IsOrth P a b)
    (hnb : IsOrth P n b) {v w : Fin 4 → ℝ} (hv : lorentz v v = -1) (hv0 : 0 < v 0)
    (hw : lorentz w w = -1) (hw0 : 0 < w 0)
    (hvp : ∀ i ∈ ({n, a, b} : Set ι), lorentz (P.wall i).normalVector v = 0)
    (hwp : ∀ i ∈ ({n, a, b} : Set ι), lorentz (P.wall i).normalVector w = 0) : v = w := by
  have e : ∀ i j : ι, IsOrth P i j → lorentz (P.wall i).normalVector (P.wall j).normalVector = 0 :=
    fun i j h => by rw [← Wall.inner_eq_lorentz]; exact h
  have hz : ∀ i ∈ ({n, a, b} : Set ι), lorentz v (P.wall i).normalVector = 0 := fun i hi => by
    rw [lorentz_comm]; exact hvp i hi
  set u : Fin 4 → Fin 4 → ℝ :=
    ![v, (P.wall n).normalVector, (P.wall a).normalVector, (P.wall b).normalVector] with hu
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk := congrArg (lorentz (u k)) hc
    simp only [Fin.sum_univ_four, map_add, map_smul, map_zero, smul_eq_mul] at hk
    fin_cases k <;>
      simpa [hu, hv, Wall.lorentz_normalVector_self, e _ _ hna, e _ _ hab, e _ _ hnb,
        e _ _ hna.symm, e _ _ hab.symm, e _ _ hnb.symm, hvp n (by simp), hvp a (by simp),
        hvp b (by simp), hz n (by simp), hz a (by simp), hz b (by simp)] using hk
  set t := lorentz v w with ht
  have hu0 : w + t • v = 0 := by
    refine eq_zero_of_lorentz_eq_zero hli fun j => ?_
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, lorentz_comm w]
    fin_cases j
    · simp [hu, hv, ht]
    · simp [hu, hwp n (by simp), hz n (by simp)]
    · simp [hu, hwp a (by simp), hz a (by simp)]
    · simp [hu, hwp b (by simp), hz b (by simp)]
  have hwv : w = -t • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hu0
  have ht2 : t ^ 2 = 1 := by
    rw [hwv] at hw
    simp only [map_smul, LinearMap.smul_apply, hv, smul_eq_mul] at hw
    linarith
  have ht0 : t < 0 := by
    rw [hwv] at hw0
    simp only [Pi.smul_apply, smul_eq_mul] at hw0
    nlinarith
  rw [hwv, show t = -1 by nlinarith, neg_neg, one_smul]

variable {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {σ : ι ≃ ι}
  (hval : ∀ i p, (P.wall (σ i)).value (g p) = (P.wall i).value p)
include hval

/-- A symmetry keeps the products of the planes. -/
theorem inner_map (i j : ι) : (P.wall (σ i)).inner (P.wall (σ j)) = (P.wall i).inner (P.wall j) :=
  Wall.inner_eq_of_value_apply_eq (hval i) (hval j)

variable (hmem : ∀ i, σ i ∈ A ↔ i ∈ A)
include hmem

/-- **The vectors of corners move along.** -/
theorem cornerVector_image {s : Finset ι} (hs : IsCorner P A s) :
    cornerVector P (s.map σ.toEmbedding) = lorentzMap g (cornerVector P s) := by
  classical
  have hs' := isCorner_map (inner_map hval) hmem hs
  have hν : ∀ i, (P.wall (σ i)).normalVector = lorentzMap g (P.wall i).normalVector := fun i =>
    Wall.normalVector_eq_lorentzMap (hval i)
  by_cases hf : IsFinite P s
  · obtain ⟨n, hn, a, b, hab, hna, hnb, hor, hiff⟩ := id hs
    have hna' : n ∈ s := (hiff n).2 (.inl rfl)
    have ha' : a ∈ s := (hiff a).2 (.inr (.inl rfl))
    have hb' : b ∈ s := (hiff b).2 (.inr (.inr (.inl rfl)))
    have hv := hs.lorentz_cornerVector_self
    rw [if_pos hf] at hv
    have hw := hs'.lorentz_cornerVector_self
    rw [if_pos ((isFinite_map_iff (inner_map hval) s).2 hf)] at hw
    have hon : ∀ i ∈ ({σ n, σ a, σ b} : Set ι), ∃ j ∈ s, i = σ j := by
      rintro i (rfl | rfl | rfl)
      exacts [⟨n, hna', rfl⟩, ⟨a, ha', rfl⟩, ⟨b, hb', rfl⟩]
    refine eq_of_isOrth_three ((isOrth_map_iff (inner_map hval) n a).2 hna)
      ((isOrth_map_iff (inner_map hval) a b).2 (hf a ha' b hb' hab))
      ((isOrth_map_iff (inner_map hval) n b).2 hnb) hw
      (hs'.cornerVector_zero_pos) (by rw [lorentz_lorentzMap, hv])
      (lorentzMap_zero_pos g hs.lorentz_cornerVector_self_nonpos hs.cornerVector_zero_pos)
      (fun i hi => ?_) fun i hi => ?_
    · obtain ⟨j, hj, rfl⟩ := hon i hi
      exact (hs'.lorentz_cornerVector_eq_zero_iff).2 (Finset.mem_map_of_mem _ hj)
    · obtain ⟨j, hj, rfl⟩ := hon i hi
      rw [hν, lorentz_lorentzMap]
      exact (hs.lorentz_cornerVector_eq_zero_iff).2 hj
  · simp only [cornerVector, if_neg hf, if_neg (mt (isFinite_map_iff (inner_map hval) s).1 hf),
      Finset.filter_map, Finset.sum_map, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i _ => hν i
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, Finset.mem_map_equiv]
    refine ⟨fun ⟨j, hj, hji, hjo⟩ => ?_, fun ⟨j, hj, hji, hjo⟩ => ?_⟩
    · refine ⟨σ.symm j, hj, fun e => hji (by rw [← e, σ.apply_symm_apply]), fun e => hjo ?_⟩
      rw [← σ.apply_symm_apply j]
      exact (isOrth_map_iff (inner_map hval) _ _).2 e
    · exact ⟨σ j, by simpa using hj, σ.injective.ne hji,
        mt (isOrth_map_iff (inner_map hval) _ _).1 hjo⟩

variable (hcentre : ∀ n ∈ A, C (σ n) = lorentzMap g (C n))

open Classical in
include hcentre in
/-- **A symmetry of the frame permutes the subdivided triangles with their vertices.** -/
theorem isComplexSymmetry_midCells :
    IsComplexSymmetry P A (midCells P A) (midPos P C) g σ
      (Equiv.finsetCongr (Equiv.sumCongr σ σ.finsetCongr)) where
  value := hval
  mem_iff := hmem
  map_mem _ hc := map_mem_midCells (inner_map hval) hmem hc
  pos_eq := by
    rintro c ⟨n, s, t, hf, hc⟩ v hv
    obtain ⟨hn, hs, ht, hst, -⟩ := hf
    have hst' : s.map σ.toEmbedding ≠ t.map σ.toEmbedding := (Finset.map_injective _).ne hst
    have hC := hcentre n hn
    have hS := cornerVector_image hval hmem hs
    have hT := cornerVector_image hval hmem ht
    have hmid : ∀ a b : Fin 4 → ℝ,
        midVector (lorentzMap g a) (lorentzMap g b) = lorentzMap g (midVector a b) := fun a b => by
      simp [midVector, lorentz_lorentzMap, map_smul, map_add]
    obtain ⟨e1, e2, e3, e4, e5⟩ := midPos_flag (P := P) (C := C) n hst
    obtain ⟨e1', e2', e3', e4', e5'⟩ := midPos_flag (P := P) (C := C) (σ n) hst'
    have key : ∀ x ∈ ({{Sum.inl n}, {Sum.inr s}, {Sum.inr t}, {Sum.inl n, Sum.inr s},
        {Sum.inr s, Sum.inr t}, {Sum.inl n, Sum.inr s, Sum.inr t}} :
          Finset (Finset (ι ⊕ Finset ι))),
        midPos P C (Equiv.finsetCongr (Equiv.sumCongr σ σ.finsetCongr) x) =
          lorentzMap g (midPos P C x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Equiv.finsetCongr_apply, Finset.map_insert, Finset.map_singleton,
          Equiv.coe_toEmbedding, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      · rw [e1, e1', hC]
      · rw [e5, e5', hS]
      · rw [(midPos_flag n hst.symm).2.2.2.2, (midPos_flag (σ n) hst'.symm).2.2.2.2, hT]
      · rw [e3, e3', ← hmid, hC, hS]
      · rw [e4, e4', ← hmid, hS, hT]
      · rw [e2, e2', ← hmid, ← hmid, hC, hS, hT]
    refine key v ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hc with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
      rcases hv with rfl | rfl | rfl <;> simp

end Kleinian.Gluing.Pairing
