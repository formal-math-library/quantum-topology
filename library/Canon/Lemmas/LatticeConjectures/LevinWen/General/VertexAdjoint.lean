import Canon.Lemmas.LatticeConjectures.LevinWen.General.CornerAdjoint

/-!
# The adjoint of a vertex factor

The adjoint of the three corners of a vertex is the three corners of the dual strings in the
opposite order; three exchanges bring them back to their order.

## Main results

* `LatticeConjectures.LevinWenNet.conjTranspose_vertexCore`
-/

open Matrix

namespace LatticeConjectures.LevinWenNet

open FusionTheory LevinWen

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Bending both sides of a bond and exchanging them. -/
theorem sum_bend_smul_exchange {N : Type*} [AddCommMonoid N] [Module ℂ N] (g : Bond T)
    (A B : State T → State T → N)
    (hA : ∀ l r, A l r = ∑ x, ∑ y, edgeExchange T l r x y • B x y) :
    ∑ l, ∑ r, (leftBend T g.1 l * rightBend T g.2 r) • A l r =
      ∑ h : Bond T, bondBend T g h • B h.1 h.2 := by
  simp only [hA, Finset.smul_sum, smul_smul, bondBend, Finset.sum_smul]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm_cycle

/-- Bending both sides of a bond and exchanging them, at the end with the conjugate. -/
theorem sum_bend_smul_exchange_star {N : Type*} [AddCommMonoid N] [Module ℂ N] (g : Bond T)
    (A B : State T → State T → N)
    (hA : ∀ l r, A l r = ∑ x, ∑ y, star (edgeExchange T l r x y) • B x y) :
    ∑ l, ∑ r, star (leftBend T g.1 l * rightBend T g.2 r) • A l r =
      ∑ h : Bond T, star (bondBend T g h) • B h.1 h.2 := by
  simp only [hA, Finset.smul_sum, smul_smul, bondBend, Finset.sum_smul, star_sum, star_mul']
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm_cycle

/-- **The adjoint of a vertex factor is the one of the dual strings in bent bonds.** -/
theorem conjTranspose_vertexCore (s : M × M × M) (ga gb gc : Bond T) :
    (vertexCore T s ga gb gc)ᴴ = ∑ ha, ∑ hb, ∑ hc,
      (bondBend T ga ha * bondBend T gb hb * star (bondBend T gc hc)) •
        vertexCore T (T.dual s.1, T.dual s.2.1, T.dual s.2.2) ha hb hc := by
  set L := cornerL T (T.dual s.1)
  set N := cornerMid T (T.dual s.2.1)
  set R := cornerR T (T.dual s.2.2)
  have h0 : (vertexCore T s ga gb gc)ᴴ =
      ∑ lc, ∑ rc, star (leftBend T gc.1 lc * rightBend T gc.2 rc) •
      ∑ lb, ∑ rb, (leftBend T gb.1 lb * rightBend T gb.2 rb) •
        ∑ la, ∑ ra, (leftBend T ga.1 la * rightBend T ga.2 ra) •
          (L la lc * N ra lb * R rb rc) := by
    rw [vertexCore, conjTranspose_mul, conjTranspose_mul, conjTranspose_cornerL,
      conjTranspose_cornerMid, conjTranspose_cornerR]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← mul_assoc, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      ⟨fun p => (p.2.2, p.1.1.2, p.1.2.2, p.1.1.1, p.2.1, p.1.2.1),
        fun q => (((q.2.2.2.1, q.2.1), (q.2.2.2.2.2, q.2.2.1)), (q.2.2.2.2.1, q.1)),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
    refine congrArg (· • _) ?_
    simp only [Equiv.coe_fn_mk, star_mul']
    ring
  have ha : ∀ lc lb rb rc,
      ∑ la, ∑ ra, (leftBend T ga.1 la * rightBend T ga.2 ra) • (L la lc * N ra lb * R rb rc) =
        ∑ h : Bond T, bondBend T ga h • (N h.2 lb * (L h.1 lc * R rb rc)) := fun lc lb rb rc =>
    sum_bend_smul_exchange ga _ (fun x y => N y lb * (L x lc * R rb rc)) fun l r => by
      simp only [L, N, cornerL_mul_cornerMid, Finset.sum_mul, smul_mul_assoc, mul_assoc]
  have hc : ∀ (h : Bond T) lb rb,
      ∑ lc, ∑ rc, star (leftBend T gc.1 lc * rightBend T gc.2 rc) •
          (N h.2 lb * (L h.1 lc * R rb rc)) =
        ∑ k : Bond T, star (bondBend T gc k) • (N h.2 lb * R rb k.2 * L h.1 k.1) := fun h lb rb =>
    sum_bend_smul_exchange_star gc _ (fun x y => N h.2 lb * R rb y * L h.1 x) fun l r => by
      simp only [L, R, cornerL_mul_cornerR, Finset.mul_sum, mul_smul_comm, mul_assoc]
  have hb : ∀ h k : Bond T,
      ∑ lb, ∑ rb, (leftBend T gb.1 lb * rightBend T gb.2 rb) •
          (N h.2 lb * R rb k.2 * L h.1 k.1) =
        ∑ m : Bond T, bondBend T gb m • (R m.2 k.2 * N h.2 m.1 * L h.1 k.1) := fun h k =>
    sum_bend_smul_exchange gb _ (fun x y => R y k.2 * N h.2 x * L h.1 k.1) fun l r => by
      simp only [N, R, cornerMid_mul_cornerR, Finset.sum_mul, smul_mul_assoc]
  rw [h0]
  simp only [ha, Finset.smul_sum]
  rw [Finset.sum_comm_cycle]
  calc _ = ∑ h : Bond T, bondBend T ga h • ∑ lb, ∑ rb,
        (leftBend T gb.1 lb * rightBend T gb.2 rb) • ∑ lc, ∑ rc,
          star (leftBend T gc.1 lc * rightBend T gc.2 rc) • (N h.2 lb * (L h.1 lc * R rb rc)) := by
        simp only [Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv
          ⟨fun p => (p.2.2.2.2, p.1, p.2.2.2.1, p.2.1, p.2.2.1),
            fun q => (q.2.1, q.2.2.2.1, q.2.2.2.2, q.2.2.1, q.1),
            fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
        refine congrArg (· • _) ?_
        simp only [Equiv.coe_fn_mk]
        ring
    _ = _ := by
        simp only [hc]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [show ∑ lb, ∑ rb, (leftBend T gb.1 lb * rightBend T gb.2 rb) • ∑ k : Bond T,
            star (bondBend T gc k) • (N h.2 lb * R rb k.2 * L h.1 k.1) =
          ∑ k : Bond T, star (bondBend T gc k) • ∑ lb, ∑ rb,
            (leftBend T gb.1 lb * rightBend T gb.2 rb) • (N h.2 lb * R rb k.2 * L h.1 k.1) by
          simp only [Finset.smul_sum]
          rw [Finset.sum_comm_cycle]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun lb _ =>
            Finset.sum_congr rfl fun rb _ => smul_comm _ _ _]
        simp only [hb, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [L, N, R, vertexCore]
        congr 1
        ring

end LatticeConjectures.LevinWenNet
