/-
Classes killed by deleting the last string have representatives with straight other strings.
-/
import Canon.Lemmas.LinkHomotopy.Inverse
import Canon.Lemmas.LinkHomotopy.LastString

/-!
# The kernel of deleting a string

A configuration whose strands other than the `k`-th are link-homotopic to straight ones is
link-homotopic to one with straight strands other than the `k`-th.  So a class killed by deleting
the last string has a representative whose other strings are straight, and the homomorphism of
the classes of the last string is onto the kernel.

## Main results

* `LinkHomotopy.Config.exists_others_straight`: the statement for configurations.
* `LinkHomotopy.exists_isStraight_mk_eq`: representatives with straight first strings.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres HomotopyClass)

noncomputable section

namespace LinkHomotopy

namespace Config

variable {n : ℕ} {p : Fin (n + 1) → ℂ}

/-- If the strands other than the `k`-th are link-homotopic to straight ones, then some
link-homotopic configuration has them straight. -/
theorem exists_others_straight (hp : ∀ i, p i ∈ Metric.ball (0 : ℂ) 1) (k : Fin (n + 1))
    (hinj : Injective fun j => p (k.succAbove j)) {c : Config p}
    (hc : (c.restrict k.succAbove Fin.succAbove_right_injective).Homotopic
      (straight (fun j => p (k.succAbove j)) (fun _ => Metric.ball_subset_closedBall (hp _)) hinj)) :
    ∃ c' : Config p, c.Homotopic c' ∧ ∀ j, j ≠ k → ∀ s : I, c'.path j s = (p j, (s : ℝ)) := by
  obtain ⟨C, hC, hC0, hC1⟩ := hc.exists_family
  let H : Fin (n + 1) → C(I × I, ℂ × ℝ) :=
    k.insertNth (ContinuousMap.const _ 0) fun j => ⟨fun z => (C z.1).path j z.2, hC j⟩
  have hHj : ∀ j t s, H (k.succAbove j) (t, s) = (C t).path j s := fun j t s => by simp [H]
  have hH : OtherHomotopy c k H := by
    constructor
    · intro j hj s
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hHj, hC0]
      rfl
    · intro j hj t
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hHj, Path.source]
    · intro j hj t
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hHj, Path.target]
    · intro j hj z
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [show z = (z.1, z.2) from rfl, hHj]
      exact (C _).mem j _
    · intro j hj t s h0 h1
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hHj]
      exact (C t).height_mem j s h0 h1
    · intro i j hi hj hij t s s'
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hHj, hHj]
      exact (C t).path_ne i j (fun e => hij (congrArg _ e)) s s'
  exact hH.exists_extension hp fun j hj s => by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [hHj, hC1]
    rfl

end Config

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- A class killed by deleting the `k`-th string has a representative whose other strings are
straight. -/
theorem exists_isStraight_mk_eq_of_sublinkHom_eq_one (k : Fin (n + 1)) {x : HomotopyClass p}
    (hx : HomotopyClass.sublinkHom k.succAboveEmb x = 1) :
    ∃ L : DiscStringLink p, (∀ j, j ≠ k → L.IsStraight j) ∧ HomotopyClass.mk L = x := by
  obtain ⟨γ, rfl⟩ := x.exists_mk_eq
  rw [HomotopyClass.sublinkHom_mk, HomotopyClass.one_def, HomotopyClass.mk_eq_mk_iff,
    ← Config.homotopic_ofDisc_iff, Config.ofDisc_trivial] at hx
  obtain ⟨c', hc, hc'⟩ := Config.exists_others_straight (p := centres p) (fun i => (p i).2) k
    ((Subtype.val_injective.comp p.injective).comp Fin.succAbove_right_injective)
    (c := Config.ofDisc γ) hx
  obtain ⟨L, hL, hL'⟩ := c'.exists_discStringLink (i := k) fun j hj t => by
    rw [hc' j hj t]
  exact ⟨L, hL,
    HomotopyClass.mk_eq_mk_iff.2 (Config.homotopic_ofDisc_iff.1 (hc.trans hL').symm)⟩

/-- A class killed by deleting the last string has a representative with straight first
strings. -/
theorem exists_isStraight_mk_eq {x : HomotopyClass p}
    (hx : HomotopyClass.sublinkHom (Fin.last n).succAboveEmb x = 1) :
    ∃ L : DiscStringLink p, (∀ j : Fin n, L.IsStraight j.castSucc) ∧ HomotopyClass.mk L = x := by
  obtain ⟨L, hL, h⟩ := exists_isStraight_mk_eq_of_sublinkHom_eq_one (Fin.last n) hx
  exact ⟨L, fun j => hL _ (Fin.castSucc_ne_last j), h⟩

end LinkHomotopy
