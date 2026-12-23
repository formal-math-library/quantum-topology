/-
Pictures of curves that run round a hole and come up to a line.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchRaise
import Canon.Lemmas.Topology.JoinedEnds
import Canon.Skein.CableCentre

/-!
# Pictures of curves round a hole

In the chart at the rim, strands come down from the line `y = 4`.  In the upper cell, which lies
between this line and the hole, they are joined to each other and to the gates, points of the line
`y = 1` on both sides of the hole.  In the lower cell, which lies below the hole, the gates are
joined to each other.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.archUpper`, `FurtherTheorems.GraphLikeBasis.archLower`: the two cells.
* `FurtherTheorems.GraphLikeBasis.IsArchPicture`: the curves in the two cells.
* `FurtherTheorems.GraphLikeBasis.archSide`: the gates from left to right.
-/

open Set Topology

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The cell between the line `y = 4` and the hole. -/
def archUpper : Set (ℝ × ℝ) := {p | |p.1 - 3| ≤ 3 / 2 ∧ p.2 ∈ Icc ((1 + archStep p.1) / 2) 4}

/-- The cell below the hole. -/
def archLower : Set (ℝ × ℝ) :=
  {p | |p.1 - 3| ≤ 3 / 2 ∧ p.2 ∈ Icc (-2) (-(1 / 2) + 3 * archStep p.1 / 2)}

variable {n c : ℕ}

/-- The gates at the distances `r` from the middle: `true` stands for those on the left. -/
def archGate (r : Bool → Fin c → ℝ) (q : Bool × Fin c) : ℝ × ℝ :=
  (if q.1 then 3 - r true q.2 else 3 + r false q.2, 1)

/-- The ends in the upper cell: the strands at the line `y = 4`, and the gates. -/
def archUpperEnd (r : Bool → Fin c → ℝ) : Fin n ⊕ Bool × Fin c → ℝ × ℝ :=
  Sum.elim (fun k => (3 + 3 / 2 * Skein.cableCentre n k, 4)) (archGate r)

/-- The ends in the lower cell: the gates on the right and those on the left. -/
def archLowerEnd (r : Bool → Fin c → ℝ) : Fin c ⊕ Fin c → ℝ × ℝ :=
  Sum.elim (fun i => archGate r (false, i)) fun i => archGate r (true, i)

/-- The set `M` consists of **curves round the hole**: `n` strands come down from the line `y = 4`;
in the upper cell they and the gates are joined as the map `δ₀` says, and in the lower cell the
gates are joined as `δ₁` says. -/
structure IsArchPicture (δ₀ : Fin n ⊕ Bool × Fin c → Fin n ⊕ Bool × Fin c)
    (δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c) (r : Bool → Fin c → ℝ) (M : Set (ℝ × ℝ)) : Prop where
  isClosed : IsClosed M
  subset : M ⊆ archUpper ∪ archLower
  mem_Icc : ∀ b i, r b i ∈ Icc (21 / 20 : ℝ) (3 / 2)
  injective : ∀ b, Function.Injective (r b)
  /-- The strands at the line `y = 4`. -/
  rim : {p ∈ M | p.2 = 4} = range fun k : Fin n => (3 + 3 / 2 * Skein.cableCentre n k, 4)
  /-- The curves pass from one cell to the other at the gates. -/
  gate : M ∩ archUpper ∩ archLower = range (archGate r)
  upper : JoinsEnds (M ∩ archUpper) (archUpperEnd r) δ₀
  lower : JoinsEnds (M ∩ archLower) (archLowerEnd r) δ₁

/-- The gates from left to right, those of each side being numbered from the hole outwards. -/
def archSide (hn : n = c + c) : Fin n ≃ Bool × Fin c :=
  (finCongr hn).trans <| finSumFinEquiv.symm.trans
    { toFun := Sum.elim (fun i => (true, i.rev)) fun i => (false, i)
      invFun := fun q => if q.1 then .inl q.2.rev else .inr q.2
      left_inv := by rintro (i | i) <;> simp
      right_inv := by rintro ⟨_ | _, i⟩ <;> simp }

theorem archSide_castAdd (i : Fin c) : archSide rfl (Fin.castAdd c i) = (true, i.rev) := by
  simp [archSide]

theorem archSide_natAdd (i : Fin c) : archSide rfl (Fin.natAdd c i) = (false, i) := by
  show Sum.elim _ _ (finSumFinEquiv.symm (Fin.natAdd c i)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- A pairing of `n` strands above and `n = 2 c` gates below, the gates being counted from left to
right. -/
def archPairing (hn : n = c + c) (δ : Fin n ⊕ Fin n → Fin n ⊕ Fin n) :
    Fin n ⊕ Bool × Fin c → Fin n ⊕ Bool × Fin c :=
  ((Equiv.refl _).sumCongr (archSide hn)).conj δ

/-- The gates may be counted from left to right. -/
theorem joinsEnds_archPairing {Y : Type*} [TopologicalSpace Y] (hn : n = c + c)
    {δ : Fin n ⊕ Fin n → Fin n ⊕ Fin n} {S : Set Y} {m : Fin n → Y} {g : Bool × Fin c → Y}
    (h : JoinsEnds S (Sum.elim m fun k => g (archSide hn k)) δ) :
    JoinsEnds S (Sum.elim m g) (archPairing hn δ) := by
  set e : Fin n ⊕ Fin n ≃ Fin n ⊕ Bool × Fin c := (Equiv.refl _).sumCongr (archSide hn)
  have h1 := h.comp_equiv e.symm (δ' := archPairing hn δ) fun k => by
    simp [archPairing, Equiv.conj_apply, e]
  convert h1 using 1
  funext k
  rcases k with k | k <;> simp [e]

end FurtherTheorems.GraphLikeBasis
