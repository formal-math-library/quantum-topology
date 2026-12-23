import Canon.Lemmas.Jacobi.Wheeling.FuseSum

/-!
# Two sums of mergings, and their commutation for disjoint pairs of colours

The sum of all mergings of the legs of a plain colour `r₂` into the legs of a plain colour `s₂`,
applied to the sum of all mergings of the legs of `r₁` into the legs of `s₁` of a diagram `D`,
is a sum over four legs `a`, `b`, `c`, `d` of `D`: the classes of the diagrams in which `b` is
merged into `a` and then `d` into `c`. When the two pairs of colours have no colour in common
the two pairs of legs are disjoint, the two mergings can be made in either order, and the two
operators commute.
-/

noncomputable section

namespace Jacobi

/-- A sum over four indices, taken in the order second, first, fourth, third, can be taken in
the order fourth, third, second, first. -/
theorem sum_comm_four {M α β γ δ : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ b, ∑ a, ∑ d, ∑ c, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d :=
  calc ∑ b, ∑ a, ∑ d, ∑ c, f a b c d
      = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ a, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

namespace TangleDiagram

open Diagram

variable {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- Legs at two different sites of a diagram are different. -/
theorem ne_of_mem_legs (D : TangleDiagram S) {s t : S} (hst : s ≠ t) {a b : D.L}
    (ha : a ∈ D.legs s) (hb : b ∈ D.legs t) : a ≠ b :=
  fun h => D.legs_disjoint s t hst ha (h ▸ hb)

/-- The class of the diagram in which the leg `b` is merged into the leg `a` and then the leg
`d` into the leg `c`; zero unless `a ≠ b`, `c ≠ b`, `d ≠ b` and `c ≠ d`. -/
def fuseTwo (D : TangleDiagram S) (a b c d : D.L) : TangleSpace k κ :=
  if h : a ≠ b ∧ c ≠ b ∧ d ≠ b ∧ c ≠ d then
    TangleSpace.of k κ ((D.fuse a b h.1).fuse ⟨c, h.2.1⟩ ⟨d, h.2.2.1⟩
      fun e => h.2.2.2 (congrArg Subtype.val e))
  else 0

/-- The term, for four legs `a`, `b`, `c`, `d` of a diagram, of the sum of all mergings of the
legs of colour `r₂` into those of colour `s₂` applied to the sum of all mergings of the legs of
colour `r₁` into those of colour `s₁`: the class of the diagram in which `b` is merged into `a`
and then `d` into `c`, when the four legs have the colours `s₁`, `r₁`, `s₂`, `r₂`; zero
otherwise. -/
def fuseTwoTerm (s₁ r₁ s₂ r₂ : S) (D : TangleDiagram S) (a b c d : D.L) : TangleSpace k κ :=
  if a ∈ D.legs s₁ ∧ b ∈ D.legs r₁ ∧ c ∈ D.legs s₂ ∧ d ∈ D.legs r₂ then fuseTwo k κ D a b c d
  else 0

/-- The sum, over the legs `b` of colour `r₁`, `a` of colour `s₁`, `d` of colour `r₂` and `c` of
colour `s₂` of a diagram, of the classes of the diagrams in which `b` is merged into `a` and then
`d` into `c`. -/
def fuseTwoSum (s₁ r₁ s₂ r₂ : S) (D : TangleDiagram S) : TangleSpace k κ :=
  ∑ b : D.L, ∑ a : D.L, ∑ d : D.L, ∑ c : D.L, fuseTwoTerm k κ s₁ r₁ s₂ r₂ D a b c d

variable {k κ}

/-- When `a ≠ b`, `c ≠ b`, `d ≠ b` and `c ≠ d`, the class of two successive mergings is the
class of the diagram in which `b` is merged into `a` and then `d` into `c`. -/
theorem fuseTwo_of_ne (D : TangleDiagram S) {a b c d : D.L} (hab : a ≠ b) (hcb : c ≠ b)
    (hdb : d ≠ b) (hcd : c ≠ d) :
    fuseTwo k κ D a b c d = TangleSpace.of k κ ((D.fuse a b hab).fuse ⟨c, hcb⟩ ⟨d, hdb⟩
      fun e => hcd (congrArg Subtype.val e)) :=
  dif_pos ⟨hab, hcb, hdb, hcd⟩

/-- Two disjoint pairs of legs can be merged in either order. -/
theorem fuseTwo_comm (D : TangleDiagram S) {a b c d : D.L} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : fuseTwo k κ D a b c d = fuseTwo k κ D c d a b := by
  by_cases hab : a = b
  · rw [fuseTwo, fuseTwo, dif_neg (fun h => h.1 hab), dif_neg (fun h => h.2.2.2 hab)]
  · by_cases hcd : c = d
    · rw [fuseTwo, fuseTwo, dif_neg (fun h => h.2.2.2 hcd), dif_neg (fun h => h.1 hcd)]
    · rw [fuseTwo_of_ne D hab (Ne.symm hbc) (Ne.symm hbd) hcd, fuseTwo_of_ne D hcd had hbd hab]
      exact (TangleSpace.of_iso (iso_fuse_fuse_comm κ D hab hcd hac had hbc hbd)).symm

/-- When the four legs have the four colours, the term of two sums of mergings is the class of
the two successive mergings. -/
theorem fuseTwoTerm_of_mem {s₁ r₁ s₂ r₂ : S} (D : TangleDiagram S) {a b c d : D.L}
    (ha : a ∈ D.legs s₁) (hb : b ∈ D.legs r₁) (hc : c ∈ D.legs s₂) (hd : d ∈ D.legs r₂) :
    fuseTwoTerm k κ s₁ r₁ s₂ r₂ D a b c d = fuseTwo k κ D a b c d :=
  if_pos ⟨ha, hb, hc, hd⟩

/-- The term of two sums of mergings vanishes when the class of the two successive mergings
vanishes. -/
theorem fuseTwoTerm_eq_zero_of_fuseTwo {s₁ r₁ s₂ r₂ : S} (D : TangleDiagram S) {a b c d : D.L}
    (h : fuseTwo k κ D a b c d = 0) : fuseTwoTerm k κ s₁ r₁ s₂ r₂ D a b c d = 0 := by
  rw [fuseTwoTerm, h, ite_self]

/-- The term of two sums of mergings for two disjoint pairs of legs is the term of the two sums
in the other order. -/
theorem fuseTwoTerm_comm {s₁ r₁ s₂ r₂ : S} (D : TangleDiagram S) {a b c d : D.L}
    (h : a ∈ D.legs s₁ → b ∈ D.legs r₁ → c ∈ D.legs s₂ → d ∈ D.legs r₂ →
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    fuseTwoTerm k κ s₁ r₁ s₂ r₂ D a b c d = fuseTwoTerm k κ s₂ r₂ s₁ r₁ D c d a b := by
  by_cases hm : a ∈ D.legs s₁ ∧ b ∈ D.legs r₁ ∧ c ∈ D.legs s₂ ∧ d ∈ D.legs r₂
  · obtain ⟨hac, had, hbc, hbd⟩ := h hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    rw [fuseTwoTerm_of_mem D hm.1 hm.2.1 hm.2.2.1 hm.2.2.2,
      fuseTwoTerm_of_mem D hm.2.2.1 hm.2.2.2 hm.1 hm.2.1]
    exact fuseTwo_comm D hac had hbc hbd
  · rw [fuseTwoTerm, fuseTwoTerm, if_neg hm,
      if_neg fun h' => hm ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩]

/-- The sum of all mergings of a diagram in which `b` has been merged into `a`, as a sum over
the pairs of legs of the original diagram. -/
theorem fuseSum_fuse (s₁ r₁ s₂ r₂ : S) (D : TangleDiagram S) {a b : D.L} (hab : a ≠ b)
    (ha : a ∈ D.legs s₁) (hb : b ∈ D.legs r₁) :
    (D.fuse a b hab).fuseSum k κ s₂ r₂
      = ∑ d : D.L, ∑ c : D.L, fuseTwoTerm k κ s₁ r₁ s₂ r₂ D a b c d := by
  have h0 : ∀ c, fuseTwoTerm k κ s₁ r₁ s₂ r₂ D a b c b = 0 := fun c =>
    fuseTwoTerm_eq_zero_of_fuseTwo D (dif_neg fun h => h.2.2.1 rfl)
  have h1 : ∀ d, fuseTwoTerm k κ s₁ r₁ s₂ r₂ D a b b d = 0 := fun d =>
    fuseTwoTerm_eq_zero_of_fuseTwo D (dif_neg fun h => h.2.1 rfl)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ b, Finset.sum_eq_zero (fun c _ => h0 c), zero_add]
  change (∑ d : {l : D.L // l ≠ b}, ∑ c : {l : D.L // l ≠ b},
    fuseTerm k κ s₂ r₂ (D.fuse a b hab) c d) = _
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ b, h1, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hcd : c = d
  · subst hcd
    have e0 : fuseTerm k κ s₂ r₂ (D.fuse a b hab) c c = 0 := dif_neg (not_not.mpr rfl)
    rw [e0]
    exact (fuseTwoTerm_eq_zero_of_fuseTwo D (dif_neg fun h => h.2.2.2 rfl)).symm
  · by_cases hc : c.1 ∈ D.legs s₂
    · by_cases hd : d.1 ∈ D.legs r₂
      · have e0 : fuseTerm k κ s₂ r₂ (D.fuse a b hab) c d
            = TangleSpace.of k κ ((D.fuse a b hab).fuse c d hcd) :=
          fuseTerm_of_ne (D.fuse a b hab) hcd ((mem_fuse_legs D hab s₂ c).mpr hc)
            ((mem_fuse_legs D hab r₂ d).mpr hd)
        rw [e0, fuseTwoTerm_of_mem D ha hb hc hd,
          fuseTwo_of_ne D hab c.2 d.2 (fun e => hcd (Subtype.ext e))]
      · have e0 : fuseTerm k κ s₂ r₂ (D.fuse a b hab) c d = 0 :=
          fuseTerm_of_notMem_right (D.fuse a b hab)
            fun h => hd ((mem_fuse_legs D hab r₂ d).mp h)
        rw [e0]
        exact (if_neg fun h => hd h.2.2.2).symm
    · have e0 : fuseTerm k κ s₂ r₂ (D.fuse a b hab) c d = 0 :=
        fuseTerm_of_notMem_left (D.fuse a b hab) fun h => hc ((mem_fuse_legs D hab s₂ c).mp h)
      rw [e0]
      exact (if_neg fun h => hc h.2.2.1).symm

/-- For two pairs of colours without a common colour, the two sums of mergings can be taken in
either order. -/
theorem fuseTwoSum_comm {s₁ r₁ s₂ r₂ : S} (h1 : s₁ ≠ s₂) (h2 : s₁ ≠ r₂) (h3 : r₁ ≠ s₂)
    (h4 : r₁ ≠ r₂) (D : TangleDiagram S) :
    fuseTwoSum k κ s₁ r₁ s₂ r₂ D = fuseTwoSum k κ s₂ r₂ s₁ r₁ D := by
  unfold fuseTwoSum
  rw [sum_comm_four fun c d a b => fuseTwoTerm k κ s₂ r₂ s₁ r₁ D c d a b]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  exact fuseTwoTerm_comm D fun ha hb hc hd =>
    ⟨D.ne_of_mem_legs h1 ha hc, D.ne_of_mem_legs h2 ha hd, D.ne_of_mem_legs h3 hb hc,
      D.ne_of_mem_legs h4 hb hd⟩

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The sum of all mergings of the legs of `r₂` into those of `s₂`, on a term of the sum of all
mergings of the legs of `r₁` into those of `s₁` of a diagram, as a sum over pairs of legs of the
diagram. -/
theorem fuseSum_fuseTerm (s₁ r₁ s₂ r₂ : S) (hs₂ : κ s₂ = SiteKind.asterisk)
    (hr₂ : κ r₂ = SiteKind.asterisk) (D : TangleDiagram S) (a b : D.L) :
    fuseSum κ s₂ r₂ hs₂ hr₂ (fuseTerm k κ s₁ r₁ D a b)
      = ∑ d : D.L, ∑ c : D.L, fuseTwoTerm k κ s₁ r₁ s₂ r₂ D a b c d := by
  by_cases hab : a = b
  · have e0 : fuseTerm k κ s₁ r₁ D a b = 0 := dif_neg (not_not.mpr hab)
    rw [e0, map_zero]
    refine (Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun c _ => ?_).symm
    exact fuseTwoTerm_eq_zero_of_fuseTwo D (dif_neg fun h => h.1 hab)
  · by_cases ha : a ∈ D.legs s₁
    · by_cases hb : b ∈ D.legs r₁
      · rw [fuseTerm_of_ne D hab ha hb, fuseSum_of]
        exact fuseSum_fuse s₁ r₁ s₂ r₂ D hab ha hb
      · rw [fuseTerm_of_notMem_right D hb, map_zero]
        refine (Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun c _ => ?_).symm
        exact if_neg fun h => hb h.2.1
    · rw [fuseTerm_of_notMem_left D ha, map_zero]
      refine (Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun c _ => ?_).symm
      exact if_neg fun h => ha h.1

/-- Two sums of mergings, one after the other, on the class of a diagram: the sum over four
legs `a`, `b`, `c`, `d` of the diagram, of the colours `s₁`, `r₁`, `s₂`, `r₂`, of the classes of
the diagrams in which `b` is merged into `a` and then `d` into `c`. -/
theorem fuseSum_fuseSum_of (s₁ r₁ s₂ r₂ : S) (hs₁ : κ s₁ = SiteKind.asterisk)
    (hr₁ : κ r₁ = SiteKind.asterisk) (hs₂ : κ s₂ = SiteKind.asterisk)
    (hr₂ : κ r₂ = SiteKind.asterisk) (D : TangleDiagram S) :
    fuseSum κ s₂ r₂ hs₂ hr₂ (fuseSum κ s₁ r₁ hs₁ hr₁ (of k κ D))
      = fuseTwoSum k κ s₁ r₁ s₂ r₂ D := by
  rw [fuseSum_of]
  unfold TangleDiagram.fuseSum fuseTwoSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => fuseSum_fuseTerm κ s₁ r₁ s₂ r₂ hs₂ hr₂ D a b

variable {κ}

/-- The sums of all mergings for two pairs of plain colours without a common colour commute. -/
theorem fuseSum_comm {s q s' q' : S} (hs : κ s = SiteKind.asterisk)
    (hq : κ q = SiteKind.asterisk) (hs' : κ s' = SiteKind.asterisk)
    (hq' : κ q' = SiteKind.asterisk) (h1 : s ≠ s') (h2 : s ≠ q') (h3 : q ≠ s') (h4 : q ≠ q')
    (x : TangleSpace k κ) :
    fuseSum κ s q hs hq (fuseSum κ s' q' hs' hq' x)
      = fuseSum κ s' q' hs' hq' (fuseSum κ s q hs hq x) := by
  induction x using induction_on with
  | h0 => simp only [map_zero]
  | hof D =>
    rw [fuseSum_fuseSum_of, fuseSum_fuseSum_of]
    exact fuseTwoSum_comm h1.symm h3.symm h2.symm h4.symm D
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]

end TangleSpace

end Jacobi

end
