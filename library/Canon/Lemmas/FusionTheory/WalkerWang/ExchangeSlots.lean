/-
The exchange at the darts of two visits of one vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.LocalIdentities

/-!
# The exchange at the darts of two visits of one vertex

Of two visits at a trivalent vertex whose shared darts are shared as two first or as two second
ends, one end or both are shared. The exchange at the three darts is then the product of the
exchanges at the two ends: the gauge of the edge at a shared end, nothing at the other.

## Main results

* `FusionTheory.exchangeFactor_eq_mul`: two visits with equal darts.
* `FusionTheory.exchangeFactor_eq_mul_of_opposite`: the second visit read backwards.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}

variable (T) in
/-- The exchange at one end of two visits: the gauge `G` if they share the dart of the end, and no
change of the two junctions else. -/
noncomputable def exchangeEnd (c : Prop) [Decidable c]
    (G : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) (j₁ k₁ j k : Σ a b c, T.V a b c) : ℂ :=
  if c then G (k₁, j₁) (j, k) else if j₁ = j ∧ k₁ = k then 1 else 0

variable (T) in
/-- The junctions of a visit from the dart `a` to the dart `z`. -/
def endBond (a z : D) (j' j : Σ a b c, T.V a b c) (d : D) : Option (Σ a b c, T.V a b c) :=
  if d = a then some j else if d = z then some j' else none

variable (hΓ : Γ.IsTrivalent) {S : Finset E}
  (X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
    (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ)
include hΓ

/-- The exchange at the darts of a vertex is the product of the exchanges at the two ends. -/
theorem prod_exchangeSlot_eq {v : V} {a z a' z' : D} (hav : Γ.vert a = v) (hzv : Γ.vert z = v)
    (hav' : Γ.vert a' = v) (hzv' : Γ.vert z' = v) (haz : a ≠ z) (haz' : a' ≠ z') (h₁ : a ≠ z')
    (h₂ : z ≠ a') (hSa : a = a' → Γ.edge a ∈ S) (hSz : z = z' → Γ.edge z ∈ S)
    (j₁' j₁ k₁' k₁ j' j k' k : Σ a b c, T.V a b c) :
    ∏ d : {d // Γ.vert d = v}, exchangeSlot Γ S X d.1
        (endBond T a' z' k₁' k₁ d.1, endBond T a z j₁' j₁ d.1)
        (endBond T a z j' j d.1, endBond T a' z' k' k d.1) =
      exchangeEnd T (a = a') (X a) j₁ k₁ j k * exchangeEnd T (z = z') (X z) j₁' k₁' j' k' := by
  subst hav
  by_cases ea : a = a'
  · subst ea
    by_cases ez : z = z'
    · subst ez
      have h1 : Γ.vert (Γ.rot a) = Γ.vert a := Γ.vert_rot_apply a
      have h2 : Γ.vert (Γ.rot (Γ.rot a)) = Γ.vert a := (Γ.vert_rot_apply _).trans h1
      obtain ⟨w, hwv, hwa, hwz⟩ : ∃ w, Γ.vert w = Γ.vert a ∧ w ≠ a ∧ w ≠ z := by
        by_cases hz : Γ.rot a = z
        · exact ⟨_, h2, hΓ.rot_rot_ne a, fun e => hΓ.rot_rot_ne_rot a (e.trans hz.symm)⟩
        · exact ⟨_, h1, hΓ.rot_ne a, hz⟩
      rw [prod_darts_eq_mul_three (a := ⟨a, rfl⟩) (z := ⟨z, hzv⟩) (w := ⟨w, hwv⟩)
        (fun ⟨d, hd⟩ => ?_) (by simpa using haz) (by simpa using hwa.symm)
        (by simpa using hwz.symm)]
      · simp [endBond, exchangeSlot, exchangeEnd, haz.symm, hwa, hwz, hSa rfl, hSz rfl]
      · by_contra hne
        simp only [not_or, Subtype.mk.injEq] at hne
        exact hΓ.not_four_distinct hzv hwv hd haz hwa.symm (Ne.symm hne.1) hwz.symm
          (Ne.symm hne.2.1) (Ne.symm hne.2.2)
    · rw [prod_darts_eq_mul_three (a := ⟨a, rfl⟩) (z := ⟨z, hzv⟩) (w := ⟨z', hzv'⟩)
        (fun ⟨d, hd⟩ => ?_) (by simpa using haz) (by simpa using haz') (by simpa using ez)]
      · simp only [endBond, exchangeSlot, exchangeEnd, haz.symm, haz'.symm, ez, Ne.symm ez,
          hSa rfl, if_true, if_false, Prod.mk.injEq, Option.some.injEq, and_true, true_and,
          mul_assoc]
        split_ifs <;> simp_all
      · by_contra hne
        simp only [not_or, Subtype.mk.injEq] at hne
        exact hΓ.not_four_distinct hzv hzv' hd haz haz' (Ne.symm hne.1) ez
          (Ne.symm hne.2.1) (Ne.symm hne.2.2)
  · have ez : z = z' := by
      by_contra ez
      exact hΓ.not_four_distinct hzv hav' hzv' haz ea h₁ h₂ ez haz'
    subst ez
    rw [prod_darts_eq_mul_three (a := ⟨a, rfl⟩) (z := ⟨z, hzv⟩) (w := ⟨a', hav'⟩)
      (fun ⟨d, hd⟩ => ?_) (by simpa using haz) (by simpa using ea) (by simpa using h₂)]
    · simp only [endBond, exchangeSlot, exchangeEnd, haz.symm, haz, Ne.symm ea, ea, h₂, h₂.symm,
        hSz rfl, if_true, if_false, Prod.mk.injEq, Option.some.injEq, and_true, true_and]
      split_ifs <;> simp_all
    · by_contra hne
      simp only [not_or, Subtype.mk.injEq] at hne
      exact hΓ.not_four_distinct hzv hav' hd haz ea (Ne.symm hne.1) h₂
        (Ne.symm hne.2.1) (Ne.symm hne.2.2)

variable {P : Type*} {L : Γ.PlaquetteSystem P} {p q : P} {x x' : Γ.SidePoint L.mid L.corner}
  (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false)
  (hv : Γ.vert x'.1 = Γ.vert x.1)
include hx hx0 hx' hx'0 hv

omit [DecidableEq V] hΓ hv in
/-- A dart at which two visits end, both loops, is on an edge of both. -/
theorem edge_mem_inter_loopEdges {d : D} (h : d = x.1 ∨ d = (L.exitPoint x).1)
    (h' : d = x'.1 ∨ d = (L.exitPoint x').1) :
    Γ.edge d ∈ loopEdges Γ L p ∩ loopEdges Γ L q := by
  have key : ∀ {p : P} {y : Γ.SidePoint L.mid L.corner}, y ∈ L.loop p → y.2.1 = false →
      d = y.1 ∨ d = (L.exitPoint y).1 → Γ.edge d ∈ loopEdges Γ L p := by
    rintro p y hy hy0 (rfl | rfl)
    · exact edge_mem_loopEdges hy hy0
    · rw [← L.edge_nextEntry hy0]
      exact edge_mem_loopEdges (L.nextEntry_mem_loop hy) (L.visitLength_spec hy0).2
  exact Finset.mem_inter.2 ⟨key hx hx0 h, key hx' hx'0 h'⟩

/-- The exchange of two visits with equal darts is the product of those at the entries and at the
exits. -/
theorem exchangeFactor_eq_mul (h₁ : (L.exitPoint x').1 ≠ x.1) (h₂ : (L.exitPoint x).1 ≠ x'.1)
    (j₁' j₁ k₁' k₁ j' j k' k : Σ a b c, T.V a b c) :
    exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q) X x x' j₁' j₁ k₁' k₁ j' j k' k =
      exchangeEnd T (x.1 = x'.1) (X x.1) j₁ k₁ j k *
        exchangeEnd T ((L.exitPoint x).1 = (L.exitPoint x').1) (X (L.exitPoint x).1)
          j₁' k₁' j' k' :=
  prod_exchangeSlot_eq hΓ X rfl (L.vert_exitPoint hx0) hv ((L.vert_exitPoint hx'0).trans hv)
    (L.dart_ne_exitPoint_dart hx hx hx0 hx0) (L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0)
    h₁.symm h₂
    (fun e => edge_mem_inter_loopEdges hx hx0 hx' hx'0 (.inl rfl) (.inl e))
    (fun e => edge_mem_inter_loopEdges hx hx0 hx' hx'0 (.inr rfl) (.inr e))
    j₁' j₁ k₁' k₁ j' j k' k

/-- The exchange of two visits with opposite darts is the product of those at the ends of the
first, the second read backwards. -/
theorem exchangeFactor_eq_mul_of_opposite (h₁ : x'.1 ≠ x.1)
    (h₂ : (L.exitPoint x).1 ≠ (L.exitPoint x').1)
    (j₁' j₁ r₁' r₁ j' j r' r : Σ a b c, T.V a b c) :
    exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q) X x x' j₁' j₁ r₁' r₁ j' j r' r =
      exchangeEnd T (x.1 = (L.exitPoint x').1) (X x.1) j₁ r₁' j r' *
        exchangeEnd T ((L.exitPoint x).1 = x'.1) (X (L.exitPoint x).1) j₁' r₁ j' r := by
  have hne := L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0
  have hb : ∀ k' k d, T.visitBond Γ L x' k' k d =
      endBond T (L.exitPoint x').1 x'.1 k k' d := by
    intro k' k d
    unfold visitBond endBond
    split_ifs <;> simp_all
  refine Eq.trans ?_ (prod_exchangeSlot_eq hΓ X rfl (L.vert_exitPoint hx0)
    ((L.vert_exitPoint hx'0).trans hv) hv (L.dart_ne_exitPoint_dart hx hx hx0 hx0) hne.symm
    h₁.symm h₂
    (fun e => edge_mem_inter_loopEdges hx hx0 hx' hx'0 (.inl rfl) (.inr e))
    (fun e => edge_mem_inter_loopEdges hx hx0 hx' hx'0 (.inr rfl) (.inl e))
    j₁' j₁ r₁ r₁' j' j r r')
  exact Finset.prod_congr rfl fun d _ => by rw [hb, hb]; rfl

end FusionTheory
