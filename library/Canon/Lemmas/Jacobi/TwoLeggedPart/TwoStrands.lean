/-
Diagrams on two strands that ψ² doubles have one leg on each strand.
-/
import Canon.Lemmas.Jacobi.OneLeg
import Canon.Lemmas.Jacobi.TwoLeggedPart.Insertion
import Canon.Lemmas.Jacobi.TwoLeggedPart.Sheets
import Canon.Lemmas.SkeinStructure.LoopExpansion.ColouredPrimitive

/-!
# Two strands and two-legged open diagrams

An element of the space of diagrams on two intervals that the operation `ψ²` at each of the two
intervals multiplies by two is the symmetrization of diagrams with one leg of each colour.  A
disconnected one has a component with one leg and so is zero.  So the element is a combination of
connected diagrams with one leg on each interval.

## Main results

* `Jacobi.TwoStrands.mem_oneLegEachPart`: the criterion.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram FiniteTypeFoundations

namespace TwoStrands

/-- Two plain colours. -/
abbrev free : Fin 2 → SiteKind := fun _ => SiteKind.asterisk

/-- Two intervals. -/
abbrev lines : Fin 2 → SiteKind := skeletonKinds fun _ : Fin 2 => false

theorem free_ne (t : Fin 2) : free t ≠ SiteKind.circledAsterisk := by decide +revert

theorem lines_ne (t : Fin 2) : lines t ≠ SiteKind.circledAsterisk := by decide +revert

variable (k : Type*) [Field k] [CharZero k]

/-- The symmetrization at both colours. -/
abbrev chi : TangleSpace k free ≃ₗ[k] TangleSpace k lines :=
  symmetrizationEquiv k (List.finRange 2) free lines (List.nodup_finRange 2)
    (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) free_ne

variable {k}

theorem chi_of (D : TangleDiagram (Fin 2)) :
    chi k (of k free D) = ((List.finRange 2).map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
      ((D.reorderings (List.finRange 2)).map fun E => of k lines E).sum :=
  symmetrization_of k _ free lines (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) D

theorem chi_of_of_numLegs_le_one {D : TangleDiagram (Fin 2)} (h : ∀ s, D.numLegs s ≤ 1) :
    chi k (of k free D) = of k lines D :=
  symmetrization_of_of_numLegs_le_one k _ free lines (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) D fun s _ => h s

/-- `ψ²` at an interval is the power of two of the number of legs. -/
theorem sheetMap_chi (s : Fin 2) (u : TangleSpace k free) :
    sheetMap k lines s rfl lines_ne (chi k u) = chi k (legScale k free s rfl 2 u) := by
  induction u using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    rw [legScale_of, map_smul, chi_of, map_smul, smul_comm]
    refine congrArg (_ • ·) ?_
    have hperm := reorderings_perm D (List.perm_cons_erase (List.mem_finRange s))
    rw [((hperm.map fun E => of k lines E).sum_eq), reorderings_cons, List.flatMap_def,
      List.map_flatten, List.sum_flatten, List.map_map, List.map_map, map_list_sum, List.map_map,
      List.smul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun E hE => ?_)
    simp only [Function.comp_apply, List.map_map]
    refine (sheetMap_sum_setLegs rfl lines_ne E).trans ?_
    rw [numLegs_of_mem_reorderings hE s]
    rfl

/-- What `ψ²` at an interval doubles has one leg of that colour. -/
theorem legWeight_eq_self {s : Fin 2} {u : TangleSpace k free}
    (h : sheetMap k lines s rfl lines_ne (chi k u) = (2 : k) • chi k u) :
    legWeight k free s rfl (fun n => if n = 1 then (1 : k) else 0) u = u := by
  rw [sheetMap_chi, ← map_smul] at h
  have h2 : legScale k free s rfl 2 u = (2 : k) • u := (chi k).injective h
  have key : ∀ x : TangleSpace k free, x - legWeight k free s rfl (fun n => if n = 1 then (1 : k) else 0) x =
      legWeight k free s rfl (fun n => if n = 1 then (0 : k) else ((2 : k) ^ n - 2)⁻¹)
        (legScale k free s rfl 2 x - (2 : k) • x) := by
    intro x
    induction x using TangleSpace.induction_on with
    | h0 => simp
    | hadd x y hx hy =>
      simp only [map_add, smul_add, add_sub_add_comm, hx, hy]
    | hsmul r x hx =>
      simp only [map_smul, smul_comm (2 : k) r, ← smul_sub, hx]
    | hof D =>
      rw [legWeight_of, legScale_of, ← sub_smul, map_smul, legWeight_of, smul_smul]
      by_cases hn : D.numLegs s = 1
      · simp [hn]
      · rw [if_neg hn, if_neg hn, zero_smul, sub_zero, mul_inv_cancel₀, one_smul]
        refine sub_ne_zero.mpr fun e => hn ?_
        exact Nat.pow_right_injective (le_refl 2)
          (show 2 ^ D.numLegs s = 2 ^ 1 from by exact_mod_cast e.trans (pow_one _).symm)
  have := key u
  rw [h2, sub_self, map_zero, sub_eq_zero] at this
  exact this.symm

/-- An open diagram with one leg is zero. -/
theorem of_eq_zero_of_numLegs_eq_one (D : TangleDiagram Unit) (h : D.numLegs () = 1) :
    of k (fun _ : Unit => SiteKind.asterisk) D = 0 := by
  have hs : ((fun _ : Unit => SiteKind.asterisk) () = SiteKind.asterisk ∨
      (fun _ : Unit => SiteKind.asterisk) () = SiteKind.circledAsterisk) ∧
      (fun _ : Unit => SiteKind.circle) () = SiteKind.circle := ⟨Or.inl rfl, rfl⟩
  refine (symmetrizationAt_bijective_of_circle (k := k) (κ' := fun _ : Unit => SiteKind.circle) hs
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 ?_
  rw [map_zero]
  refine (lift_of _ _ _ _ _ _ D).trans ((orderingSum_of_numLegs_le_two
    (fun n => (n.factorial : k)⁻¹) rfl D (by omega)).trans ?_)
  rw [TangleSpace.of_eq_zero_of_numLegs_eq_one D h, smul_zero]

/-- A diagram with one leg, of either colour, is zero. -/
theorem of_eq_zero_of_one_leg {s t : Fin 2} (hst : t ≠ s) (E : TangleDiagram (Fin 2))
    (hs : E.numLegs s = 1) (ht : E.legs t = []) : of k free E = 0 := by
  let E₀ : TangleDiagram Unit :=
    { V := E.V
      L := E.L
      graph := E.graph
      legs := fun _ => E.legs s
      legs_nodup := fun _ => E.legs_nodup s
      legs_disjoint := fun a b h => absurd (Subsingleton.elim a b) h
      legs_cover := fun l => by
        obtain ⟨r, hr⟩ := E.legs_cover l
        refine ⟨(), ?_⟩
        by_cases h : r = s
        · exact h ▸ hr
        · have : r = t := by omega
          rw [this, ht] at hr
          simp at hr
      linked_leg := E.linked_leg }
  have h0 := congrArg (TangleSpace.embedSites k (fun _ : Unit => SiteKind.asterisk) free
    (isPartialInv_const_unit s) fun _ => rfl) (of_eq_zero_of_numLegs_eq_one (k := k) E₀ hs)
  rw [map_zero, embedSites_of] at h0
  refine (congrArg (of k free) ?_).trans h0
  refine mk_legs_congr _ (funext fun r => ?_) ..
  by_cases h : r = s
  · subst h
    simp [E₀]
  · have : r = t := by omega
    subst this
    simp [E₀, h, ht]

/-- A disconnected diagram with one leg of each colour is zero. -/
theorem of_eq_zero_of_not_connected {D : TangleDiagram (Fin 2)} (h : ∀ s, D.numLegs s = 1)
    (hD : ¬ D.graph.Connected) : of k free D = 0 := by
  classical
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp (h 0)
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp (h 1)
  have hleg : ∀ l : D.L, l = p ∨ l = q := by
    intro l
    obtain ⟨s, hs⟩ := D.legs_cover l
    rcases Fin.exists_fin_two.1 ⟨s, rfl⟩ with e | e <;> rw [e] at hs
    · exact Or.inl (by rwa [hp, List.mem_singleton] at hs)
    · exact Or.inr (by rwa [hq, List.mem_singleton] at hs)
  have hpq : ¬ D.graph.Linked (Sum.inr p) (Sum.inr q) := by
    intro hl
    have all : ∀ a, D.graph.Linked a (Sum.inr p) := by
      rintro (v | l)
      · obtain ⟨l, hv⟩ := D.linked_leg v
        rcases hleg l with rfl | rfl
        · exact hv
        · exact hv.trans hl.symm
      · rcases hleg l with rfl | rfl
        · exact Diagram.Linked.refl _ _
        · exact hl.symm
    exact hD ⟨⟨Sum.inr p⟩, fun a b => (all a).trans (all b).symm⟩
  set c : D.V ⊕ D.L → Fin 2 := fun a => if D.graph.Linked a (Sum.inr p) then 0 else 1 with hc
  have hnc : D.IsNodeColoring c := fun x => by
    have hx := D.graph.linked_pair x
    simp only [hc]
    exact if_congr ⟨fun h => hx.trans h, fun h => hx.symm.trans h⟩ rfl rfl
  have : Fact (∀ s, free s = SiteKind.interval ∨ free s = SiteKind.asterisk) :=
    ⟨fun _ => Or.inr rfl⟩
  rw [← SkeinStructure.LoopExpansion.ColouredPrimitive.of_part_mul_of_part (fun _ => rfl) D hnc]
  have hcp : c (Sum.inr p) = 0 := if_pos (Diagram.Linked.refl _ _)
  have hcq : ¬ c (Sum.inr q) = 0 := by
    rw [show c (Sum.inr q) = 1 from if_neg fun h => hpq h.symm]
    decide
  have hl : ∀ s, (D.part c hnc 0).numLegs s =
      ((D.legs s).filter fun l => decide (c (Sum.inr l) = 0)).length := by
    intro s
    change (List.filterMap _ (D.legs s)).length = _
    refine List.length_filterMap_eq_countP.trans (List.countP_eq_length_filter.trans ?_)
    refine congrArg List.length (List.filter_congr fun a _ => ?_)
    by_cases ha : c (Sum.inr a) = 0 <;> simp [ha] <;> rfl
  rw [of_eq_zero_of_one_leg (s := 0) (t := 1) (by decide) (D.part c hnc 0)
    (by rw [hl, hp]; simp [hcp])
    (List.eq_nil_of_length_eq_zero (by
      refine (hl 1).trans ?_
      rw [hq]; simp [hcq])), zero_mul]

/-- An element of degree `d` that `ψ²` at both intervals doubles is the symmetrization of a
combination of connected diagrams with one leg of each colour. -/
theorem mem_oneLegEachPart {d : ℕ} {a : TangleSpace k lines}
    (ha : a ∈ degreePart k lines d)
    (h : ∀ s, sheetMap k lines s rfl lines_ne a = (2 : k) • a) :
    a ∈ oneLegEachPart k d := by
  rw [← LinearEquiv.apply_symm_apply (chi k) a]
  set u := (chi k).symm a with hu
  have hd : u ∈ Submodule.span k {x | ∃ D : TangleDiagram (Fin 2),
      D.degree = d ∧ x = of k free D} :=
    symmetrizationEquiv_symm_mem_span (P := fun D => D.degree = d) _ _ _ free_ne
      (fun D _ p q hpq hD _ _ _ => (degree_fuse D hpq).trans hD) ha
  have hw : ∀ s, legWeight k free s rfl (fun n => if n = 1 then (1 : k) else 0) u = u := fun s =>
    legWeight_eq_self (by rw [hu, LinearEquiv.apply_symm_apply]; exact h s)
  rw [← hw 1, ← hw 0]
  refine Submodule.span_induction (p := fun x _ => chi k (legWeight k free 1 rfl _
    (legWeight k free 0 rfl _ x)) ∈ oneLegEachPart k d) ?_ ?_ (fun x y _ _ hx hy => ?_)
    (fun r x _ hx => ?_) hd
  · rintro _ ⟨D, hD, rfl⟩
    rw [legWeight_of, map_smul, legWeight_of, smul_smul, map_smul]
    by_cases h01 : ∀ s, D.numLegs s = 1
    · refine (oneLegEachPart k d).smul_mem _ ?_
      by_cases hcon : D.graph.Connected
      · rw [chi_of_of_numLegs_le_one fun s => (h01 s).le]
        exact Submodule.subset_span ⟨D, hcon, h01, hD, rfl⟩
      · rw [of_eq_zero_of_not_connected h01 hcon, map_zero]
        exact (oneLegEachPart k d).zero_mem
    · obtain ⟨s, hs⟩ := not_forall.mp h01
      rcases Fin.exists_fin_two.1 ⟨s, rfl⟩ with rfl | rfl <;>
        simp only [hs, if_false, zero_mul, mul_zero, zero_smul] <;>
        exact (oneLegEachPart k d).zero_mem
  · rw [map_zero, map_zero, map_zero]
    exact (oneLegEachPart k d).zero_mem
  · rw [map_add, map_add, map_add]
    exact (oneLegEachPart k d).add_mem hx hy
  · rw [map_smul, map_smul, map_smul]
    exact (oneLegEachPart k d).smul_mem r hx

end TwoStrands

end Jacobi

end
