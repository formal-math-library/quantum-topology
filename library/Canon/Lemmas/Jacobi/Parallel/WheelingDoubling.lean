/-
The operators of open diagrams and the doubling of a colour.
-/
import Canon.Lemmas.Jacobi.Wheeling.DoublingDiffOp

/-!
# The operators of open diagrams and the doubling of a colour

For an element without legs of the colour `y`, gluing an open diagram at either of the colours
`x`, `y` into its doubling is doubling the result of gluing at `x`: `∂_c` commutes with the
substitution `x ↦ x + y`.

## Main results

* `Jacobi.TangleSpace.diffOp_doubling`.
-/

noncomputable section

namespace List

/-- A partial renaming commutes with filtering by predicates that correspond. -/
theorem filterMap_filter_of_forall {α β : Type*} (u : α → Option β) (P : α → Bool) (Q : β → Bool)
    (h : ∀ a b, u a = some b → P a = Q b) (l : List α) :
    (l.filter P).filterMap u = (l.filterMap u).filter Q := by
  rw [filterMap_filter, filter_filterMap]
  refine filterMap_congr fun a _ => ?_
  cases hu : u a with
  | none => simp
  | some b => have := h a b hu; cases hP : P a <;> simp_all [Option.filter]

end List

namespace Jacobi

namespace TangleDiagram

open Diagram (freeLeg freeLeg_injective freeLeg_ne)

variable {S : Type} [DecidableEq S] (C : TangleDiagram Unit) (D : TangleDiagram S) (x y : S)

/-- Gluing and moving legs commute. -/
theorem glueInto_recolour (φ : C.L ↪ D.L) (T : Finset D.L) (h : C.GlueAdmissible D φ) :
    C.glueInto (D.recolour x y T) φ h =
      (C.glueInto D φ h).recolour x y
        (T.preimage (freeLeg φ) (freeLeg_injective φ).injOn) := by
  refine mk_legs_congr _ (funext fun s => ?_) ..
  change (D.recolourLegs x y T s).filterMap _ = movedLegs (s = x) (s = y) _
    ((D.legs s).filterMap _) ((D.legs x).filterMap _)
  have hu : ∀ (a : D.L) (b : {z : C.L ⊕ D.L // Diagram.matching φ z = z}),
      (if hl : Diagram.matching φ (Sum.inr a) = Sum.inr a then
        some (⟨Sum.inr a, hl⟩ : {z : C.L ⊕ D.L // Diagram.matching φ z = z}) else none) = some b →
      freeLeg φ b = a := fun a b hb => by
    split_ifs at hb with hl
    rw [← Option.some.inj hb]
    rfl
  unfold recolourLegs movedLegs
  refine List.filterMap_append.trans (congrArg₂ (· ++ ·) ?_ ?_)
  · exact List.filterMap_filter_of_forall _ _ _ (fun a b hb => decide_eq_decide.2
      (not_congr (and_congr_right fun _ => (hu a b hb ▸ Finset.mem_preimage.symm)))) _
  · split_ifs
    · exact List.filterMap_filter_of_forall _ _ _
        (fun a b hb => decide_eq_decide.2 (hu a b hb ▸ Finset.mem_preimage.symm)) _
    · rfl

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- The sets of legs to move whose glued part is `I` are the sets of legs to move after gluing. -/
theorem sum_glueInto_recolour (φ : C.L ↪ D.L) (hφ : ∀ l, φ l ∈ D.legs x)
    (h : C.GlueAdmissible D φ) (I : Finset D.L) (hI : I ⊆ Finset.univ.map φ) :
    ∑ T ∈ (D.legs x).toFinset.powerset,
        (if T ∩ Finset.univ.map φ = I then TangleSpace.of k κ (C.glueInto (D.recolour x y T) φ h)
          else 0) =
      ∑ U ∈ ((C.glueInto D φ h).legs x).toFinset.powerset,
        TangleSpace.of k κ ((C.glueInto D φ h).recolour x y U) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun T => T.preimage (freeLeg φ) (freeLeg_injective φ).injOn)
    (fun U => (U.map ⟨freeLeg φ, freeLeg_injective φ⟩ : Finset D.L) ∪ I) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [Finset.mem_powerset]
    intro z hz
    exact List.mem_toFinset.2
      ((mem_legs_glueInto_iff h x z).2 (List.mem_toFinset.1 (hT.1 (Finset.mem_preimage.1 hz))))
  · intro U hU
    rw [Finset.mem_powerset] at hU
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun a ha => ?_, Finset.ext fun a => ?_⟩
    · rcases Finset.mem_union.1 ha with ha | ha
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ha
        exact List.mem_toFinset.2 ((mem_legs_glueInto_iff h x z).1 (List.mem_toFinset.1 (hU hz)))
      · obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 (hI ha)
        exact List.mem_toFinset.2 (hφ l)
    · refine ⟨fun ha' => ?_, fun ha => Finset.mem_inter.2 ⟨Finset.mem_union_right _ ha, hI ha⟩⟩
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.1 ha'
      obtain ⟨l, -, hl⟩ := Finset.mem_map.1 ha₂
      rcases Finset.mem_union.1 ha₁ with ha | ha
      · obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 ha
        exact absurd hl (freeLeg_ne φ z l)
      · exact ha
  · intro T hT
    rw [Finset.mem_filter] at hT
    ext a
    rw [Finset.mem_union, ← hT.2, Finset.mem_inter]
    constructor
    · rintro (ha | ha)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ha
        exact Finset.mem_preimage.1 hz
      · exact ha.1
    · intro ha
      by_cases hr : a ∈ Finset.univ.map φ
      · exact Or.inr ⟨ha, hr⟩
      · have hfix : Diagram.matching φ (Sum.inr a) = Sum.inr a := by
          rw [Diagram.matching, dif_neg]
          rintro ⟨l, rfl⟩
          exact hr (Finset.mem_map_of_mem φ (Finset.mem_univ l))
        exact Or.inl (Finset.mem_map.2 ⟨⟨Sum.inr a, hfix⟩,
          Finset.mem_preimage.2 ha, rfl⟩)
  · intro U _
    ext z
    refine ⟨fun hz => ?_, fun hz =>
      Finset.mem_preimage.2 (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hz))⟩
    rcases Finset.mem_union.1 (Finset.mem_preimage.1 hz) with hz | hz
    · obtain ⟨w, hw, e⟩ := Finset.mem_map.1 hz
      exact freeLeg_injective φ e ▸ hw
    · obtain ⟨l, -, hl⟩ := Finset.mem_map.1 (hI hz)
      exact absurd hl (freeLeg_ne φ z l)
  · intro T _
    exact congrArg _ (glueInto_recolour C D x y φ T h)

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  {x y : S}

omit [Invertible (2 : k)] in
/-- The operator at one of the two colours of a doubling, on a diagram. -/
theorem diffOp_doubling_of (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (hxy : x ≠ y) (s : S) (hs : s = x ∨ s = y) (C : TangleDiagram Unit) (D : TangleDiagram S)
    (hD : D.legs y = []) :
    ∑ T ∈ (D.legs x).toFinset.powerset, C.diffOp k κ s (D.recolour x y T) =
      doubling κ x y hx hy (C.diffOp k κ x D) := by
  classical
  unfold TangleDiagram.diffOp
  rw [map_sum]
  refine (Finset.sum_comm (s := (D.legs x).toFinset.powerset) (t := (Finset.univ : Finset (C.L ↪ D.L)))).trans (Finset.sum_congr rfl fun φ _ => ?_)
  have hsite : ∀ (T : Finset D.L) (a : D.L), a ∈ D.recolourLegs x y T s →
      a ∈ D.legs x ∧ (s = y → a ∈ T) ∧ (s = x → a ∉ T) := fun T a ha => by
    rcases (D.mem_recolourLegs x y T s a).1 ha with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rcases hs with rfl | rfl
      · exact ⟨h1, fun e => absurd e hxy, fun _ hT => h2 ⟨rfl, hT⟩⟩
      · rw [hD] at h1
        exact absurd h1 List.not_mem_nil
    · exact ⟨h2, fun _ => h3, fun e => absurd (e.symm.trans h1) hxy⟩
  by_cases h : (∀ l, φ l ∈ D.legs x) ∧ C.GlueAdmissible D φ
  · rw [dif_pos h, doubling_of, ← sum_glueInto_recolour C D x y k κ φ h.1 h.2
      (if s = y then Finset.univ.map φ else ∅) (by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hiff : (∀ l, φ l ∈ D.recolourLegs x y T s) ↔
        T ∩ Finset.univ.map φ = if s = y then Finset.univ.map φ else ∅ := by
      constructor
      · intro hl
        ext a
        rcases hs with rfl | rfl
        · simp only [if_neg hxy, Finset.mem_inter, Finset.mem_map, Finset.notMem_empty,
            iff_false, not_and, not_exists]
          intro ha l _ e
          exact (hsite T _ (hl l)).2.2 rfl (e.symm ▸ ha)
        · simp only [if_true, Finset.mem_inter, and_iff_right_iff_imp]
          intro ha
          obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 ha
          exact (hsite T _ (hl l)).2.1 rfl
      · intro hT l
        rw [mem_recolourLegs]
        have hm : φ l ∈ Finset.univ.map φ := Finset.mem_map_of_mem φ (Finset.mem_univ l)
        rcases hs with rfl | rfl
        · rw [if_neg hxy] at hT
          refine Or.inl ⟨h.1 l, fun hc => ?_⟩
          have : φ l ∈ T ∩ Finset.univ.map φ := Finset.mem_inter.2 ⟨hc.2, hm⟩
          rw [hT] at this
          exact Finset.notMem_empty _ this
        · rw [if_pos rfl] at hT
          refine Or.inr ⟨rfl, h.1 l, ?_⟩
          rw [← hT] at hm
          exact (Finset.mem_inter.1 hm).1
    by_cases hT : T ∩ Finset.univ.map φ = if s = y then Finset.univ.map φ else ∅
    · rw [if_pos hT, dif_pos ⟨hiff.2 hT, h.2⟩]
    · rw [if_neg hT, dif_neg fun h' => hT (hiff.1 h'.1)]
  · rw [dif_neg h, map_zero]
    exact Finset.sum_eq_zero fun T _ =>
      dif_neg fun h' => h ⟨fun l => (hsite T _ (h'.1 l)).1, h'.2⟩

/-- The operator at one of the two colours of a doubling. -/
theorem diffOp_doubling (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (hxy : x ≠ y) (s : S) (hs : s = x ∨ s = y)
    (hs' : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (c : OpenSpace k)
    (f : TangleSpace k κ) :
    diffOp k s hs' c (doubling κ x y hx hy (legFree κ y (Or.inl hy) f)) =
      doubling κ x y hx hy (diffOp k x (Or.inl hx) c (legFree κ y (Or.inl hy) f)) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    by_cases hD : D.numLegs y = 0
    · rw [legFree_of, if_pos hD]
      have hD' : D.legs y = [] := List.length_eq_zero_iff.1 hD
      induction c using induction_on with
      | h0 => simp
      | hof C =>
        rw [doubling_of, map_sum, diffOp_of_of, ← diffOp_doubling_of κ hx hy hxy s hs C D hD']
        exact Finset.sum_congr rfl fun T _ => diffOp_of_of k s hs' C _
      | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
    · rw [legFree_of, if_neg hD]
      simp
  | hadd f g hf hg => simp only [map_add, hf, hg]
  | hsmul r f hf => simp only [map_smul, hf]

end TangleSpace

end Jacobi

end
