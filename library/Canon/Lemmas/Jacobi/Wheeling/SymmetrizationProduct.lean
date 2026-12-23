import Canon.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.SymmetrizationAll
import Canon.Lemmas.Jacobi.CloseStrands
import Canon.Lemmas.Jacobi.Wheeling.Closing
import Canon.Lemmas.Jacobi.Wheeling.FuseSum
import Canon.Lemmas.Jacobi.Wheeling.LegsOnly

/-!
# The symmetrization along a list, one colour first

The symmetrization map along a list of colours is the symmetrization at one of them followed by
the symmetrization along the others. Two consequences: the symmetrization is multiplicative on
factors that share none of the colours of the list, and, once the strands are closed to circles,
it kills the link relators at the colours of the list.

## Main statements

* `Jacobi.symmetrization_eq_comp_symmetrizationAt`: one colour first.
* `Jacobi.symmetrization_mul`: multiplicativity.
* `Jacobi.closeStrands_symmetrization_eq_zero_of_mem_linkRelators`: link relators die.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The reorderings along a list followed by one site: first at this site. -/
theorem reorderings_concat (D : TangleDiagram S) (l : List S) (p : S) :
    D.reorderings (l ++ [p]) =
      ((D.legs p).permutations.map fun q => D.setLegs p q).flatMap fun E => E.reorderings l := by
  induction l with
  | nil =>
    rw [List.nil_append, reorderings_cons, reorderings_nil, List.flatMap_singleton]
    exact (List.flatMap_singleton' _).symm
  | cons s l ih =>
    rw [List.cons_append, reorderings_cons, ih, List.flatMap_assoc]
    exact List.flatMap_congr fun E _ => (reorderings_cons E s l).symm

/-- Reordering the legs at a site where the second of two stacked diagrams has none. -/
theorem setLegs_stack_left (D E : TangleDiagram S) {p : S} (hE : E.legs p = [])
    {q : List D.L} (hq : q.Perm (D.legs p)) :
    (D.stack E).setLegs p (q.map Sum.inl) = (D.setLegs p q).stack E := by
  have hperm : (q.map (Sum.inl : D.L → D.L ⊕ E.L)).Perm ((D.stack E).legs p) := by
    refine (hq.map _).trans (List.Perm.of_eq ?_)
    change _ = (D.legs p).map Sum.inl ++ (E.legs p).map Sum.inr
    rw [hE, List.map_nil, List.append_nil]
  refine mk_legs_congr _ (funext fun t => ?_) _ _ _ _ _ _ _
  by_cases h : t = p
  · subst h
    rw [Function.update_self, reorder_of_perm _ hperm]
    refine Eq.trans ?_ (congrArg (· ++ (E.legs t).map Sum.inr)
      (congrArg (List.map Sum.inl) (setLegs_legs_self D hq).symm))
    rw [hE]
    exact (List.append_nil _).symm
  · rw [Function.update_of_ne h]
    exact congrArg (· ++ (E.legs t).map Sum.inr)
      (congrArg (List.map Sum.inl) (setLegs_legs_of_ne D q h).symm)

/-- Reordering the legs at a site where the first of two stacked diagrams has none. -/
theorem setLegs_stack_right (D E : TangleDiagram S) {p : S} (hD : D.legs p = [])
    {q : List E.L} (hq : q.Perm (E.legs p)) :
    (D.stack E).setLegs p (q.map Sum.inr) = D.stack (E.setLegs p q) := by
  have hperm : (q.map (Sum.inr : E.L → D.L ⊕ E.L)).Perm ((D.stack E).legs p) := by
    refine (hq.map _).trans (List.Perm.of_eq ?_)
    change _ = (D.legs p).map Sum.inl ++ (E.legs p).map Sum.inr
    rw [hD, List.map_nil, List.nil_append]
  refine mk_legs_congr _ (funext fun t => ?_) _ _ _ _ _ _ _
  by_cases h : t = p
  · subst h
    rw [Function.update_self, reorder_of_perm _ hperm]
    refine Eq.trans ?_ (congrArg ((D.legs t).map Sum.inl ++ ·)
      (congrArg (List.map Sum.inr) (setLegs_legs_self E hq).symm))
    rw [hD]
    rfl
  · rw [Function.update_of_ne h]
    exact congrArg ((D.legs t).map Sum.inl ++ ·)
      (congrArg (List.map Sum.inr) (setLegs_legs_of_ne E q h).symm)

end TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S]

/-- **One colour first.** The symmetrization along a list is the symmetrization at one of its
colours followed by the symmetrization along the others. -/
theorem symmetrization_eq_comp_symmetrizationAt {l rest : List S} {p : S}
    (hperm : l.Perm (rest ++ [p])) {κ κm κ' : S → SiteKind} (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hrest : rest.Nodup) (hp : κ p = SiteKind.asterisk)
    (hm : κm p = SiteKind.interval) (hκm : ∀ t, t ≠ p → κm t = κ t)
    (h' : ∀ s ∈ rest, κm s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ' : ∀ t, t ∉ rest → κ' t = κm t) (x : TangleSpace k κ) :
    symmetrization k l κ κ' hl h hκ x =
      symmetrization k rest κm κ' hrest h' hκ'
        (symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    have hat : symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm (of k κ D) =
        ((D.numLegs p).factorial : k)⁻¹ •
          ((D.legs p).permutations.map fun q => of k κm (D.setLegs p q)).sum :=
      lift_of _ _ _ _ _ _ D
    have hterm : ∀ q ∈ (D.legs p).permutations,
        symmetrization k rest κm κ' hrest h' hκ' (of k κm (D.setLegs p q)) =
          (rest.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
            (((D.setLegs p q).reorderings rest).map fun E => of k κ' E).sum := by
      intro q _
      rw [symmetrization_of]
      refine congrArg (fun c : k => c • _)
        (congrArg List.prod (List.map_congr_left fun s _ => ?_))
      rw [numLegs_setLegs]
    have hsum : ∀ (c : k) (f : List D.L → TangleSpace k κ') (L : List (List D.L)),
        (L.map fun q => c • f q).sum = c • (L.map f).sum := fun c f L => by
      rw [List.smul_sum, List.map_map]
      rfl
    rw [symmetrization_of, hat, map_smul, map_list_sum, List.map_map, Function.comp_def,
      List.map_congr_left hterm, hsum, ((D.reorderings_perm hperm).map _).sum_eq,
      reorderings_concat, list_sum_map_flatMap, List.map_map, smul_smul,
      (hperm.map _).prod_eq, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, mul_comm]
    rfl

/-- Symmetrizing at a site where the second factor has no legs. -/
theorem symmetrizationAt_mul_of_legFree_eq {κ κm : S → SiteKind}
    [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
    [Fact (∀ s, κm s = SiteKind.interval ∨ κm s = SiteKind.asterisk)] {p : S}
    (hp : κ p = SiteKind.asterisk) (hm : κm p = SiteKind.interval)
    (hκm : ∀ t, t ≠ p → κm t = κ t) {T U : Set S} (hpU : p ∉ U) {f g : TangleSpace k κ}
    (hf : f ∈ legsOnly k κ T) (hg : g ∈ legsOnly k κ U) :
    symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm (f * g) =
      symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm f *
        symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm g := by
  set χ := symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm
  refine sub_eq_zero.mp ((Submodule.mem_bot k).mp (map_mem_of_mem_legSpan
    (χ ∘ₗ LinearMap.mulRight k g - LinearMap.mulRight k (χ g) ∘ₗ χ) ⊥ (fun D hD => ?_) hf))
  refine (Submodule.mem_bot k).mpr ?_
  refine (Submodule.mem_bot k).mp (map_mem_of_mem_legSpan
    (χ ∘ₗ LinearMap.mulLeft k (of k κ D) - LinearMap.mulLeft k (χ (of k κ D)) ∘ₗ χ) ⊥
    (fun E hE => ?_) hg)
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
  change χ (of k κ D * of k κ E) = χ (of k κ D) * χ (of k κ E)
  have hEp : E.numLegs p = 0 := hE p hpU
  have hχ : ∀ G : TangleDiagram S, χ (of k κ G) = ((G.numLegs p).factorial : k)⁻¹ •
      ((G.legs p).permutations.map fun q => of k κm (G.setLegs p q)).sum :=
    fun G => lift_of _ _ _ _ _ _ G
  have hlegs : (D.stack E).legs p = (D.legs p).map Sum.inl := by
    change (D.legs p).map Sum.inl ++ (E.legs p).map Sum.inr = _
    rw [List.length_eq_zero_iff.mp hEp, List.map_nil]
    exact List.append_nil _
  have hEχ : χ (of k κ E) = of k κm E := by
    rw [hχ, hEp, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      permutations_of_length_le_one (hEp.le.trans zero_le_one), List.map_singleton,
      List.sum_singleton, setLegs_self]
  rw [of_mul_of, hχ, hχ D, hEχ, smul_mul_assoc, numLegs_stack_eq_add, Pi.add_apply, hEp,
    add_zero, ← List.sum_map_mul_right]
  refine congrArg (_ • ·) ?_
  refine (congrArg (fun L : List (D.stack E).L => (L.permutations.map fun q =>
    of k κm ((D.stack E).setLegs p q)).sum) hlegs).trans ?_
  refine congrArg List.sum ?_
  refine ((congrArg (List.map fun q => of k κm ((D.stack E).setLegs p q))
    (List.map_permutations Sum.inl (D.legs p)).symm).trans (List.map_map ..)).trans ?_
  refine List.map_congr_left fun q hq => ?_
  rw [of_mul_of]
  exact congrArg (of k κm)
    (setLegs_stack_left D E (List.length_eq_zero_iff.mp hEp) (List.mem_permutations.mp hq))

/-- Symmetrizing at a site where the first factor has no legs. -/
theorem symmetrizationAt_mul_of_legFree_eq_left {κ κm : S → SiteKind}
    [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
    [Fact (∀ s, κm s = SiteKind.interval ∨ κm s = SiteKind.asterisk)] {p : S}
    (hp : κ p = SiteKind.asterisk) (hm : κm p = SiteKind.interval)
    (hκm : ∀ t, t ≠ p → κm t = κ t) {T U : Set S} (hpT : p ∉ T) {f g : TangleSpace k κ}
    (hf : f ∈ legsOnly k κ T) (hg : g ∈ legsOnly k κ U) :
    symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm (f * g) =
      symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm f *
        symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm g := by
  set χ := symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm
  refine sub_eq_zero.mp ((Submodule.mem_bot k).mp (map_mem_of_mem_legSpan
    (χ ∘ₗ LinearMap.mulRight k g - LinearMap.mulRight k (χ g) ∘ₗ χ) ⊥ (fun D hD => ?_) hf))
  refine (Submodule.mem_bot k).mpr ?_
  refine (Submodule.mem_bot k).mp (map_mem_of_mem_legSpan
    (χ ∘ₗ LinearMap.mulLeft k (of k κ D) - LinearMap.mulLeft k (χ (of k κ D)) ∘ₗ χ) ⊥
    (fun E hE => ?_) hg)
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
  change χ (of k κ D * of k κ E) = χ (of k κ D) * χ (of k κ E)
  have hDp : D.numLegs p = 0 := hD p hpT
  have hχ : ∀ G : TangleDiagram S, χ (of k κ G) = ((G.numLegs p).factorial : k)⁻¹ •
      ((G.legs p).permutations.map fun q => of k κm (G.setLegs p q)).sum :=
    fun G => lift_of _ _ _ _ _ _ G
  have hlegs : (D.stack E).legs p = (E.legs p).map Sum.inr := by
    change (D.legs p).map Sum.inl ++ (E.legs p).map Sum.inr = _
    rw [List.length_eq_zero_iff.mp hDp, List.map_nil]
    exact List.nil_append _
  have hDχ : χ (of k κ D) = of k κm D := by
    rw [hχ, hDp, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      permutations_of_length_le_one (hDp.le.trans zero_le_one), List.map_singleton,
      List.sum_singleton, setLegs_self]
  rw [of_mul_of, hχ, hχ E, hDχ, mul_smul_comm, numLegs_stack_eq_add, Pi.add_apply, hDp,
    zero_add, ← List.sum_map_mul_left]
  refine congrArg (_ • ·) ?_
  refine (congrArg (fun L : List (D.stack E).L => (L.permutations.map fun q =>
    of k κm ((D.stack E).setLegs p q)).sum) hlegs).trans ?_
  refine congrArg List.sum ?_
  refine ((congrArg (List.map fun q => of k κm ((D.stack E).setLegs p q))
    (List.map_permutations Sum.inr (E.legs p)).symm).trans (List.map_map ..)).trans ?_
  refine List.map_congr_left fun q hq => ?_
  rw [of_mul_of]
  exact congrArg (of k κm)
    (setLegs_stack_right D E (List.length_eq_zero_iff.mp hDp) (List.mem_permutations.mp hq))

/-- The symmetrization at a site keeps the diagrams with legs at the sites of `T` only. -/
theorem symmetrizationAt_mem_legsOnly {κ κm : S → SiteKind} {p : S}
    (hp : κ p = SiteKind.asterisk) (hm : κm p = SiteKind.interval)
    (hκm : ∀ t, t ≠ p → κm t = κ t) {T : Set S} {f : TangleSpace k κ}
    (hf : f ∈ legsOnly k κ T) :
    symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm f ∈ legsOnly k κm T := by
  refine map_mem_of_mem_legSpan (symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm)
    (legsOnly k κm T) (fun D hD => ?_) hf
  have hat : symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm (of k κ D) =
      ((D.numLegs p).factorial : k)⁻¹ •
        ((D.legs p).permutations.map fun q => of k κm (D.setLegs p q)).sum :=
    lift_of _ _ _ _ _ _ D
  rw [hat]
  refine Submodule.smul_mem _ _ (list_sum_mem fun y hy => ?_)
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
  exact of_mem_legsOnly fun c hc => (numLegs_setLegs D p c q).trans (hD c hc)

/-- **The symmetrization along colours that two factors do not share is multiplicative.** -/
theorem symmetrization_mul {T U : Set S} :
    ∀ {l : List S} {κ κ' : S → SiteKind}
      [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
      [Fact (∀ s, κ' s = SiteKind.interval ∨ κ' s = SiteKind.asterisk)]
      (hl : l.Nodup) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
      (hκ : ∀ t, t ∉ l → κ' t = κ t), (∀ s ∈ l, s ∉ T ∨ s ∉ U) →
      ∀ {f g : TangleSpace k κ}, f ∈ legsOnly k κ T → g ∈ legsOnly k κ U →
        symmetrization k l κ κ' hl h hκ (f * g) =
          symmetrization k l κ κ' hl h hκ f * symmetrization k l κ κ' hl h hκ g
  | [], κ, κ', _, _, hl, h, hκ, _, f, g, _, _ => by
    obtain rfl : κ' = κ := funext fun t => hκ t List.not_mem_nil
    have hid : ∀ z : TangleSpace k κ', symmetrization k [] κ' κ' hl h hκ z = z := fun z =>
      LinearMap.congr_fun (TangleSpace.hom_ext (f := symmetrization k [] κ' κ' hl h hκ)
        (g := LinearMap.id) fun D => symmetrization_of_of_numLegs_le_one k [] κ' κ' hl h hκ D
          fun s hs => absurd hs List.not_mem_nil) z
    rw [hid, hid, hid]
  | p :: rest, κ, κ', iκ, iκ', hl, h, hκ, hdis, f, g, hf, hg => by
    have hpr : p ∉ rest := (List.nodup_cons.mp hl).1
    have hp := (h p List.mem_cons_self).1
    set κm := Function.update κ p SiteKind.interval with hκm'
    have hm : κm p = SiteKind.interval := Function.update_self _ _ _
    have hκm : ∀ t, t ≠ p → κm t = κ t := fun t ht => Function.update_of_ne ht _ _
    have : Fact (∀ s, κm s = SiteKind.interval ∨ κm s = SiteKind.asterisk) := ⟨fun s => by
      by_cases hs : s = p
      · exact Or.inl (hs ▸ hm)
      · rw [hκm s hs]
        exact iκ.out s⟩
    have h' : ∀ s ∈ rest, κm s = SiteKind.asterisk ∧ κ' s = SiteKind.interval := fun s hs =>
      ⟨(hκm s fun e => hpr (e ▸ hs)).trans (h s (List.mem_cons_of_mem _ hs)).1,
        (h s (List.mem_cons_of_mem _ hs)).2⟩
    have hκ' : ∀ t, t ∉ rest → κ' t = κm t := fun t ht => by
      by_cases htp : t = p
      · subst htp
        exact (h t List.mem_cons_self).2.trans hm.symm
      · exact (hκ t fun e => (List.mem_cons.mp e).elim htp ht).trans (hκm t htp).symm
    have hperm : (p :: rest).Perm (rest ++ [p]) := (List.perm_append_singleton p rest).symm
    simp only [symmetrization_eq_comp_symmetrizationAt hperm hl h hκ (List.nodup_cons.mp hl).2 hp
      hm hκm h' hκ']
    have hmul : symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm (f * g) =
        symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm f *
          symmetrizationAt k p κ κm (Or.inl ⟨hp, hm⟩) hκm g := by
      rcases hdis p List.mem_cons_self with hs | hs
      · exact symmetrizationAt_mul_of_legFree_eq_left hp hm hκm hs hf hg
      · exact symmetrizationAt_mul_of_legFree_eq hp hm hκm hs hf hg
    rw [hmul]
    exact symmetrization_mul _ h' hκ' (fun s hs => hdis s (List.mem_cons_of_mem _ hs))
      (symmetrizationAt_mem_legsOnly hp hm hκm hf) (symmetrizationAt_mem_legsOnly hp hm hκm hg)

/-- **Once the strands are closed to circles, the symmetrization along a list kills the link
relators at its colours.** -/
theorem closeStrands_symmetrization_eq_zero_of_mem_linkRelators {l : List S}
    {κ κ₁ κ' : S → SiteKind} (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ₁ s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ₁ t = κ t)
    (hc : ∀ s, κ' s = κ₁ s ∨ (κ₁ s = SiteKind.interval ∧ κ' s = SiteKind.circle)) {p : S}
    (hp : p ∈ l) (hpc : κ' p = SiteKind.circle) {R : TangleSpace k κ}
    (hR : R ∈ linkRelators κ p) :
    closeStrands k κ₁ κ' hc (symmetrization k l κ κ₁ hl h hκ R) = 0 := by
  have hp₀ := (h p hp).1
  set κm := Function.update κ p SiteKind.interval
  set κc := Function.update κ p SiteKind.circle
  set κL := Function.update κ p SiteKind.circledAsterisk
  have hm : κm p = SiteKind.interval := Function.update_self _ _ _
  have hκm : ∀ t, t ≠ p → κm t = κ t := fun t ht => Function.update_of_ne ht _ _
  have hcp : κc p = SiteKind.circle := Function.update_self _ _ _
  have hκc : ∀ t, t ≠ p → κc t = κ t := fun t ht => Function.update_of_ne ht _ _
  have hκcm : ∀ t, t ≠ p → κc t = κm t := fun t ht => (hκc t ht).trans (hκm t ht).symm
  have hκL : ∀ t, t ≠ p → κc t = κL t := fun t ht =>
    (hκc t ht).trans (Function.update_of_ne ht _ _).symm
  have hL : κL p = SiteKind.circledAsterisk := Function.update_self _ _ _
  have hlink : ∀ t, κL t = κ t ∨
      (κ t = SiteKind.asterisk ∧ κL t = SiteKind.circledAsterisk) := fun t => by
    by_cases ht : t = p
    · subst ht
      exact Or.inr ⟨hp₀, hL⟩
    · exact Or.inl (Function.update_of_ne ht _ _)
  set rest := l.erase p
  have hperm : l.Perm (rest ++ [p]) :=
    (List.perm_cons_erase hp).trans (List.perm_append_singleton p rest).symm
  have hrest : rest.Nodup := hl.erase p
  have hpr : p ∉ rest := hl.not_mem_erase
  have hmem : ∀ {s}, s ∈ rest ↔ s ≠ p ∧ s ∈ l := hl.mem_erase_iff
  have h' : ∀ s ∈ rest, κm s = SiteKind.asterisk ∧ κ₁ s = SiteKind.interval := fun s hs =>
    ⟨(hκm s (hmem.mp hs).1).trans (h s (hmem.mp hs).2).1, (h s (hmem.mp hs).2).2⟩
  have hκ' : ∀ t, t ∉ rest → κ₁ t = κm t := fun t ht => by
    by_cases htp : t = p
    · subst htp
      exact (h t hp).2.trans hm.symm
    · exact (hκ t fun e => ht (hmem.mpr ⟨htp, e⟩)).trans (hκm t htp).symm
  set κ₁c := Function.update κ₁ p SiteKind.circle
  have h'' : ∀ s ∈ rest, κc s = SiteKind.asterisk ∧ κ₁c s = SiteKind.interval := fun s hs =>
    ⟨(hκcm s (hmem.mp hs).1).trans (h' s hs).1,
      (Function.update_of_ne (hmem.mp hs).1 _ _).trans (h' s hs).2⟩
  have hκ'' : ∀ t, t ∉ rest → κ₁c t = κc t := fun t ht => by
    by_cases htp : t = p
    · subst htp
      exact (Function.update_self t SiteKind.circle κ₁).trans hcp.symm
    · exact ((Function.update_of_ne htp _ _).trans (hκ' t ht)).trans (hκcm t htp).symm
  have hc' : ∀ s, κ' s = κ₁c s ∨ (κ₁c s = SiteKind.interval ∧ κ' s = SiteKind.circle) :=
    fun s => by
      by_cases hs : s = p
      · subst hs
        exact Or.inl (hpc.trans (Function.update_self s SiteKind.circle κ₁).symm)
      · rw [show κ₁c s = κ₁ s from Function.update_of_ne hs _ _]
        exact hc s
  have key : (closeStrands k κ₁ κ' hc).comp (symmetrization k rest κm κ₁ hrest h' hκ') =
      ((closeStrands k κ₁c κ' hc').comp (symmetrization k rest κc κ₁c hrest h'' hκ'')).comp
        (closeIntervalAt k p κm κc hm hcp hκcm) := by
    refine TangleSpace.hom_ext fun D => ?_
    simp only [LinearMap.comp_apply, closeIntervalAt_of, symmetrization_of, map_smul, map_list_sum,
      List.map_map, Function.comp_def, closeStrands_of]
  rw [symmetrization_eq_comp_symmetrizationAt hperm hl h hκ hrest hp₀ hm hκm h' hκ',
    ← LinearMap.comp_apply, key, LinearMap.comp_apply,
    closeIntervalAt_symmetrizationAt_eq_toLinked hp₀ hm ⟨Or.inr hL, hcp⟩ hκm hκcm hκL hlink,
    toLinked_eq_zero_of_mem_linkRelators κ κL hlink p hL hR, map_zero, map_zero]

end Jacobi

end
