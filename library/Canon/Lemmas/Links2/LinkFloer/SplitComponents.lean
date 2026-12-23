/-
Two basepoints in the place of one basepoint of a diagram of a link.
-/
import Canon.Lemmas.Links2.LinkFloer.Basepoints
import Canon.Published2.FreeStabilisation.Basic

/-!
# Two basepoints in the place of one

A lower and an upper circle and a basepoint `w` are added to a diagram of a link, in a closed disc
off the other circles and basepoints that contains the basepoint `z i`. If `z i` is replaced by a
point on the side of `w` of the new lower circle only and a point on the side of `w` of the new
upper circle only, then the basepoints of the second kind are again one in each component.

## Main statements

* `Published2.Links.existsUnique_split`: the components of the complement of one family of circles.
* `Published2.Links.split_basepoint`: the basepoints of the enlarged diagram.
-/

namespace Published2.Links

open Set Matrix Published2.FreeStabilisation Published2.LinkFloer

/-- Exchanging the first point and the point with index `i` of a family. -/
theorem vecCons_update_swap {α : Type*} {k : ℕ} (f : Fin k → α) (i : Fin k) (x y : α)
    (m : Fin (k + 1)) : vecCons x (Function.update f i y) (Equiv.swap 0 i.succ m) =
      vecCons y (Function.update f i x) m := by
  cases m using Fin.cases with
  | zero => simp
  | succ m =>
    by_cases h : m = i
    · subst h
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne m.succ_ne_zero fun h' => h (Fin.succ_injective _ h')]
      simp [h]

/-- Let every component of `F` hold exactly one of the points `w` and exactly one of the points `z`.
Let a set `R` be removed from `F`, such that every component of the rest holds exactly one of the
points `w` and a further point `v`. The set `R` lies with `v`, with `z i` and with two further
points `x` and `y` in a connected subset of `F`; the component of `v` in the rest contains `x`, but
not `y`. If `z i` is replaced by `x` and `y`, then every component of the rest holds exactly one of
the points `z`. -/
theorem existsUnique_split {X : Type*} [TopologicalSpace X] {k : ℕ} {F R K : Set X}
    {w z : Fin k → X} {v x y : X} {i : Fin k} (hw : ∀ p ∈ F, ∃! m, w m ∈ connectedComponentIn F p)
    (hz : ∀ p ∈ F, ∃! m, z m ∈ connectedComponentIn F p)
    (hv : ∀ p ∈ F \ R, ∃! m, vecCons v w m ∈ connectedComponentIn (F \ R) p)
    (hK : IsPreconnected K) (hKF : K ⊆ F) (hR : R ⊆ K) (hvK : v ∈ K) (hiK : z i ∈ K) (hxK : x ∈ K)
    (hyK : y ∈ K) (hx : x ∈ connectedComponentIn (F \ R) v) (hyR : y ∉ R)
    (hy : y ∉ connectedComponentIn (F \ R) v) :
    ∀ p ∈ F \ R, ∃! m, vecCons x (Function.update z i y) m ∈ connectedComponentIn (F \ R) p := by
  have hmono : ∀ {p q}, q ∈ connectedComponentIn (F \ R) p → q ∈ connectedComponentIn F p :=
    fun h => connectedComponentIn_mono _ sdiff_subset h
  have hsub : ∀ {p q}, q ∈ K → q ∈ connectedComponentIn F p → K ⊆ connectedComponentIn F p :=
    fun hq hqp => connectedComponentIn_eq hqp ▸ hK.subset_connectedComponentIn hq hKF
  have hold : ∀ {p l}, p ∈ F → z l ∈ connectedComponentIn F p → z i ∈ connectedComponentIn F p →
      l = i := fun hp h h' => (hz _ hp).unique h h'
  intro p hp
  obtain ⟨m, hm, hu⟩ := hv p hp
  have hvx : x ∈ connectedComponentIn (F \ R) p → v ∈ connectedComponentIn (F \ R) p := fun h => by
    rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hx]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩)
  cases m using Fin.cases with
  | zero =>
    have hm' : v ∈ connectedComponentIn (F \ R) p := hm
    refine ⟨0, by simpa [connectedComponentIn_eq hm'] using hx, fun n hn => ?_⟩
    cases n using Fin.cases with
    | zero => rfl
    | succ l =>
      by_cases hl : l = i
      · subst hl
        refine (hy ?_).elim
        rw [← connectedComponentIn_eq hm']
        simpa using hn
      · refine (hl (hold hp.1 (hmono (by simpa [hl] using hn)) (hsub hvK (hmono hm') hiK))).elim
  | succ a =>
    have hm' : w a ∈ connectedComponentIn (F \ R) p := hm
    have hv' : v ∉ connectedComponentIn (F \ R) p := fun h => (a.succ_ne_zero (hu 0 h).symm).elim
    obtain ⟨l, hl, hlu⟩ := hz p hp.1
    by_cases hli : l = i
    · subst hli
      have hyp : y ∈ connectedComponentIn (F \ R) p := by
        have hyF : y ∈ F \ R := ⟨hKF hyK, hyR⟩
        obtain ⟨b, hb, -⟩ := hv y hyF
        cases b using Fin.cases with
        | zero =>
          have hb' : v ∈ connectedComponentIn (F \ R) y := hb
          exact (hy (connectedComponentIn_eq hb' ▸ mem_connectedComponentIn hyF)).elim
        | succ b =>
          have hb' : w b ∈ connectedComponentIn (F \ R) y := hb
          have h1 := connectedComponentIn_eq (hsub hiK hl hyK)
          obtain rfl : b = a := (hw p hp.1).unique (h1 ▸ hmono hb') (hmono hm')
          rw [connectedComponentIn_eq hm', ← connectedComponentIn_eq hb']
          exact mem_connectedComponentIn hyF
      refine ⟨l.succ, by simpa using hyp, fun n hn => ?_⟩
      cases n using Fin.cases with
      | zero => exact (hv' (hvx hn)).elim
      | succ l' =>
        by_cases hl' : l' = l
        · rw [hl']
        · exact (hl' (hlu l' (hmono (by simpa [hl'] using hn)))).elim
    · have hKp : ∀ {q}, q ∈ K → q ∉ connectedComponentIn F p := fun hq h =>
        hli (hold hp.1 hl (hsub hq h hiK))
      have heq : connectedComponentIn F p ⊆ connectedComponentIn (F \ R) p :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hp.1) fun q hq =>
            ⟨connectedComponentIn_subset _ _ hq, fun h => hKp (hR h) hq⟩
      refine ⟨l.succ, by simpa [hli] using heq hl, fun n hn => ?_⟩
      cases n using Fin.cases with
      | zero => exact (hKp hxK (hmono hn)).elim
      | succ l' =>
        by_cases hl' : l' = i
        · subst hl'
          exact (hKp hyK (hmono (by simpa using hn))).elim
        · rw [hlu l' (hmono (by simpa [hl'] using hn))]

/-- The same if the component of `v` in the rest contains exactly one of the points `x` and `y`. -/
theorem existsUnique_split_or {X : Type*} [TopologicalSpace X] {k : ℕ} {F R K : Set X}
    {w z : Fin k → X} {v x y : X} {i : Fin k} (hw : ∀ p ∈ F, ∃! m, w m ∈ connectedComponentIn F p)
    (hz : ∀ p ∈ F, ∃! m, z m ∈ connectedComponentIn F p)
    (hv : ∀ p ∈ F \ R, ∃! m, vecCons v w m ∈ connectedComponentIn (F \ R) p)
    (hK : IsPreconnected K) (hKF : K ⊆ F) (hR : R ⊆ K) (hvK : v ∈ K) (hiK : z i ∈ K) (hxK : x ∈ K)
    (hyK : y ∈ K) (h : x ∈ connectedComponentIn (F \ R) v ∧ y ∉ R ∪ connectedComponentIn (F \ R) v ∨
      y ∈ connectedComponentIn (F \ R) v ∧ x ∉ R ∪ connectedComponentIn (F \ R) v) :
    ∀ p ∈ F \ R, ∃! m, vecCons x (Function.update z i y) m ∈ connectedComponentIn (F \ R) p := by
  obtain ⟨hx, hy⟩ | ⟨hy, hx⟩ := h
  · exact existsUnique_split hw hz hv hK hKF hR hvK hiK hxK hyK hx (fun h => hy (Or.inl h))
      fun h => hy (Or.inr h)
  · intro p hp
    obtain ⟨m, hm, hm'⟩ := existsUnique_split hw hz hv hK hKF hR hvK hiK hyK hxK hy
      (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)) p hp
    refine ⟨Equiv.swap 0 i.succ m, by simpa [vecCons_update_swap] using hm, fun n hn => ?_⟩
    rw [← hm' (Equiv.swap 0 i.succ n) (by simpa [vecCons_update_swap] using hn),
      Equiv.swap_apply_self]

/-- The complement of a family of circles with one more circle. -/
theorem compl_iUnion_range_vecCons {S : Type*} {n : ℕ} (c : Circle → S) (γ : Fin n → Circle → S) :
    (⋃ l, range (vecCons c γ l))ᶜ = (⋃ l, range (γ l))ᶜ \ range c := by
  ext x
  simp [Fin.forall_fin_succ, and_comm]

/-- Let a lower and an upper circle and a basepoint `w` be added to a diagram of a link in a closed
disc off the other circles and basepoints that contains the basepoint `z i`. Let `x` and `y` be
points of the disc other than `w`, exactly one on the side of `w` of the new lower circle and
exactly one on the side of `w` of the new upper circle. If they replace `z i`, then all the
basepoints are different points, and those of the second kind are one in each component of the
complement of the lower circles, and of the upper circles. -/
theorem split_basepoint_or {D : LinkDiagram} {i : Fin D.k} {P : NewPair D.toPointedDiagram}
    {x y : D.Surface} (hφ : ∃ φ : Metric.closedBall (0 : ℂ) 1 → D.Surface, Topology.IsEmbedding φ ∧
      {P.w, x, y, D.z i} ∪ range P.lower ∪ range P.upper ⊆ range φ ∧
      Disjoint (range φ) ((⋃ l, range (D.lower l)) ∪ (⋃ l, range (D.upper l)) ∪ range D.w ∪
        D.z '' {i}ᶜ)) (hxw : x ≠ P.w) (hyw : y ≠ P.w)
    (h1 : x ∈ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w ∧
        y ∉ range P.lower ∪ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w ∨
      y ∈ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w ∧
        x ∉ range P.lower ∪ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w)
    (h2 : x ∈ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w ∧
        y ∉ range P.upper ∪ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w ∨
      y ∈ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w ∧
        x ∉ range P.upper ∪ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w) :
    Function.Injective (Sum.elim P.diagram.w (vecCons x (Function.update D.z i y))) ∧
      (∀ p ∉ ⋃ l, range (P.diagram.lower l), ∃! m, vecCons x (Function.update D.z i y) m ∈
        connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ p) ∧
      ∀ p ∉ ⋃ l, range (P.diagram.upper l), ∃! m, vecCons x (Function.update D.z i y) m ∈
        connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ p := by
  obtain ⟨φ, hφ, hsub, hdis⟩ := hφ
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  have hK := isPreconnected_range hφ.continuous
  set K := range φ
  obtain ⟨⟨⟨hw, hxK, hyK, hiK⟩, hl⟩, hu⟩ :
      ((P.w ∈ K ∧ x ∈ K ∧ y ∈ K ∧ D.z i ∈ K) ∧ range P.lower ⊆ K) ∧ range P.upper ⊆ K := by
    simpa only [union_subset_iff, insert_subset_iff, singleton_subset_iff] using hsub
  have hoff : ∀ {q}, q ∈ K → q ∉ range D.w ∧ ∀ m, m ≠ i → q ≠ D.z m := fun hq =>
    ⟨fun h => disjoint_left.1 hdis hq (Or.inl (Or.inr h)),
      fun m hm h => disjoint_left.1 hdis hq (Or.inr ⟨m, hm, h.symm⟩)⟩
  have hxy : x ≠ y := by
    rintro rfl
    exact h1.elim (fun h => h.2 (Or.inr h.1)) fun h => h.2 (Or.inr h.1)
  refine ⟨Function.Injective.sumElim P.diagram.w_injective
    (Fin.cons_injective_iff.2 ⟨?_, fun m n h => ?_⟩) fun m n h => ?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    by_cases hmi : m = i
    · subst hmi
      rw [Function.update_self] at hm
      exact hxy hm.symm
    · rw [Function.update_of_ne hmi] at hm
      exact (hoff hxK).2 m hmi hm.symm
  · by_cases hm : m = i <;> by_cases hn : n = i
    · exact hm.trans hn.symm
    · subst hm
      rw [Function.update_self, Function.update_of_ne hn] at h
      exact ((hoff hyK).2 n hn h).elim
    · subst hn
      rw [Function.update_self, Function.update_of_ne hm] at h
      exact ((hoff hyK).2 m hm h.symm).elim
    · rw [Function.update_of_ne hm, Function.update_of_ne hn] at h
      exact D.z_injective h
  · cases m using Fin.cases with
    | zero =>
      cases n using Fin.cases with
      | zero => exact hxw h.symm
      | succ n =>
        by_cases hn : n = i
        · subst hn
          exact hyw (by simpa using h.symm)
        · exact (hoff hw).2 n hn (by simpa [hn] using h)
    | succ m =>
      cases n using Fin.cases with
      | zero => exact (hoff hxK).1 ⟨m, h⟩
      | succ n =>
        by_cases hn : n = i
        · subst hn
          exact (hoff hyK).1 ⟨m, by simpa using h⟩
        · exact D.w_ne_z m n (by simpa [hn] using h)
  · have h := existsUnique_split_or (F := (⋃ l, range (D.lower l))ᶜ) (R := range P.lower)
      D.lower_component D.lower_component_z ?_ hK
      (fun q hq hq' => disjoint_left.1 hdis hq (Or.inl (Or.inl (Or.inl hq')))) hl hw hiK hxK hyK ?_
    · rwa [← compl_iUnion_range_vecCons] at h
    all_goals rw [← compl_iUnion_range_vecCons]
    exacts [P.lower_isPointedSet.existsUnique_mem, h1]
  · have h := existsUnique_split_or (F := (⋃ l, range (D.upper l))ᶜ) (R := range P.upper)
      D.upper_component D.upper_component_z ?_ hK
      (fun q hq hq' => disjoint_left.1 hdis hq (Or.inl (Or.inl (Or.inr hq')))) hu hw hiK hxK hyK ?_
    · rwa [← compl_iUnion_range_vecCons] at h
    all_goals rw [← compl_iUnion_range_vecCons]
    exacts [P.upper_isPointedSet.existsUnique_mem, h2]

/-- The same if `x` lies on the side of `w` of the new lower circle only, and `y` on the side of `w`
of the new upper circle only. -/
theorem split_basepoint {D : LinkDiagram} {i : Fin D.k} {P : NewPair D.toPointedDiagram}
    {x y : D.Surface} (hφ : ∃ φ : Metric.closedBall (0 : ℂ) 1 → D.Surface, Topology.IsEmbedding φ ∧
      {P.w, x, y, D.z i} ∪ range P.lower ∪ range P.upper ⊆ range φ ∧
      Disjoint (range φ) ((⋃ l, range (D.lower l)) ∪ (⋃ l, range (D.upper l)) ∪ range D.w ∪
        D.z '' {i}ᶜ))
    (hx : x ∈ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w \
      (range P.upper ∪ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w))
    (hy : y ∈ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w \
      (range P.lower ∪ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w)) :
    Function.Injective (Sum.elim P.diagram.w (vecCons x (Function.update D.z i y))) ∧
      (∀ p ∉ ⋃ l, range (P.diagram.lower l), ∃! m, vecCons x (Function.update D.z i y) m ∈
        connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ p) ∧
      ∀ p ∉ ⋃ l, range (P.diagram.upper l), ∃! m, vecCons x (Function.update D.z i y) m ∈
        connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ p :=
  split_basepoint_or hφ
    (ne_of_mem_of_not_mem (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy.1⟩))
      fun h => hx.2 (Or.inr h)).symm
    (ne_of_mem_of_not_mem (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hx.1⟩))
      fun h => hy.2 (Or.inr h)).symm
    (Or.inl ⟨hx.1, hy.2⟩) (Or.inr ⟨hy.1, hx.2⟩)

end Published2.Links
