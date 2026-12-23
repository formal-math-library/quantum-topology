/-
The components of the link of a stabilised diagram.
-/
import Canon.Lemmas.Links2.LinkFloer.Basepoints
import Canon.Published2.LinkFloer.Stabilisation

/-!
# The components of the link of a stabilised diagram

A stabilisation adds a basepoint of each kind to a component of the link, and no new component.

## Main statements

* `Published2.LinkFloer.SplitsBasepoint.component_eq`: the new basepoints lie on the component of
  the basepoint that is split.
* `Published2.LinkFloer.SplitsBasepoint.nonempty_component_equiv`: the components of the two links
  correspond to each other. -/

open Set Matrix FloerAnalysis Metric Topology Published2.FreeStabilisation

namespace Published2.LinkFloer.SplitsBasepoint

variable {D : LinkDiagram} {i : Fin D.k} {P : NewPair D.toPointedDiagram} {x y : D.Surface}
  (hs : SplitsBasepoint D i P x y)

include hs in
/-- The two points into which `z i` is split lie in its component in the complement of the old
circles. -/
theorem mem_component_old {n : ℕ} {γ : Fin n → Circle → D.Surface}
    (hγ : (⋃ l, range (γ l)) ⊆ (⋃ l, range (D.lower l)) ∪ ⋃ l, range (D.upper l)) :
    x ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (D.z i) ∧
      y ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (D.z i) := by
  obtain ⟨φ, hφ, hsub, hdis⟩ := hs.2.1
  have hpre : IsPreconnected (range φ) := by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
    exact isPreconnected_range hφ.continuous
  have h := hpre.subset_connectedComponentIn (F := (⋃ l, range (γ l))ᶜ) (x := D.z i)
    (hsub (by simp)) fun q hx hx' => disjoint_left.1 hdis hx (Or.inl (Or.inl (hγ hx')))
  exact ⟨h (hsub (by simp)), h (hsub (by simp))⟩

/-- The basepoint of the old diagram that a basepoint `z` of the stabilised diagram comes from. -/
def oldIndex (i : Fin D.k) : Fin (D.k + 1) → Fin D.k := vecCons i id

/-- If a basepoint `z` of the stabilised diagram lies in a component of the complement of the old
circles, then so does the basepoint of the old diagram that it comes from. -/
theorem z_oldIndex_mem {n : ℕ} {γ : Fin n → Circle → D.Surface}
    (hγ : (⋃ l, range (γ l)) ⊆ (⋃ l, range (D.lower l)) ∪ ⋃ l, range (D.upper l)) {p : D.Surface}
    {m : Fin (D.k + 1)} (hm : hs.diagram.z m ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ p) :
    D.z (oldIndex i m) ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ p := by
  have key : ∀ {q : D.Surface}, q ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (D.z i) →
      q ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ p →
      D.z i ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ p := fun {q} hq hp => by
    rw [connectedComponentIn_eq hp, ← connectedComponentIn_eq hq]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩)
  cases m using Fin.cases with
  | zero => exact key (mem_component_old hs hγ).1 hm
  | succ m =>
    replace hm : Function.update D.z i y m ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ p := hm
    by_cases h : m = i
    · subst h
      rw [Function.update_self] at hm
      exact key (mem_component_old hs hγ).2 hm
    · rwa [Function.update_of_ne h] at hm

/-- The new basepoint `w` and the two points into which `z i` is split lie on one component of the
link. -/
theorem component_eq :
    hs.diagram.componentOfW (0 : Fin (D.k + 1)) = hs.diagram.componentOfZ i.succ ∧
      hs.diagram.componentOfZ (0 : Fin (D.k + 1)) = hs.diagram.componentOfZ i.succ := by
  have h1 : hs.diagram.componentOfW (0 : Fin (D.k + 1)) =
      hs.diagram.componentOfZ (0 : Fin (D.k + 1)) :=
    Quot.sound ⟨(0 : Fin (D.k + 1)), (0 : Fin (D.k + 1)), rfl, rfl, Or.inl hs.2.2.1.1⟩
  have h2 : hs.diagram.componentOfW (0 : Fin (D.k + 1)) = hs.diagram.componentOfZ i.succ :=
    Quot.sound ⟨(0 : Fin (D.k + 1)), i.succ, rfl, rfl,
      Or.inr ((congrArg (· ∈ _) (Function.update_self i y D.z)).mpr hs.2.2.2.1)⟩
  exact ⟨h2, h1.symm.trans h2⟩

/-- The basepoints `z` of the stabilised diagram that come from the same basepoint of the old one
lie on the same component of the link. -/
theorem componentOfZ_succ_oldIndex (m : Fin (D.k + 1)) :
    hs.diagram.componentOfZ (oldIndex i m).succ = hs.diagram.componentOfZ m := by
  cases m using Fin.cases with
  | zero => exact (component_eq hs).2.symm
  | succ m => rfl

include hs in
/-- The stabilisation does not change the number of components of the link. -/
theorem nonempty_component_equiv :
    Nonempty (hs.diagram.Component ≃ D.Component) := by
  have hsub : ∀ {n : ℕ} (c : Circle → D.Surface) (γ : Fin n → Circle → D.Surface) (p : D.Surface),
      connectedComponentIn (⋃ l, range (vecCons c γ l))ᶜ p ⊆
        connectedComponentIn (⋃ l, range (γ l))ᶜ p := fun c γ p =>
    connectedComponentIn_mono p (compl_subset_compl.2 (iUnion_subset fun l =>
      subset_iUnion_of_subset l.succ (subset_refl _)))
  have hl : (⋃ l, range (D.lower l)) ⊆ (⋃ l, range (D.lower l)) ∪ ⋃ l, range (D.upper l) :=
    subset_union_left
  have hu : (⋃ l, range (D.upper l)) ⊆ (⋃ l, range (D.lower l)) ∪ ⋃ l, range (D.upper l) :=
    subset_union_right
  refine ⟨{
    toFun := Quot.lift (Sum.elim (vecCons (D.componentOfZ i) D.componentOfW)
      fun m => D.componentOfZ (oldIndex i m)) ?_
    invFun := Quot.lift (Sum.elim (fun a => hs.diagram.componentOfW a.succ)
      fun j => hs.diagram.componentOfZ j.succ) ?_
    left_inv := ?_
    right_inv := ?_ }⟩
  · rintro _ _ ⟨a, m, rfl, rfl, h⟩
    have hi : ∀ {m' : Fin (D.k + 1)}, m = m' → oldIndex i m' = i →
        D.componentOfZ i = D.componentOfZ (oldIndex i m) := by
      rintro _ rfl h
      rw [h]
    cases a using Fin.cases with
    | zero =>
      obtain h | h := h
      · exact hi ((hs.diagram.lower_component_z _
          fun h => hs.diagram.w_notMem _ (Or.inl h)).unique h (y₂ := (0 : Fin (D.k + 1)))
          hs.2.2.1.1) rfl
      · exact hi ((hs.diagram.upper_component_z _
          fun h => hs.diagram.w_notMem _ (Or.inr h)).unique h (y₂ := i.succ)
          ((congrArg (· ∈ _) (Function.update_self i y D.z)).mpr hs.2.2.2.1)) rfl
    | succ a =>
      exact Quot.sound ⟨a, oldIndex i m, rfl, rfl, h.imp
        (fun h => z_oldIndex_mem hs hl (hsub _ _ _ h)) fun h => z_oldIndex_mem hs hu (hsub _ _ _ h)⟩
  · rintro _ _ ⟨a, j, rfl, rfl, h⟩
    obtain h | h := h
    · obtain ⟨m, hm, -⟩ := hs.diagram.lower_component_z (D.w a)
        fun h => hs.diagram.w_notMem a.succ (Or.inl h)
      obtain rfl := (D.lower_component_z _ fun h => D.w_notMem a (Or.inl h)).unique h
        (z_oldIndex_mem hs hl (hsub _ _ _ hm))
      exact (Quot.sound ⟨a.succ, m, rfl, rfl, Or.inl hm⟩ : hs.diagram.componentOfW a.succ =
        hs.diagram.componentOfZ m).trans (componentOfZ_succ_oldIndex hs m).symm
    · obtain ⟨m, hm, -⟩ := hs.diagram.upper_component_z (D.w a)
        fun h => hs.diagram.w_notMem a.succ (Or.inr h)
      obtain rfl := (D.upper_component_z _ fun h => D.w_notMem a (Or.inr h)).unique h
        (z_oldIndex_mem hs hu (hsub _ _ _ hm))
      exact (Quot.sound ⟨a.succ, m, rfl, rfl, Or.inr hm⟩ : hs.diagram.componentOfW a.succ =
        hs.diagram.componentOfZ m).trans (componentOfZ_succ_oldIndex hs m).symm
  · rintro ⟨a | m⟩
    · cases a using Fin.cases with
      | zero => exact (component_eq hs).1.symm
      | succ a => rfl
    · exact componentOfZ_succ_oldIndex hs m
  · rintro ⟨a | j⟩
    · rfl
    · rfl

end Published2.LinkFloer.SplitsBasepoint
