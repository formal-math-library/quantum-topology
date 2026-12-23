/-
The colourings of the two ways to one crossing thick at a standard antiparallel bigon.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiArcs
import Canon.Lemmas.FloerLinks.Reidemeister.AntiRoles
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMatrix

/-!
# Traces of the two ways

A colouring of either chain sorts the pigments into the three roles, and over one colouring of the
straight strands there is one colouring of either chain for each such sorting.  Both have the same
top, surfaces and pairing of the points of the planes, so the chains have the same colour matrix.

* `FloerLinks.StandardAntiBigon.IsThickTrace`, `FloerLinks.StandardAntiBigon.IsCircleTrace`:
  the colourings with given roles.
* `FloerLinks.StandardAntiBigon.colourMatrix_chains`: **the same colour matrix**.
-/

open GlFoam GlFoam.Triangulation GlFoam.Witness

namespace FloerLinks.StandardAntiBigon

set_option maxSynthPendingDepth 3

variable {N : ℕ} {up l : Bool}

/-- The roles are told by the strands and by a step whose membrane has the circle's pigment. -/
theorem role_table : ∀ (l : Bool) (c d : Fin 3) (s : Fin 5), s = 0 ∨ s = 3 →
    (∀ e, baseWeight l c e = baseWeight l d e) → (c ∈ member l s ↔ d ∈ member l s) → c = d := by
  decide +kernel

/-- The strands' weights by the roles. -/
theorem baseWeight_roleOf (l : Bool) {a e : Fin N} (i : Fin N) :
    baseWeight l (roleOf a e i) = stripWeight l (i = a) (i = a) := by
  have hrole : roleOf a e i = 0 ↔ i = a := by
    by_cases h : i = a <;> by_cases h' : i = e <;> simp [roleOf, h, h']
  funext f
  simp only [baseWeight, stripWeight, hrole]
  by_cases h : i = a <;> simp [h]

/-- Flows add along a step. -/
theorem IsReading.add_turn {Γ Γ' : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S : Finset (Fin N)} {W : Fin N → Fin 18 → ℤ}
    {s : Fin 5} (h : IsReading Γ γ W)
    (hstep : IsPigmentStep γ γ' S fun k => intPoint ((chainCycle up l s).get k)) :
    IsReading Γ' γ' fun i => W i + turnIf up l s (i ∈ S) :=
  h.add fun i p q => by
    rw [hstep i p q, polygonTurns_chainCycle]
    by_cases hi : i ∈ S <;> simp [turnIf, hi, frameFlow, intFlow]

/-- A colouring is told by the flows of the pigments. -/
theorem eq_of_pigmentFlow {Γ : PlaneWeb} {γ γ' : Fin Γ.numEdges → Finset (Fin N)}
    (h : ∀ i p q, Γ.pigmentFlow γ i p q = Γ.pigmentFlow γ' i p q) : γ = γ' := by
  funext e
  rw [← Γ.flowColour_ends γ (e := e) rfl, ← Γ.flowColour_ends γ' (e := e) rfl]
  exact Finset.filter_congr fun i _ => by rw [h]

variable {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ : PlaneWeb} {b₁ b₂ d₁ d₂ d₃ : Bool}
  (h₁ : IsCycleStep Γ₀ Γ₁ 2 (fun k => intPoint ((chainCycle up l 0).get k)) b₁)
  (h₂ : IsCycleStep Γ₁ Γ₂ 1 (fun k => intPoint ((chainCycle up l 1).get k)) b₂)
  (k₁ : IsCycleStep Γ₀ Γ₃ 1 (fun k => intPoint ((chainCycle up l 2).get k)) d₁)
  (k₂ : IsCycleStep Γ₃ Γ₄ 1 (fun k => intPoint ((chainCycle up l 3).get k)) d₂)
  (k₃ : IsCycleStep Γ₄ Γ₂ 1 (fun k => intPoint ((chainCycle up l 4).get k)) d₃)

/-- The chain through both crossings thick. -/
noncomputable abbrev thickChain : SlabFoam Γ₀ Γ₂ := (h₁.slab 1).stack (h₂.slab 1)

/-- The chain through the circle. -/
noncomputable abbrev circleChain : SlabFoam Γ₀ Γ₂ :=
  (k₁.slab 1).stack ((k₂.slab 1).stack (k₃.slab 1))

/-- A colouring of the chain through both crossings thick with given roles. -/
def IsThickTrace (c : Colouring N (thickChain h₁ h₂).toFoam) (ρ : Fin N → Fin 3) : Prop :=
  IsReading Γ₀ ((thickChain h₁ h₂).bottomPigments c) (fun i => baseWeight l (ρ i)) ∧
    (∀ i, i ∈ ((h₁.slab 1).lowerColouring (h₂.slab 1) c).1 h₁.membraneFacet ↔
      ρ i ∈ member l 0) ∧
    ∀ i, i ∈ ((h₁.slab 1).upperColouring (h₂.slab 1) c).1 h₂.membraneFacet ↔ ρ i ∈ member l 1

/-- A colouring of the chain through the circle with given roles. -/
def IsCircleTrace (c : Colouring N (circleChain k₁ k₂ k₃).toFoam) (ρ : Fin N → Fin 3) : Prop :=
  IsReading Γ₀ ((circleChain k₁ k₂ k₃).bottomPigments c) (fun i => baseWeight l (ρ i)) ∧
    (∀ i, i ∈ ((k₁.slab 1).lowerColouring ((k₂.slab 1).stack (k₃.slab 1)) c).1
        k₁.membraneFacet ↔ ρ i ∈ member l 2) ∧
    (∀ i, i ∈ ((k₂.slab 1).lowerColouring (k₃.slab 1)
        ((k₁.slab 1).upperColouring ((k₂.slab 1).stack (k₃.slab 1)) c)).1
        k₂.membraneFacet ↔ ρ i ∈ member l 3) ∧
    ∀ i, i ∈ ((k₂.slab 1).upperColouring (k₃.slab 1)
        ((k₁.slab 1).upperColouring ((k₂.slab 1).stack (k₃.slab 1)) c)).1
        k₃.membraneFacet ↔ ρ i ∈ member l 4

section

variable {h₁ h₂ k₁ k₂ k₃}

/-- **What the chain through both crossings thick does.** -/
theorem IsThickTrace.isHistory {c : Colouring N (thickChain h₁ h₂).toFoam} {ρ : Fin N → Fin 3}
    (h : IsThickTrace h₁ h₂ c ρ) :
    IsHistory up l 0 thickTail (baseWeight l) ρ (thickChain h₁ h₂) c := by
  obtain ⟨hr, hS, hT⟩ := h
  rw [SlabFoam.bottomPigments_stack] at hr
  refine IsHistory.stack c (isHistory_slab h₁ _ hS hr) (isHistory_slab h₂ _ hT ?_)
  rw [← SlabFoam.topPigments_lowerColouring]
  exact hr.step hS (h₁.isPigmentStep 1 _)

/-- **What the chain through the circle does.** -/
theorem IsCircleTrace.isHistory {c : Colouring N (circleChain k₁ k₂ k₃).toFoam}
    {ρ : Fin N → Fin 3} (h : IsCircleTrace k₁ k₂ k₃ c ρ) :
    IsHistory up l 2 circleTail (baseWeight l) ρ (circleChain k₁ k₂ k₃) c := by
  obtain ⟨hr, hS, hT, hU⟩ := h
  rw [SlabFoam.bottomPigments_stack] at hr
  have hr' := hr.step hS (k₁.isPigmentStep 1 _)
  rw [SlabFoam.topPigments_lowerColouring, SlabFoam.bottomPigments_stack] at hr'
  refine IsHistory.stack c (isHistory_slab k₁ _ hS hr)
    (IsHistory.stack _ (isHistory_slab k₂ _ hT hr') (isHistory_slab k₃ _ hU ?_))
  rw [← SlabFoam.topPigments_lowerColouring]
  exact hr'.step hT (k₂.isPigmentStep 1 _)

/-- A colouring through both crossings thick is told by the roles and the first web. -/
theorem IsThickTrace.unique {c c' : Colouring N (thickChain h₁ h₂).toFoam} {ρ : Fin N → Fin 3}
    (h : IsThickTrace h₁ h₂ c ρ) (h' : IsThickTrace h₁ h₂ c' ρ)
    (hb : (thickChain h₁ h₂).bottomPigments c = (thickChain h₁ h₂).bottomPigments c') : c = c' := by
  rw [SlabFoam.bottomPigments_stack, SlabFoam.bottomPigments_stack] at hb
  refine IsCycleStep.stackColouring_ext h₁ h₂ 1 1 hb ?_ ?_ <;> ext i
  exacts [(h.2.1 i).trans (h'.2.1 i).symm, (h.2.2 i).trans (h'.2.2 i).symm]

/-- A colouring through the circle is told by the roles and the first web. -/
theorem IsCircleTrace.unique {c c' : Colouring N (circleChain k₁ k₂ k₃).toFoam}
    {ρ : Fin N → Fin 3} (h : IsCircleTrace k₁ k₂ k₃ c ρ) (h' : IsCircleTrace k₁ k₂ k₃ c' ρ)
    (hb : (circleChain k₁ k₂ k₃).bottomPigments c = (circleChain k₁ k₂ k₃).bottomPigments c') :
    c = c' := by
  rw [SlabFoam.bottomPigments_stack, SlabFoam.bottomPigments_stack] at hb
  have hlow := k₁.colouring_eq_of_bottom 1 hb
    (Finset.ext fun i => (h.2.1 i).trans (h'.2.1 i).symm)
  refine ((k₁.slab 1).stackColouringEquiv _).injective (Subtype.ext (Prod.ext hlow ?_))
  have hmid : ∀ c : Colouring N (circleChain k₁ k₂ k₃).toFoam,
      (k₁.slab 1).topPigments ((k₁.slab 1).lowerColouring _ c) =
        (k₂.slab 1).bottomPigments ((k₂.slab 1).lowerColouring (k₃.slab 1)
          ((k₁.slab 1).upperColouring _ c)) := fun c =>
    ((k₁.slab 1).topPigments_lowerColouring _ c).trans (SlabFoam.bottomPigments_stack _ _ _)
  refine IsCycleStep.stackColouring_ext k₂ k₃ 1 1 ?_ ?_ ?_
  · exact (hmid c).symm.trans ((congrArg _ hlow).trans (hmid c'))
  · exact Finset.ext fun i => (h.2.2.1 i).trans (h'.2.2.1 i).symm
  · exact Finset.ext fun i => (h.2.2.2 i).trans (h'.2.2.2 i).symm

/-- The roles in the chain through both crossings thick are unique. -/
theorem IsThickTrace.roles_unique {c : Colouring N (thickChain h₁ h₂).toFoam}
    {ρ ρ' : Fin N → Fin 3} (h : IsThickTrace h₁ h₂ c ρ) (h' : IsThickTrace h₁ h₂ c ρ') : ρ = ρ' :=
  funext fun i => role_table l _ _ 0 (.inl rfl)
    (fun e => (h.1.pigmentFlow_edge i e).symm.trans (h'.1.pigmentFlow_edge i e))
    ((h.2.1 i).symm.trans (h'.2.1 i))

/-- The roles in the chain through the circle are unique. -/
theorem IsCircleTrace.roles_unique {c : Colouring N (circleChain k₁ k₂ k₃).toFoam}
    {ρ ρ' : Fin N → Fin 3} (h : IsCircleTrace k₁ k₂ k₃ c ρ) (h' : IsCircleTrace k₁ k₂ k₃ c ρ') :
    ρ = ρ' :=
  funext fun i => role_table l _ _ 3 (.inr rfl)
    (fun e => (h.1.pigmentFlow_edge i e).symm.trans (h'.1.pigmentFlow_edge i e))
    ((h.2.2.1 i).symm.trans (h'.2.2.1 i))

end

variable (hw : IsNetReading Γ₀ (netAfter up l []))
include hw

/-- **Every colouring through both crossings thick has roles.** -/
theorem exists_thickTrace (c : Colouring N (thickChain h₁ h₂).toFoam) :
    ∃ a e, e ≠ a ∧ IsThickTrace h₁ h₂ c (roleOf a e) := by
  classical
  set y := (h₁.slab 1).lowerColouring (h₂.slab 1) c with hy
  set y' := (h₁.slab 1).upperColouring (h₂.slab 1) c with hy'
  have hγ := (h₁.slab 1).isColouring_bottomPigments y
  obtain ⟨a, b, hr⟩ := exists_stripReading hγ hw
  have hr₁ := hr.add_turn (h₁.isPigmentStep 1 y)
  rw [(h₁.slab 1).topPigments_lowerColouring] at hr₁
  have hr₂ := hr₁.add_turn (h₂.isPigmentStep 1 y')
  have hw₁ : IsNetReading Γ₁ (netAfter up l [0]) := hw.step (by cases l <;> rfl) h₁
  have hw₂ : IsNetReading Γ₂ (netAfter up l [0, 1]) := hw₁.step (by cases l <;> rfl) h₂
  have key := fun i => admissible_thick up l _ _ _ _
    (hr₁.admissible ((h₂.slab 1).isColouring_bottomPigments y') hw₁ i)
    (hr₂.admissible ((h₂.slab 1).isColouring_topPigments y') hw₂ i)
  simp only [decide_eq_true_eq] at key
  have hab : b = a := (show a = b by simpa using (key a).1).symm
  subst hab
  have haS : b ∈ y.1 h₁.membraneFacet := by simpa using (key b).2.1
  obtain ⟨e, he⟩ : ∃ e, (y.1 h₁.membraneFacet).erase b = {e} := Finset.card_eq_one.1 (by
    rw [Finset.card_erase_of_mem haS, h₁.card_membrane y])
  have hS : ∀ i, i ∈ y.1 h₁.membraneFacet ↔ i = b ∨ i = e := fun i => by
    rw [← Finset.insert_erase haS, he]
    simp
  have heb : e ≠ b := fun hh => Finset.notMem_erase b _ (by rw [he, hh]; simp)
  refine ⟨b, e, heb, ?_, fun i => ?_, fun i => ?_⟩
  · rw [SlabFoam.bottomPigments_stack, ← hy]
    simpa only [baseWeight_roleOf] using hr
  · rw [← hy, hS]
    by_cases hib : i = b
    · simp [roleOf, member, hib]
    · by_cases hie : i = e <;> simp [roleOf, member, hib, hie, heb]
  · rw [← hy']
    rw [← decide_eq_true_iff (p := i ∈ y'.1 h₂.membraneFacet), (key i).2.2]
    by_cases hib : i = b
    · cases l <;> simp [roleOf, member, lastRole, hib]
    · by_cases hie : i = e <;> cases l <;> simp [roleOf, member, lastRole, hib, hie, heb, hS]

/-- **Every colouring through the circle has roles.** -/
theorem exists_circleTrace (c : Colouring N (circleChain k₁ k₂ k₃).toFoam) :
    ∃ a e, e ≠ a ∧ IsCircleTrace k₁ k₂ k₃ c (roleOf a e) := by
  classical
  set y := (k₁.slab 1).lowerColouring ((k₂.slab 1).stack (k₃.slab 1)) c with hy
  set z := (k₁.slab 1).upperColouring ((k₂.slab 1).stack (k₃.slab 1)) c with hz
  set z₁ := (k₂.slab 1).lowerColouring (k₃.slab 1) z with hz₁
  set z₂ := (k₂.slab 1).upperColouring (k₃.slab 1) z with hz₂
  obtain ⟨a, b, hr⟩ := exists_stripReading ((k₁.slab 1).isColouring_bottomPigments y) hw
  have hr₁ := hr.add_turn (k₁.isPigmentStep 1 y)
  rw [(k₁.slab 1).topPigments_lowerColouring, SlabFoam.bottomPigments_stack] at hr₁
  have hr₂ := hr₁.add_turn (k₂.isPigmentStep 1 z₁)
  rw [(k₂.slab 1).topPigments_lowerColouring] at hr₂
  have hr₃ := hr₂.add_turn (k₃.isPigmentStep 1 z₂)
  have hw₁ : IsNetReading Γ₃ (netAfter up l [2]) := hw.step (by cases l <;> rfl) k₁
  have hw₂ : IsNetReading Γ₄ (netAfter up l [2, 3]) := hw₁.step (by cases l <;> rfl) k₂
  have hw₃ : IsNetReading Γ₂ (netAfter up l [2, 3, 4]) := hw₂.step (by cases l <;> rfl) k₃
  have key := fun i => admissible_circle up l _ _ _ _ _
    (hr₁.admissible ((k₂.slab 1).isColouring_bottomPigments z₁) hw₁ i)
    (hr₂.admissible ((k₃.slab 1).isColouring_bottomPigments z₂) hw₂ i)
    (hr₃.admissible ((k₃.slab 1).isColouring_topPigments z₂) hw₃ i)
  simp only [decide_eq_true_eq] at key
  have hab : b = a := (show a = b by simpa using (key a).1).symm
  subst hab
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (k₂.card_membrane z₁)
  have hE : ∀ i, i ∈ z₁.1 k₂.membraneFacet ↔ i = e := fun i => by rw [he, Finset.mem_singleton]
  have heb : e ≠ b := fun hh => by
    have h := (key e).2.2.1 ((hE e).2 rfl)
    simp [hh] at h
  refine ⟨b, e, heb, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [SlabFoam.bottomPigments_stack, ← hy]
    simpa only [baseWeight_roleOf] using hr
  · rw [← hy]
    have h := (key i).2.1
    by_cases hib : i = b <;> by_cases hie : i = e <;> simp_all [roleOf, member]
  · rw [← hz, ← hz₁, hE]
    by_cases hib : i = b
    · simp [roleOf, member, hib, heb.symm]
    · by_cases hie : i = e <;> simp [roleOf, member, hib, hie, heb]
  · rw [← hz, ← hz₂]
    rw [← decide_eq_true_iff (p := i ∈ z₂.1 k₃.membraneFacet), (key i).2.2.2]
    by_cases hib : i = b
    · cases l <;> simp [roleOf, member, lastRole, hib]
    · by_cases hie : i = e <;> cases l <;> simp [roleOf, member, lastRole, hib, hie, heb, hE]

/-- **The colourings through the circle over those through both crossings thick.** -/
theorem exists_circle_of_thick {c : Colouring N (thickChain h₁ h₂).toFoam} {a e : Fin N}
    (hea : e ≠ a) (h : IsThickTrace h₁ h₂ c (roleOf a e)) :
    ∃ c' : Colouring N (circleChain k₁ k₂ k₃).toFoam,
      (circleChain k₁ k₂ k₃).bottomPigments c' = (thickChain h₁ h₂).bottomPigments c ∧
        IsCircleTrace k₁ k₂ k₃ c' (roleOf a e) := by
  obtain ⟨y, hb, hy⟩ := exists_fill k₁ (P := []) (by simp) (by cases l <;> rfl) hea
    ((thickChain h₁ h₂).isColouring_bottomPigments c) hw h.1
  have hw₁ : IsNetReading Γ₃ (netAfter up l [2]) := hw.step (by cases l <;> rfl) k₁
  have hr₁ := (hb.symm ▸ h.1).step hy (k₁.isPigmentStep 1 y)
  obtain ⟨z, hzb, hz⟩ := exists_fill k₂ (P := [2]) (by simp) (by cases l <;> rfl) hea
    ((k₁.slab 1).isColouring_topPigments y) hw₁ hr₁
  have htop := h.isHistory.flow
  obtain ⟨x, hxb, -, hx⟩ := k₃.exists_colouring 1 ((k₂.slab 1).isColouring_topPigments z)
    ((thickChain h₁ h₂).isColouring_topPigments c)
    (S := Finset.univ.filter fun i => roleOf a e i ∈ member l 4)
    ((card_filter_roleOf hea (two_notMem_member l 4)).trans (by cases l <;> rfl))
    fun i p q => by
      rw [htop i p q, pigmentFlow_step (R := moved up l (baseWeight l) 2) hz (k₂.isPigmentStep 1 z),
        hzb, pigmentFlow_step (R := baseWeight l) hy (k₁.isPigmentStep 1 y), hb,
        polygonTurns_chainCycle, add_assoc, add_assoc, weightAfter_chains]
      congr 1
      rw [← add_assoc, ← frameFlow_add, sub_add_sub_cancel']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightAfter, List.foldl_cons,
        List.foldl_nil]
      by_cases hc : roleOf a e i ∈ member l 4
      · rw [if_pos hc, ← frameFlow_add]
        congr 1
        rw [show moved up l (moved up l (moved up l (baseWeight l) 2) 3) 4 (roleOf a e i) =
          moved up l (moved up l (baseWeight l) 2) 3 (roleOf a e i) + turnWeight up l 4 from
          if_pos hc]
        abel
      · rw [if_neg hc, add_zero, show moved up l (moved up l (moved up l (baseWeight l) 2) 3) 4
          (roleOf a e i) = moved up l (moved up l (baseWeight l) 2) 3 (roleOf a e i) from if_neg hc]
  set w := (k₂.slab 1).glueColouring (k₃.slab 1) z x hxb.symm with hwd
  have hw' := SlabFoam.restrict_glueColouring (k₂.slab 1) (k₃.slab 1) z x hxb.symm
  set c' := (k₁.slab 1).glueColouring ((k₂.slab 1).stack (k₃.slab 1)) y w
    (by rw [SlabFoam.bottomPigments_stack, hw'.1, hzb]) with hc'
  have hres := SlabFoam.restrict_glueColouring (k₁.slab 1) ((k₂.slab 1).stack (k₃.slab 1)) y w
    (by rw [SlabFoam.bottomPigments_stack, hw'.1, hzb])
  refine ⟨c', ?_, ?_, ?_, ?_, ?_⟩
  · rw [SlabFoam.bottomPigments_stack, hres.1, hb]
  · rw [SlabFoam.bottomPigments_stack, hres.1, hb]
    exact h.1
  · rw [hres.1]
    exact hy
  · rw [hres.2, hw'.1]
    exact hz
  · rw [hres.2, hw'.2, hx]
    exact fun i => by simp

/-- **The colourings through both crossings thick over those through the circle.** -/
theorem exists_thick_of_circle {c : Colouring N (circleChain k₁ k₂ k₃).toFoam} {a e : Fin N}
    (hea : e ≠ a) (h : IsCircleTrace k₁ k₂ k₃ c (roleOf a e)) :
    ∃ c' : Colouring N (thickChain h₁ h₂).toFoam,
      (thickChain h₁ h₂).bottomPigments c' = (circleChain k₁ k₂ k₃).bottomPigments c ∧
        IsThickTrace h₁ h₂ c' (roleOf a e) := by
  obtain ⟨y, hb, hy⟩ := exists_fill h₁ (P := []) (by simp) (by cases l <;> rfl) hea
    ((circleChain k₁ k₂ k₃).isColouring_bottomPigments c) hw h.1
  obtain ⟨x, hxb, -, hx⟩ := h₂.exists_colouring 1 ((h₁.slab 1).isColouring_topPigments y)
    ((circleChain k₁ k₂ k₃).isColouring_topPigments c)
    (S := Finset.univ.filter fun i => roleOf a e i ∈ member l 1)
    ((card_filter_roleOf hea (two_notMem_member l 1)).trans (by cases l <;> rfl))
    fun i p q => by
      rw [h.isHistory.flow i p q, pigmentFlow_step (R := baseWeight l) hy (h₁.isPigmentStep 1 y),
        hb, polygonTurns_chainCycle, add_assoc, ← weightAfter_chains]
      congr 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightAfter, List.foldl_cons,
        List.foldl_nil]
      by_cases hc : roleOf a e i ∈ member l 1
      · rw [if_pos hc, ← frameFlow_add]
        congr 1
        rw [show moved up l (moved up l (baseWeight l) 0) 1 (roleOf a e i) =
          moved up l (baseWeight l) 0 (roleOf a e i) + turnWeight up l 1 from
          if_pos hc]
        abel
      · rw [if_neg hc, add_zero, show moved up l (moved up l (baseWeight l) 0) 1 (roleOf a e i) =
          moved up l (baseWeight l) 0 (roleOf a e i) from if_neg hc]
  have hres := SlabFoam.restrict_glueColouring (h₁.slab 1) (h₂.slab 1) y x hxb.symm
  refine ⟨(h₁.slab 1).glueColouring (h₂.slab 1) y x hxb.symm, ?_, ?_, ?_, ?_⟩
  · rw [SlabFoam.bottomPigments_stack, hres.1, hb]
  · rw [SlabFoam.bottomPigments_stack, hres.1, hb]
    exact h.1
  · rw [hres.1]
    exact hy
  · rw [hres.2, hx]
    exact fun i => by simp

/-- **The two ways have the same colour matrix.** -/
theorem colourMatrix_chains :
    SlabFoam.colourMatrix N (thickChain h₁ h₂) =
      SlabFoam.colourMatrix N (circleChain k₁ k₂ k₃) := by
  classical
  have ex : ∀ c : Colouring N (thickChain h₁ h₂).toFoam,
      ∃ (c' : Colouring N (circleChain k₁ k₂ k₃).toFoam) (ρ : Fin N → Fin 3),
        (circleChain k₁ k₂ k₃).bottomPigments c' = (thickChain h₁ h₂).bottomPigments c ∧
          IsThickTrace h₁ h₂ c ρ ∧ IsCircleTrace k₁ k₂ k₃ c' ρ := fun c => by
    obtain ⟨a, e, hea, hc⟩ := exists_thickTrace h₁ h₂ hw c
    obtain ⟨c', hb, hc'⟩ := exists_circle_of_thick h₁ h₂ k₁ k₂ k₃ hw hea hc
    exact ⟨c', _, hb, hc, hc'⟩
  choose f ρ hb hthick hcircle using ex
  have hf : Function.Bijective f := by
    refine ⟨fun c d hcd => ?_, fun c' => ?_⟩
    · have hρ : ρ c = ρ d := (hcd ▸ hcircle c).roles_unique (hcircle d)
      exact (hthick c).unique (hρ ▸ hthick d) (by rw [← hb c, hcd, hb d])
    · obtain ⟨a, e, hea, hc'⟩ := exists_circleTrace k₁ k₂ k₃ hw c'
      obtain ⟨c, hcb, hc⟩ := exists_thick_of_circle h₁ h₂ k₁ k₂ k₃ hw hea hc'
      refine ⟨c, IsCircleTrace.unique (hcircle c) ?_ ((hb c).trans hcb)⟩
      rwa [(hthick c).roles_unique hc]
  have H := fun c => (hthick c).isHistory
  have H' := fun c => (hcircle c).isHistory
  have htop : ∀ c, (circleChain k₁ k₂ k₃).topPigments (f c) =
      (thickChain h₁ h₂).topPigments c := fun c => eq_of_pigmentFlow fun i p q => by
    rw [(H' c).flow i p q, (H c).flow i p q, hb c, weightAfter_chains]
  choose A B hA hA₀ _ hcon using fun c i j => (H c).arcs i j
  choose A' B' hA' hA₀' _ hcon' using fun c i j => (H' c).arcs i j
  refine SlabFoam.colourMatrix_eq_of_pairing (Equiv.ofBijective f hf) hb htop
    (fun c => (H' c).numerator.trans (H c).numerator.symm) (fun c i => ?_) (fun c i j => ?_)
    _ _ hA hA' fun c i j => ?_
  · have e₁ := (H c).mono i
    have e₂ := (H' c).mono i
    rw [← (total_table up l (ρ c i) (ρ c i)).2.1] at e₂
    exact mul_left_cancel₀ two_ne_zero (e₂.trans e₁.symm)
  · have e₁ := (H c).bi i j
    have e₂ := (H' c).bi i j
    rw [← (total_table up l (ρ c i) (ρ c j)).2.2] at e₂
    exact mul_left_cancel₀ two_ne_zero (e₂.trans e₁.symm)
  · refine isArcPairing_chains (hcon c i j) (hcon' c i j) ?_
    rw [hA₀, hA₀', hb]

end FloerLinks.StandardAntiBigon
