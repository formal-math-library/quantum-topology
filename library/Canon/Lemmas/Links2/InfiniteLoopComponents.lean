import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Connected infinite loop spaces

* `Published2.InfiniteLoopComponents.subsingleton_π₀`: the infinite loop space of a spectrum without
  stable homotopy in degree zero is connected.
-/

open CategoryTheory Limits Simplicial CobordismProgram
open scoped unitInterval Topology

namespace Published2.InfiniteLoopComponents

variable (E : SequentialSpectrum.{0})

/-- The component of a based loop in the infinite loop space. -/
noncomputable def component (q : ℕ) (γ : loopStage E q) : (infiniteLoop.obj E).π₀ :=
  SSet.π₀.mk ((colimit.ι (loopSystem E) q).app _ (TopCat.toSSetObj₀Equiv.symm γ))

variable {E}

/-- Homotopic loops lie in one component. -/
theorem component_congr {q : ℕ} {γ δ : loopStage E q} (h : GenLoop.Homotopic γ δ) :
    component E q γ = component E q δ := by
  obtain ⟨H⟩ := h
  have hj : Joined γ δ := ⟨{
    toFun := fun s => ⟨H.toHomotopy.curry s, fun y hy => (H.eq_fst s hy).trans (γ.2 y hy)⟩
    continuous_toFun := Continuous.subtype_mk H.toHomotopy.curry.continuous _
    source' := Subtype.ext (ContinuousMap.ext fun y => H.apply_zero y)
    target' := Subtype.ext (ContinuousMap.ext fun y => H.apply_one y) }⟩
  have hc : SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm γ) = SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm δ) :=
    ((TopCat.zerothHomotopyEquiv (X := loopStage E q)).injective.eq_iff (a := .mk γ)
      (b := .mk δ)).2 (Quotient.sound hj)
  exact congrArg (SSet.mapπ₀ (colimit.ι (loopSystem E) q)) hc

/-- A loop and its suspension lie in one component. -/
theorem component_succ (q : ℕ) (γ : loopStage E q) :
    component E (q + 1) ((loopStageSucc E q).hom γ) = component E q γ := by
  have h := colimit.w (loopSystem E) (homOfLE q.le_succ)
  rw [SphereGamma.loopSystem_map_succ] at h
  exact congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) (TopCat.toSSetObj₀Equiv.symm γ))

/-- The component of an element of a homotopy group of a space of the spectrum. -/
noncomputable def stage (j : ℕ) : E.Stage 0 2 j → (infiniteLoop.obj E).π₀ :=
  Quotient.lift (component E (2 + j)) fun _ _ h => component_congr h

/-- The component does not change when the element is suspended. -/
theorem stage_bonding {i j : ℕ} (h : i ≤ j) (x : E.Stage 0 2 i) :
    stage j (E.bonding 0 2 i j h x) = stage i x := by
  induction j, h using Nat.le_induction with
  | base => rw [SequentialSpectrum.bonding_self]
  | succ j h ih =>
    rw [← ih, E.bonding_succ 0 2 h]
    generalize E.bonding 0 2 i j h x = w
    induction w using Quotient.inductionOn with
    | _ γ => exact component_succ (2 + j) γ

/-- The infinite loop space of a spectrum without stable homotopy in degree zero is connected. -/
theorem subsingleton_π₀ (h : Subsingleton (E.homotopyGroup 0)) :
    Subsingleton (infiniteLoop.obj E).π₀ := by
  have hconst (j : ℕ) : component E j GenLoop.const = component E 0 GenLoop.const := by
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (congrArg (component E (j + 1)) (E.suspendLoop_const j j).symm).trans
        ((component_succ j GenLoop.const).trans ih)
  have hloop (q : ℕ) (hq : 2 ≤ q) (γ : loopStage E q) :
      component E q γ = component E 0 GenLoop.const := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
    obtain ⟨k, hk, e⟩ := (E.homotopyGroupOf_eq_one_iff 0 r ⟦γ⟧).1 (Subsingleton.elim _ _)
    exact (stage_bonding hk ⟦γ⟧).symm.trans ((congrArg (stage k) e).trans (hconst (2 + k)))
  suffices H : ∀ a : (infiniteLoop.obj E).π₀, a = component E 0 GenLoop.const from
    ⟨fun a b => (H a).trans (H b).symm⟩
  intro a
  induction a with
  | _ v =>
  obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop v
  obtain ⟨γ, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective x
  exact ((component_succ q γ).symm.trans (component_succ (q + 1) _).symm).trans
    (hloop (q + 1 + 1) (by omega) _)

end Published2.InfiniteLoopComponents
