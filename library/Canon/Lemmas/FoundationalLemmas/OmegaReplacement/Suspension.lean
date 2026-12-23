import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Equivariant
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.LoopEquiv

/-!
# The suspension homomorphisms of the replacement are bijective

A suspended cube is the cube made, with the time as first coordinate, from the cube of loops that
the adjoint of the structure map gives.  In the replacement this adjoint is a homotopy
equivalence, so every suspension homomorphism `π_m LX_k → π_{m+1} LX_{k+1}` is bijective.

## Main statements

* `bijective_suspensionHom_replacement`, `bijective_suspensionHom_equivariantReplacement`.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace FoundationalLemmas.OmegaReplacement

section Curry

variable {W : Type*} [TopologicalSpace W] {w : W} {m : ℕ}

/-- A cube of loops as a cube of one more dimension, the time being the first coordinate. -/
def uncurryFirst (γ : GenLoop (Fin m) (Path w w) (Path.refl w)) : GenLoop (Fin (m + 1)) W w :=
  ⟨⟨fun y => γ (fun i => y i.succ) (y 0), continuous_eval.comp
      ((γ.1.continuous.comp (continuous_pi fun i => continuous_apply i.succ)).prodMk
        (continuous_apply 0))⟩,
    fun y ⟨i, hi⟩ => by
      change γ (fun i => y i.succ) (y 0) = w
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h <;> rw [h]
        exacts [Path.source _, Path.target _]
      | succ j =>
        rw [show γ (fun i => y i.succ) = Path.refl w from γ.2 _ ⟨j, hi⟩]
        rfl⟩

/-- A cube as a cube of loops of one dimension less, the time being the first coordinate. -/
def curryFirst (δ : GenLoop (Fin (m + 1)) W w) : GenLoop (Fin m) (Path w w) (Path.refl w) :=
  ⟨⟨fun y =>
      { toFun := fun t => δ (Fin.cons t y)
        continuous_toFun :=
          δ.1.continuous.comp (continuous_id.finCons (A := fun _ => I) continuous_const)
        source' := δ.2 _ ⟨0, Or.inl rfl⟩
        target' := δ.2 _ ⟨0, Or.inr rfl⟩ },
      Path.continuous_uncurry_iff.1
        (δ.1.continuous.comp (continuous_snd.finCons (A := fun _ => I) continuous_fst))⟩,
    fun y ⟨j, hj⟩ => Path.ext (funext fun t => δ.2 (Fin.cons t y) ⟨j.succ, by simpa using hj⟩)⟩

/-- Curried and uncurried again, a cube is itself. -/
theorem uncurryFirst_curryFirst (δ : GenLoop (Fin (m + 1)) W w) :
    uncurryFirst (curryFirst δ) = δ :=
  GenLoop.ext _ _ fun y => congrArg δ (Fin.cons_self_tail y)

/-- Homotopic cubes of loops give homotopic cubes. -/
theorem uncurryFirst_homotopic {γ γ' : GenLoop (Fin m) (Path w w) (Path.refl w)}
    (h : GenLoop.Homotopic γ γ') : GenLoop.Homotopic (uncurryFirst γ) (uncurryFirst γ') := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun ty => H (ty.1, fun i => ty.2 i.succ) (ty.2 0)
    continuous_toFun := continuous_eval.comp ((H.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))).prodMk
        ((continuous_apply 0).comp continuous_snd))
    map_zero_left := fun y => congrArg (fun z : Path w w => z (y 0))
      (ContinuousMap.HomotopyWith.apply_zero H _)
    map_one_left := fun y => congrArg (fun z : Path w w => z (y 0))
      (ContinuousMap.HomotopyWith.apply_one H _)
    prop' := fun t y hy => ((uncurryFirst ⟨⟨fun x => H (t, x), H.continuous.comp
      (continuous_const.prodMk continuous_id)⟩, fun x hx => (H.eq_fst t hx).trans (γ.2 x hx)⟩).2
        y hy).trans ((uncurryFirst γ).2 y hy).symm }⟩

/-- Cubes of loops with homotopic cubes are homotopic. -/
theorem homotopic_of_uncurryFirst {γ γ' : GenLoop (Fin m) (Path w w) (Path.refl w)}
    (h : GenLoop.Homotopic (uncurryFirst γ) (uncurryFirst γ')) : GenLoop.Homotopic γ γ' := by
  obtain ⟨H⟩ := h
  let S (t : I) : GenLoop (Fin (m + 1)) W w :=
    ⟨⟨fun x => H (t, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun x hx => (H.eq_fst t hx).trans ((uncurryFirst γ).2 x hx)⟩
  exact ⟨{
    toFun := fun ty => curryFirst (S ty.1) ty.2
    continuous_toFun := Path.continuous_uncurry_iff.1 (H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.finCons (A := fun _ => I) (continuous_snd.comp continuous_fst))))
    map_zero_left := fun y => Path.ext (funext fun u => by
      refine (ContinuousMap.HomotopyWith.apply_zero H _).trans ?_
      show γ (fun i => Fin.cons (α := fun _ => I) u y i.succ)
        (Fin.cons (α := fun _ => I) u y 0) = γ y u
      simp)
    map_one_left := fun y => Path.ext (funext fun u => by
      refine (ContinuousMap.HomotopyWith.apply_one H _).trans ?_
      show γ' (fun i => Fin.cons (α := fun _ => I) u y i.succ)
        (Fin.cons (α := fun _ => I) u y 0) = γ' y u
      simp)
    prop' := fun t y hy => ((curryFirst (S t)).2 y hy).trans (γ.2 y hy).symm }⟩

end Curry

variable {X : SequentialSpectrum.{u}}

/-- Every suspension homomorphism of the replacement is bijective. -/
theorem bijective_suspensionHom_replacement (X : SequentialSpectrum.{u}) (k m : ℕ)
    [Nonempty (Fin m)] :
    Function.Bijective ((replacementObj X).suspensionHom k m) := by
  have hb : toLoop X k (Telescope.base X k) = Path.refl _ :=
    Path.ext (funext fun t => step_base t)
  have hf : (toLoop X k).IsWeakHomotopyEquiv :=
    Export.isWeakHomotopyEquiv_of_homotopic _ (ofLoop X k) ⟨ofLoopToLoopHomotopy X k⟩
      ⟨(toLoopOfLoopHomotopy X k).symm⟩
  let T (γ : GenLoop (Fin m) (Telescope X k) (Telescope.base X k)) :
      GenLoop (Fin m) (TelescopeLoop X k) (Path.refl _) :=
    ⟨(toLoop X k).comp γ.1, fun y hy => (congrArg (toLoop X k) (γ.2 y hy)).trans hb⟩
  constructor
  · intro a b h
    induction a using Quotient.inductionOn with
    | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
    obtain ⟨H⟩ := homotopic_of_uncurryFirst (γ := T p) (γ' := T q) (Quotient.exact h)
    exact (hf.2 m (Telescope.base X k)).1 (Quotient.sound ⟨H⟩)
  · intro c
    induction c using Quotient.inductionOn with
    | _ δ =>
    obtain ⟨a, ha⟩ := (hf.2 m (Telescope.base X k)).2
      (Quotient.mk _ ⟨(curryFirst δ).1, fun y hy => ((curryFirst δ).2 y hy).trans hb.symm⟩)
    induction a using Quotient.inductionOn with
    | _ γ =>
    obtain ⟨H⟩ := Quotient.exact ha
    refine ⟨Quotient.mk _ γ, Quotient.sound ?_⟩
    have h : GenLoop.Homotopic (T γ) (curryFirst δ) := ⟨H⟩
    exact (congrArg (GenLoop.Homotopic _) (uncurryFirst_curryFirst δ)).mp
      (uncurryFirst_homotopic h)

/-- Every suspension homomorphism of the replacement of a naive `G`-spectrum is bijective. -/
theorem bijective_suspensionHom_equivariantReplacement {G : Type u} [Group G] [TopologicalSpace G]
    (X : GSpectrum.{u} G) (k m : ℕ) [Nonempty (Fin m)] :
    Function.Bijective
      (((equivariantReplacement G).obj X).toSequentialSpectrum.suspensionHom k m) :=
  bijective_suspensionHom_replacement X.toSequentialSpectrum k m

end FoundationalLemmas.OmegaReplacement

end
