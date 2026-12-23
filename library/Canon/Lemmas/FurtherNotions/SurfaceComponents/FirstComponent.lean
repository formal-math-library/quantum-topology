/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Components
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SuspendedMap

/-!
# The first component of a surface

The components of a surface after the first are those of another surface.  A flat connection on the
surface is one on the first component and one on that surface.

## Main definitions

* `FurtherNotions.SurfaceComponents.splitCircles`: the circles of the first component and the others.
* `FurtherNotions.SurfaceComponents.rest`: the type of the surface of the other components.
* `FurtherNotions.SurfaceComponents.joinConnections`: flat connections on both.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting Topology

namespace FurtherNotions.SurfaceComponents

section circles

variable {N k : ℕ} {c : Fin (N + 1) → ℕ} (e : (Σ i, Fin (c i)) ≃ Fin k)

/-- **The circles of the first component** and the circles of the others, as those of all. -/
def splitCircles : Fin (c 0) ⊕ Fin (∑ i : Fin N, c i.succ) ≃ Fin k :=
  ((Equiv.refl _).sumCongr finSigmaFinEquiv.symm).trans <| Equiv.trans
    { toFun := Sum.elim (fun j => (⟨0, j⟩ : Σ i, Fin (c i))) fun s => ⟨s.1.succ, s.2⟩
      invFun := fun s => Fin.cases (motive := fun i => Fin (c i) →
        Fin (c 0) ⊕ Σ i : Fin N, Fin (c i.succ)) Sum.inl (fun i j => .inr ⟨i, j⟩) s.1 s.2
      left_inv := by rintro (j | ⟨i, j⟩) <;> rfl
      right_inv := by
        rintro ⟨i, j⟩
        induction i using Fin.cases with
        | zero => rfl
        | succ i => rfl } e

/-- The circles of the first component. -/
theorem symm_splitCircles_inl (j : Fin (c 0)) : e.symm (splitCircles e (.inl j)) = ⟨0, j⟩ :=
  e.symm_apply_apply _

/-- The circles of the other components. -/
theorem symm_splitCircles_inr (j : Fin (∑ i : Fin N, c i.succ)) :
    e.symm (splitCircles e (.inr j)) =
      ⟨(finSigmaFinEquiv.symm j).1.succ, (finSigmaFinEquiv.symm j).2⟩ :=
  e.symm_apply_apply _

/-- The circles of another component. -/
theorem splitCircles_inr (i : Fin N) (j : Fin (c i.succ)) :
    splitCircles e (.inr (finSigmaFinEquiv ⟨i, j⟩)) = e ⟨i.succ, j⟩ :=
  congrArg (fun s : Σ i : Fin N, Fin (c i.succ) => e ⟨s.1.succ, s.2⟩)
    (finSigmaFinEquiv.symm_apply_apply (⟨i, j⟩ : Σ i : Fin N, Fin (c i.succ)))

end circles

section connections

variable {N p q : ℕ} (g a b : Fin (N + 1) → ℕ)

/-- **The surface of the components after the first.** -/
abbrev rest : SurfaceType (∑ i : Fin N, a i.succ) (∑ i : Fin N, (b i.succ + 1)) where
  components := N
  genus i := g i.succ
  incoming i := a i.succ
  outgoing i := b i.succ
  inCircle := finSigmaFinEquiv
  outCircle := finSigmaFinEquiv

variable {g a b} (e : (Σ i, Fin (a i)) ≃ Fin p) (o : (Σ i, Fin (b i + 1)) ≃ Fin q)
  (G : Type) [Group G] [TopologicalSpace G]

/-- Gauge transformations restrict to the outgoing circles of the first component. -/
abbrev firstHom : (Fin q → G) →ₜ* (Fin (b 0 + 1) → G) :=
  powerHom G fun j => o ⟨0, j⟩

/-- Gauge transformations restrict to the outgoing circles of the other components. -/
abbrev restHom : (Fin q → G) →ₜ* (Fin (∑ i : Fin N, (b i.succ + 1)) → G) :=
  powerHom G fun j => splitCircles (c := fun i => b i + 1) o (.inr j)

variable (d : ℕ)

variable (g) in
/-- **Flat connections on the first component and on the others** are those on the surface, also
when suspended by a vector for each incoming circle. -/
def joinConnections : EquivariantMap (Fin q → G)
    (Along (firstHom o G) (SurfaceConnection G (g 0) (a 0) (b 0) ×
        WithTrivialAction (Fin (b 0 + 1) → G) (Fin (a 0) → EuclideanSpace ℝ (Fin d))) ×
      Along (restHom o G) ((rest g a b).Connection G × WithTrivialAction
        (Fin (∑ i : Fin N, (b i.succ + 1)) → G)
          (Fin (∑ i : Fin N, a i.succ) → EuclideanSpace ℝ (Fin d))))
    ((⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).Connection G ×
      WithTrivialAction (Fin q → G) (Fin p → EuclideanSpace ℝ (Fin d))) :=
  ⟨⟨fun y => (Fin.cons (α := fun i => SurfaceConnection G (g i) (a i) (b i)) y.1.out.1 y.2.out.1,
      WithTrivialAction.mk fun j =>
        Sum.elim y.1.out.2.out y.2.out.2.out ((splitCircles e).symm j)), by
    refine Continuous.prodMk (Continuous.finCons
      (A := fun i => SurfaceConnection G (g i) (a i) (b i)) (continuous_fst.comp continuous_fst)
        (continuous_fst.comp continuous_snd)) (continuous_pi fun j => ?_)
    change Continuous fun y : Along (firstHom o G) (SurfaceConnection G (g 0) (a 0) (b 0) ×
        WithTrivialAction (Fin (b 0 + 1) → G) (Fin (a 0) → EuclideanSpace ℝ (Fin d))) ×
      Along (restHom o G) ((rest g a b).Connection G × WithTrivialAction
        (Fin (∑ i : Fin N, (b i.succ + 1)) → G)
          (Fin (∑ i : Fin N, a i.succ) → EuclideanSpace ℝ (Fin d))) =>
      Sum.elim y.1.out.2.out y.2.out.2.out ((splitCircles e).symm j)
    rcases (splitCircles e).symm j with i | i
    · exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    · exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)⟩, by
    intro u y
    refine Prod.ext ?_ rfl
    change Fin.cons (α := fun i => SurfaceConnection G (g i) (a i) (b i)) (u • y).1.out.1
      (u • y).2.out.1 = _
    refine funext fun i : Fin (N + 1) => ?_
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrArg (fun v : Fin (b i.succ + 1) → G => v • y.2.out.1 i)
        (funext fun k => congrArg u (splitCircles_inr (c := fun i => b i + 1) o i k))⟩

/-- Every flat connection on the surface is given by them. -/
theorem isHomeomorph_joinConnections : IsHomeomorph (joinConnections g e o G d).1 := by
  have hc := (joinConnections g e o G d).1.continuous
  refine isHomeomorph_iff_exists_inverse.2 ⟨hc, fun y =>
    (Along.mk _ (y.1 (0 : Fin (N + 1)), WithTrivialAction.mk fun j =>
      y.2.out (splitCircles e (.inl j))),
      Along.mk _ (fun i => y.1 i.succ, WithTrivialAction.mk fun j =>
        y.2.out (splitCircles e (.inr j)))), fun y => ?_, fun y => ?_, ?_⟩
  · exact Prod.ext (Prod.ext rfl (funext fun j =>
      congrArg (Sum.elim y.1.out.2.out y.2.out.2.out) ((splitCircles e).symm_apply_apply (.inl j))))
      (Prod.ext rfl (funext fun j => congrArg (Sum.elim y.1.out.2.out y.2.out.2.out)
        ((splitCircles e).symm_apply_apply (.inr j))))
  · refine Prod.ext (Fin.cons_self_tail (α := fun i => SurfaceConnection G (g i) (a i) (b i)) y.1)
      (funext fun j => ?_)
    obtain ⟨j | j, rfl⟩ := (splitCircles e).surjective j
    · exact congrArg (Sum.elim (fun j => y.2.out (splitCircles e (.inl j)))
        fun j => y.2.out (splitCircles e (.inr j))) ((splitCircles e).symm_apply_apply (.inl j))
    · exact congrArg (Sum.elim (fun j => y.2.out (splitCircles e (.inl j)))
        fun j => y.2.out (splitCircles e (.inr j))) ((splitCircles e).symm_apply_apply (.inr j))
  · exact ((((continuous_apply (0 : Fin (N + 1))).comp continuous_fst).prodMk
      (continuous_pi fun j => (continuous_apply _).comp continuous_snd))).prodMk
      ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
        (continuous_pi fun j => (continuous_apply _).comp continuous_snd))

/-- The restriction to the incoming circles is that of both. -/
theorem suspendedMap_joinConnections (y) (c : Fin p) :
    ((suspendedMap ((⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).inMap G) d).1
      ((joinConnections g e o G d).1 y)).out c =
        Sum.elim ((suspendedMap (SurfaceConnection.inMap G (g 0) (a 0) (b 0)) d).1 y.1.out).out
          ((suspendedMap ((rest g a b).inMap G) d).1 y.2.out).out ((splitCircles e).symm c) := by
  obtain ⟨c | c, rfl⟩ := (splitCircles e).surjective c
  · rw [Equiv.symm_apply_apply]
    exact Prod.ext (congrArg (fun s : Σ i, Fin (a i) => ((SurfaceConnection.inMap G _ _ _).1
      (((joinConnections g e o G d).1 y).1 s.1)).out s.2) (symm_splitCircles_inl e c))
      (congrArg (Sum.elim y.1.out.2.out y.2.out.2.out) ((splitCircles e).symm_apply_apply (.inl c)))
  · rw [Equiv.symm_apply_apply]
    exact Prod.ext (congrArg (fun s : Σ i, Fin (a i) => ((SurfaceConnection.inMap G _ _ _).1
      (((joinConnections g e o G d).1 y).1 s.1)).out s.2) (symm_splitCircles_inr e c))
      (congrArg (Sum.elim y.1.out.2.out y.2.out.2.out) ((splitCircles e).symm_apply_apply (.inr c)))

variable [IsTopologicalGroup G]

/-- The restriction to the outgoing circles is that of both. -/
theorem outMap_joinConnections (y) (k : Fin q) :
    ((⟨N + 1, g, a, b, e, o⟩ : SurfaceType p q).outMap G).1 ((joinConnections g e o G d).1 y).1 k =
      Sum.elim ((SurfaceConnection.outMap G (g 0) (a 0) (b 0)).1 y.1.out.1)
        (((rest g a b).outMap G).1 y.2.out.1)
          ((splitCircles (c := fun i => b i + 1) o).symm k) := by
  obtain ⟨k | k, rfl⟩ := (splitCircles (c := fun i => b i + 1) o).surjective k
  · rw [Equiv.symm_apply_apply]
    exact congrArg (fun s : Σ i, Fin (b i + 1) => (SurfaceConnection.outMap G _ _ _).1
      (((joinConnections g e o G d).1 y).1 s.1) s.2)
        (symm_splitCircles_inl (c := fun i => b i + 1) o k)
  · rw [Equiv.symm_apply_apply]
    exact congrArg (fun s : Σ i, Fin (b i + 1) => (SurfaceConnection.outMap G _ _ _).1
      (((joinConnections g e o G d).1 y).1 s.1) s.2)
        (symm_splitCircles_inr (c := fun i => b i + 1) o k)

end connections

end FurtherNotions.SurfaceComponents
