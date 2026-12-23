/-
The span of the values of a diagram.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.DiagramReindex

/-!
# The span of the values of a diagram

The values of a diagram at all labels, in all orders of its balls, span a submodule of the module
of its output link; another order changes a value by a sign at most.  This submodule grows when a
diagram is cut along a ball, and when the part inside a ball without input balls is replaced by a
diagram whose values span the module of the link on that ball.

## Main definitions

* `Lasagna.Theory.valueSpan A D`: the span of the values of the diagram `D`.

## Main results

* `Lasagna.Theory.valueSpan_le_of_relabel`: renaming the balls.
* `Lasagna.Theory.valueSpan_le_of_isInsertion`: cutting along a ball.
* `Lasagna.Theory.valueSpan_le_of_replace`: replacing the inside of a ball.
* `Lasagna.Theory.exists_sum_of_mem_valueSpan`: members as finite sums, in a given order.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna.Theory

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {ι ι' : Type} {L : ι → SphereLink}
  {L' : ι' → SphereLink} {K T : SphereLink}

/-- The span of the values of a diagram, over all labels and all orders of its balls. -/
def valueSpan [Finite ι] (D : Diagram L T) : Submodule R (⨁ p, A.space T p) :=
  Submodule.span R {x | ∃ (_ : Fintype ι) (_ : LinearOrder ι) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)),
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) = x}

/-- Every value lies in the span of the values. -/
theorem evaluate_mem_valueSpan [Fintype ι] [LinearOrder ι] (D : Diagram L T) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) ∈
      A.valueSpan D :=
  Submodule.subset_span ⟨‹_›, ‹_›, d, v, rfl⟩

/-- Renaming the balls of a diagram keeps the span of the values. -/
theorem valueSpan_le_of_relabel [Finite ι] [Finite ι'] (D : Diagram L T) (D' : Diagram L' T)
    (e : ι ≃ ι') (hL : ∀ i, L i = L' (e i)) (hS : D.surface = D'.surface)
    (hb : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball i).toFun p = (D'.ball (e i)).toFun p) :
    A.valueSpan D ≤ A.valueSpan D' := by
  obtain rfl : L = fun i => L' (e i) := funext hL
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, _, d, v, rfl⟩
  let _ : Fintype ι' := Fintype.ofEquiv ι e
  let _ : LinearOrder ι' := LinearOrder.lift' e.symm e.symm.injective
  set q := Equiv.piCongrLeft (fun j => Σ p, A.space (L' j) p) e
    fun i => (⟨d i, v i⟩ : Σ p, A.space (L' (e i)) p)
  have hq : (fun i => q (e i)) = fun i => (⟨d i, v i⟩ : Σ p, A.space (L' (e i)) p) :=
    funext fun i => Equiv.piCongrLeft_apply_apply (fun j => Σ p, A.space (L' j) p) e _ i
  have hDR : DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) =
      DirectSum.of (fun p => A.space T p) ((D'.reindex e).surface.degree N d)
        (A.evaluate (D'.reindex e) d v) :=
    A.of_evaluate_eq_of_eqOn (D'.reindex e) D (fun i p hp => hb i p hp)
      (congrArg Surface.carrier hS.symm) (congrArg Surface.frames hS.symm)
      (congrArg Surface.normal hS.symm) d v
  have h := A.of_evaluate_eq_reindex D' e (fun j => (q j).1) fun j => (q j).2
  rw [congrArg (fun r : ∀ i, Σ p, A.space (L' (e i)) p => DirectSum.of (fun p => A.space T p)
    ((D'.reindex e).surface.degree N fun i => (r i).1)
      (A.evaluate (D'.reindex e) (fun i => (r i).1) fun i => (r i).2)) hq, ← hDR] at h
  have hm := zsmul_mem (A.evaluate_mem_valueSpan D' (fun j => (q j).1) fun j => (q j).2)
    (koszulSign e fun i => (q (e i)).1 : ℤ)
  rw [h, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at hm
  exact hm

/-- In two orders of the balls a diagram has the same values up to sign. -/
theorem exists_evaluate_eq_smul [Finite ι] (D : Diagram L T) (i₁ i₂ : Fintype ι)
    (o₁ o₂ : LinearOrder ι) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    ∃ s : ℤˣ, DirectSum.of (fun p => A.space T p) (@Surface.degree _ _ _ _ _ _ _ _ _ _ _ _ i₁ N D.surface d)
        (@Theory.evaluate _ _ _ A _ i₁ o₁ _ _ D d v) =
      (s : ℤ) • DirectSum.of (fun p => A.space T p)
        (@Surface.degree _ _ _ _ _ _ _ _ _ _ _ _ i₂ N D.surface d)
        (@Theory.evaluate _ _ _ A _ i₂ o₂ _ _ D d v) := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact ⟨_, @of_evaluate_eq_reindex _ _ _ _ _ _ _ A i₁ i₁ o₁ o₂ D (Equiv.refl ι) d v⟩

/-- The span of the values in one order of the balls is the span of all values. -/
theorem valueSpan_eq [hι : Fintype ι] [ho : LinearOrder ι] (D : Diagram L T) :
    A.valueSpan D = Submodule.span R (range fun q : Σ d : ι → ℤ × ℤ, ∀ i, A.space (L i) (d i) =>
      DirectSum.of (fun p => A.space T p) (D.surface.degree N q.1) (A.evaluate D q.1 q.2)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, o, d, v, rfl⟩
    obtain ⟨s, hs⟩ := A.exists_evaluate_eq_smul D i hι o ho d v
    rw [SetLike.mem_coe, hs]
    refine zsmul_mem (Submodule.subset_span ?_) _
    exact ⟨⟨d, v⟩, rfl⟩
  · rintro _ ⟨q, rfl⟩
    exact A.evaluate_mem_valueSpan D q.1 q.2

/-- A member of the span is a finite combination of values in a given order of the balls. -/
theorem exists_sum_of_mem_valueSpan [Fintype ι] [LinearOrder ι] (D : Diagram L T)
    {x : ⨁ p, A.space T p} (hx : x ∈ A.valueSpan D) :
    ∃ (n : ℕ) (c : Fin n → R) (d : Fin n → ι → ℤ × ℤ) (z : ∀ k i, A.space (L i) (d k i)),
      x = ∑ k, c k • DirectSum.of (fun p => A.space T p) (D.surface.degree N (d k))
        (A.evaluate D (d k) (z k)) := by
  rw [A.valueSpan_eq D, Submodule.mem_span_set'] at hx
  obtain ⟨n, c, g, hg⟩ := hx
  choose q hq using fun k => (g k).2
  refine ⟨n, c, fun k => (q k).1, fun k => (q k).2, hg.symm.trans (Finset.sum_congr rfl fun k _ => ?_)⟩
  rw [← hq k]

section

variable {ι₁ ι₂ : Type} {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}

/-- The values of a diagram cut along a ball are values of the part outside. -/
theorem valueSpan_le_of_isInsertion [Finite ι₁] [Finite ι₂] (D₁ : Diagram L₁ K)
    (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (D : Diagram (Sum.elim L₁ L₂) T)
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) :
    A.valueSpan D ≤ A.valueSpan D₂ := by
  classical
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  let _ : LinearOrder ι₁ := LinearOrder.lift' _ (Fintype.equivFin ι₁).injective
  let _ : LinearOrder ι₂ := LinearOrder.lift' _ (Fintype.equivFin ι₂).injective
  let _ : LinearOrder (ι₁ ⊕ ι₂) := sumOrder ι₁ ι₂
  let _ : LinearOrder (Option ι₂) := optionOrder ι₂
  rw [A.valueSpan_eq D, Submodule.span_le]
  rintro _ ⟨⟨d, v⟩, rfl⟩
  obtain ⟨d₁, d₂, rfl⟩ : ∃ d₁ d₂, d = Sum.elim d₁ d₂ := ⟨_, _, (Sum.elim_comp_inl_inr d).symm⟩
  have hv : v = fun i => match i with
      | .inl j => v (.inl j)
      | .inr j => v (.inr j) := funext fun i => by cases i <;> rfl
  show DirectSum.of (fun p => A.space T p) (D.surface.degree N (Sum.elim d₁ d₂))
    (A.evaluate D (Sum.elim d₁ d₂) v) ∈ _
  rw [hv]
  exact (A.evaluate_comp' D₁ D₂ D hins d₁ d₂ (fun j => v (.inl j)) fun j => v (.inr j)).symm ▸
    A.evaluate_mem_valueSpan D₂ _ _

/-- If the values of a diagram span the module of the link of a ball without input balls, putting
it into the ball gives a diagram whose values span those of the first. -/
theorem valueSpan_le_of_replace [Fintype ι₁] [LinearOrder ι₁] [Finite ι₂]
    (D₁ : Diagram (fun e : Empty => (e.elim : SphereLink)) K)
    (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (D : Diagram L₂ T) (E : Diagram L₁ K)
    (D' : Diagram (Sum.elim L₁ L₂) T)
    (hins : IsInsertion D₁ D₂.ball D₂.surface (Sum.elim (fun e : Empty => e.elim) D.ball) D.surface)
    (hins' : IsInsertion E D₂.ball D₂.surface D'.ball D'.surface)
    (hE : Submodule.span R (range fun q : Σ d : ι₁ → ℤ × ℤ, ∀ i, A.space (L₁ i) (d i) =>
      DirectSum.of (fun p => A.space K p) (E.surface.degree N q.1) (A.evaluate E q.1 q.2)) = ⊤) :
    A.valueSpan D ≤ A.valueSpan D' := by
  classical
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  let _ : LinearOrder ι₂ := LinearOrder.lift' _ (Fintype.equivFin ι₂).injective
  let _ : LinearOrder (ι₁ ⊕ ι₂) := sumOrder ι₁ ι₂
  let _ : LinearOrder (Option ι₂) := optionOrder ι₂
  rw [A.valueSpan_eq D, Submodule.span_le]
  rintro _ ⟨⟨d, v⟩, rfl⟩
  let lab : ∀ p, A.space K p → ∀ i : Option ι₂, A.space (i.elim K L₂) (i.elim p d) :=
    fun p x i => match i with
      | none => x
      | some j => v j
  let ev : ∀ p, A.space K p →ₗ[R]
      A.space T (D₂.surface.degree N fun i : Option ι₂ => i.elim p d) := fun p =>
    (A.evaluate D₂ fun i : Option ι₂ => i.elim p d).toLinearMap (lab p 0) none
  let Φ : (⨁ p, A.space K p) →ₗ[R] ⨁ p, A.space T p := DirectSum.toModule R (ℤ × ℤ) _ fun p =>
    (DirectSum.lof R (ℤ × ℤ) (fun q => A.space T q) _).comp (ev p)
  have hΦ : ∀ p (x : A.space K p), Φ (DirectSum.of (fun q => A.space K q) p x) =
      DirectSum.of (fun q => A.space T q) (D₂.surface.degree N fun i : Option ι₂ => i.elim p d)
        (A.evaluate D₂ (fun i : Option ι₂ => i.elim p d) (lab p x)) := fun p x => by
    refine (DirectSum.toModule_lof (M := fun q => A.space K q) R p x).trans ?_
    refine congrArg (DirectSum.lof R (ℤ × ℤ) (fun q => A.space T q) _) ?_
    refine congrArg (A.evaluate D₂ _) (funext fun i => ?_)
    cases i with
    | none => exact update_self ..
    | some j => exact update_of_ne (by simp) ..
  have hle : ⊤ ≤ (A.valueSpan D').comap Φ := by
    rw [← hE, Submodule.span_le]
    rintro _ ⟨⟨d₁, v₁⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hΦ]
    exact A.evaluate_comp' E D₂ D' hins' d₁ d v₁ v ▸ A.evaluate_mem_valueSpan D' _ _
  have h := hle (Submodule.mem_top (x := DirectSum.of (fun q => A.space K q) _
    (A.evaluate D₁ (fun e : Empty => e.elim) fun e => e.elim)))
  rw [Submodule.mem_comap, hΦ] at h
  show DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) ∈ _
  rw [A.of_evaluate_eq_of_insertion_outer D₁ D₂ D hins d v]
  exact h

end

end Lasagna.Theory
