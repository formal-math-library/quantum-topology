import Canon.CGP.SurfaceDecoration
import Canon.Lemmas.SharedLemmasB.Proofs.DecoratedSurface

/-!
# Decorated surfaces

A decorated surface of the proofs numbers its marked points; the official notion is a condition on
a closed oriented surface with base points, a set of marked points, a cohomology class and a
Lagrangian subspace.  Forgetting the numbers turns the first into the second.  Every official
decorated surface arises in this way, and two surfaces of the proofs give the same one exactly when
they differ by the order of their marked points.

The reading exchanges the signs of the marked points, of the framing vectors at one sign, and of
the class, since the two notions direct and frame the ribbons over a marked point oppositely.

## Main results

* `isDecoratedSurface_iff`: the quadruples that satisfy `CGP.IsDecoratedSurface` are those of the
  surfaces `Canon.DecoratedSurface`.
* `data_eq_data_iff`: the quadruple determines the surface up to the order of the marked points.
-/

open AlgebraicTopology SharedLemmasB.DecoratedSurface BordismB CGP Set
open scoped Manifold

noncomputable section

namespace Published2.Links.DecoratedSurface

/-- A closed oriented surface with base points, marked points, a class and a subspace: the data of
which the official notion says when they form a decorated surface. -/
abbrev Data (r : ℕ) :=
  Σ (S : ClosedOrientedManifold 2) (n : ℕ) (base : Fin n → S.carrier)
    (marks : Set (MarkedPoint r S)),
    relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' range base) 1 × Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)

variable {r : ℕ}

/-- The data of an official decorated surface. -/
def officialData (D : CGP.DecoratedSurface r) : Data r :=
  ⟨D.surface, D.numComponentsB, D.base, D.marks, D.cohomologyClass, D.lagrangian⟩

/-- The data determine the official decorated surface. -/
theorem injective_officialData : Function.Injective (officialData (r := r)) := by
  rintro ⟨⟨S, L, hL⟩, n, b, hb, m, hf, hi, hn, w, hw⟩
    ⟨⟨S', L', hL'⟩, n', b', hb', m', hf', hi', hn', w', hw'⟩ h
  cases h
  rfl

variable [r.AtLeastTwo]

/-- The data of a decorated surface of the proofs, in the official conventions. A ribbon runs
upwards at an official positive point and downwards at a point of sign `+` of the proofs, so the
signs of the points, the vectors at the points of sign `+` and the class are reversed. -/
def data (T : Canon.DecoratedSurface r) : Data r :=
  officialData (ofOther T)

/-- **The two notions of a decorated surface agree.** A surface with base points, marked points, a
class and a subspace satisfies the official condition exactly when these are the data of a
decorated surface of the proofs. -/
theorem isDecoratedSurface_iff {S : ClosedOrientedManifold 2} {n : ℕ} {base : Fin n → S.carrier}
    {marks : Set (MarkedPoint r S)}
    {w : relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' range base) 1}
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} :
    IsDecoratedSurface S base marks w L ↔
      ∃ T : Canon.DecoratedSurface r, data T = ⟨S, n, base, marks, w, L⟩ := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    let D : CGP.DecoratedSurface r :=
      { surface := S, lagrangian := L, isLagrangian := h₆, numComponentsB := n, base := base,
        existsUnique_base := h₁, marks := marks, finite_marks := h₂, injOn_pt := h₃,
        base_notMem := h₄, cohomologyClass := w, exists_loop := h₅ }
    exact ⟨D.toOther, congrArg officialData (ofOther_toOther D)⟩
  · rintro ⟨T, hT⟩
    have h : ∀ t, data T = t →
        IsDecoratedSurface t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
      rintro _ rfl
      exact ⟨(ofOther T).existsUnique_base, (ofOther T).finite_marks, (ofOther T).injOn_pt,
        (ofOther T).base_notMem, (ofOther T).exists_loop, (ofOther T).isLagrangian⟩
    exact h _ hT

/-- Numbering the marked points twice. -/
theorem renumber_renumber (T : Canon.DecoratedSurface r) {k l : ℕ} (σ : Fin k ≃ Fin T.numPoints)
    (τ : Fin l ≃ Fin k) : renumber (renumber T σ) τ = renumber T (τ.trans σ) :=
  otherSurface_eq rfl rfl rfl rfl (ContinuousMap.id _) (fun _ => rfl) (fun _ h => h)
    ((Canon.RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (Canon.RelativeCohomologyOne.map_id _).symm)

/-- Keeping the numbers of the marked points. -/
theorem renumber_refl (T : Canon.DecoratedSurface r) : renumber T (Equiv.refl _) = T :=
  otherSurface_eq rfl rfl rfl rfl (ContinuousMap.id _) (fun _ => rfl) (fun _ h => h) rfl

/-- A surface that is renumbered can be renumbered back. -/
theorem exists_eq_renumber {T U : Canon.DecoratedSurface r} {k : ℕ} {σ : Fin k ≃ Fin T.numPoints}
    (h : U = renumber T σ) : ∃ (l : ℕ) (τ : Fin l ≃ Fin U.numPoints), T = renumber U τ := by
  subst h
  exact ⟨_, σ.symm, by rw [renumber_renumber, Equiv.symm_trans_self, renumber_refl]⟩

/-- **The official data determine the surface up to the order of its marked points.** -/
theorem data_eq_data_iff (T T' : Canon.DecoratedSurface r) :
    data T = data T' ↔ ∃ (k : ℕ) (σ : Fin k ≃ Fin T.numPoints), T' = renumber T σ := by
  constructor
  · intro h
    obtain ⟨l, τ, hτ⟩ := exists_eq_renumber (toOther_ofOther T')
    have hU : (ofOther T').toOther = renumber T (order T) :=
      (congrArg (fun D : CGP.DecoratedSurface r => D.toOther) (injective_officialData h).symm).trans
        (toOther_ofOther T)
    generalize (ofOther T').toOther = U at hU τ hτ
    subst hU
    exact ⟨l, τ.trans (order T), hτ.trans (renumber_renumber T _ τ)⟩
  · rintro ⟨k, σ, rfl⟩
    exact congrArg officialData (ofOther_renumber T σ).symm

end Published2.Links.DecoratedSurface
