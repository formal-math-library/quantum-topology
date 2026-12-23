import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorSquare
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.Lifts

/-!
# Lifts of a torsor with connection by rows

Let `q : E → T₀` be a map of affine torsors over a square-zero surjection of the bases, under a
smooth group that need not be reductive, and `δ` a connection on `E` over one on `T₀`.  The rows
that `q` kills parametrise the lifts of `T₀` with its connection; two of them give isomorphic
lifts exactly when they differ by the derivative of a third, and the automorphisms are the rows
killed by `q` and by the derivative, composed by adding.

## Main definitions

* `LanglandsSpectral.rowsDerivative`: the derivation, entrywise on rows.
* `LanglandsSpectral.twistRow`: the automorphism of a row.

## Main results

* `HopfAlgebra.AffineTorsor.IsConnectionOver.exists_row_lift`.
* `HopfAlgebra.AffineTorsor.Hom.exists_twistRow_eq`, `HopfAlgebra.AffineTorsor.Hom.twistRow_add`.
* `HopfAlgebra.AffineTorsor.IsConnectionOver.isRestriction_twistRow_iff`.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (PointDerivation adjointCoact antipode)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n : ℕ}

section Derivative

variable {T : AffineTorsor k H B} {c : Fin n → Fin n → H} (δ : Derivation k T.A T.A)
  (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap)

/-- An equivariant derivation acts on rows entrywise. -/
def _root_.LanglandsSpectral.rowsDerivative : T.rows c →ₗ[k] T.rows c where
  toFun v := ⟨fun i ↦ δ ((v : Fin n → T.A) i), (mem_equivariantRows _ _).2 fun j ↦ by
    have h := (mem_equivariantRows _ _).1 v.2 j
    rw [show T.coaction.coact (δ ((v : Fin n → T.A) j)) = _ from (hδ.apply _).symm, h, map_sum]
    simp⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add δ _ _)
  map_smul' a _ := Subtype.ext (funext fun _ ↦ Derivation.map_smul δ a _)

open LanglandsSpectral (rowsDerivative)

/-- The entries of the derivative of a row. -/
@[simp]
theorem rowsDerivative_apply (v : T.rows c) (i : Fin n) :
    (rowsDerivative δ hδ v : Fin n → T.A) i = δ ((v : Fin n → T.A) i) :=
  rfl

/-- The derivative is natural in maps that intertwine the derivations up to a factor. -/
theorem Hom.mapRows_rowsDerivative {ψ : B →ₐ[k] B'} {T' : AffineTorsor k H B'}
    {δ' : Derivation k T'.A T'.A} (hδ' : T'.coaction.IsEquivariant T'.coaction δ'.toLinearMap)
    {f : Hom ψ T T'} {e : B'} (hf : f.IsRestriction e δ δ') (v : T.rows c) :
    rowsDerivative δ' hδ' (f.mapRows v) = e • f.mapRows (rowsDerivative δ hδ v) :=
  Subtype.ext (funext fun i ↦ (hf ((v : Fin n → T.A) i)).trans (Algebra.smul_def _ _).symm)

end Derivative

variable [Algebra.FiniteType k H] {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- A row is determined by its derivation. -/
theorem rowDerivation_injective (T : AffineTorsor k H B) :
    Function.Injective (T.rowDerivation hb) := fun v w h ↦ by
  have h₀ : T.IsConnectionOver (0 : Derivation k B B) (0 : Derivation k T.A T.A) :=
    ⟨LinearMap.ext fun a ↦ by simp,
      fun b ↦ by simp⟩
  obtain ⟨u, -, hu⟩ := h₀.existsUnique_row hb (h₀.add_row hb v)
  exact (hu v rfl).trans (hu w (congrArg ((0 : Derivation k T.A T.A) + ·) h)).symm

variable {π : B' →ₐ[k] B} {E : AffineTorsor k H B'} {T₀ : AffineTorsor k H B} (q : Hom π E T₀)

/-- A row is killed when its derivation vanishes downstairs. -/
theorem Hom.mapRows_eq_zero_of_rowDerivation (hπ : Function.Surjective π)
    {v : E.rows (fun i l ↦ antipode k (d l i))}
    (h : ∀ a, q.toAlgHom (E.rowDerivation hb v a) = 0) : q.mapRows v = 0 :=
  rowDerivation_injective hb T₀ (Derivation.ext fun z ↦ by
    obtain ⟨a, rfl⟩ := q.surjective hπ z
    rw [← q.apply_rowDerivation, h, map_zero, Derivation.zero_apply])

/-- The derivation of a killed row has values in the kernel. -/
theorem Hom.apply_rowDerivation_eq_zero {v : E.rows (fun i l ↦ antipode k (d l i))}
    (hv : q.mapRows v = 0) (a : E.A) : q.toAlgHom (E.rowDerivation hb v a) = 0 := by
  rw [q.apply_rowDerivation, hv, map_zero, Derivation.zero_apply]

variable (hI : q.ker ^ 2 = ⊥) (v : E.rows (fun i l ↦ antipode k (d l i)))

/-- The automorphism of a row in the kernel of a map. -/
def _root_.LanglandsSpectral.twistRow (hv : q.mapRows v = 0) : Hom (AlgHom.id k B') E E :=
  (Hom.id E).twist hI (exists_form_of_row hb q v hv).choose

open LanglandsSpectral (rowsDerivative twistRow)

/-- The values of the automorphism of a row. -/
theorem Hom.twistRow_apply (hv : q.mapRows v = 0) (a : E.A) :
    (twistRow hb q hI v hv).toAlgHom a = a + E.rowDerivation hb v a := by
  rw [twistRow, id_twist_apply_eq, (exists_form_of_row hb q v hv).choose_spec]

variable {v}

include hI in
/-- The automorphisms of rows compose by adding the rows. -/
theorem Hom.twistRow_add {w : E.rows (fun i l ↦ antipode k (d l i))} (hv : q.mapRows v = 0)
    (hw : q.mapRows w = 0) (a : E.A) :
    (twistRow hb q hI w hw).toAlgHom ((twistRow hb q hI v hv).toAlgHom a) =
      (twistRow hb q hI (v + w) (by rw [map_add, hv, hw, add_zero])).toAlgHom a := by
  obtain ⟨ω, hω⟩ := exists_form_of_row hb q v hv
  obtain ⟨ε, hε⟩ := exists_form_of_row hb q w hw
  rw [Hom.twistRow_apply, Hom.twistRow_apply, Hom.twistRow_apply, map_add, map_add, ← hω, ← hε,
    formDerivation_formDerivation hI, Derivation.add_apply]
  abel

/-- Automorphisms of rows preserve the map. -/
theorem Hom.apply_twistRow (hv : q.mapRows v = 0) (a : E.A) :
    q.toAlgHom ((twistRow hb q hI v hv).toAlgHom a) = q.toAlgHom a := by
  rw [Hom.twistRow_apply, map_add, q.apply_rowDerivation_eq_zero hb hv, add_zero]

include hI in
/-- **Every automorphism over the target is that of exactly one killed row.** -/
theorem Hom.exists_twistRow_eq (f : Hom (AlgHom.id k B') E E)
    (hf : ∀ a, q.toAlgHom (f.toAlgHom a) = q.toAlgHom a) :
    ∃ (w : E.rows (fun i l ↦ antipode k (d l i))) (hw : q.mapRows w = 0),
      twistRow hb q hI w hw = f := by
  obtain ⟨ε, rfl, -⟩ := (Hom.id E).existsUnique_twist hI f fun a ↦
    (RingHom.sub_mem_ker_iff _).2 (hf a)
  obtain ⟨w, hw, hw'⟩ := exists_row_of_form hb q ε
  refine ⟨w, hw', Hom.ext (AlgHom.ext fun a ↦ ?_)⟩
  rw [Hom.twistRow_apply, id_twist_apply_eq, hw]

/-- The automorphism of a row determines it. -/
theorem Hom.twistRow_injective {w : E.rows (fun i l ↦ antipode k (d l i))}
    (hv : q.mapRows v = 0) (hw : q.mapRows w = 0)
    (h : twistRow hb q hI v hv = twistRow hb q hI w hw) : v = w :=
  rowDerivation_injective hb E (Derivation.ext fun a ↦ add_left_cancel (a := a) (by
    rw [← q.twistRow_apply hb hI v hv, ← q.twistRow_apply hb hI w hw, h]))

variable {D' : Derivation k B' B'} {δ : Derivation k E.A E.A} {δ₀ : Derivation k T₀.A T₀.A}

/-- The bracket with a connection is the derivation of the derivative of the row. -/
theorem IsConnectionOver.apply_rowDerivation (h : E.IsConnectionOver D' δ)
    (v : E.rows (fun i l ↦ antipode k (d l i))) (a : E.A) :
    δ (E.rowDerivation hb v a) = E.rowDerivation hb v (δ a) +
      E.rowDerivation hb (rowsDerivative δ h.isEquivariant v) a := by
  refine (apply_formDerivation h.isEquivariant (fun i _ ↦ Submodule.mem_top)
    (E.isTorsor.adjointFormsEquivEquivariantRows b hb v) a).trans ?_
  refine congrArg (E.rowDerivation hb v (δ a) + ·) (congrArg (fun ω ↦ formDerivation ω a) ?_)
  refine Subtype.ext (LinearMap.ext fun f ↦ ?_)
  show δ (formOfRow b (v : Fin n → E.A) f) =
    formOfRow b (fun i ↦ δ ((v : Fin n → E.A) i)) f
  simp [formOfRow_apply, map_sum]

include hI in
/-- **Automorphisms of rows carry one changed connection to another** exactly when the changes
differ by the derivative. -/
theorem IsConnectionOver.isRestriction_twistRow_iff (h : E.IsConnectionOver D' δ)
    {r r' ε : E.rows (fun i l ↦ antipode k (d l i))}
    (hr : q.mapRows r = 0) (hr' : q.mapRows r' = 0) (hε : q.mapRows ε = 0) :
    (twistRow hb q hI ε hε).IsRestriction 1 (δ + E.rowDerivation hb r)
        (δ + E.rowDerivation hb r') ↔
      r = r' + rowsDerivative δ h.isEquivariant ε := by
  obtain ⟨ω, hω⟩ := exists_form_of_row hb q r' hr'
  obtain ⟨η, hη⟩ := exists_form_of_row hb q ε hε
  have hr₀ : ∀ a, E.rowDerivation hb r' (E.rowDerivation hb ε a) = 0 := fun a ↦ by
    rw [← hω, ← hη, formDerivation_formDerivation hI]
  obtain ⟨ρ, hρ⟩ := exists_form_of_row hb q r hr
  have hr₁ : ∀ a, E.rowDerivation hb ε (E.rowDerivation hb r a) = 0 := fun a ↦ by
    rw [← hρ, ← hη, formDerivation_formDerivation hI]
  have key : ∀ a, (δ + E.rowDerivation hb r') ((twistRow hb q hI ε hε).toAlgHom a) -
      (twistRow hb q hI ε hε).toAlgHom ((δ + E.rowDerivation hb r) a) =
        E.rowDerivation hb (r' + rowsDerivative δ h.isEquivariant ε) a -
          E.rowDerivation hb r a := fun a ↦ by
    simp only [Hom.twistRow_apply, Derivation.add_apply, map_add,
      h.apply_rowDerivation hb ε a, hr₀, hr₁]
    abel
  refine ⟨fun hf ↦ rowDerivation_injective hb E (Derivation.ext fun a ↦ ?_), fun e a ↦ ?_⟩
  · have := key a
    rw [hf a, map_one, one_mul, sub_self] at this
    exact (sub_eq_zero.1 this.symm).symm
  · rw [map_one, one_mul]
    refine sub_eq_zero.1 ?_
    rw [key, ← e, sub_self]

/-- Changing by a killed row does not change the derivation downstairs. -/
theorem Hom.IsRestriction.add_row {q : Hom π E T₀} (hq : q.IsRestriction 1 δ δ₀)
    {v : E.rows (fun i l ↦ antipode k (d l i))} (hv : q.mapRows v = 0) :
    q.IsRestriction 1 (δ + E.rowDerivation hb v) δ₀ := fun a ↦ by
  rw [Derivation.add_apply, map_add, q.apply_rowDerivation_eq_zero hb hv, add_zero]
  exact hq a

include hb in
/-- **Every lift of a torsor with connection is given by a killed row.** -/
theorem IsConnectionOver.exists_row_lift [Algebra.Smooth k H] (hπ : Function.Surjective π)
    (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) (h : E.IsConnectionOver D' δ)
    (hq : q.IsRestriction 1 δ δ₀) {E' : AffineTorsor k H B'} (q' : Hom π E' T₀)
    {δ' : Derivation k E'.A E'.A} (h' : E'.IsConnectionOver D' δ')
    (hq' : q'.IsRestriction 1 δ' δ₀) :
    ∃ (v : E.rows (fun i l ↦ antipode k (d l i))) (_ : q.mapRows v = 0)
      (f : Hom (AlgHom.id k B') E E'), (∀ a, q'.toAlgHom (f.toAlgHom a) = q.toAlgHom a) ∧
        f.IsRestriction 1 (δ + E.rowDerivation hb v) δ' := by
  obtain ⟨f, hf⟩ := Hom.exists_lift_of_smooth hπ ⟨2, hsq⟩ q' q
  replace hf : ∀ a, q'.toAlgHom (f.toAlgHom a) = q.toAlgHom a := DFunLike.congr_fun hf
  obtain ⟨δ'', h'', hf''⟩ := h'.exists_transport f
  obtain ⟨v, rfl, -⟩ := h.existsUnique_row hb h''
  refine ⟨v, q.mapRows_eq_zero_of_rowDerivation hb hπ fun a ↦ ?_, f, hf, hf''⟩
  have e₁ := hq' (f.toAlgHom a)
  have e₂ := congrArg q'.toAlgHom (hf'' a)
  have e₃ := hq a
  rw [map_one, one_mul] at e₁ e₂ e₃
  rw [hf] at e₁ e₂
  rw [e₂, e₃, Derivation.add_apply, map_add] at e₁
  exact add_left_cancel (a := q.toAlgHom (δ a)) (by rw [add_zero]; exact e₁.symm)

end HopfAlgebra.AffineTorsor

end
