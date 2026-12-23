/-
First order deformations of an affine torsor with a connection.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections

/-!
# Lifts of an affine torsor with a connection

Let `q : E → T₀` be a map of affine torsors over a square-zero surjection of the bases and `δ` a
connection on `E` over a connection `δ₀` on `T₀`.  Every lift of `(T₀, δ₀)` is `(E, δ + ω)` for an
adjoint form `ω` with values in the kernel of `q`, and two of these are isomorphic over `T₀`
exactly when the forms differ by the derivative of a form.  So the lifts are the cokernel of the
derivative, naturally in maps of torsors.

## Main results

* `HopfAlgebra.AffineTorsor.IsConnectionOver.exists_form_lift`: every lift is given by a form.
* `HopfAlgebra.AffineTorsor.IsConnectionOver.exists_hom_iff`: isomorphisms of the lifts of forms.
* `HopfAlgebra.AffineTorsor.Hom.IsRestriction.extend`: naturality.
* `HopfAlgebra.AffineTorsor.exists_row_of_form`, `HopfAlgebra.AffineTorsor.exists_form_of_row`:
  forms with values in a kernel as adjoint rows in it.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (PointDerivation adjointCoact antipode)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' B₂ B₂' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B₂] [Algebra k B₂] [CommRing B₂']
  [Algebra k B₂']

/-- Changing a connection by a form gives a connection. -/
theorem IsConnectionOver.add_form {T : AffineTorsor k H B} {D : Derivation k B B}
    {δ : Derivation k T.A T.A} (h : T.IsConnectionOver D δ) {I : Ideal T.A}
    (ω : adjointForms T.coaction I) : T.IsConnectionOver D (δ + formDerivation ω) where
  isEquivariant := LinearMap.ext fun a ↦ by
    show ((δ + formDerivation ω).toLinearMap).rTensor H (T.coaction.coact a) =
      T.coaction.coact (δ a + formDerivation ω a)
    rw [map_add, show T.coaction.coact (δ a) = _ from (h.isEquivariant.apply a).symm,
      show T.coaction.coact (formDerivation ω a) = _ from
        ((isEquivariant_formDerivation ω).apply a).symm,
      show (δ + formDerivation ω).toLinearMap =
        δ.toLinearMap + (formDerivation ω).toLinearMap from rfl, LinearMap.rTensor_add]
    rfl
  apply_algebraMap b := by
    rw [Derivation.add_apply, h.apply_algebraMap, formDerivation_algebraMap, add_zero]

section Transport

variable {T T' : AffineTorsor k H B}

/-- A connection is carried back along a map over the identity. -/
theorem IsConnectionOver.exists_transport {D : Derivation k B B} {δ' : Derivation k T'.A T'.A}
    (h : T'.IsConnectionOver D δ') (f : Hom (AlgHom.id k B) T T') :
    ∃ δ : Derivation k T.A T.A, T.IsConnectionOver D δ ∧ f.IsRestriction 1 δ δ' := by
  have hid : ∀ b, AlgHom.id k B b = b := fun _ ↦ rfl
  obtain ⟨δ, h₁, h₂, h₃⟩ := (f.inv hid).exists_derivation δ' h.isEquivariant h.apply_algebraMap D
    (e := 1) fun b ↦ by simp
  refine ⟨δ, ⟨h₁, h₂⟩, fun a ↦ ?_⟩
  have ha := h₃ (f.toAlgHom a)
  rw [f.inv_apply_apply hid, map_one, one_mul] at ha
  rw [ha, f.apply_inv_apply hid, map_one, one_mul]

end Transport

namespace Hom

variable {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}

/-- A form with values in the kernel does not change the derivation downstairs. -/
theorem IsRestriction.add_form {q : Hom ψ T T'} {e : B'} {δ : Derivation k T.A T.A}
    {δ' : Derivation k T'.A T'.A} (h : q.IsRestriction e δ δ')
    (ω : adjointForms T.coaction q.ker) : q.IsRestriction e (δ + formDerivation ω) δ' := fun a ↦ by
  rw [Derivation.add_apply, map_add, h a,
    show q.toAlgHom (formDerivation ω a) = 0 from formDerivation_apply_mem ω a, add_zero]

/-- A connection over another with the unit as factor preserves the kernel. -/
theorem IsRestriction.apply_mem_ker {q : Hom ψ T T'} {δ : Derivation k T.A T.A}
    {δ' : Derivation k T'.A T'.A} (h : q.IsRestriction 1 δ δ') : ∀ i ∈ q.ker, δ i ∈ q.ker :=
  fun i hi ↦ by
    have := h i
    rw [map_one, one_mul, show q.toAlgHom i = 0 from hi, map_zero] at this
    exact this.symm

/-- **Naturality of lifts**: if restrictions with one factor lie over an isomorphism `f` of the
sources and `f'` is the induced map of the targets, then `f'` carries the restricted connection to
the restricted one. -/
theorem IsRestriction.extend {E E' : AffineTorsor k H B} {E₂ E₂' : AffineTorsor k H B'}
    {g : Hom ψ E E₂} {g' : Hom ψ E' E₂'} {f : Hom (AlgHom.id k B) E E'}
    {f' : Hom (AlgHom.id k B') E₂ E₂'}
    (hcomm : ∀ a, f'.toAlgHom (g.toAlgHom a) = g'.toAlgHom (f.toAlgHom a))
    {D₂ : Derivation k B' B'} {e : B'} {δ : Derivation k E.A E.A} {δ' : Derivation k E'.A E'.A}
    {δ₂ : Derivation k E₂.A E₂.A} {δ₂' : Derivation k E₂'.A E₂'.A}
    (h₂ : E₂.IsConnectionOver D₂ δ₂) (h₂' : E₂'.IsConnectionOver D₂ δ₂')
    (hg : g.IsRestriction e δ δ₂) (hg' : g'.IsRestriction e δ' δ₂')
    (hf : f.IsRestriction 1 δ δ') : f'.IsRestriction 1 δ₂ δ₂' := fun z ↦ by
  induction z using g.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | mul b a =>
    have h₁ : δ₂' (f'.toAlgHom (g.toAlgHom a)) = f'.toAlgHom (δ₂ (g.toAlgHom a)) := by
      have hfa := hf a
      rw [map_one, one_mul] at hfa
      rw [hcomm, hg', hg, map_mul, f'.map_algebraMap, hcomm, hfa]
      rfl
    simp only [map_one, one_mul, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      f'.map_algebraMap, AlgHom.id_apply, h₂'.apply_algebraMap, h₂.apply_algebraMap, h₁]

end Hom

variable {π : B' →ₐ[k] B} {E : AffineTorsor k H B'} {T₀ : AffineTorsor k H B} {q : Hom π E T₀}
  {D' : Derivation k B' B'} {δ : Derivation k E.A E.A} {δ₀ : Derivation k T₀.A T₀.A}

/-- **Every lift of a torsor with connection is given by a form.** -/
theorem IsConnectionOver.exists_form_lift [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (hπ : Function.Surjective π)
    (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) (h : E.IsConnectionOver D' δ)
    (hq : q.IsRestriction 1 δ δ₀) {E' : AffineTorsor k H B'} (q' : Hom π E' T₀)
    {δ' : Derivation k E'.A E'.A} (h' : E'.IsConnectionOver D' δ')
    (hq' : q'.IsRestriction 1 δ' δ₀) :
    ∃ (ω : adjointForms E.coaction q.ker) (f : Hom (AlgHom.id k B') E E'),
      (∀ a, q'.toAlgHom (f.toAlgHom a) = q.toAlgHom a) ∧
        f.IsRestriction 1 (δ + formDerivation ω) δ' := by
  obtain ⟨f, hf⟩ := q'.exists_lift hμ hπ hsq (χ := AlgHom.id k B') (fun _ ↦ rfl) q
  obtain ⟨δ'', h'', hf''⟩ := h'.exists_transport f
  have hmem : ∀ a, δ'' a - δ a ∈ q.ker := fun a ↦ (RingHom.sub_mem_ker_iff _).2 <| by
    have e₁ : δ₀ (q'.toAlgHom (f.toAlgHom a)) = q'.toAlgHom (δ' (f.toAlgHom a)) := by
      simpa using hq' (f.toAlgHom a)
    have e₂ : δ' (f.toAlgHom a) = f.toAlgHom (δ'' a) := by simpa using hf'' a
    have e₃ : δ₀ (q.toAlgHom a) = q.toAlgHom (δ a) := by simpa using hq a
    rw [hf, e₂, hf, e₃] at e₁
    exact e₁.symm
  obtain ⟨ω, hω, -⟩ := existsUnique_formDerivation_add (q.ker_sq_eq_bot hπ hsq) h.isEquivariant
    h''.isEquivariant (fun b ↦ (h''.apply_algebraMap b).trans (h.apply_algebraMap b).symm) hmem
  exact ⟨ω, f, hf, hω.symm ▸ hf''⟩

/-- **Two lifts of forms are isomorphic over the torsor exactly when the forms differ by a
derivative.** -/
theorem IsConnectionOver.exists_hom_iff (hπ : Function.Surjective π)
    (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) (h : E.IsConnectionOver D' δ)
    (hq : q.IsRestriction 1 δ δ₀) (ω ω' : adjointForms E.coaction q.ker) :
    (∃ f : Hom (AlgHom.id k B') E E, (∀ a, q.toAlgHom (f.toAlgHom a) = q.toAlgHom a) ∧
        f.IsRestriction 1 (δ + formDerivation ω) (δ + formDerivation ω')) ↔
      ω - ω' ∈ LinearMap.range (formDerivative h.isEquivariant hq.apply_mem_ker) := by
  have hI := q.ker_sq_eq_bot hπ hsq
  constructor
  · rintro ⟨f, hf, hr⟩
    obtain ⟨ε, rfl, -⟩ := (Hom.id E).existsUnique_twist hI f fun a ↦
      (RingHom.sub_mem_ker_iff _).2 (hf a)
    exact ⟨ε, ((twist_comm_iff hI h.isEquivariant hq.apply_mem_ker ω ω' ε).1
      fun a ↦ by simpa using hr a).symm⟩
  · rintro ⟨ε, hε⟩
    refine ⟨(Hom.id E).twist hI ε, fun a ↦ (RingHom.sub_mem_ker_iff _).1
      ((Hom.id E).twist_apply_sub_mem hI ε a), fun a ↦ ?_⟩
    rw [map_one, one_mul]
    exact (twist_comm_iff hI h.isEquivariant hq.apply_mem_ker ω ω' ε).2 hε.symm a

section Rows

variable {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  [Algebra.FiniteType k H] (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} (g : Hom ψ T T')

/-- A form with values in the kernel of a map is that of a row which the map kills. -/
theorem exists_row_of_form (ω : adjointForms T.coaction g.ker) :
    ∃ v : T.rows (fun i l ↦ antipode k (d l i)),
      T.rowDerivation hb v = formDerivation ω ∧ g.mapRows v = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : T.rows (fun i l ↦ antipode k (d l i)),
      T.isTorsor.adjointFormsEquivEquivariantRows b hb v =
        ⟨ω.1, ω.2.1, fun _ ↦ Submodule.mem_top, ω.2.2.2⟩ :=
    (T.isTorsor.adjointFormsEquivEquivariantRows b hb).surjective _
  have hv' : formOfRow b (v : Fin n → T.A) = ω.1 := congrArg Subtype.val hv
  refine ⟨v, Derivation.ext fun a ↦ ?_, ?_⟩
  · rw [rowDerivation_apply, formDerivation_apply, hv']
  · refine (T'.isTorsor.adjointFormsEquivEquivariantRows b hb).map_eq_zero_iff.1
      (Subtype.ext (LinearMap.ext fun f ↦ ?_))
    show formOfRow b (g.toAlgHom ∘ (v : Fin n → T.A)) f = 0
    rw [← comp_formOfRow, hv']
    exact ω.2.2.1 f

/-- A row that a map kills gives a form with values in its kernel. -/
theorem exists_form_of_row (v : T.rows (fun i l ↦ antipode k (d l i))) (hv : g.mapRows v = 0) :
    ∃ ω : adjointForms T.coaction g.ker, formDerivation ω = T.rowDerivation hb v := by
  have hω := (T.isTorsor.adjointFormsEquivEquivariantRows b hb v).2
  refine ⟨⟨formOfRow b (v : Fin n → T.A), hω.1, fun f ↦ ?_, hω.2.2⟩, Derivation.ext fun a ↦ rfl⟩
  show g.toAlgHom (formOfRow b (v : Fin n → T.A) f) = 0
  rw [show g.toAlgHom (formOfRow b (v : Fin n → T.A) f) =
    formOfRow b (g.toAlgHom ∘ (v : Fin n → T.A)) f from LinearMap.congr_fun (comp_formOfRow ..) f,
    show g.toAlgHom ∘ (v : Fin n → T.A) = 0 from congrArg Subtype.val hv, map_zero]
  rfl

include hb in
/-- Two lifts of rows are isomorphic over the torsor exactly when the rows differ by the
derivative of a form. -/
theorem IsConnectionOver.exists_hom_iff_row {π : B' →ₐ[k] B} {E : AffineTorsor k H B'}
    {T₀ : AffineTorsor k H B} {q : Hom π E T₀} {D' : Derivation k B' B'}
    {δ : Derivation k E.A E.A} {δ₀ : Derivation k T₀.A T₀.A} (hπ : Function.Surjective π)
    (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) (h : E.IsConnectionOver D' δ)
    (hq : q.IsRestriction 1 δ δ₀) {r r' : E.rows (fun i l ↦ antipode k (d l i))}
    (hr : q.mapRows r = 0) (hr' : q.mapRows r' = 0) :
    (∃ f : Hom (AlgHom.id k B') E E, (∀ a, q.toAlgHom (f.toAlgHom a) = q.toAlgHom a) ∧
        f.IsRestriction 1 (δ + E.rowDerivation hb r) (δ + E.rowDerivation hb r')) ↔
      ∃ ε, E.rowDerivation hb r = E.rowDerivation hb r' +
        formDerivation (formDerivative h.isEquivariant hq.apply_mem_ker ε) := by
  obtain ⟨ω, hω⟩ := exists_form_of_row hb q r hr
  obtain ⟨ω', hω'⟩ := exists_form_of_row hb q r' hr'
  rw [← hω, ← hω', h.exists_hom_iff hπ hsq hq]
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨ε, ?_⟩, fun ⟨ε, hε⟩ ↦ ⟨ε, ?_⟩⟩
  · rw [hε, map_sub formDerivation ω ω', add_sub_cancel]
  · refine Hom.twist_injective (q.ker_sq_eq_bot hπ hsq) (Hom.id E)
      (Hom.ext (AlgHom.ext fun a ↦ ?_))
    rw [id_twist_apply_eq, id_twist_apply_eq, map_sub formDerivation ω ω', hε, add_sub_cancel_left]

end Rows

end HopfAlgebra.AffineTorsor

end
