/-
Trivialisations of the Serre automorphism of an algebra and symmetric Frobenius forms.
-/
import Canon.CobordismGeneral.Algebras.Proofs.DualBasisAdjoint
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.SerreForm
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.StandardDual

/-!
# Trivialisations of the Serre automorphism and Frobenius forms

Let `A` be an algebra with its opposite algebra as dual, and let `R` be a right adjoint of the
evaluation. The functional `s ↦ ⟨s⟩` on the Serre composite identifies the composite with the dual
module of `A`, by `s ↦ (a ↦ ⟨a · s⟩)`. Hence the linear form of a trivialisation is non-degenerate,
and every symmetric Frobenius form is the form of a trivialisation.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.serreDual adj`: the bilinear map `(s, a) ↦ ⟨a · s⟩`.
* `FurtherTheorems.FrobeniusTheories.trivOfForm`: the trivialisation given by a symmetric Frobenius
  form.

## Main statements

* `FurtherTheorems.FrobeniusTheories.serreDual_bijective`
* `FurtherTheorems.FrobeniusTheories.trivForm_bijective`,
  `FurtherTheorems.FrobeniusTheories.trivForm_trivOfForm`
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open CobordismGeneral.Algebras
open scoped TensorProduct

noncomputable section

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

section
variable {A' : Alg2.{u} k} {R : of k k ⟶ tensorObj A A'} {E : tensorObj A A' ⟶ of k k}

/-- The bilinear map `(s, a) ↦ ⟨a · s⟩` on the Serre composite and `A`. -/
def serreDual (adj : E ⊣ R) : (serreComposite R E).carrier →ₗ[k] A.carrier →ₗ[k] k :=
  ((serreComposite R E).str.lsmul.toLinearMap.flip).compr₂ (serreForm adj)

theorem serreDual_apply (adj : E ⊣ R) (s : (serreComposite R E).carrier) (a : A.carrier) :
    serreDual adj s a = serreForm adj ((serreComposite R E).str.lsmul a s) :=
  rfl

theorem serreDual_lsmul (adj : E ⊣ R) (s : (serreComposite R E).carrier) (a b : A.carrier) :
    serreDual adj ((serreComposite R E).str.lsmul b s) a = serreDual adj s (a * b) := by
  rw [serreDual_apply, serreDual_apply, SemilinearIso.lsmul_mul]

theorem serreDual_rsmul (adj : E ⊣ R) (s : (serreComposite R E).carrier) (a b : A.carrier) :
    serreDual adj ((serreComposite R E).str.rsmul (op b) s) a = serreDual adj s (b * a) := by
  rw [serreDual_apply, serreDual_apply, SemilinearIso.lsmul_mul,
    (serreComposite R E).str.lsmul_rsmul, serreForm_lsmul]

end

variable (A) in
/-- The element `1` of the evaluation. -/
def evOne : (stdEv A).carrier :=
  (1 : A.carrier)

theorem lsmul_evOne (a b : A.carrier) :
    (stdEv A).str.lsmul (a ⊗ₜ[k] op b) (evOne A) = (a * b : A.carrier) := by
  show a * (1 * b) = a * b
  rw [one_mul]

variable {R : of k k ⟶ tensorObj A (opAlg A)}

theorem serreElt_eq_one (r : R.carrier) (x : A.carrier) :
    (serreElt r x : (serreComposite R (stdEv A)).carrier) =
      serreElt (R.str.rsmul (op ((1 : A.carrier) ⊗ₜ[k] op x)) r) (evOne A) := by
  rw [serreElt_rsmul_right, lsmul_evOne, one_mul]

theorem serreDual_evOne (P : AdjointPairing (stdEv A) R) (r : R.carrier) (a : A.carrier) :
    serreDual P.adjunction (serreElt r (evOne A)) a = P.pair r a := by
  rw [serreDual_apply, lsmul_serreElt, serreForm_serreElt]
  exact congrArg (P.pair r) ((lsmul_evOne a 1).trans (mul_one a))

theorem exists_serreElt_evOne (s : (serreComposite R (stdEv A)).carrier) :
    ∃ r : R.carrier, serreElt r (evOne A) = s := by
  let W : Submodule k (serreComposite R (stdEv A)).carrier :=
    LinearMap.range ((serreBilin R (stdEv A)).flip (evOne A))
  have h : W.mkQ = 0 := serreElt_ext fun r x => by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_, (serreElt_eq_one r x).symm⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (LinearMap.congr_fun h s)

/-- The ground ring acts by scalars on a bimodule over it. -/
theorem lsmul_scalar {X : Alg2.{u} k} (M : of k k ⟶ X) (c : k) (m : M.carrier) :
    M.str.lsmul c m = c • m :=
  LinearMap.congr_fun (M.str.lsmul.commutes c) m

/-- Over the standard dual the Serre composite is the dual module of the algebra. -/
theorem serreDual_bijective (P : AdjointPairing (stdEv A) R) :
    Function.Bijective (serreDual P.adjunction) := by
  let κ : R.carrier →ₗ[k] A.carrier →ₗ[k] k := P.pair
  let x : Fin P.r → A.carrier := P.x
  have hx : ∀ a : A.carrier, ∑ i, κ (P.y i) a • x i = a := P.sum_rsmul
  have hy : ∀ r, ∑ i, κ r (x i) • P.y i = r := fun r =>
    (Finset.sum_congr rfl fun i _ => (lsmul_scalar R _ _).symm).trans (P.sum_lsmul r)
  have hκ : ∀ r a, serreDual P.adjunction (serreElt r (evOne A)) a = κ r a := serreDual_evOne P
  refine ⟨(injective_iff_map_eq_zero _).2 fun s h => ?_, fun f => ?_⟩
  · obtain ⟨r, rfl⟩ := exists_serreElt_evOne s
    have hr : r = 0 := by
      rw [← hy r]
      exact Finset.sum_eq_zero fun i _ => by rw [← hκ, h, LinearMap.zero_apply, zero_smul]
    rw [hr, ← serreBilin_apply, map_zero, LinearMap.zero_apply]
  · refine ⟨serreElt (∑ i, f (x i) • P.y i) (evOne A), LinearMap.ext fun a => ?_⟩
    rw [hκ, map_sum, LinearMap.sum_apply]
    conv_rhs => rw [← hx a, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The form of a trivialisation `t` at a product: `⟨a · t⁻¹ b⟩`. -/
theorem trivForm_mul {A' : Alg2.{u} k} {R : of k k ⟶ tensorObj A A'} {E : tensorObj A A' ⟶ of k k}
    (adj : E ⊣ R) (t : serreComposite R E ≅ 𝟙 A) (a b : A.carrier) :
    trivForm adj t (a * b) = serreDual adj (t.inv b) a :=
  congrArg (serreForm adj) (map_lsmul t.inv a b)

/-- The form of a trivialisation over the standard dual identifies the algebra with its dual. -/
theorem trivForm_bijective (P : AdjointPairing (stdEv A) R)
    (t : serreComposite R (stdEv A) ≅ 𝟙 A) :
    Function.Bijective ((LinearMap.mul k A.carrier).compr₂ (trivForm P.adjunction t)) := by
  have h : ⇑((LinearMap.mul k A.carrier).compr₂ (trivForm P.adjunction t)) =
      ⇑(serreDual P.adjunction) ∘ fun b : A.carrier => t.inv b := funext fun b =>
    LinearMap.ext fun a => (trivForm_mul_comm P.adjunction t b a).trans
      (trivForm_mul P.adjunction t a b)
  rw [h]
  refine (serreDual_bijective P).comp ⟨fun a b hab => ?_, fun s => ⟨t.hom s, hom_inv_apply t s⟩⟩
  have := congrArg t.hom hab
  rwa [inv_hom_apply, inv_hom_apply] at this

section Triv

variable (P : AdjointPairing (stdEv A) R) {l : A.carrier →ₗ[k] k}
  (hl : Function.Bijective ((LinearMap.mul k A.carrier).compr₂ l))
  (hs : ∀ x y : A.carrier, l (x * y) = l (y * x))

/-- The bijection `T` from the Serre composite to the algebra with `l (T s * a) = ⟨a · s⟩`. -/
def trivEquiv : (serreComposite R (stdEv A)).carrier ≃ₗ[k] A.carrier :=
  (LinearEquiv.ofBijective _ (serreDual_bijective P)).trans (LinearEquiv.ofBijective _ hl).symm

theorem apply_trivEquiv_mul (s : (serreComposite R (stdEv A)).carrier) (a : A.carrier) :
    l (trivEquiv P hl s * a) = serreDual P.adjunction s a :=
  LinearMap.congr_fun ((LinearEquiv.ofBijective _ hl).apply_symm_apply
    (LinearEquiv.ofBijective _ (serreDual_bijective P) s)) a

include hl in
theorem eq_of_form_mul {a b : A.carrier} (h : ∀ c, l (a * c) = l (b * c)) : a = b :=
  hl.1 (LinearMap.ext h)

/-- The trivialisation of the Serre composite given by a symmetric Frobenius form. -/
def trivOfForm : serreComposite R (stdEv A) ≅ 𝟙 A :=
  BimoduleCat.isoMk (M := serreComposite R (stdEv A)) (N := 𝟙 A) (trivEquiv P hl)
    ⟨fun b s => eq_of_form_mul hl fun a => by
      show l (trivEquiv P hl _ * a) = l (b * trivEquiv P hl s * a)
      rw [apply_trivEquiv_mul, serreDual_lsmul, ← apply_trivEquiv_mul P hl, mul_assoc, hs b,
        mul_assoc],
    fun b s => eq_of_form_mul hl fun a => by
      show l (trivEquiv P hl ((serreComposite R (stdEv A)).str.rsmul (op b.unop) s) * a) =
        l (trivEquiv P hl s * b.unop * a)
      rw [apply_trivEquiv_mul, serreDual_rsmul, ← apply_trivEquiv_mul P hl, mul_assoc]⟩

theorem trivForm_trivOfForm : trivForm P.adjunction (trivOfForm P hl hs) = l :=
  LinearMap.ext fun a => by
    obtain ⟨s, rfl⟩ := (trivEquiv P hl).surjective a
    refine (trivForm_apply P.adjunction (trivOfForm P hl hs) s).trans ?_
    rw [← mul_one (trivEquiv P hl s), apply_trivEquiv_mul, serreDual_apply, SemilinearIso.lsmul_one]

end Triv

end FurtherTheorems.FrobeniusTheories
