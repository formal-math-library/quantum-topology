/-
The linear form of a trivialised Serre automorphism in the Morita bicategory.
-/
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.SerreElement
import Canon.Lemmas.Morita.Compatible
import Canon.Lemmas.Morita.Pairing
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The form of a trivialised Serre automorphism

Let `E : A ⊗ A' ⟶ k` be a bimodule with right adjoint `R`, and write `⟨r, e⟩` for the values of the
counit. The Serre composite `R ⊗_{A'} E` has the functional `(r, e) ↦ ⟨r, e⟩`, so that every
trivialisation of it gives a linear form on `A`. This form is symmetric, and the naturality 2-cell
of the Serre automorphisms at an equivalence `f` preserves the functionals. Hence, if `f` is
compatible with two trivialisations, the Morita context of `f` is compatible with the two forms.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.serreForm adj`: the functional on the Serre composite.
* `FurtherTheorems.FrobeniusTheories.trivForm adj t`: the linear form of a trivialisation `t`.

## Main statements

* `FurtherTheorems.FrobeniusTheories.trivForm_mul_comm`: the form is symmetric.
* `FurtherTheorems.FrobeniusTheories.trivForm_pairing`: compatible 1-cells preserve the forms.
-/

universe w v u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace FurtherTheorems.FrobeniusTheories

section Mate

variable {B : Type u} [Bicategory.{w, v} B] {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d}
  {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e}

/-- The mate of a 2-cell followed by the counit of the second adjunction is the 2-cell followed by
the counit of the first adjunction. -/
theorem mateEquiv_counit (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    Bicategory.mateEquiv adj₁ adj₂ α ▷ l₂ ≫ (α_ h r₂ l₂).hom ≫ h ◁ adj₂.counit ≫ (ρ_ h).hom =
      (α_ r₁ g l₂).hom ≫ r₁ ◁ α ≫ (α_ r₁ l₁ h).inv ≫ adj₁.counit ▷ h ≫ (λ_ h).hom := by
  have hα : adj₂.homEquiv₂.symm (adj₂.homEquiv₂ α) = α := Equiv.symm_apply_apply _ _
  rw [Adjunction.homEquiv₂_symm_apply] at hα
  rw [Bicategory.mateEquiv_apply, Adjunction.homEquiv₁_apply]
  generalize adj₂.homEquiv₂ α = γ at hα
  subst hα
  calc _ = (α_ _ _ _).hom ≫ r₁ ◁ γ ▷ l₂ ⊗≫ (adj₁.counit ▷ (h ≫ r₂ ≫ l₂) ≫
          𝟙 d ◁ h ◁ adj₂.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

end Mate

variable {k : Type u} [CommRing k]

/-- If `ρ : R ≫ G ≅ R'` is the mate of `ε : E ≅ G ≫ E'`, then
`⟨ρ (r ⊗ x), e⟩ = ⟨r, ε⁻¹ (x ⊗ e)⟩`. -/
theorem counit_of_mate {X Y : Alg2.{u} k} {G : X ⟶ Y} {E : X ⟶ of k k} {R : of k k ⟶ X}
    {E' : Y ⟶ of k k} {R' : of k k ⟶ Y} (adj : E ⊣ R) (adj' : E' ⊣ R') (ε : E ≅ G ≫ E')
    (ρ : R ≫ G ≅ R')
    (h : ρ.hom ≫ (λ_ R').inv = Bicategory.mateEquiv adj adj' (ε.inv ≫ (ρ_ E).inv))
    (r : R.carrier) (x : G.carrier) (e : E'.carrier) :
    adj'.counit (tmul R'.str E'.str (ρ.hom (tmul R.str G.str r x)) e) =
      adj.counit (tmul R.str E.str r (ε.inv (tmul G.str E'.str x e))) := by
  have key := mateEquiv_counit adj adj' (ε.inv ≫ (ρ_ E).inv)
  rw [← h] at key
  have h' := congrArg (fun a => a (tmul (R ≫ G).str E'.str (tmul R.str G.str r x) e)) key
  simp at h'
  exact h'

section Form

variable {A A' : Alg2.{u} k} {R : of k k ⟶ tensorObj A A'} {E : tensorObj A A' ⟶ of k k}

/-- The functional `(r, e) ↦ ⟨r, e⟩` on the Serre composite, for an adjunction `E ⊣ R`. -/
def serreForm (adj : E ⊣ R) : (serreComposite R E).carrier →ₗ[k] k :=
  serreLift ((tmul R.str E.str).compr₂ (BimoduleCat.Hom.toLinearMap adj.counit)) fun z r e => by
    show adj.counit (tmul R.str E.str _ e) = adj.counit (tmul R.str E.str r _)
    rw [tmul_rsmul]

theorem serreForm_serreElt (adj : E ⊣ R) (r : R.carrier) (e : E.carrier) :
    serreForm adj (serreElt r e) = adj.counit (tmul R.str E.str r e) :=
  serreLift_serreElt _ _ r e

theorem serreForm_lsmul (adj : E ⊣ R) (a : A.carrier) (s : (serreComposite R E).carrier) :
    serreForm adj ((serreComposite R E).str.lsmul a s) =
      serreForm adj ((serreComposite R E).str.rsmul (op a) s) := by
  refine LinearMap.congr_fun (f := serreForm adj ∘ₗ (serreComposite R E).str.lsmul a)
    (g := serreForm adj ∘ₗ (serreComposite R E).str.rsmul (op a)) (serreElt_ext fun r e => ?_) s
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lsmul_serreElt, rsmul_serreElt,
    serreForm_serreElt, serreForm_serreElt, tmul_rsmul]

/-- The linear form on `A` given by a trivialisation of the Serre composite. -/
def trivForm (adj : E ⊣ R) (t : serreComposite R E ≅ 𝟙 A) : A.carrier →ₗ[k] k :=
  serreForm adj ∘ₗ BimoduleCat.Hom.toLinearMap t.inv

theorem trivForm_apply (adj : E ⊣ R) (t : serreComposite R E ≅ 𝟙 A)
    (s : (serreComposite R E).carrier) : trivForm adj t (t.hom s) = serreForm adj s :=
  congrArg (serreForm adj) (hom_inv_apply t s)

/-- The form of a trivialisation is symmetric. -/
theorem trivForm_mul_comm (adj : E ⊣ R) (t : serreComposite R E ≅ 𝟙 A) (x y : A.carrier) :
    trivForm adj t (x * y) = trivForm adj t (y * x) := by
  have h₁ : t.inv (x * y : A.carrier) = (serreComposite R E).str.lsmul x (t.inv y) :=
    map_lsmul t.inv x y
  have h₂ : t.inv (y * x : A.carrier) = (serreComposite R E).str.rsmul (op x) (t.inv y) :=
    map_rsmul t.inv (op x) y
  show serreForm adj (t.inv (x * y : A.carrier)) = serreForm adj (t.inv (y * x : A.carrier))
  rw [h₁, h₂, serreForm_lsmul]

end Form

section Pairing

variable {A B A' B' : Alg2.{u} k} {R : of k k ⟶ tensorObj A A'} {E : tensorObj A A' ⟶ of k k}
  {R' : of k k ⟶ tensorObj B B'} {E' : tensorObj B B' ⟶ of k k} {g : A' ⟶ B'}

variable (c : Context A B)

theorem rsmul_triv_eq (ε : E ≅ tensorHom c.N g ≫ E') (ρ : R ≫ tensorHom c.N g ≅ R')
    (t : serreComposite R E ≅ 𝟙 A) (t' : serreComposite R' E' ≅ 𝟙 B)
    (hcomp : c.N ◁ t'.hom ≫ (ρ_ c.N).hom =
      (serreSquare (λ_ R' ≪≫ ρ.symm) (ε.symm ≪≫ (ρ_ E).symm)).hom ≫ t.hom ▷ c.N ≫ (λ_ c.N).hom)
    (n m : c.N.carrier) (p : g.carrier) (r : R.carrier) (e' : E'.carrier) :
    c.N.str.rsmul (op (t'.hom (serreElt (ρ.hom (tmul R.str (tensorHom c.N g).str r
        (m ⊗ₜ[k] p))) e'))) n =
      c.N.str.lsmul (t.hom (serreElt r (ε.inv (tmul (tensorHom c.N g).str E'.str
        (n ⊗ₜ[k] p) e')))) m := by
  have h := congrArg (fun φ => φ (tmul c.N.str (serreComposite R' E').str n
    (serreElt (ρ.hom (tmul R.str (tensorHom c.N g).str r (m ⊗ₜ[k] p))) e'))) hcomp
  simp only [comp₂_apply] at h
  rw [serreSquare_apply] at h
  exact h

theorem trivForm_pairing_aux (adj : E ⊣ R) (adj' : E' ⊣ R') (ε : E ≅ tensorHom c.N g ≫ E')
    (ρ : R ≫ tensorHom c.N g ≅ R')
    (hmate : ρ.hom ≫ (λ_ R').inv = Bicategory.mateEquiv adj adj' (ε.inv ≫ (ρ_ E).inv))
    (t : serreComposite R E ≅ 𝟙 A) (t' : serreComposite R' E' ≅ 𝟙 B)
    (hcomp : c.N ◁ t'.hom ≫ (ρ_ c.N).hom =
      (serreSquare (λ_ R' ≪≫ ρ.symm) (ε.symm ≪≫ (ρ_ E).symm)).hom ≫ t.hom ▷ c.N ≫ (λ_ c.N).hom)
    (m₀ : c.M.carrier) (n m : c.N.carrier) (p : g.carrier) (r : R.carrier) (e' : E'.carrier) :
    trivForm adj' t' (c.pairB m₀ (c.N.str.lsmul (t.hom (serreElt r (ε.inv
        (tmul (tensorHom c.N g).str E'.str (n ⊗ₜ[k] p) e')))) m)) =
      trivForm adj t (c.pairA m m₀ * t.hom (serreElt r (ε.inv
        (tmul (tensorHom c.N g).str E'.str (n ⊗ₜ[k] p) e')))) := by
  rw [← rsmul_triv_eq c ε ρ t t' hcomp, c.pairB_rsmul]
  have h₁ : c.pairB m₀ n * t'.hom (serreElt (ρ.hom (tmul R.str (tensorHom c.N g).str r
      (m ⊗ₜ[k] p))) e') = t'.hom ((serreComposite R' E').str.lsmul (c.pairB m₀ n)
        (serreElt (ρ.hom (tmul R.str (tensorHom c.N g).str r (m ⊗ₜ[k] p))) e')) :=
    (map_lsmul t'.hom _ _).symm
  have h₂ : c.pairA m m₀ * t.hom (serreElt r (ε.inv
      (tmul (tensorHom c.N g).str E'.str (n ⊗ₜ[k] p) e'))) =
      t.hom ((serreComposite R E).str.lsmul (c.pairA m m₀) (serreElt r (ε.inv
        (tmul (tensorHom c.N g).str E'.str (n ⊗ₜ[k] p) e')))) :=
    (map_lsmul t.hom _ _).symm
  rw [h₁, h₂, trivForm_apply, trivForm_apply, lsmul_serreElt, lsmul_serreElt, serreForm_serreElt,
    serreForm_serreElt, counit_of_mate adj adj' ε ρ hmate, ← map_lsmul, comp_lsmul_tmul,
    ← tmul_rsmul, tensorHom_rsmul_tmul, tensorHom_lsmul_tmul, op_one, map_one, map_one,
    Module.End.one_apply, c.lsmul_pairA]

/-- A 1-cell that is compatible with two trivialisations preserves their forms: the two pairings
of its Morita context have the same values under the forms. -/
theorem trivForm_pairing (adj : E ⊣ R) (adj' : E' ⊣ R') (ε : E ≅ tensorHom c.N g ≫ E')
    (ρ : R ≫ tensorHom c.N g ≅ R')
    (hmate : ρ.hom ≫ (λ_ R').inv = Bicategory.mateEquiv adj adj' (ε.inv ≫ (ρ_ E).inv))
    (t : serreComposite R E ≅ 𝟙 A) (t' : serreComposite R' E' ≅ 𝟙 B)
    (hcomp : c.N ◁ t'.hom ≫ (ρ_ c.N).hom =
      (serreSquare (λ_ R' ≪≫ ρ.symm) (ε.symm ≪≫ (ρ_ E).symm)).hom ≫ t.hom ▷ c.N ≫ (λ_ c.N).hom)
    (m₀ : c.M.carrier) (m : c.N.carrier) :
    trivForm adj' t' (c.pairB m₀ m) = trivForm adj t (c.pairA m m₀) := by
  have key : trivForm adj' t' ∘ₗ BimoduleCat.Hom.toLinearMap c.unit.inv ∘ₗ
        tmul c.M.str c.N.str m₀ ∘ₗ c.N.str.lsmul.toLinearMap.flip m ∘ₗ
          BimoduleCat.Hom.toLinearMap t.hom =
      trivForm adj t ∘ₗ LinearMap.mulLeft k (c.pairA m m₀) ∘ₗ
        BimoduleCat.Hom.toLinearMap t.hom := serreElt_ext fun r e => by
    obtain ⟨z, rfl⟩ : ∃ z, ε.inv z = e := ⟨ε.hom e, hom_inv_apply ε e⟩
    refine LinearMap.congr_fun
      (f := (trivForm adj' t' ∘ₗ BimoduleCat.Hom.toLinearMap c.unit.inv ∘ₗ
        tmul c.M.str c.N.str m₀ ∘ₗ c.N.str.lsmul.toLinearMap.flip m ∘ₗ
          BimoduleCat.Hom.toLinearMap t.hom) ∘ₗ serreBilin R E r ∘ₗ
            BimoduleCat.Hom.toLinearMap ε.inv)
      (g := (trivForm adj t ∘ₗ LinearMap.mulLeft k (c.pairA m m₀) ∘ₗ
        BimoduleCat.Hom.toLinearMap t.hom) ∘ₗ serreBilin R E r ∘ₗ
            BimoduleCat.Hom.toLinearMap ε.inv)
      (Tensor.ext (TensorProduct.ext' fun n p => LinearMap.ext fun e' => ?_)) z
    exact trivForm_pairing_aux c adj adj' ε ρ hmate t t' hcomp m₀ n m p r e'
  have h₁ : trivForm adj' t' (c.pairB m₀ (c.N.str.lsmul (t.hom (t.inv (1 : A.carrier))) m)) =
      trivForm adj t (c.pairA m m₀ * t.hom (t.inv (1 : A.carrier))) :=
    LinearMap.congr_fun key (t.inv (1 : A.carrier))
  rw [inv_hom_apply] at h₁
  have h₂ : c.N.str.lsmul (1 : A.carrier) m = m := SemilinearIso.lsmul_one c.N m
  have h₃ : c.pairA m m₀ * (1 : A.carrier) = c.pairA m m₀ := mul_one _
  exact (congrArg (fun x => trivForm adj' t' (c.pairB m₀ x)) h₂).symm.trans
    (h₁.trans (congrArg (trivForm adj t) h₃))

end Pairing

end FurtherTheorems.FrobeniusTheories
