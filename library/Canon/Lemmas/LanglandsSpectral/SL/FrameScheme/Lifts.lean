import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Functions
import Mathlib.RingTheory.FinitePresentation

/-!
# Members as open parts of the functions on the framed families

Maps out of the functions that invert the function of a member come from unique maps out of the
member, so a function on the member cuts out a finitely presented open part.

See more: Faltings, *Stable G-bundles and projective connections*, §1.

## Main results

* `LanglandsSpectral.GramAtlas.existsUnique_lift`: maps out of a member.
* `LanglandsSpectral.GramAtlas.finitePresentation_away`: the open parts are finitely presented.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace LanglandsSpectral

open Algebra

variable {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A lift to a localisation restricts to the map lifted. -/
theorem liftAlgHom_comp_toAlgHom {S P : Type u} [CommRing S] [Algebra A S] [Algebra k S]
    [IsScalarTower k A S] [CommRing P] [Algebra k P] (g : A) [IsLocalization.Away g S]
    {f : A →ₐ[k] P} (hu : IsUnit (f g)) :
    (IsLocalization.Away.liftAlgHom g hu : S →ₐ[k] P).comp (IsScalarTower.toAlgHom k A S) = f :=
  AlgHom.ext fun y ↦ by
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, IsLocalization.Away.liftAlgHom_apply]
    exact IsLocalization.Away.lift_eq g hu y

/-- A map inverting `g` which is bijective up to powers of `g` is the localisation at `g`: maps
inverting `g` come from unique maps out of its target. -/
theorem existsUnique_lift_of_pow (p : A →ₐ[k] B) (g : A) (hg : IsUnit (p g))
    (hsurj : ∀ b, ∃ (N : ℕ) (x : A), p x = p g ^ N * b)
    (hinj : ∀ x, p x = 0 → ∃ M : ℕ, g ^ M * x = 0) {S : Type u} [CommRing S] [Algebra k S]
    (f : A →ₐ[k] S) (hu : IsUnit (f g)) : ∃! ψ : B →ₐ[k] S, ψ.comp p = f := by
  let : Algebra A B := p.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algHom p
  have : IsLocalization.Away g B := IsLocalization.Away.mk g hg
    (fun b ↦ by
      obtain ⟨N, x, hx⟩ := hsurj b
      exact ⟨N, x, (mul_comm _ _).trans hx.symm⟩)
    fun x y hxy ↦ by
      obtain ⟨M, hM⟩ := hinj (x - y) ((map_sub p x y).trans (sub_eq_zero.2 hxy))
      exact ⟨M, sub_eq_zero.1 ((mul_sub _ _ _).symm.trans hM)⟩
  let ψ : B →ₐ[k] S := IsLocalization.Away.liftAlgHom g hu
  have hp : p = IsScalarTower.toAlgHom k A B := AlgHom.ext fun _ ↦ rfl
  refine ⟨ψ, ?_, fun ψ' hψ' ↦ IsLocalization.algHom_ext (Submonoid.powers g) ?_⟩
  · rw [hp]
    exact liftAlgHom_comp_toAlgHom g hu
  · show ψ'.comp (IsScalarTower.toAlgHom k A B) = ψ.comp (IsScalarTower.toAlgHom k A B)
    rw [liftAlgHom_comp_toAlgHom g hu, ← hp]
    exact hψ' 

/-- If `B` is `A` with `g` inverted, then inverting `g * x` in `A` inverts in `B` what `x` is a
unit multiple of. -/
theorem finitePresentation_away_of_lift [Algebra.FinitePresentation k B] (p : A →ₐ[k] B) (g x : A)
    (hg : IsUnit (p g))
    (hlift : ∀ (S : Type u) [CommRing S] [Algebra k S] (f : A →ₐ[k] S), IsUnit (f g) →
      ∃! ψ : B →ₐ[k] S, ψ.comp p = f) {u g' : B} (hu : IsUnit u) (hx : p x = u * g') :
    Algebra.FinitePresentation k (Localization.Away (g * x)) := by
  let q : B →ₐ[k] Localization.Away g' := IsScalarTower.toAlgHom k _ _
  let q' : A →ₐ[k] Localization.Away (g * x) := IsScalarTower.toAlgHom k _ _
  have hF : IsUnit (q (p (g * x))) := by
    rw [map_mul, hx, map_mul, map_mul]
    exact (hg.map q).mul ((hu.map q).mul (IsLocalization.Away.algebraMap_isUnit g'))
  have hq' : IsUnit (q' g * q' x) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (g * x)
  obtain ⟨hgu, hxu⟩ := IsUnit.mul_iff.1 hq'
  obtain ⟨ψ, hψ, -⟩ := hlift _ q' hgu
  have hg' : IsUnit (ψ g') := by
    rw [← hψ, AlgHom.comp_apply, hx, map_mul] at hxu
    exact (IsUnit.mul_iff.1 hxu).2
  let e : Localization.Away (g * x) →ₐ[k] Localization.Away g' :=
    IsLocalization.Away.liftAlgHom (g * x) (f := q.comp p) hF
  let e' : Localization.Away g' →ₐ[k] Localization.Away (g * x) :=
    IsLocalization.Away.liftAlgHom g' hg'
  have he : e.comp q' = q.comp p := liftAlgHom_comp_toAlgHom (g * x) hF
  have he' : e'.comp q = ψ := liftAlgHom_comp_toAlgHom g' hg'
  have : Algebra.FinitePresentation B (Localization.Away g') :=
    IsLocalization.Away.finitePresentation g'
  have : Algebra.FinitePresentation k (Localization.Away g') := .trans k B _
  refine Algebra.FinitePresentation.equiv (AlgEquiv.ofAlgHom e' e ?_ ?_)
  · refine IsLocalization.algHom_ext (Submonoid.powers (g * x)) ?_
    show (e'.comp e).comp q' = (AlgHom.id k _).comp q'
    rw [AlgHom.comp_assoc, he, ← AlgHom.comp_assoc, he', hψ, AlgHom.id_comp]
  · refine IsLocalization.algHom_ext (Submonoid.powers g') ?_
    show (e.comp e').comp q = (AlgHom.id k _).comp q
    rw [AlgHom.comp_assoc, he', AlgHom.id_comp]
    refine (hlift _ (q.comp p) (hg.map q)).unique ?_ rfl
    rw [AlgHom.comp_assoc, hψ, he]

end LanglandsSpectral

namespace LanglandsSpectral.GramAtlas

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {C : TwoChartCurve k}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {m : ℤ} {a : ℕ}
  (D : GramAtlas C c σ m a) (hc : FDComod.IsComatrix (k := k) c)

include hc

/-- **Maps inverting the function of a member come from unique maps out of the member.** -/
theorem existsUnique_lift (i : D.ι) {S : Type u} [CommRing S] [Algebra k S]
    (f : D.functions →ₐ[k] S) (hu : IsUnit (f (D.toFunctions (D.g i)))) :
    ∃! ψ : D.B i →ₐ[k] S, ψ.comp (D.proj i) = f :=
  existsUnique_lift_of_pow (D.proj i) (D.toFunctions (D.g i)) (D.isGramFamily i).isUnit
    (fun b ↦ D.exists_proj_eq hc i b) (fun x hx ↦ by
      obtain ⟨M, hM⟩ := D.exists_pow_mul_eq hc i (hx.trans (map_zero (D.proj i)).symm)
      exact ⟨M, hM.trans (mul_zero _)⟩) f hu

/-- **The open part cut out in a member by a function is finitely presented.** -/
theorem finitePresentation_away (i : D.ι) (g' : D.B i) {N : ℕ} {x : D.functions}
    (hx : D.proj i x = D.κ i (D.g i) ^ N * g') :
    Algebra.FinitePresentation k (Localization.Away (D.toFunctions (D.g i) * x)) :=
  haveI := D.finitePresentation i
  finitePresentation_away_of_lift (D.proj i) (D.toFunctions (D.g i)) x
    (D.isGramFamily i).isUnit
    (fun _ _ _ f hu ↦ D.existsUnique_lift hc i f hu) ((D.isGramFamily i).isUnit.pow N) hx

end LanglandsSpectral.GramAtlas

end
