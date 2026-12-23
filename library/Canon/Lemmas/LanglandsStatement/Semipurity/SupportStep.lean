import Canon.Lemmas.LanglandsStatement.Semipurity.FreeStalks
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenClosed
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Cutting the support of a free module by a hypersurface

Let `Y'` be closed in a locally closed `Y` and let `V' ≤ V` be opens with `Y ∩ V'` the complement
of `Y'` in `Y ∩ V`. Then the extensions by zero give a short exact sequence
`(D|_{V'})_Y → (D|_V)_Y → (D|_V)_{Y'}`. If the extension groups of the first two by `O` are
concentrated in degree `q` and restriction is injective there, those of the third are concentrated
in degree `q + 1`, where they are the cokernel of the restriction. This is the inductive step for
local cohomology along coordinate subspaces.

## Main results

* `Semipurity.shortExact_supportStep`: the short exact sequence.
* `Semipurity.subsingleton_ext_of_concentrated`, `Semipurity.connecting_surjective`,
  `Semipurity.connecting_eq_zero_iff`: the shift of degree.
-/

universe w v u

open CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace Semipurity

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {S : ShortComplex C}
  (hS : S.ShortExact) (Y : C) {q : ℕ}

include hS in
/-- Extension groups concentrated in degree `q` on the first two terms, with injective restriction
there, are concentrated in degree `q + 1` on the third. -/
theorem subsingleton_ext_of_concentrated (h₁ : ∀ p, p ≠ q → Subsingleton (Ext.{w} S.X₁ Y p))
    (h₂ : ∀ p, p ≠ q → Subsingleton (Ext.{w} S.X₂ Y p))
    (hinj : Function.Injective fun α : Ext.{w} S.X₂ Y q => (Ext.mk₀ S.f).comp α (zero_add q))
    {p : ℕ} (hp : p ≠ q + 1) : Subsingleton (Ext.{w} S.X₃ Y p) := by
  refine subsingleton_of_forall_eq 0 fun γ => ?_
  have hg : (Ext.mk₀ S.g).comp γ (zero_add p) = 0 := by
    by_cases h : p = q
    · subst h
      apply hinj
      simp
    · have := h₂ p h
      exact Subsingleton.elim _ _
  cases p with
  | zero =>
    have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y S.g (by simpa using hg)
  | succ p =>
    obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y γ hg (add_comm 1 p)
    have := h₁ p (by omega)
    rw [Subsingleton.elim β 0, Ext.comp_zero]

/-- The connecting map out of degree `q` is surjective. -/
theorem connecting_surjective (h₂ : ∀ p, p ≠ q → Subsingleton (Ext.{w} S.X₂ Y p)) :
    Function.Surjective
      fun β : Ext.{w} S.X₁ Y q => hS.extClass.comp β (add_comm 1 q) := fun γ => by
  have := h₂ (q + 1) (by omega)
  exact Ext.contravariant_sequence_exact₃ hS Y γ (Subsingleton.elim _ _) (add_comm 1 q)

/-- A class dies under the connecting map exactly when it is a restriction. -/
theorem connecting_eq_zero_iff (β : Ext.{w} S.X₁ Y q) :
    hS.extClass.comp β (add_comm 1 q) = 0 ↔
      ∃ α : Ext.{w} S.X₂ Y q, (Ext.mk₀ S.f).comp α (zero_add q) = β :=
  ⟨fun h => Ext.contravariant_sequence_exact₁ hS Y β (add_comm 1 q) h,
    fun ⟨α, hα⟩ => by rw [← hα, hS.extClass_comp_assoc]⟩

end Generic

open SheafOfModules LanglandsStatement

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {Y Y' : Set X} (hY : IsLocallyClosed Y) (hY' : IsLocallyClosed Y')

/-- The map `(D|_{V'})_Y → (D|_V)_Y` of extensions by zero of free modules. -/
def supportStepMap {V' V : Opens X} (h : V' ≤ V) :
    (extendByZero hY).obj (freeOn R V') ⟶ (extendByZero hY).obj (freeOn R V) :=
  (extendByZero hY).map (freeOnMap R h)

variable {V' V : Opens X} (h : V' ≤ V) (hc : coborder Y ⊆ coborder Y')
  (he : closure Y' ⊆ closure Y)

/-- The composite `(D|_{V'})_Y → (D|_V)_Y → (D|_V)_{Y'}` vanishes when `V'` avoids `Y'`. -/
theorem supportStepMap_comp (hd : ∀ x ∈ Y', x ∉ V') :
    supportStepMap R hY h ≫ (extendByZeroTrans hY hY' hc he).app (freeOn R V) = 0 := by
  refine hom_ext_stalkAb fun x => ?_
  by_cases hx : x ∈ Y'
  · refine IsZero.eq_of_src ?_ _ _
    by_cases hxY : x ∈ Y
    · exact (isZero_stalkAb_freeOn (hd x hx)).of_iso (stalkExtendByZeroIso hY _ hxY)
    · exact isZero_stalkAb_extendByZero hY _ hxY
  · exact (isZero_stalkAb_extendByZero hY' _ hx).eq_of_tgt _ _

/-- The sequence `(D|_{V'})_Y → (D|_V)_Y → (D|_V)_{Y'}` is short exact when `Y ∩ V'` is the
complement of `Y'` in `Y ∩ V`. -/
theorem shortExact_supportStep (hsub : Y' ⊆ Y) (hd : ∀ x ∈ Y', x ∉ V')
    (hu : ∀ x ∈ Y, x ∈ V → x ∈ Y' ∨ x ∈ V') :
    (ShortComplex.mk _ _ (supportStepMap_comp R hY hY' h hc he hd)).ShortExact := by
  rw [shortExact_iff_stalkAb]
  intro x
  by_cases h1 : x ∈ Y ∧ x ∈ V'
  · obtain ⟨hxY, hxV'⟩ := h1
    have h0 := isZero_stalkAb_extendByZero hY' (freeOn R V) fun hx => hd x hx hxV'
    have := isIso_stalkAb_freeOnMap (R := R) h hxV'
    have : IsIso ((stalkAb R x).map (supportStepMap R hY h)) := by
      have : IsIso ((stalkAb R x).map (supportStepMap R hY h) ≫
          (stalkExtendByZeroIso hY (freeOn R V) hxY).hom) := by
        rw [supportStepMap, stalkExtendByZeroIso_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hY (freeOn R V) hxY).hom
    exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi _ (h0.eq_of_tgt _ _)).2
      (inferInstanceAs (Epi ((stalkAb R x).map (supportStepMap R hY h)))))
      (inferInstanceAs (Mono ((stalkAb R x).map (supportStepMap R hY h))))
      ⟨fun _ _ _ => h0.eq_of_src _ _⟩
  · have h0 : IsZero ((stalkAb R x).obj ((extendByZero hY).obj (freeOn R V'))) := by
      by_cases hxY : x ∈ Y
      · exact (isZero_stalkAb_freeOn fun hv => h1 ⟨hxY, hv⟩).of_iso (stalkExtendByZeroIso hY _ hxY)
      · exact isZero_stalkAb_extendByZero hY _ hxY
    by_cases hx' : x ∈ Y'
    · have : IsIso ((stalkAb R x).map ((extendByZeroTrans hY hY' hc he).app (freeOn R V))) := by
        have : IsIso ((stalkAb R x).map ((extendByZeroTrans hY hY' hc he).app (freeOn R V)) ≫
            (stalkExtendByZeroIso hY' (freeOn R V) hx').hom) := by
          rw [isCanonical_extendByZeroTrans hc he x (hsub hx') hx']
          infer_instance
        exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hY' (freeOn R V) hx').hom
      exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_mono _ (h0.eq_of_src _ _)).2
        (inferInstanceAs
          (Mono ((stalkAb R x).map ((extendByZeroTrans hY hY' hc he).app (freeOn R V))))))
        ⟨fun _ _ _ => h0.eq_of_tgt _ _⟩
        (inferInstanceAs
          (Epi ((stalkAb R x).map ((extendByZeroTrans hY hY' hc he).app (freeOn R V)))))
    · have h2 : IsZero ((stalkAb R x).obj ((extendByZero hY).obj (freeOn R V))) := by
        by_cases hxY : x ∈ Y
        · refine (isZero_stalkAb_freeOn fun hv => ?_).of_iso (stalkExtendByZeroIso hY _ hxY)
          exact (hu x hxY hv).elim hx' fun hv' => h1 ⟨hxY, hv'⟩
        · exact isZero_stalkAb_extendByZero hY _ hxY
      have h3 := isZero_stalkAb_extendByZero hY' (freeOn R V) hx'
      exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ h2)
        ⟨fun _ _ _ => h0.eq_of_tgt _ _⟩ ⟨fun _ _ _ => h3.eq_of_src _ _⟩

end Semipurity
