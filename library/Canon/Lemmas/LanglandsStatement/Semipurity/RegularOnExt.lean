import Canon.Lemmas.LanglandsStatement.Semipurity.RegularExt

/-!
# Extensions out of a quotient by a family acting regularly on extensions

If a regular family of `n` commuting endomorphisms of `M` with quotient `N` acts by a regular
family on the extensions of `M` by `L` in every degree, the extensions of `N` by `L` vanish below
degree `n`.

## Main results

* `Semipurity.subsingleton_ext_quotient_of_regularOnExt`: the vanishing.
-/

universe t w v u

open CategoryTheory Limits Abelian CochainComplex

noncomputable section

namespace Semipurity

variable {k : Type t} [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasExt.{w} (ModuleCat.{v} D)]

/-- If a regular family acts regularly on all extensions by `L` of a module with none below degree
`d`, its quotient has none below `d` plus the length of the family. -/
theorem subsingleton_ext_quotient_lt_add : ∀ (n : ℕ) {M N : ModuleCat.{v} D}
    (f : Fin n → (M ⟶ M)) (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom)
    (a : M ⟶ N), IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (L : ModuleCat.{v} D) (d : ℕ),
    (∀ j, j < d → Subsingleton (Ext.{w} M L j)) →
    (∀ j, ∃ (K : Type w) (_ : AddCommGroup K) (_ : Module k K) (b : Ext.{w} M L j →ₗ[k] K),
      IsRegularFamily (fun i => extPrecomp k (f i) L j) b) →
    ∀ i, i < d + n → Subsingleton (Ext.{w} N L i)
  | 0, M, N, f, _, a, ⟨hs, hk, _⟩, L, d, hlow, _, i, hi => by
    have hinj : Function.Injective a.hom := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun l => l.elim0
    have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).2 ⟨hinj, hs⟩
    have := hlow i hi
    refine @Function.Injective.subsingleton _ _ (extPrecomp k a L i) (fun x y h => ?_) this
    have h' := congrArg (extPrecomp k (inv a) L i) h
    rw [extPrecomp_comp, extPrecomp_comp, IsIso.inv_hom_id] at h'
    exact (Ext.mk₀_id_comp x).symm.trans (h'.trans (Ext.mk₀_id_comp y))
  | n + 1, M, N, f, hf, a, hreg, L, d, hlow, hreg', i, hi => by
    obtain ⟨hinj, a', ha', hregN⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    let q : M ⟶ cutQuotient f := ModuleCat.ofHom (LinearMap.range (f 0).hom).mkQ
    have hinj0 : ∀ j, Function.Injective (extPrecomp k (f 0) L j) := fun j => by
      obtain ⟨K, _, _, b, hb⟩ := hreg' j
      exact (isRegularFamily_quotientEndo (fun i l => extPrecomp_commute f hf i l) hb).1
    have hzero : Subsingleton (Ext.{w} (cutQuotient f) L 0) := by
      refine subsingleton_of_forall_eq 0 fun γ => ?_
      have := hS.epi_g
      refine Ext.precomp_mk₀_injective_of_epi L q (a₁ := γ) (a₂ := 0) ?_
      refine (hinj0 0 ?_).trans (Ext.comp_zero (Ext.mk₀ q) L 0 0 (zero_add 0)).symm
      rw [map_zero]
      refine (extPrecomp_comp (k := k) (f 0) q γ).trans ?_
      change (Ext.mk₀ (f 0 ≫ q)).comp γ (zero_add 0) = 0
      rw [show f 0 ≫ q = 0 from (cutSequence f).zero, Ext.mk₀_zero, Ext.zero_comp]
    have hδ : ∀ j, Function.Surjective (cutConnecting (k := k) (L := L) (j := j) f hS) :=
      fun j γ => by
        have h0 : (Ext.mk₀ q).comp γ (zero_add (j + 1)) = 0 := hinj0 (j + 1) (by
          rw [map_zero]
          refine (extPrecomp_comp (k := k) (f 0) q γ).trans ?_
          change (Ext.mk₀ (f 0 ≫ q)).comp γ (zero_add (j + 1)) = 0
          rw [show f 0 ≫ q = 0 from (cutSequence f).zero, Ext.mk₀_zero, Ext.zero_comp])
        obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS L γ h0 (add_comm 1 j)
        exact ⟨β, hβ⟩
    have hcut : ∀ j, ∃ (K : Type w) (_ : AddCommGroup K) (_ : Module k K)
        (b : Ext.{w} (cutQuotient f) L j →ₗ[k] K),
        IsRegularFamily (fun i => extPrecomp k (cutEndo f hf i) L j) b := by
      rintro (_ | j)
      · refine ⟨Ext.{w} (cutQuotient f) L 0, inferInstance, inferInstance, 0,
          fun y => ⟨y, Subsingleton.elim _ _⟩, Subsingleton.elim _ _, fun _ m _ => ?_⟩
        rw [Subsingleton.elim m 0]
        exact zero_mem _
      · obtain ⟨K, _, _, b, hb⟩ := hreg' j
        obtain ⟨b', -, hb'⟩ := exists_isRegularFamily_connecting (k := k) f hf (le_refl n) hS (hδ j) b hb
        exact ⟨K, _, _, b', hb'⟩
    refine subsingleton_ext_quotient_lt_add n (cutEndo f hf) (cutEndo_comm f hf)
      (ModuleCat.ofHom a') hregN L (d + 1) ?_ hcut i (by omega)
    rintro (_ | j) hj
    · exact hzero
    · have := hlow j (by omega)
      exact (hδ j).subsingleton

variable (k) in
/-- A regular family acting regularly on all extensions by `L` leaves the quotient none below the
length of the family. -/
theorem subsingleton_ext_quotient_of_regularOnExt {n : ℕ} {M N : ModuleCat.{v} D}
    (f : Fin n → (M ⟶ M)) (hf : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom)
    (a : M ⟶ N) (hreg : IsRegularFamily (fun i => (f i).hom) a.hom) (L : ModuleCat.{v} D)
    (hext : ∀ j, ∃ (K : Type w) (_ : AddCommGroup K) (_ : Module k K)
      (b : Ext.{w} M L j →ₗ[k] K), IsRegularFamily (fun i => extPrecomp k (f i) L j) b)
    {i : ℕ} (hi : i < n) : Subsingleton (Ext.{w} N L i) :=
  subsingleton_ext_quotient_lt_add (k := k) n f hf a hreg L 0
    (fun j hj => absurd hj (Nat.not_lt_zero j)) hext i (by omega)

end Semipurity
