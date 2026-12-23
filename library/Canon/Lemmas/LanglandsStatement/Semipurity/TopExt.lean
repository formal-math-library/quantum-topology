import Canon.Lemmas.LanglandsStatement.Semipurity.RegularExt

/-!
# The top extensions of a quotient by a regular family

If the extensions of `M` by `L` are concentrated in degree `j` and a regular family of `n`
endomorphisms of `M` with quotient `N` acts there regularly, the extensions of `N` by `L` in
degree `j + n` are the classes of `M` modulo the images, by a map commuting with the endomorphisms
of `M` that commute with the family.

## Main results

* `Semipurity.exists_extTop`: the comparison map.
-/

universe t w v u

open CategoryTheory Limits Abelian CochainComplex

noncomputable section

namespace Semipurity

variable (k : Type t) [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasExt.{w} (ModuleCat.{v} D)]

/-- Classes of a module with a regular family map onto the top extensions of the quotient, with
kernel the images, compatibly with endomorphisms commuting with the family. -/
theorem exists_extTop : ∀ (n : ℕ) {M N : ModuleCat.{v} D} (f : Fin n → (M ⟶ M))
    (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom) (a : M ⟶ N),
    IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (L : ModuleCat.{v} D) (j : ℕ),
    (∀ i, i ≠ j → Subsingleton (Ext.{w} M L i)) →
    ∀ {K : Type w} [AddCommGroup K] [Module k K] (b : Ext.{w} M L j →ₗ[k] K),
    IsRegularFamily (fun i => extPrecomp k (f i) L j) b →
    ∀ p, p = j + n → ∃ Θ : Ext.{w} M L j →ₗ[k] Ext.{w} N L p, Function.Surjective Θ ∧
      LinearMap.ker Θ = ⨆ i, LinearMap.range (extPrecomp k (f i) L j) ∧
      ∀ (g : M ⟶ M) (g' : N ⟶ N), (∀ i, f i ≫ g = g ≫ f i) → a ≫ g' = g ≫ a →
        ∀ β, extPrecomp k g' L p (Θ β) = Θ (extPrecomp k g L j β)
  | 0, M, N, f, _, a, ⟨hs, hk, _⟩, L, j, _, K, _, _, b, _, p, hp => by
    obtain rfl : p = j := by omega
    have hinj : Function.Injective a.hom := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i => i.elim0
    have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).2 ⟨hinj, hs⟩
    refine ⟨extPrecomp k (inv a) L p, fun γ => ⟨extPrecomp k a L p γ, ?_⟩, ?_, ?_⟩
    · rw [extPrecomp_comp, IsIso.inv_hom_id]
      exact Ext.mk₀_id_comp γ
    · rw [iSup_eq_bot.2 fun i => i.elim0, LinearMap.ker_eq_bot]
      intro γ γ' h
      have h' := congrArg (extPrecomp k a L p) h
      rw [extPrecomp_comp, extPrecomp_comp, IsIso.hom_inv_id] at h'
      exact (Ext.mk₀_id_comp γ).symm.trans (h'.trans (Ext.mk₀_id_comp γ'))
    · intro g g' _ hg β
      have h : g' ≫ inv a = inv a ≫ g := by
        rw [IsIso.comp_inv_eq, Category.assoc, ← hg, IsIso.inv_hom_id_assoc]
      rw [extPrecomp_comp, extPrecomp_comp, h]
  | n + 1, M, N, f, hf, a, hreg, L, j, hM, K, _, _, b, hb, p, hp => by
    obtain ⟨hinj, a', ha', hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    obtain ⟨hM', b', -, hregb⟩ := exists_isRegularFamily_cut f hf (le_refl n) hS hM b hb
    obtain ⟨Θ, hΘ, hker, hnat⟩ := exists_extTop n (cutEndo f hf) (cutEndo_comm f hf)
      (ModuleCat.ofHom a') hreg' L (j + 1) hM' b' hregb p (by omega)
    let δ := cutConnecting (k := k) (L := L) (j := j) f hS
    have hδ : Function.Surjective δ := connecting_surjective hS L hM
    have hδker : LinearMap.ker δ = LinearMap.range (extPrecomp k (f 0) L j) :=
      Submodule.ext fun β => connecting_eq_zero_iff hS L β
    refine ⟨Θ ∘ₗ δ, hΘ.comp hδ, ?_, fun g g' hg hgg' β => ?_⟩
    · rw [LinearMap.ker_comp, hker]
      have hrange : ∀ i : Fin n, LinearMap.range (extPrecomp k (cutEndo f hf i) L (j + 1)) =
          (LinearMap.range (extPrecomp k (f i.succ) L j)).map δ := fun i => by
        refine le_antisymm ?_ ?_
        · rintro _ ⟨γ, rfl⟩
          obtain ⟨β, rfl⟩ := hδ γ
          exact ⟨_, ⟨β, rfl⟩, (cutConnecting_comm f hf hS i β).symm⟩
        · rintro _ ⟨_, ⟨β, rfl⟩, rfl⟩
          exact ⟨δ β, cutConnecting_comm f hf hS i β⟩
      simp only [hrange, ← Submodule.map_iSup, Submodule.comap_map_eq, hδker]
      refine le_antisymm (sup_le (iSup_le fun i => le_iSup_of_le i.succ le_rfl)
        (le_iSup_of_le 0 le_rfl)) (iSup_le fun i => ?_)
      induction i using Fin.cases with
      | zero => exact le_sup_right
      | succ i => exact le_sup_of_le_left (le_iSup_of_le i le_rfl)
    · let gc : cutQuotient f ⟶ cutQuotient f :=
        ModuleCat.ofHom (Submodule.mapQ _ _ g.hom fun x ⟨y, hy⟩ => ⟨g.hom y, by
          rw [← hy]
          exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hg 0).symm) y⟩)
      let E : cutSequence f ⟶ cutSequence f :=
        { τ₁ := g, τ₂ := g, τ₃ := gc, comm₁₂ := (hg 0).symm, comm₂₃ := rfl }
      have hgc : ∀ i, cutEndo f hf i ≫ gc = gc ≫ cutEndo f hf i := fun i =>
        ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
          congrArg Submodule.Quotient.mk
            (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hg i.succ)) x)))
      have hga : ModuleCat.ofHom a' ≫ g' = gc ≫ ModuleCat.ofHom a' :=
        ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
          have h1 := LinearMap.congr_fun ha' x
          have h2 := LinearMap.congr_fun ha' (g.hom x)
          change g'.hom (a' (Submodule.Quotient.mk x)) = a' (Submodule.Quotient.mk (g.hom x))
          rw [show a' (Submodule.Quotient.mk x) = a.hom x from h1,
            show a' (Submodule.Quotient.mk (g.hom x)) = a.hom (g.hom x) from h2]
          exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hgg') x))
      change extPrecomp k g' L p (Θ (δ β)) = Θ (δ _)
      rw [hnat gc g' hgc hga]
      congr 1
      have h := ShortComplex.ShortExact.extClass_naturality hS hS E
      change (Ext.mk₀ E.τ₃).comp (hS.extClass.comp β (add_comm 1 j)) (zero_add (j + 1)) =
        hS.extClass.comp ((Ext.mk₀ E.τ₁).comp β (zero_add j)) (add_comm 1 j)
      refine (Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 j) (by omega)).symm.trans ?_
      refine (congrArg (fun e => Ext.comp e β (add_comm 1 j)) h.symm).trans ?_
      exact Ext.comp_assoc _ _ _ (add_zero 1) (zero_add j) (by omega)

end Semipurity
