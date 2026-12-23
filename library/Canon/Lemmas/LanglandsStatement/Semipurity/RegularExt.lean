import Canon.Lemmas.LanglandsStatement.Semipurity.SupportStep
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularKoszul
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Extensions out of the quotient by a regular family

Let `N` be the quotient of a module `M` by a regular family `f` of `n` commuting endomorphisms and
let the extensions of `M` by `L` be concentrated in degree `j`. If the first `c` endomorphisms act
on that group as a regular family with quotient `K`, the extensions of `N` by `L` vanish below
`j + c`, and in degree `j + c` they are the elements of `K` killed by the other endomorphisms. For
the Spencer family this computes de Rham cohomology of a module supported on a coordinate
subspace.

## Main results

* `Semipurity.ext_quotient_of_vanishing`: without endomorphisms acting regularly.
* `Semipurity.ext_quotient_of_isRegularFamily`: the general case.
-/

universe t w v u

open CategoryTheory Limits Abelian CochainComplex

noncomputable section

namespace Semipurity

variable {k : Type t} [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasExt.{w} (ModuleCat.{v} D)]

variable (k) in
/-- Precomposition of extensions with a map of modules, linear over the field. -/
def extPrecomp {M M' : ModuleCat.{v} D} (g : M' ⟶ M) (L : ModuleCat.{v} D) (j : ℕ) :
    Ext.{w} M L j →ₗ[k] Ext.{w} M' L j where
  toFun := fun γ => (Ext.mk₀ g).comp γ (zero_add j)
  map_add' _ _ := Ext.comp_add _ _ _ _
  map_smul' r _ := Ext.comp_smul _ _ _ r

theorem extPrecomp_comp {M M' M'' : ModuleCat.{v} D} (g : M'' ⟶ M') (g' : M' ⟶ M)
    {L : ModuleCat.{v} D} {j : ℕ} (α : Ext.{w} M L j) :
    extPrecomp k g L j (extPrecomp k g' L j α) = extPrecomp k (g ≫ g') L j α :=
  Ext.mk₀_comp_mk₀_assoc _ _ _

section

variable {n : ℕ} {M : ModuleCat.{v} D} (f : Fin (n + 1) → (M ⟶ M))
  (hf : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom)

/-- The quotient by the image of the first endomorphism. -/
abbrev cutQuotient : ModuleCat.{v} D :=
  ModuleCat.of D (M ⧸ LinearMap.range (f 0).hom)

/-- The sequence cutting by the first endomorphism. -/
abbrev cutSequence : ShortComplex (ModuleCat.{v} D) :=
  ShortComplex.mk (f 0) (ModuleCat.ofHom (Y := M ⧸ LinearMap.range (f 0).hom)
    (LinearMap.range (f 0).hom).mkQ) (ModuleCat.hom_ext (LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))

omit [Algebra k D] [HasExt.{w} (ModuleCat.{v} D)] in
theorem shortExact_cutSequence (h : Function.Injective (f 0).hom) :
    (cutSequence f).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun _ hx =>
    (Submodule.Quotient.mk_eq_zero _).1 hx
  mono_f := (ModuleCat.mono_iff_injective _).2 h
  epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

/-- The other endomorphisms on the quotient. -/
abbrev cutEndo (i : Fin n) : cutQuotient f ⟶ cutQuotient f :=
  ModuleCat.ofHom (quotientEndo (fun i => (f i).hom) hf i)

omit [Algebra k D] [HasExt.{w} (ModuleCat.{v} D)] in
theorem cutEndo_comm (i l : Fin n) :
    (cutEndo f hf i).hom ∘ₗ (cutEndo f hf l).hom = (cutEndo f hf l).hom ∘ₗ (cutEndo f hf i).hom :=
  Submodule.linearMap_qext _ (LinearMap.ext fun x =>
    congrArg Submodule.Quotient.mk (LinearMap.congr_fun (hf i.succ l.succ) x))

/-- The endomorphisms of the cutting sequence. -/
def cutSequenceEndo (i : Fin n) : cutSequence f ⟶ cutSequence f where
  τ₁ := f i.succ
  τ₂ := f i.succ
  τ₃ := cutEndo f hf i
  comm₁₂ := ModuleCat.hom_ext (hf 0 i.succ)
  comm₂₃ := rfl

end

/-- If the extensions of `M` vanish below degree `j`, so do those of the quotient, and in degree
`j` they are the classes of `M` killed by the endomorphisms. -/
theorem ext_quotient_of_vanishing : ∀ (n : ℕ) {M N : ModuleCat.{v} D} (f : Fin n → (M ⟶ M))
    (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom) (a : M ⟶ N),
    IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (L : ModuleCat.{v} D) (j : ℕ),
    (∀ i, i < j → Subsingleton (Ext.{w} M L i)) →
    (∀ i, i < j → Subsingleton (Ext.{w} N L i)) ∧ Function.Injective (extPrecomp k a L j) ∧
      ∀ α, α ∈ LinearMap.range (extPrecomp k a L j) ↔ ∀ l, extPrecomp k (f l) L j α = 0
  | 0, M, N, f, _, a, ⟨hs, hk, _⟩, L, j, hM => by
    have hinj : Function.Injective a.hom := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i => i.elim0
    have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).2 ⟨hinj, hs⟩
    have hbij : ∀ i, Function.Bijective (extPrecomp (k := k) a L i) := fun i =>
      ⟨fun α β h => by
        have h' := congrArg (extPrecomp (k := k) (inv a) L i) h
        rw [extPrecomp_comp, extPrecomp_comp, IsIso.inv_hom_id] at h'
        exact (Ext.mk₀_id_comp α).symm.trans (h'.trans (Ext.mk₀_id_comp β)),
      fun α => ⟨extPrecomp (k := k) (inv a) L i α, by
        rw [extPrecomp_comp, IsIso.hom_inv_id]; exact Ext.mk₀_id_comp α⟩⟩
    refine ⟨fun i hi => ?_, (hbij j).1, fun α => ⟨fun _ l => l.elim0, fun _ => (hbij j).2 α⟩⟩
    have := hM i hi
    exact (hbij i).1.subsingleton
  | n + 1, M, N, f, hf, a, hreg, L, j, hM => by
    obtain ⟨hinj, a', ha', hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    let q : M ⟶ cutQuotient f := ModuleCat.ofHom (LinearMap.range (f 0).hom).mkQ
    have hq : ∀ i, i ≤ j → Function.Injective (extPrecomp (k := k) q L i) := fun i hi =>
      (injective_iff_map_eq_zero _).2 fun γ hγ => by
        cases i with
        | zero =>
          have := hS.epi_g
          exact Ext.precomp_mk₀_injective_of_epi L q
            (hγ.trans (Ext.comp_zero (Ext.mk₀ q) L 0 0 (zero_add 0)).symm)
        | succ i =>
          obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS L γ hγ (add_comm 1 i)
          have := hM i (by omega)
          rw [Subsingleton.elim β 0, Ext.comp_zero]
    have hM' : ∀ i, i < j → Subsingleton (Ext.{w} (cutQuotient f) L i) := fun i hi =>
      @Function.Injective.subsingleton _ _ _ (hq i hi.le) (hM i hi)
    obtain ⟨hN, hinj', hrange⟩ := ext_quotient_of_vanishing n (cutEndo f hf) (cutEndo_comm f hf)
      (ModuleCat.ofHom a') hreg' L j hM'
    have hqa : q ≫ ModuleCat.ofHom a' = a := ModuleCat.hom_ext ha'
    have hfac : ∀ γ, extPrecomp k a L j γ =
        extPrecomp k q L j (extPrecomp k (ModuleCat.ofHom a') L j γ) := fun γ => by
      rw [extPrecomp_comp, hqa]
    have hcomm : ∀ (l : Fin n) β, extPrecomp k q L j (extPrecomp k (cutEndo f hf l) L j β) =
        extPrecomp k (f l.succ) L j (extPrecomp k q L j β) := fun l β => by
      rw [extPrecomp_comp, extPrecomp_comp]
      rfl
    refine ⟨hN, fun γ γ' h => hinj' (hq j le_rfl ?_), fun α => ⟨?_, fun h => ?_⟩⟩
    · rwa [hfac, hfac] at h
    · rintro ⟨γ, rfl⟩ l
      rw [hfac]
      induction l using Fin.cases with
      | zero =>
        rw [extPrecomp_comp, (cutSequence f).zero]
        exact (congrArg (fun e => Ext.comp e _ (zero_add j)) (Ext.mk₀_zero _ _)).trans
          (Ext.zero_comp _ _ _ _ _)
      | succ l => rw [← hcomm, (hrange _).1 ⟨γ, rfl⟩ l, map_zero]
    · obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₂ hS L α (h 0)
      replace hβ : extPrecomp k q L j β = α := hβ
      obtain ⟨γ, rfl⟩ := (hrange β).2 fun l => hq j le_rfl (by rw [hcomm, hβ, h, map_zero])
      exact ⟨γ, by rw [hfac, hβ]⟩

section

variable {n c : ℕ} {M : ModuleCat.{v} D} (f : Fin (n + 1) → (M ⟶ M))
  (hf : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom) {L : ModuleCat.{v} D} {j : ℕ}

include hf in
/-- Precompositions with commuting endomorphisms commute. -/
theorem extPrecomp_commute (i l : Fin (n + 1)) :
    extPrecomp k (f i) L j ∘ₗ extPrecomp k (f l) L j =
      extPrecomp k (f l) L j ∘ₗ extPrecomp k (f i) L j :=
  LinearMap.ext fun α => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, extPrecomp_comp, extPrecomp_comp,
      show f i ≫ f l = f l ≫ f i from ModuleCat.hom_ext (hf l i)]

/-- The connecting map of the cutting sequence, linear over the field. -/
def cutConnecting (hS : (cutSequence f).ShortExact) :
    Ext.{w} M L j →ₗ[k] Ext.{w} (cutQuotient f) L (j + 1) where
  toFun := fun γ => hS.extClass.comp γ (add_comm 1 j)
  map_add' _ _ := Ext.comp_add _ _ _ _
  map_smul' r _ := Ext.comp_smul _ _ _ r

/-- The connecting map commutes with the other endomorphisms. -/
theorem cutConnecting_comm (hS : (cutSequence f).ShortExact) (l : Fin n) (β : Ext.{w} M L j) :
    extPrecomp k (cutEndo f hf l) L (j + 1) (cutConnecting (k := k) f hS β) =
      cutConnecting (k := k) f hS (extPrecomp k (f l.succ) L j β) := by
  have h := ShortComplex.ShortExact.extClass_naturality hS hS (cutSequenceEndo f hf l)
  change (Ext.mk₀ (cutSequenceEndo f hf l).τ₃).comp (hS.extClass.comp β (add_comm 1 j))
      (zero_add (j + 1)) =
    hS.extClass.comp ((Ext.mk₀ (cutSequenceEndo f hf l).τ₁).comp β (zero_add j)) (add_comm 1 j)
  refine (Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 j) (by omega)).symm.trans ?_
  refine (congrArg (fun e => Ext.comp e β (add_comm 1 j)) h.symm).trans ?_
  exact Ext.comp_assoc _ _ _ (add_zero 1) (zero_add j) (by omega)

/-- Where the connecting map is onto and the first endomorphisms act regularly, the others act
regularly on the next group of the quotient, with the same quotient. -/
theorem exists_isRegularFamily_connecting (hc : c ≤ n) (hS : (cutSequence f).ShortExact)
    (hδ : Function.Surjective (cutConnecting (k := k) (L := L) (j := j) f hS))
    {K : Type w} [AddCommGroup K] [Module k K] (b : Ext.{w} M L j →ₗ[k] K)
    (hb : IsRegularFamily
      (fun i : Fin (c + 1) => extPrecomp k (f (Fin.castLE (Nat.succ_le_succ hc) i)) L j) b) :
    ∃ b' : Ext.{w} (cutQuotient f) L (j + 1) →ₗ[k] K,
      (∀ β, b' (cutConnecting (k := k) f hS β) = b β) ∧
      IsRegularFamily
        (fun i : Fin c => extPrecomp k (cutEndo f hf (Fin.castLE hc i)) L (j + 1)) b' := by
  let F : Fin (c + 1) → (Ext.{w} M L j →ₗ[k] Ext.{w} M L j) :=
    fun i => extPrecomp k (f (Fin.castLE (Nat.succ_le_succ hc) i)) L j
  have hF : ∀ i l, F i ∘ₗ F l = F l ∘ₗ F i := fun i l => extPrecomp_commute f hf _ _
  obtain ⟨hbinj, b₀, hb₀, hs, hk, hl⟩ := isRegularFamily_quotientEndo hF hb
  let δ := cutConnecting (k := k) (L := L) (j := j) f hS
  have hker : LinearMap.ker δ = LinearMap.range (F 0) := by
    ext β
    exact connecting_eq_zero_iff hS L β
  let e : (Ext.{w} M L j ⧸ LinearMap.range (F 0)) ≃ₗ[k] Ext.{w} (cutQuotient f) L (j + 1) :=
    LinearEquiv.ofBijective ((LinearMap.range (F 0)).liftQ δ hker.ge)
      ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker.le),
        fun γ => by obtain ⟨β, rfl⟩ := hδ γ; exact ⟨Submodule.Quotient.mk β, rfl⟩⟩
  have he : ∀ β, e.symm (δ β) = Submodule.Quotient.mk β := fun β => e.symm_apply_eq.2 rfl
  refine ⟨b₀ ∘ₗ e.symm.toLinearMap,
    fun β => (congrArg b₀ (he β)).trans (LinearMap.congr_fun hb₀ β), ?_⟩
  have hcut : ∀ i : Fin c, extPrecomp k (cutEndo f hf (Fin.castLE hc i)) L (j + 1) =
      e.toLinearMap ∘ₗ quotientEndo F hF i ∘ₗ e.symm.toLinearMap := fun i =>
    LinearMap.ext fun γ => by
      obtain ⟨β, rfl⟩ := hδ γ
      rw [cutConnecting_comm f hf hS]
      change _ = e (quotientEndo F hF i (e.symm (δ β)))
      rw [he]
      rfl
  have hrange : ∀ i : Fin c, LinearMap.range (e.toLinearMap ∘ₗ quotientEndo F hF i ∘ₗ
      e.symm.toLinearMap) = (LinearMap.range (quotientEndo F hF i)).map e.toLinearMap := fun i => by
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  refine ⟨hs.comp e.symm.surjective, ?_, fun i γ hγ => ?_⟩
  · simp only [hcut, hrange, LinearMap.ker_comp, hk, ← Submodule.map_iSup]
    rw [Submodule.map_equiv_eq_comap_symm]
  · simp only [hcut, hrange, ← Submodule.map_iSup, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at hγ ⊢
    exact hl i _ hγ

/-- Cutting by the first of the endomorphisms acting regularly raises the degree by one and keeps
the quotient. -/
theorem exists_isRegularFamily_cut (hc : c ≤ n) (hS : (cutSequence f).ShortExact)
    (hM : ∀ i, i ≠ j → Subsingleton (Ext.{w} M L i)) {K : Type w} [AddCommGroup K] [Module k K]
    (b : Ext.{w} M L j →ₗ[k] K)
    (hb : IsRegularFamily
      (fun i : Fin (c + 1) => extPrecomp k (f (Fin.castLE (Nat.succ_le_succ hc) i)) L j) b) :
    (∀ i, i ≠ j + 1 → Subsingleton (Ext.{w} (cutQuotient f) L i)) ∧
      ∃ b' : Ext.{w} (cutQuotient f) L (j + 1) →ₗ[k] K,
        (∀ β, b' (cutConnecting (k := k) f hS β) = b β) ∧
        IsRegularFamily
          (fun i : Fin c => extPrecomp k (cutEndo f hf (Fin.castLE hc i)) L (j + 1)) b' := by
  obtain ⟨hinj, -⟩ := isRegularFamily_quotientEndo
    (fun i l => extPrecomp_commute f hf _ _) hb
  exact ⟨fun i hi => subsingleton_ext_of_concentrated hS L hM hM hinj hi,
    exists_isRegularFamily_connecting f hf hc hS (connecting_surjective hS L hM) b hb⟩

end

/-- If the extensions of `M` are concentrated in degree `j` and the first `c` endomorphisms act
there as a regular family with quotient `K`, those of the quotient vanish below `j + c`, and in
degree `j + c` they are the elements of `K` killed by the other endomorphisms. -/
theorem ext_quotient_of_isRegularFamily : ∀ (c n : ℕ) (hc : c ≤ n) {M N : ModuleCat.{v} D}
    (f : Fin n → (M ⟶ M)) (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom)
    (a : M ⟶ N), IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (L : ModuleCat.{v} D) (j : ℕ),
    (∀ i, i ≠ j → Subsingleton (Ext.{w} M L i)) →
    ∀ {K : Type w} [AddCommGroup K] [Module k K] (b : Ext.{w} M L j →ₗ[k] K),
    IsRegularFamily (fun i : Fin c => extPrecomp k (f (Fin.castLE hc i)) L j) b →
    ∀ p, p = j + c → (∀ i, i < p → Subsingleton (Ext.{w} N L i)) ∧
      ∃ τ : Ext.{w} N L p →ₗ[k] K, Function.Injective τ ∧
        ∀ z, z ∈ LinearMap.range τ ↔
          ∃ α, b α = z ∧ ∀ l : Fin n, c ≤ l → b (extPrecomp k (f l) L j α) = 0
  | 0, n, hc, M, N, f, hf, a, hreg, L, j, hM, K, _, _, b, ⟨hs, hk, _⟩, p, hp => by
    obtain rfl : p = j := by omega
    obtain ⟨hN, hinj, hrange⟩ :=
      ext_quotient_of_vanishing (k := k) n f hf a hreg L p fun i hi => hM i hi.ne
    have hb : Function.Injective b := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i => i.elim0
    refine ⟨hN, b ∘ₗ extPrecomp k a L p, hb.comp hinj, fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨_, rfl, fun l _ => by rw [(hrange _).1 ⟨γ, rfl⟩ l, map_zero]⟩
    · rintro ⟨α, rfl, h⟩
      obtain ⟨γ, rfl⟩ := (hrange α).2 fun l => hb (by rw [h l (Nat.zero_le _), map_zero])
      exact ⟨γ, rfl⟩
  | c + 1, 0, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hc (by omega)
  | c + 1, n + 1, hc, M, N, f, hf, a, hreg, L, j, hM, K, _, _, b, hb, p, hp => by
    obtain ⟨hinj, a', ha', hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    obtain ⟨hM', b', hb', hregb⟩ :=
      exists_isRegularFamily_cut f hf (Nat.le_of_succ_le_succ hc) hS hM b hb
    obtain ⟨hN, τ, hτ, hrange⟩ := ext_quotient_of_isRegularFamily c n (Nat.le_of_succ_le_succ hc)
      (cutEndo f hf) (cutEndo_comm f hf) (ModuleCat.ofHom a') hreg' L (j + 1) hM' b' hregb p
      (by omega)
    refine ⟨hN, τ, hτ, fun z => (hrange z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨γ, rfl, h⟩
      obtain ⟨β, rfl⟩ : ∃ β, cutConnecting (k := k) f hS β = γ := connecting_surjective hS L hM γ
      refine ⟨β, (hb' β).symm, fun l hl => ?_⟩
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := l) (by
        intro h0; simp [h0] at hl)
      rw [← hb', ← cutConnecting_comm f hf hS]
      exact h l (by simpa using hl)
    · rintro ⟨β, rfl, h⟩
      exact ⟨cutConnecting (k := k) f hS β, hb' β,
        fun l hl => by rw [cutConnecting_comm f hf hS, hb']; exact h _ (by simpa using hl)⟩

end Semipurity
