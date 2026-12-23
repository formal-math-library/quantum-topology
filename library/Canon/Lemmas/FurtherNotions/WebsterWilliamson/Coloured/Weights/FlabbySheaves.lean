import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.InjectivePresheaves
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AcyclicObjects
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Sections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small

/-!
# Flabby sheaves on the charts of a quotient stack

Injective sheaves are flabby: they have no higher cohomology on the charts, and their sections
extend from étale subobjects, with control of the zeros. The extensions of the quotient of a free
sheaf by the free sheaves of finitely many étale subobjects by a flabby sheaf vanish.
-/

open CategoryTheory Opposite Abelian Limits WebsterWilliamson QuotientStack Chart
open StatementNotions.EtaleCohomology

noncomputable section

universe w

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The free sheaf of a chart. -/
abbrev freeSheaf (R : Type) [CommRing R] (p : Chart S F) :
    Sheaf (etaleTopology S F) (ModuleCat.{0} R) :=
  Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R)

/-- A quotient of the free sheaf of a chart `p` is the quotient by the free sheaves of the charts
`q i` over `p`. -/
structure IsFreeQuotient {p : Chart S F} {ι : Type} {q : ι → Chart S F} (f : ∀ i, q i ⟶ p)
    {M : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} (π : freeSheaf R p ⟶ M) : Prop where
  epi : Epi π
  map_comp (i : ι) : freeYonedaMap (f i) ≫ π = 0
  exists_comp_eq {N : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} (s : freeSheaf R p ⟶ N)
    (h : ∀ i, freeYonedaMap (f i) ≫ s = 0) : ∃ t, π ≫ t = s

variable {p : Chart S F} {ι : Type} {q : ι → Chart S F} {f : ∀ i, q i ⟶ p}

variable (R f) in
/-- The quotient by the free sheaves of finitely many charts exists. -/
theorem exists_isFreeQuotient [Finite ι] :
    ∃ (M : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) (π : freeSheaf R p ⟶ M),
      IsFreeQuotient f π := by
  have : HasFiniteCoproducts (Sheaf (etaleTopology S F) (ModuleCat.{0} R)) := inferInstance
  have : HasCoproduct (fun i ↦ freeSheaf R (q i)) :=
    (hasColimitsOfShape_discrete _ ι).has_colimit _
  let s : ∐ (fun i ↦ freeSheaf R (q i)) ⟶ freeSheaf R p := Sigma.desc fun i ↦ freeYonedaMap (f i)
  have hs (i : ι) : Sigma.ι _ i ≫ s = freeYonedaMap (f i) := Sigma.ι_desc _ i
  refine ⟨cokernel s, cokernel.π s, inferInstance, fun i ↦ ?_, fun t h ↦ ?_⟩
  · rw [← hs, Category.assoc, cokernel.condition, comp_zero]
  · exact ⟨cokernel.desc s t (Sigma.hom_ext _ _ fun i ↦ by rw [← Category.assoc, hs, h, comp_zero]),
      cokernel.π_desc _ _ _⟩

variable [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]

/-- A sheaf is flabby, if it has no higher cohomology on the charts and the following property. Let
a section on an étale subobject `q` of a chart `p` vanish where some étale charts over `p` meet `q`.
Then it extends to a section on `p` that vanishes on these charts. -/
structure IsFlabby (N : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) : Prop where
  ext_eq_zero {p : Chart S F} {n : ℕ} (x : Ext (freeSheaf R p) N (n + 1)) : x = 0
  exists_map_eq {p q : Chart S F} {f : q ⟶ p} (hf : IsEtale f) [Mono f] {ι : Type}
    {r : ι → Chart S F} {g : ∀ i, r i ⟶ p} (hg : ∀ i, IsEtale (g i)) (s : N.obj.obj (op q))
    (h : ∀ i (t : Chart S F) (a : t ⟶ q) (b : t ⟶ r i), a ≫ f = b ≫ g i → N.obj.map a.op s = 0) :
    ∃ t : N.obj.obj (op p), N.obj.map f.op t = s ∧ ∀ i, N.obj.map (g i).op t = 0

omit [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))] in
/-- The maps of free sheaves compose. -/
theorem freeYonedaMap_comp_comp {p q r : Chart S F} (a : p ⟶ q) (b : q ⟶ r)
    {N : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} (s : freeSheaf R r ⟶ N) :
    freeYonedaMap a ≫ freeYonedaMap b ≫ s = freeYonedaMap (a ≫ b) ≫ s :=
  sectionEquiv.injective <| by
    rw [sectionEquiv_freeYonedaMap_comp, sectionEquiv_freeYonedaMap_comp,
      sectionEquiv_freeYonedaMap_comp, op_comp, N.obj.map_comp, ConcreteCategory.comp_apply]

/-- A map to a flabby sheaf extends from the quotient of the free sheaf of an étale subobject. -/
theorem IsFlabby.exists_comp_eq {N : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
    (hN : IsFlabby N) {p q : Chart S F} {f : q ⟶ p} (hf : IsEtale f) [Mono f] {ι : Type}
    {r : ι → Chart S F} {g : ∀ i, r i ⟶ p} (hg : ∀ i, IsEtale (g i)) {t : ι → Chart S F}
    {a : ∀ i, t i ⟶ q} {b : ∀ i, t i ⟶ r i} (H : ∀ i, IsPullback (a i) (b i) f (g i))
    {M M' : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
    {π : freeSheaf R p ⟶ M} {π' : freeSheaf R q ⟶ M'} (hπ : IsFreeQuotient g π)
    (hπ' : IsFreeQuotient a π') {α : M' ⟶ M} (hα : π' ≫ α = freeYonedaMap f ≫ π) (s : M' ⟶ N) :
    ∃ s' : M ⟶ N, α ≫ s' = s := by
  obtain ⟨x, hx, hx'⟩ := hN.exists_map_eq hf hg (sectionEquiv (π' ≫ s)) fun i t c d h ↦ by
    rw [← (H i).lift_fst c d h, op_comp, N.obj.map_comp, ConcreteCategory.comp_apply,
      ← sectionEquiv_freeYonedaMap_comp, ← Category.assoc, hπ'.map_comp, zero_comp, map_zero,
      map_zero]
  obtain ⟨s', hs'⟩ := hπ.exists_comp_eq (sectionEquiv.symm x) fun i ↦ sectionEquiv.injective <| by
    rw [sectionEquiv_freeYonedaMap_comp, AddEquiv.apply_symm_apply, hx', map_zero]
  have := hπ'.epi
  refine ⟨s', (cancel_epi π').1 (sectionEquiv.injective ?_)⟩
  rw [← Category.assoc, hα, Category.assoc, hs', sectionEquiv_freeYonedaMap_comp,
    AddEquiv.apply_symm_apply, hx]

/-- Injective sheaves are flabby. -/
theorem IsFlabby.of_injective (I : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) [Injective I] :
    IsFlabby I where
  ext_eq_zero x := Ext.eq_zero_of_injective x
  exists_map_eq {p q f} hf _ ι r g hg s h := by
    have : Injective I.obj := Injective.injective_of_adjoint (sheafificationAdjunction _ _) I
    obtain ⟨t, ht, ht'⟩ := exists_map_eq_and_forall_of_injective (I := I.obj) f
      (Sieve.generate (Presieve.ofArrows r g)) s (by
        rintro t a ⟨_, b, _, ⟨i⟩, e⟩
        exact h i t a b e.symm)
    exact ⟨t, ht, fun i ↦ ht' (g i) ⟨_, 𝟙 _, _, ⟨i⟩, Category.id_comp _⟩⟩

/-- The quotient of a free sheaf by the free sheaves of finitely many étale subobjects has no
higher extensions by a flabby sheaf. -/
theorem IsFlabby.ext_isFreeQuotient_eq_zero {N : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
    (hN : IsFlabby N) :
    ∀ {n : ℕ} {p : Chart S F} {q : Fin n → Chart S F} {f : ∀ i, q i ⟶ p} (_ : ∀ i, IsEtale (f i))
      (_ : ∀ i, Mono (f i)) {M : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
      {π : freeSheaf R p ⟶ M} (_ : IsFreeQuotient f π) {m : ℕ} (x : Ext M N (m + 1)), x = 0
  | 0, p, q, f, hf, hf', M, π, hπ, m, x => by
    obtain ⟨r, hr⟩ := hπ.exists_comp_eq (𝟙 _) (fun i ↦ i.elim0)
    have := hπ.epi
    have : r ≫ π = 𝟙 M := by rw [← cancel_epi π, ← Category.assoc, hr, Category.id_comp,
      Category.comp_id]
    rw [← Ext.mk₀_id_comp x, ← this, ← Ext.mk₀_comp_mk₀_assoc,
      hN.ext_eq_zero ((Ext.mk₀ π).comp x _), Ext.comp_zero]
  | n + 1, p, q, f, hf, hf', M, π, hπ, m, x => by
    choose r g g' hg H using fun i : Fin n ↦ (hf i.succ).exists_isBaseChange (f 0)
    have H' (i : Fin n) := (H i).isPullback (hg i) (hf i.succ)
    have hg' (i : Fin n) : Mono (g i) := (H' i).mono_fst_of_mono (hf' i.succ)
    obtain ⟨M', π', hπ'⟩ := exists_isFreeQuotient R fun i : Fin n ↦ f i.succ
    obtain ⟨M'', π'', hπ''⟩ := exists_isFreeQuotient R g
    have := hπ.epi
    have := hπ'.epi
    have := hπ''.epi
    obtain ⟨α, hα⟩ := hπ''.exists_comp_eq (freeYonedaMap (f 0) ≫ π') fun i ↦ by
      rw [freeYonedaMap_comp_comp, (H i).1, ← freeYonedaMap_comp_comp, hπ'.map_comp, comp_zero]
    obtain ⟨β, hβ⟩ := hπ'.exists_comp_eq π fun i ↦ hπ.map_comp i.succ
    have h₀ : α ≫ β = 0 := by
      rw [← cancel_epi π'', ← Category.assoc, hα, Category.assoc, hβ, hπ.map_comp, comp_zero]
    have h₁ : Mono α := by
      obtain ⟨s, hs⟩ := (IsFlabby.of_injective (Injective.under M'')).exists_comp_eq (hf 0)
        (fun i ↦ hf i.succ) H' hπ' hπ'' hα (Injective.ι M'')
      exact mono_of_mono_fac hs
    have h₂ : Epi β := epi_of_epi_fac hβ
    have h₃ : (ShortComplex.mk α β h₀).Exact := by
      refine ShortComplex.exact_of_g_is_cokernel _
        (CokernelCofork.IsColimit.ofπ' β h₀ fun t ht ↦ ?_)
      have h := hπ.exists_comp_eq (π' ≫ t) fun i ↦ by
        cases i using Fin.cases with
        | zero => rw [← Category.assoc, ← hα, Category.assoc, ht, comp_zero]
        | succ i => rw [← Category.assoc, hπ'.map_comp, zero_comp]
      exact ⟨h.choose, by rw [← cancel_epi π', ← Category.assoc, hβ, h.choose_spec]⟩
    have hS : (ShortComplex.mk α β h₀).ShortExact := ⟨h₃⟩
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N x
      (hN.ext_isFreeQuotient_eq_zero (fun i ↦ hf i.succ) (fun i ↦ hf' i.succ) hπ' _) (add_comm 1 m)
    cases m with
    | zero =>
      obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      obtain ⟨s, rfl⟩ := hN.exists_comp_eq (hf 0) (fun i ↦ hf i.succ) H' hπ' hπ'' hα s
      rw [← Ext.mk₀_comp_mk₀, hS.extClass_comp_assoc]
    | succ m =>
      rw [hN.ext_isFreeQuotient_eq_zero hg hg' hπ'' y, Ext.comp_zero]

end FurtherNotions.WebsterWilliamson
