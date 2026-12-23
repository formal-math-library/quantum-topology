import Canon.Lemmas.ClassicalLanglands.Koszul.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The Koszul resolution of a regular family of endomorphisms

For a module `M` over a ring and commuting endomorphisms `f₀, …, f_{n-1}` of which each is
injective on `M` modulo the images of the preceding ones, the iterated cone resolves the quotient
of `M` by all the images. So a triangulated class of the derived category containing `M` contains
the quotient: for `M` free of rank one the quotient is perfect, and so compact. This applies to
the structure sheaf of affine space over the Weyl algebra.

## Main results

* `CochainComplex.quasiIso_iteratedConeAug_of_regular`: the resolution.
* `DerivedCategory.mem_of_regular`: the consequence for triangulated classes.
-/

noncomputable section

open CategoryTheory Limits

universe w v u

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- A family of endomorphisms of `M` is regular with quotient `a : M → N` when `a` is surjective,
its kernel is the sum of the images and each is injective modulo the images of the preceding
ones. -/
def IsRegularFamily {n : ℕ} {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : Fin n → (M →ₗ[R] M)) (a : M →ₗ[R] N) : Prop :=
  Function.Surjective a ∧ LinearMap.ker a = ⨆ i, LinearMap.range (f i) ∧
    ∀ j m, f j m ∈ ⨆ i : {i // i < j}, LinearMap.range (f i.1) →
      m ∈ ⨆ i : {i // i < j}, LinearMap.range (f i.1)

variable {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The endomorphism of the quotient by the image of the first endomorphism. -/
def quotientEndo {n : ℕ} (f : Fin (n + 1) → (M →ₗ[R] M)) (h : ∀ i j, f i ∘ₗ f j = f j ∘ₗ f i)
    (i : Fin n) : (M ⧸ LinearMap.range (f 0)) →ₗ[R] (M ⧸ LinearMap.range (f 0)) :=
  Submodule.mapQ _ _ (f i.succ) fun x ⟨y, hy⟩ ↦
    ⟨f i.succ y, by rw [← hy]; exact LinearMap.congr_fun (h 0 i.succ) y⟩

theorem iSup_range_quotientEndo {n : ℕ} (f : Fin (n + 1) → (M →ₗ[R] M))
    (h : ∀ i j, f i ∘ₗ f j = f j ∘ₗ f i) {p : Fin n → Prop} {p' : Fin (n + 1) → Prop} (h₀ : p' 0)
    (hp : ∀ i, p' i.succ ↔ p i) :
    (⨆ i : {i // p i}, LinearMap.range (quotientEndo f h i.1)).comap
        (LinearMap.range (f 0)).mkQ = ⨆ i : {i // p' i}, LinearMap.range (f i.1) := by
  have e : ∀ i, LinearMap.range (quotientEndo f h i) =
      (LinearMap.range (f i.succ)).map (LinearMap.range (f 0)).mkQ := fun i ↦ by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨(LinearMap.range (f 0)).mkQ z, rfl⟩
  simp only [e, ← Submodule.map_iSup, Submodule.comap_map_eq, Submodule.ker_mkQ]
  apply le_antisymm
  · exact sup_le (iSup_le fun i ↦ le_iSup_of_le ⟨i.1.succ, (hp _).2 i.2⟩ le_rfl)
      (le_iSup_of_le ⟨0, h₀⟩ le_rfl)
  · refine iSup_le fun ⟨i, hi⟩ ↦ ?_
    induction i using Fin.cases with
    | zero => exact le_sup_right
    | succ i => exact le_sup_of_le_left (le_iSup_of_le ⟨i, (hp i).1 hi⟩ le_rfl)

theorem isRegularFamily_quotientEndo {n : ℕ} {f : Fin (n + 1) → (M →ₗ[R] M)}
    (h : ∀ i j, f i ∘ₗ f j = f j ∘ₗ f i) {a : M →ₗ[R] N} (hreg : IsRegularFamily f a) :
    Function.Injective (f 0) ∧ ∃ a' : (M ⧸ LinearMap.range (f 0)) →ₗ[R] N,
      a' ∘ₗ (LinearMap.range (f 0)).mkQ = a ∧ IsRegularFamily (quotientEndo f h) a' := by
  obtain ⟨hs, hk, hj⟩ := hreg
  have hbot : (⨆ i : {i : Fin (n + 1) // i < 0}, LinearMap.range (f i.1)) = ⊥ :=
    iSup_eq_bot.2 fun i ↦ absurd i.2 (by simp)
  refine ⟨?_, Submodule.liftQ _ a (hk ▸ le_iSup (fun i ↦ LinearMap.range (f i)) 0),
    Submodule.liftQ_mkQ _ _ _, ?_, ?_, fun j m hm ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    rw [Submodule.mem_bot]
    have hj' := hj 0 m
    rw [hbot, Submodule.mem_bot, Submodule.mem_bot] at hj'
    exact hj' hm
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  · refine Submodule.comap_injective_of_surjective (f := (LinearMap.range (f 0)).mkQ)
      (Submodule.mkQ_surjective _) ?_
    rw [← LinearMap.ker_comp, Submodule.liftQ_mkQ, hk]
    have := iSup_range_quotientEndo f h (p := fun _ ↦ True) (p' := fun _ ↦ True) trivial
      fun _ ↦ Iff.rfl
    rw [iSup_subtype, iSup_subtype] at this
    simpa using this.symm
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ m
    have e := iSup_range_quotientEndo f h (p := fun i ↦ i < j) (p' := fun i ↦ i < j.succ)
      (Fin.succ_pos j) fun i ↦ Fin.succ_lt_succ_iff
    have hm' : f j.succ x ∈
        (⨆ i : {i // i < j}, LinearMap.range (quotientEndo f h i.1)).comap
          (LinearMap.range (f 0)).mkQ := hm
    rw [e] at hm'
    have := hj j.succ x hm'
    rw [← e] at this
    exact this

/-- The endomorphisms of the complex in degree zero commute. -/
theorem single_map_comm {n : ℕ} {M : ModuleCat.{v} R} (f : Fin n → (M ⟶ M))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (i j : Fin n) :
    (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) 0).map (f i) ≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (f j) =
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (f j) ≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (f i) := by
  rw [← Functor.map_comp, h i j, Functor.map_comp]

/-- The iterated cone of a regular family resolves the quotient. -/
theorem quasiIso_iteratedConeAug_of_regular : ∀ (n : ℕ) {M N : ModuleCat.{v} R}
    (f : Fin n → (M ⟶ M)) (h : ∀ i j, f i ≫ f j = f j ≫ f i) (a : M ⟶ N) (ha : ∀ i, f i ≫ a = 0),
    IsRegularFamily (fun i ↦ (f i).hom) a.hom →
      QuasiIso (iteratedConeAug n (fun i ↦ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (f i)) (single_map_comm f h)
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map a) fun i ↦ by
          rw [← Functor.map_comp, ha i, Functor.map_zero])
  | 0, M, N, f, h, a, ha, ⟨hs, hk, _⟩ => by
    have hinj : Function.Injective a.hom := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i ↦ i.elim0
    have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).2 ⟨hinj, hs⟩
    exact (inferInstance : QuasiIso ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map a))
  | n + 1, M, N, f, h, a, ha, hreg => by
    have h' : ∀ i j, (f i).hom ∘ₗ (f j).hom = (f j).hom ∘ₗ (f i).hom := fun i j ↦ by
      simpa using congrArg ModuleCat.Hom.hom (h j i)
    obtain ⟨hinj, a', ha', hreg'⟩ := isRegularFamily_quotientEndo h' hreg
    let q : M ⟶ ModuleCat.of R (M ⧸ LinearMap.range (f 0).hom) :=
      ModuleCat.ofHom (LinearMap.range (f 0).hom).mkQ
    let g : Fin n → (ModuleCat.of R (M ⧸ LinearMap.range (f 0).hom) ⟶
        ModuleCat.of R (M ⧸ LinearMap.range (f 0).hom)) := fun i ↦
      ModuleCat.ofHom (quotientEndo (fun i ↦ (f i).hom) h' i)
    let b : ModuleCat.of R (M ⧸ LinearMap.range (f 0).hom) ⟶ N := ModuleCat.ofHom a'
    have hq : f 0 ≫ q = 0 := ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)
    have hg : ∀ i j, g i ≫ g j = g j ≫ g i := fun i j ↦ ModuleCat.hom_ext
      (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦
        congrArg Submodule.Quotient.mk (LinearMap.congr_fun (h' j.succ i.succ) x)))
    have hqb : q ≫ b = a := ModuleCat.hom_ext ha'
    have hgb : ∀ i, g i ≫ b = 0 := fun i ↦ ModuleCat.hom_ext
      (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ by
        exact (LinearMap.congr_fun ha' ((f i.succ).hom x)).trans
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ha i.succ)) x)))
    let F (i : Fin (n + 1)) :=
      (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) 0).map (f i)
    let G (i : Fin n) := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (g i)
    let S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) :=
      ShortComplex.mk (F 0) ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map q)
        (by rw [← Functor.map_comp, hq, Functor.map_zero])
    have hS : S.ShortExact := by
      refine ShortComplex.ShortExact.map_of_exact (S := ShortComplex.mk (f 0) q hq) ?_
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0)
      exact
        { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
            (Submodule.Quotient.mk_eq_zero _).1 hx
          mono_f := (ModuleCat.mono_iff_injective _).2 hinj
          epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
    have hqi := mappingCone.quasiIso_descShortComplex hS
    have hf : ∀ i : Fin n, f i.succ ≫ q = q ≫ g i := fun i ↦ ModuleCat.hom_ext rfl
    have hcom : ∀ i : Fin n, coneEndo (F 0) (F i.succ) (single_map_comm f h _ _) ≫
        mappingCone.descShortComplex S = mappingCone.descShortComplex S ≫ G i := fun i ↦
      mappingCone.map_descShortComplex S S
        { τ₁ := F i.succ, τ₂ := F i.succ, τ₃ := G i
          comm₁₂ := (single_map_comm f h _ _).symm
          comm₂₃ := by
            show F i.succ ≫ _ = _ ≫ G i
            simp only [F, G, S, ← Functor.map_comp, hf] }
    have h₁ := quasiIso_iteratedConeMap n
      (fun i ↦ coneEndo (F 0) (F i.succ) (single_map_comm f h _ _)) G
      (fun _ _ ↦ coneEndo_comm _ _ _ _ _ (single_map_comm f h _ _)) (single_map_comm g hg)
      (mappingCone.descShortComplex S) hcom hqi
    have h₂ := quasiIso_iteratedConeAug_of_regular n g hg b hgb hreg'
    have h₃ := iteratedConeMap_aug n
      (fun i ↦ coneEndo (F 0) (F i.succ) (single_map_comm f h _ _)) G
      (fun _ _ ↦ coneEndo_comm _ _ _ _ _ (single_map_comm f h _ _)) (single_map_comm g hg)
      (mappingCone.descShortComplex S) hcom ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map b)
      (fun i ↦ by rw [← Functor.map_comp, hgb i, Functor.map_zero])
    have h₄ : mappingCone.descShortComplex S ≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map b =
        mappingCone.descShortComplex (ShortComplex.mk (F 0) ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map a)
          (by rw [← Functor.map_comp, ha 0, Functor.map_zero])) := by
      refine (descShortComplex_comp S _).trans ?_
      have e : S.g ≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map b =
          (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map a :=
        ((HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) 0).map_comp q b).symm.trans
          (by rw [hqb])
      have key : ∀ (T : CochainComplex (ModuleCat.{v} R) ℤ)
          (t t' : (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) 0).obj M ⟶ T)
          (w : F 0 ≫ t = 0) (w' : F 0 ≫ t' = 0), t = t' →
          (mappingCone.descShortComplex (ShortComplex.mk (F 0) t w) : mappingCone (F 0) ⟶ _) =
            mappingCone.descShortComplex (ShortComplex.mk (F 0) t' w') := by
        rintro T t _ w w' rfl
        rfl
      exact key _ _ _ _ _ e
    have := quasiIso_comp (hφ := h₁) (hφ' := h₂)
    rw [h₃, iteratedConeAug_congr n _ _ (ha' := fun i ↦ by
      rw [← h₄, reassoc_of% hcom i, ← Functor.map_comp, hgb i, Functor.map_zero, comp_zero]) h₄]
      at this
    exact this

end CochainComplex

namespace DerivedCategory

open CochainComplex

/-- A triangulated class containing a module contains the quotient by a regular family. -/
theorem mem_of_regular {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (P : ObjectProperty (DerivedCategory (ModuleCat.{v} R))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {n : ℕ} {M N : ModuleCat.{v} R} (f : Fin n → (M ⟶ M))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (a : M ⟶ N) (ha : ∀ i, f i ≫ a = 0)
    (hreg : IsRegularFamily (fun i ↦ (f i).hom) a.hom)
    (hM : P (Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))) :
    P (Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) := by
  have := quasiIso_iteratedConeAug_of_regular n f h a ha hreg
  exact P.prop_of_iso (asIso (Q.map (iteratedConeAug n (fun i ↦ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (f i))
    (single_map_comm f h) ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map a) fun i ↦ by
      rw [← Functor.map_comp, ha i, Functor.map_zero])))
    (prop_Q_iteratedCone P n _ _ hM)

end DerivedCategory

end
