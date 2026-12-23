/-
Descent for smooth families of elements of a prefactorization algebra.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyCech
import Canon.Lemmas.FurtherNotions.CompletedDescent.FilteredLinear
import Canon.Lemmas.FurtherNotions.CompletedDescent.Gluing
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothClass

/-!
# Smooth families and descent

A differentiable cochain complex has smooth maps from every manifold, and a map of such complexes is
a quasi-isomorphism when it is one on these.  With a partition of unity this follows from the same
for the smooth maps with support in each compact set.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.isQuasiIsoOn_smooth`: descent for smooth families, from
  families with compact support.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)}
  {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)} {ι : Type w} {V : ι → Opens X}
  {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]

/-- The steps of a complete filtration contain zero. -/
theorem IsCompleteFiltration.zero_mem (hS : IsCompleteFiltration F S) (k : ℕ) (U : Opens X)
    (p : ℤ) : 0 ∈ S k U p := by
  obtain ⟨N, hN⟩ := hS.exists_submodule k U p
  exact hN ▸ N.zero_mem

/-- The extension maps respect a complete filtration, as they are products with the unit. -/
theorem IsCompleteFiltration.extend_mem (hS : IsCompleteFiltration F S) {k : ℕ} {U W : Opens X}
    (hU : U ≤ W) {p : ℤ} {a : (F.obj U).X p} (ha : a ∈ S k U p) :
    (F.extend hU).f p a ∈ S k W p := by
  rw [← F.one_mul hU, ← zero_add k]
  exact hS.mul_mem _ _ _ _ 0 k _ ((hS.zero ⊥ 0).ge trivial) a ha

/-- **Limits of families in a class**, as that of the smooth maps, are in it if each form is
additive and vanishes on a step of the filtration. -/
theorem IsCompleteFiltration.exists_limit_families (hS : IsCompleteFiltration F S) {U : Opens X}
    {p : ℤ} (hadd : ∀ φ ∈ probe U p, ∀ x y, φ (x + y) = φ x + φ y)
    (hP : ∀ φ ∈ probe U p, ∃ k, ∀ x ∈ S k U p, φ x = 0) {β : Type*} {K : (β → ℝ) → Prop}
    {b : ℕ → β → (F.obj U).X p} (hb : ∀ k, ∀ φ ∈ probe U p, K fun t => φ (b k t))
    (hbS : ∀ k t, b (k + 1) t - b k t ∈ S k U p) :
    ∃ c : β → (F.obj U).X p, (∀ φ ∈ probe U p, K fun t => φ (c t)) ∧
      ∀ k t, c t - b k t ∈ S k U p := by
  choose c hc using fun t => hS.exists_limit U p (fun k => b k t) fun k => hbS k t
  refine ⟨c, fun φ hφ => ?_, fun k t => hc t k⟩
  obtain ⟨k, hk⟩ := hP φ hφ
  convert hb k φ hφ using 2 with t
  rw [← sub_add_cancel (c t) (b k t), hadd φ hφ, hk _ (hc t k), zero_add]

variable [Algebra ℝ R]

variable [∀ U p, Module ℝ ((F.obj U).X p)] [∀ U p, IsScalarTower ℝ R ((F.obj U).X p)]

/-- The steps of a complete filtration are real subspaces. -/
theorem IsCompleteFiltration.smul_mem (hS : IsCompleteFiltration F S) {k : ℕ} {U : Opens X} {p : ℤ}
    (r : ℝ) {a : (F.obj U).X p} (ha : a ∈ S k U p) : r • a ∈ S k U p := by
  obtain ⟨N, hN⟩ := hS.exists_submodule k U p
  rw [← hN] at ha ⊢
  exact N.smul_of_tower_mem r ha

variable (hP : ∀ {U p}, ∀ φ ∈ probe U p, ∀ (r : ℝ) x, φ (r • x) = r * φ x)
  (hS : IsCompleteFiltration F S) [T2Space N] [IsManifold (𝓡 d) ∞ N]
include hP hS

/-- The families on the cover that are locally smooth with compact support are the smooth ones. -/
theorem glued_cechFamilies (k : ℕ) (m : ℤ) :
    FamilyGluing.Glued (𝓡 d) (fun K : Set N =>
        cechFamilies F S probe (FamilyClass.smooth d K : Set (N → ℝ)) V k m) =
      {c : N → CechFamily F V | ((∀ t (p : ℕ) i q, q ≠ m + p → c t p i q = 0) ∧
        (∀ k t₀, ∃ W ∈ 𝓝 t₀,
          {σ : Σ p : ℕ, Fin (p + 1) → ι | ∃ t ∈ W, c t σ.1 σ.2 (m + σ.1) ∉ S k _ _}.Finite) ∧
        ∀ p i q, ∀ φ ∈ probe _ q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (c t p i q)) ∧
        ∀ t p i q, c t p i q ∈ S k _ q} := by
  refine Set.ext fun c => ⟨fun hc => ?_, fun hc χ hχ hχc => ⟨fun t p i q hq => ?_, fun j => ?_,
    fun p i q φ hφ => ?_, fun t p i q => hS.smul_mem _ (hc.2 t p i q)⟩⟩
  · -- near a point the family is its product with a function
    have hone (t₀ : N) : ∃ χ : N → ℝ, (∀ᶠ t in 𝓝 t₀, χ t = 1) ∧ χ t₀ = 1 ∧
        (fun t => χ t • c t) ∈ cechFamilies F S probe
          (FamilyClass.smooth d (tsupport χ) : Set (N → ℝ)) V k m := by
      let χ : SmoothBumpFunction (𝓡 d) t₀ := Classical.arbitrary _
      exact ⟨χ, χ.eventuallyEq_one, χ.eq_one, hc χ χ.contMDiff χ.hasCompactSupport⟩
    choose χ hχ hχ₀ hχc using hone
    refine ⟨⟨fun t p i q hq => ?_, fun j t₀ => ⟨_, hχ t₀, ((hχc t₀).2.1 j).subset ?_⟩,
      fun p i q φ hφ t₀ => ?_⟩, fun t p i q => ?_⟩
    · simpa [hχ₀] using (hχc t).1 t p i q hq
    · rintro σ ⟨t, ht, h⟩
      refine ⟨t, ?_⟩
      simpa [show χ t₀ t = 1 from ht] using h
    · refine (((hχc t₀).2.2.1 p i q φ hφ).1 t₀).congr_of_eventuallyEq ((hχ t₀).mono fun t ht => ?_)
      simp [ht]
    · simpa [hχ₀] using (hχc t).2.2.2 t p i q
  · dsimp only [Pi.smul_apply]
    rw [hc.1.1 t p i q hq, smul_zero]
  · choose W hW hfin using hc.1.2.1 j
    obtain ⟨s, -, hs⟩ := hχc.elim_nhds_subcover W fun t _ => hW t
    refine (s.finite_toSet.biUnion fun t _ => hfin t).subset ?_
    rintro σ ⟨t, ht⟩
    by_cases h : t ∈ tsupport χ
    · obtain ⟨t₀, ht₀, htW⟩ := mem_iUnion₂.1 (hs h)
      exact mem_biUnion ht₀ ⟨t, htW, fun h' => ht (hS.smul_mem _ h')⟩
    · refine absurd ?_ ht
      dsimp only [Pi.smul_apply]
      rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
      exact hS.zero_mem _ _ _
  · simp only [Pi.smul_apply, hP φ hφ]
    exact ⟨hχ.mul (hc.1.2.2 p i q φ hφ), fun t ht => by
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]⟩

/-- The families on an open that are locally smooth with compact support are the smooth ones. -/
theorem glued_openFamilies (U : Opens X) (k : ℕ) (m : ℤ) :
    FamilyGluing.Glued (𝓡 d) (fun K : Set N =>
        openFamilies F S probe (FamilyClass.smooth d K : Set (N → ℝ)) U k m) =
      {b : N → ∀ q, (F.obj U).X q | (∀ t q, q ≠ m → b t q = 0) ∧
        (∀ q, ∀ φ ∈ probe U q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (b t q)) ∧
          ∀ t q, b t q ∈ S k U q} := by
  refine Set.ext fun b => ⟨fun hb => ?_, fun hb χ hχ hχc => ⟨fun t q hq => ?_, fun q φ hφ => ?_,
    fun t q => hS.smul_mem _ (hb.2.2 t q)⟩⟩
  · choose χ hχ hχ₀ hχb using fun t₀ : N =>
      let χ : SmoothBumpFunction (𝓡 d) t₀ := Classical.arbitrary _
      (⟨χ, χ.eventuallyEq_one, χ.eq_one, hb χ χ.contMDiff χ.hasCompactSupport⟩ :
        ∃ χ : N → ℝ, (∀ᶠ t in 𝓝 t₀, χ t = 1) ∧ χ t₀ = 1 ∧ (fun t => χ t • b t) ∈
          openFamilies F S probe (FamilyClass.smooth d (tsupport χ) : Set (N → ℝ)) U k m)
    refine ⟨fun t q hq => ?_, fun q φ hφ t₀ => ?_, fun t q => ?_⟩
    · simpa [hχ₀] using (hχb t).1 t q hq
    · refine (((hχb t₀).2.1 q φ hφ).1 t₀).congr_of_eventuallyEq ((hχ t₀).mono fun t ht => ?_)
      simp [ht]
    · simpa [hχ₀] using (hχb t).2.2 t q
  · dsimp only [Pi.smul_apply]
    rw [hb.1 t q hq, smul_zero]
  · simp only [Pi.smul_apply, hP φ hφ]
    exact ⟨hχ.mul (hb.2.1 q φ hφ), fun t ht => by
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]⟩

/-- **Descent for smooth families**: if the map of the completed Čech complex of a cover to the
complex of the whole is a quasi-isomorphism on the smooth families with support in each compact set,
it is one on all smooth families. -/
theorem isQuasiIsoOn_smooth [SigmaCompactSpace N]
    (h₀ : ∀ {U p x}, (∀ φ ∈ probe U p, φ x = 0) → x = 0) {U : Opens X} (hV : ∀ i, V i ≤ U) (k : ℕ)
    (h : ∀ K : Set N, IsCompact K → IsQuasiIsoOn
      (cechFamilies F S probe (FamilyClass.smooth d K : Set (N → ℝ)) V k)
      (fun m c t => cechDifferential F S V m (c t))
      (openFamilies F S probe (FamilyClass.smooth d K : Set (N → ℝ)) U k)
      (fun _ b t q => (F.obj U).d (q - 1) q (b t (q - 1)))
      fun c t => cechAugmentation F S V hV (c t)) :
    IsQuasiIsoOn
      (fun m => {c : N → CechFamily F V | ((∀ t (p : ℕ) i q, q ≠ m + p → c t p i q = 0) ∧
        (∀ k t₀, ∃ W ∈ 𝓝 t₀,
          {σ : Σ p : ℕ, Fin (p + 1) → ι | ∃ t ∈ W, c t σ.1 σ.2 (m + σ.1) ∉ S k _ _}.Finite) ∧
        ∀ p i q, ∀ φ ∈ probe _ q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (c t p i q)) ∧
        ∀ t p i q, c t p i q ∈ S k _ q})
      (fun m c t => cechDifferential F S V m (c t))
      (fun m => {b : N → ∀ q, (F.obj U).X q | (∀ t q, q ≠ m → b t q = 0) ∧
        (∀ q, ∀ φ ∈ probe U q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (b t q)) ∧
          ∀ t q, b t q ∈ S k U q})
      (fun _ b t q => (F.obj U).d (q - 1) q (b t (q - 1)))
      fun c t => cechAugmentation F S V hV (c t) := by
  have hr (r : ℝ) (c : CechFamily F V) : r • c = algebraMap ℝ R r • c :=
    funext fun p => funext fun i => funext fun q => (algebraMap_smul R r (c p i q)).symm
  have hr' (r : ℝ) (b : ∀ q, (F.obj U).X q) : r • b = algebraMap ℝ R r • b :=
    funext fun q => (algebraMap_smul R r (b q)).symm
  have hK' {K K' : Set N} (hK : K ⊆ K') : FamilyClass.smooth d K ≤ FamilyClass.smooth d K' :=
    fun _ hf => ⟨hf.1, fun t ht => hf.2 t fun h => ht (hK h)⟩
  have hmul {K : Set N} {f χ : N → ℝ} (hf : f ∈ FamilyClass.smooth d K)
      (hχ : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ χ) :
      (fun t => χ t * f t) ∈ FamilyClass.smooth d (K ∩ tsupport χ) :=
    ⟨hχ.mul hf.1, fun t ht => by
      dsimp only
      by_cases h : t ∈ K
      · rw [image_eq_zero_of_notMem_tsupport fun h' => ht ⟨h, h'⟩, zero_mul]
      · rw [hf.2 t h, mul_zero]⟩
  have hzero (m : ℤ) : IsCompletedCechCochain F S V m 0 :=
    ⟨fun _ _ _ _ => rfl, fun j => finite_empty.subset fun σ hσ => hσ (hS.zero_mem j _ _)⟩
  let L (m : ℤ) : Submodule ℝ (CechFamily F V) :=
    { carrier := {c | IsCompletedCechCochain F S V m c}
      add_mem' := fun {a b} ha hb => by
        simpa using isCompletedCechCochain_smul_add hS ha hb 1
      zero_mem' := hzero m
      smul_mem' := fun r a ha => by
        rw [hr]
        simpa using isCompletedCechCochain_smul_add hS ha (hzero m) (algebraMap ℝ R r) }
  have key := FamilyGluing.isQuasiIsoOn_glued (I := 𝓡 d) (N := N) (S := L) (S' := fun _ => ⊤)
    (C := fun m K => cechFamilies F S probe (FamilyClass.smooth d K : Set (N → ℝ)) V k m)
    (D := fun m K => openFamilies F S probe (FamilyClass.smooth d K : Set (N → ℝ)) U k m)
    (dC := cechDifferential F S V) (dD := fun _ b q => (F.obj U).d (q - 1) q (b (q - 1)))
    (f := cechAugmentation F S V hV) (fun m => ⟨fun hc t => ⟨hc.1 t, fun j =>
      (hc.2.1 j).subset fun σ hσ => ⟨t, hσ⟩⟩, fun hc t ht => ?_, fun K K' hK c hc => ?_,
        fun hc χ hχ => ?_⟩) (fun m => ⟨fun _ _ => trivial, fun hb t ht => ?_,
          fun K K' hK b hb => ?_, fun hb χ hχ => ?_⟩) (fun m r a ha b hb => ?_)
    (fun m r a _ b _ => ?_) (fun m r a ha b hb => ?_) h
  · simpa only [glued_cechFamilies hP hS, glued_openFamilies hP hS] using key
  · exact funext fun p => funext fun i => funext fun q => h₀ fun φ hφ =>
      (hc.2.2.1 p i q φ hφ).2 t ht
  · exact ⟨hc.1, hc.2.1, fun p i q φ hφ => hK' hK (hc.2.2.1 p i q φ hφ), hc.2.2.2⟩
  · refine ⟨fun t p i q hq => ?_, fun j => (hc.2.1 j).subset fun σ ⟨t, ht⟩ =>
      ⟨t, fun h => ht (hS.smul_mem _ h)⟩, fun p i q φ hφ => ?_,
        fun t p i q => hS.smul_mem _ (hc.2.2.2 t p i q)⟩
    · dsimp only [Pi.smul_apply]
      rw [hc.1 t p i q hq, smul_zero]
    · simp only [Pi.smul_apply, hP φ hφ]
      exact hmul (hc.2.2.1 p i q φ hφ) hχ
  · exact funext fun q => h₀ fun φ hφ => (hb.2.1 q φ hφ).2 t ht
  · exact ⟨hb.1, fun q φ hφ => hK' hK (hb.2.1 q φ hφ), hb.2.2⟩
  · refine ⟨fun t q hq => ?_, fun q φ hφ => ?_, fun t q => hS.smul_mem _ (hb.2.2 t q)⟩
    · dsimp only [Pi.smul_apply]
      rw [hb.1 t q hq, smul_zero]
    · simp only [Pi.smul_apply, hP φ hφ]
      exact hmul (hb.2.1 q φ hφ) hχ
  · rw [hr, hr]
    exact cechDifferential_smul_add hS ha hb _
  · rw [hr', hr']
    exact funext fun q => by simp
  · rw [hr, hr']
    exact cechAugmentation_smul_add hS hV ha hb _

end FurtherNotions.PrefactorizationAlgebra
