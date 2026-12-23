/-
Semilinear automorphisms of the lattices that linear forms define.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.BundleAutomorphisms
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Lattices given by linear forms

Let `Φ` be a finitely generated module of linear forms on a vector space.  The vectors on which all
members of `Φ` have values that are regular on the chart `x i ≠ 0` of a projective scheme are the
sections of a bundle.  Semilinear automorphisms that keep `Φ` after a base change are automorphisms
of it.

## Main results

* `FurtherNotions.TorusCentre.IsLinearAut.isBundleAut_of_functionals`
-/

open StatementNotions.GenusOne TensorProduct

namespace FurtherNotions.TorusCentre

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {ι : Type*} {x : ι → K}
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {S F : Type*} [CommRing S] [Algebra R S] [CommRing F] [Algebra R F] [Algebra S F]
  [IsScalarTower R S F] [Algebra K F] [IsScalarTower R K F] {ψ : S ≃+* S} {κ : F ≃+* F} {u : Fˣ}
  {C : ∀ i, Submodule (chartRing R x i) V}

variable (R x) in
/-- The functions on the charts, as the sections of a bundle. -/
def chartFunctions (i : ι) : Submodule (chartRing R x i) K :=
  Submodule.span (chartRing R x i) {1}

theorem mem_chartFunctions {i : ι} {c : K} : c ∈ chartFunctions R x i ↔ c ∈ chartRing R x i := by
  refine Submodule.mem_span_singleton.trans ⟨?_, fun hc => ⟨⟨c, hc⟩, mul_one c⟩⟩
  rintro ⟨b, rfl⟩
  exact (congrArg (· ∈ chartRing R x i) (mul_one (b : K))).mpr b.2

/-- The automorphism `κ` keeps the functions with poles, up to the powers of the factor `u`. -/
theorem IsLinearAut.tmul_one_mem_iff (hκ : IsLinearAut x ψ κ u) (hx : ∀ i, x i ≠ 0) {n : ℕ}
    {c : F} : c ⊗ₜ[K] (1 : K) ∈ twistedSections S F (chartFunctions R x) n ↔
      ((↑u⁻¹ : F) ^ n * κ c) ⊗ₜ[K] (1 : K) ∈ twistedSections S F (chartFunctions R x) n := by
  let e : F ⊗[K] K ≃ₗ[F] F := AlgebraTensorModule.rid K F F
  let σ : F ⊗[K] K ≃+ F ⊗[K] K := e.toAddEquiv.trans (κ.toAddEquiv.trans e.symm.toAddEquiv)
  have hσ (c : F) : σ (c ⊗ₜ 1) = κ c ⊗ₜ 1 := by
    change κ (e (c ⊗ₜ 1)) ⊗ₜ 1 = _
    simp [e]
  have h1 (v : F ⊗[K] K) : ∃ c : F, v = c ⊗ₜ 1 := ⟨e v, (e.symm_apply_apply v).symm⟩
  have hN (c : F) : c ⊗ₜ[K] (1 : K) ∈ extendLattice K S F (Submodule.span R {(1 : K)}) ↔
      ∃ s : S, algebraMap S F s = c := by
    refine ⟨fun h => ?_, fun ⟨s, hs⟩ =>
      hs ▸ tmul_mem_extendLattice K F s (Submodule.mem_span_singleton_self 1)⟩
    have h2 := extendLattice_le (H := (algebraMap S F).range.toAddSubgroup.comap
      (e : F ⊗[K] K →+ F)).2 (fun s v hv => ?_) h
    · obtain ⟨s, hs⟩ := h2
      exact ⟨s, hs.trans (by simp [e])⟩
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
      refine ⟨r • s, ?_⟩
      simp [e, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have h := (hκ.isBundleAut hx (C := chartFunctions R x) (N := Submodule.span R {1}) (σ := σ)
    (fun i => (Submodule.span_span_of_tower R (chartRing R x i) {(1 : K)}).symm) (fun c v => by
      obtain ⟨b, rfl⟩ := h1 v
      rw [smul_tmul', hσ, hσ, smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]) fun v => by
      obtain ⟨b, rfl⟩ := h1 v
      rw [hσ, hN, hN]
      refine ⟨?_, ?_⟩
      · rintro ⟨s, rfl⟩
        exact ⟨ψ s, (hκ.map_algebraMap s).symm⟩
      · rintro ⟨s, hs⟩
        exact ⟨ψ.symm s, κ.injective ((hκ.map_algebraMap _).trans
          ((ψ.apply_symm_apply s).symm ▸ hs))⟩).mem_iff n (c ⊗ₜ 1)
  rwa [hσ, smul_tmul', smul_eq_mul] at h

theorem functionMap_toTensor (z : Extend R S K) :
    functionMap R K S F (Extend.toTensor R S K z) =
      AlgebraTensorModule.rid K F F (vectorMap R K S F K z) := by
  induction z using Extend.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul s c =>
    rw [vectorMap_tmul, AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]
    exact functionMap_tmul R K S F s c

/-- The extension of the lattice is tested by the linear forms. -/
theorem mem_extendLattice_iff_of_functionals [Module.Flat R S] [FiniteDimensional K V]
    (hF : Function.Injective (functionMap R K S F)) {Φ : Submodule R (Module.Dual K V)}
    (hΦ : Φ.FG) (hΦK : Submodule.span K (Φ : Set (Module.Dual K V)) = ⊤) {i : ι}
    (hC : ∀ v, v ∈ C i ↔ ∀ f ∈ Φ, f v ∈ chartRing R x i) {v : F ⊗[K] V} :
    v ∈ extendLattice K S F ((C i).restrictScalars R) ↔ ∀ f ∈ Φ, f.baseChange F v ⊗ₜ[K] (1 : K) ∈
      extendLattice K S F ((chartFunctions R x i).restrictScalars R) := by
  constructor
  · intro hv f hf
    refine (extendLattice_le (H := (extendLattice K S F
      ((chartFunctions R x i).restrictScalars R)).comap ((AlgebraTensorModule.rid K F F).symm ∘ₗ
        f.baseChange F).toAddMonoidHom)).2 (fun s v hv => ?_) hv
    have h := tmul_mem_extendLattice (P := (chartFunctions R x i).restrictScalars R) K F s
      (mem_chartFunctions.2 ((hC v).1 hv f hf))
    rwa [← mul_one (f v), ← smul_eq_mul, ← smul_tmul] at h
  · intro h
    -- the vector comes from `S ⊗ V`
    have h1 (f : Module.Dual K V) : ∃ c, functionMap R K S F c = f.baseChange F v := by
      have hf : f ∈ Submodule.span K (Φ : Set (Module.Dual K V)) := hΦK ▸ Submodule.mem_top
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨z, hz⟩ := h f hf
        refine ⟨Extend.toTensor R S K (Extend.baseMap S (Submodule.subtype _) z), ?_⟩
        rw [functionMap_toTensor]
        exact (congrArg (AlgebraTensorModule.rid K F F) hz).trans (by simp)
      | zero => exact ⟨0, by simp⟩
      | add f g _ _ hf hg =>
        obtain ⟨a, ha⟩ := hf
        obtain ⟨b, hb⟩ := hg
        exact ⟨a + b, by simp [ha, hb]⟩
      | smul c f _ hf =>
        obtain ⟨a, ha⟩ := hf
        exact ⟨1 ⊗ₜ c * a, by simp [ha, functionMap_tmul, Algebra.smul_def]⟩
    obtain ⟨z, rfl⟩ : ∃ z, vectorMap R K S F V z = v := by
      choose c hc using h1
      let b := Module.finBasis K V
      have hb (v : F ⊗[K] V) : ∑ k, Module.Dual.baseChange F (b.coord k) v ⊗ₜ[K] b k = v := by
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v w hv hw => simp only [map_add, add_tmul, Finset.sum_add_distrib, hv, hw]
        | tmul s v =>
          simp only [Module.Dual.baseChange_apply_tmul, smul_tmul, ← tmul_sum]
          exact congrArg (s ⊗ₜ[K] ·) (b.sum_repr v)
      refine ⟨∑ k, c (b.coord k) • Extend.tmul R S 1 (b k), ?_⟩
      rw [map_sum]
      simpa only [vectorMap_smul, hc, vectorMap_tmul, map_one, smul_tmul', smul_eq_mul, mul_one]
        using hb v
    obtain ⟨T, hT⟩ := hΦ
    have h2 (f : Module.Dual K V) (z : Extend R S V) :
        f.baseChange F (vectorMap R K S F V z) ⊗ₜ[K] (1 : K) =
          vectorMap R K S F K (Extend.baseMap S (f.restrictScalars R) z) := by
      induction z using Extend.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, add_tmul, hy, hz]
      | tmul s v =>
        rw [vectorMap_tmul, Module.Dual.baseChange_apply_tmul, smul_tmul, smul_eq_mul, mul_one]
        rfl
    have hT1 (v : V) : (∀ f : T, (f : Module.Dual K V).restrictScalars R v ∈
        (chartFunctions R x i).restrictScalars R) ↔
          v ∈ LinearMap.range ((C i).restrictScalars R).subtype := by
      rw [Submodule.range_subtype]
      refine Iff.trans ⟨fun hv f hf => ?_, fun hv f => ?_⟩ (hC v).symm
      · refine (Submodule.span_le (p := (Subalgebra.toSubmodule (chartRing R x i)).comap
          ((LinearMap.applyₗ v).restrictScalars R))).2 (fun f hf => ?_) (hT ▸ hf)
        exact mem_chartFunctions.1 (hv ⟨f, hf⟩)
      · exact mem_chartFunctions.2 (hv f (hT ▸ Submodule.subset_span f.2))
    obtain ⟨y, rfl⟩ := exists_baseMap_eq _ _ _ hT1 (z := z) fun f => by
      obtain ⟨y, hy⟩ := h f (hT ▸ Submodule.subset_span f.2)
      exact ⟨y, vectorMap_injective R K S F K hF (hy.trans (h2 _ z))⟩
    exact ⟨y, rfl⟩

/-- The sections of the twists are tested by the linear forms. -/
theorem mem_twistedSections_iff_of_functionals [Module.Flat R S] [FiniteDimensional K V]
    (hF : Function.Injective (functionMap R K S F)) {Φ : Submodule R (Module.Dual K V)}
    (hΦ : Φ.FG) (hΦK : Submodule.span K (Φ : Set (Module.Dual K V)) = ⊤)
    (hC : ∀ i v, v ∈ C i ↔ ∀ f ∈ Φ, f v ∈ chartRing R x i) {n : ℕ} {v : F ⊗[K] V} :
    v ∈ twistedSections S F C n ↔ ∀ f ∈ Φ, f.baseChange F v ⊗ₜ[K] (1 : K) ∈
      twistedSections S F (chartFunctions R x) n := by
  rw [mem_twistedSections]
  simp only [mem_extendLattice_iff_of_functionals hF hΦ hΦK (hC _), mem_twistedSections]
  rw [forall_comm]
  refine forall_congr' fun f => ?_
  rw [forall_comm]
  simp only [map_smul, smul_eq_mul, smul_tmul']

/-- **Automorphisms that keep the linear forms** are automorphisms of the bundle. -/
theorem IsLinearAut.isBundleAut_of_functionals [Module.Flat R S] [FiniteDimensional K V]
    (hF : Function.Injective (functionMap R K S F)) (hκ : IsLinearAut x ψ κ u) (hx : ∀ i, x i ≠ 0)
    {Φ : Submodule R (Module.Dual K V)} (hΦ : Φ.FG)
    (hΦK : Submodule.span K (Φ : Set (Module.Dual K V)) = ⊤)
    (hC : ∀ i v, v ∈ C i ↔ ∀ f ∈ Φ, f v ∈ chartRing R x i) {σ : F ⊗[K] V ≃+ F ⊗[K] V}
    (hσ : ∀ (c : F) v, σ (c • v) = κ c • σ v)
    (h₁ : ∀ f ∈ Φ, ∃ g ∈ Submodule.span S (Module.Dual.baseChange F '' Φ),
      ∀ v, f.baseChange F (σ v) = κ (g v))
    (h₂ : ∀ f ∈ Φ, ∃ g ∈ Submodule.span S (Module.Dual.baseChange F '' Φ),
      ∀ v, κ (f.baseChange F v) = g (σ v)) : IsBundleAut S C κ u σ where
  map_smul := hσ
  mem_iff n v := by
    have h {v : F ⊗[K] V} (hv : v ∈ twistedSections S F C n) {g : Module.Dual F (F ⊗[K] V)}
        (hg : g ∈ Submodule.span S (Module.Dual.baseChange F '' Φ)) :
        g v ⊗ₜ[K] (1 : K) ∈ twistedSections S F (chartFunctions R x) n := by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨f, hf, rfl⟩ := hg
        exact (mem_twistedSections_iff_of_functionals hF hΦ hΦK hC).1 hv f hf
      | zero => simp
      | add f g _ _ hf hg => simpa only [LinearMap.add_apply, add_tmul] using add_mem hf hg
      | smul s g _ hg =>
        intro i
        have h := (latticeScalars K S F ((chartFunctions R x i).restrictScalars R)).algebraMap_mem s
          _ (hg i)
        rwa [smul_comm, smul_tmul', smul_eq_mul, ← Algebra.smul_def] at h
    refine ⟨fun hv => ?_, fun hv => ?_⟩ <;>
      refine (mem_twistedSections_iff_of_functionals hF hΦ hΦK hC).2 fun f hf => ?_
    · obtain ⟨g, hg, hfg⟩ := h₁ f hf
      rw [map_smul, hfg, smul_eq_mul, ← hκ.tmul_one_mem_iff hx]
      exact h hv hg
    · obtain ⟨g, hg, hfg⟩ := h₂ f hf
      rw [hκ.tmul_one_mem_iff hx, hfg, ← smul_eq_mul, ← map_smul]
      exact h hv hg

end FurtherNotions.TorusCentre
