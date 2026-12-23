/-
Spectral sequences with prescribed finite dimensions.
-/
import Canon.Algebra.Homology.SpectralSequence.Basic
import Canon.Lemmas.Algebra.FinrankAdditive
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spectral sequences with prescribed dimensions

Let `M` and `N` be graded finite-dimensional vector spaces of finite support such that `N` is at
most as large as `M` in every degree and the two total dimensions have the same parity.  Then
there is a spectral sequence of graded vector spaces, each differential homogeneous of some
degree, whose second page is `M` and which collapses to `N`: on each page one differential of
rank one cancels two of the surplus dimensions.

## Main results

* `SyntheticSpectralSequence.exists_finset_subsingleton`: finite dimension bounds the support.
* `SyntheticSpectralSequence.finrank_homology_stepComplex`: one cancellation.
* `SyntheticSpectralSequence.exists_spectralSequence`: the spectral sequence.
-/

open CategoryTheory
open scoped DirectSum

namespace SyntheticSpectralSequence

variable (K : Type) [Field K]

/-- A finite-dimensional direct sum has only finitely many nonzero summands. -/
theorem exists_finset_subsingleton {ι : Type} (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] [Module.Finite K (⨁ i, M i)] :
    ∃ t : Finset ι, ∀ i, i ∉ t → Subsingleton (M i) := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule K (⨁ i, M i)).FG)
  refine ⟨S.biUnion DFinsupp.support, fun i hi => ⟨fun x y => ?_⟩⟩
  have h : ∀ z : ⨁ i, M i, DirectSum.component K ι M i z = 0 := fun z => by
    have hz : z ∈ Submodule.span K (S : Set (⨁ i, M i)) := hS ▸ Submodule.mem_top
    refine (Submodule.span_le (p := LinearMap.ker (DirectSum.component K ι M i))).2 ?_ hz
    exact fun v hv => DFinsupp.notMem_support_iff.1 fun h =>
      hi (Finset.mem_biUnion.2 ⟨v, hv, h⟩)
  have hx := h (DirectSum.lof K ι M i x)
  have hy := h (DirectSum.lof K ι M i y)
  rw [DirectSum.component.lof_self] at hx hy
  rw [hx, hy]

/-- Each summand of a finite-dimensional direct sum is finite-dimensional. -/
theorem finite_summand {ι : Type} (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] [Module.Finite K (⨁ i, M i)] (i : ι) : Module.Finite K (M i) := by
  classical
  refine Module.Finite.of_surjective (DirectSum.component K ι M i) fun x => ?_
  exact ⟨DirectSum.lof K ι M i x, DirectSum.component.lof_self (R := K) i x⟩

/-- The map of coordinate spaces that carries the last coordinate to the first one. -/
noncomputable def lastToFirst (a b : ℕ) : (Fin a → K) →ₗ[K] (Fin b → K) :=
  if h : 0 < a ∧ 0 < b then
    LinearMap.smulRight (LinearMap.proj (⟨a - 1, by omega⟩ : Fin a))
      (Pi.single (⟨0, h.2⟩ : Fin b) (1 : K))
  else 0

/-- The map carrying the last coordinate to the first one has rank one. -/
theorem finrank_range_lastToFirst {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Module.finrank K (LinearMap.range (lastToFirst K a b)) = 1 := by
  have h : LinearMap.range (lastToFirst K a b) = K ∙ (Pi.single (⟨0, hb⟩ : Fin b) (1 : K)) := by
    rw [lastToFirst, dif_pos ⟨ha, hb⟩]
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton, LinearMap.smulRight_apply,
      LinearMap.proj_apply]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Pi.single (⟨a - 1, by omega⟩ : Fin a) c, by rw [Pi.single_eq_same]⟩
  rw [h, finrank_span_singleton]
  exact fun h0 => one_ne_zero (α := K) (by simpa using congrFun h0 (⟨0, hb⟩ : Fin b))

/-- On a space of dimension at least two the map carrying the last coordinate to the first one
squares to zero. -/
theorem lastToFirst_comp_lastToFirst {a : ℕ} (ha : 2 ≤ a) :
    lastToFirst K a a ∘ₗ lastToFirst K a a = 0 := by
  rw [lastToFirst, dif_pos ⟨by omega, by omega⟩]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Pi.smul_apply, LinearMap.zero_apply]
  rw [Pi.single_eq_of_ne (fun h : (⟨a - 1, _⟩ : Fin a) = ⟨0, _⟩ => by
    have := congrArg Fin.val h; simp at this; omega), smul_zero, zero_smul]

/-- The data of a cancellation: a page of dimensions `A` and two degrees `i`, `j` to be cancelled
against each other. -/
def CanCancel (A : ℤ → ℕ) (i j : ℤ) : Prop :=
  0 < A i ∧ 0 < A j ∧ (i = j → 2 ≤ A i)

open Classical in
/-- The differential of a page with dimensions `A`: rank one from degree `i` to degree `j` when
these two can be cancelled, and zero otherwise. -/
noncomputable def stepMap (A : ℤ → ℕ) (i j : ℤ) (x y : ℤ) :
    (Fin (A x) → K) →ₗ[K] (Fin (A y) → K) :=
  if x = i ∧ y = j ∧ CanCancel A i j then lastToFirst K (A x) (A y) else 0

/-- The complex with coordinate spaces of dimensions `A` and the differential
`SyntheticSpectralSequence.stepMap`, homogeneous of degree `j - i`. -/
noncomputable def stepComplex (A : ℤ → ℕ) (i j : ℤ) :
    HomologicalComplex (ModuleCat.{0} K) (ComplexShape.up' (j - i)) where
  X x := ModuleCat.of K (Fin (A x) → K)
  d x y := ModuleCat.ofHom (stepMap K A i j x y)
  shape x y hxy := by
    have : ¬(x = i ∧ y = j ∧ CanCancel A i j) := fun h => hxy (by
      change x + (j - i) = y
      omega)
    simp [stepMap, this]
  d_comp_d' x y z hxy hyz := by
    rw [← ModuleCat.ofHom_comp]
    suffices h : stepMap K A i j y z ∘ₗ stepMap K A i j x y = 0 by rw [h]; rfl
    by_cases h1 : x = i ∧ y = j ∧ CanCancel A i j
    · by_cases h2 : y = i ∧ z = j ∧ CanCancel A i j
      · rw [stepMap, stepMap, if_pos h1, if_pos h2]
        obtain ⟨hx, hy, -, -, h⟩ := h1
        obtain rfl : y = x := h2.1.trans hx.symm
        obtain rfl : z = y := h2.2.1.trans hy.symm
        exact lastToFirst_comp_lastToFirst K (hx ▸ h (hx.symm.trans hy))
      · simp [stepMap, h2]
    · simp [stepMap, h1]

open Classical in
/-- The rank of the differential of a page. -/
theorem finrank_range_stepMap (A : ℤ → ℕ) (i j x y : ℤ) :
    Module.finrank K (LinearMap.range (stepMap K A i j x y)) =
      if x = i ∧ y = j ∧ CanCancel A i j then 1 else 0 := by
  by_cases h : x = i ∧ y = j ∧ CanCancel A i j
  · rw [stepMap, if_pos h, if_pos h]
    obtain ⟨rfl, rfl, hi, hj, -⟩ := h
    exact finrank_range_lastToFirst K hi hj
  · rw [stepMap, if_neg h, if_neg h, LinearMap.range_zero, finrank_bot]

open Classical in
/-- The homology of a page has one dimension less in each of the two cancelled degrees. -/
theorem finrank_homology_stepComplex (A : ℤ → ℕ) (i j δ : ℤ) :
    Module.finrank K ((stepComplex K A i j).homology δ) +
      ((if δ = i ∧ CanCancel A i j then 1 else 0) + (if δ = j ∧ CanCancel A i j then 1 else 0)) =
      A δ := by
  let S := (stepComplex K A i j).sc δ
  have hnext : (ComplexShape.up' (j - i)).next δ = δ + (j - i) :=
    (ComplexShape.up' (j - i)).next_eq' rfl
  have hprev : (ComplexShape.up' (j - i)).prev δ = δ - (j - i) :=
    (ComplexShape.up' (j - i)).prev_eq' (sub_add_cancel δ (j - i))
  have hg : Module.finrank K (LinearMap.range S.g.hom) =
      if δ = i ∧ CanCancel A i j then 1 else 0 := by
    change Module.finrank K (LinearMap.range (stepMap K A i j δ _)) = _
    rw [finrank_range_stepMap]
    refine if_congr ?_ rfl rfl
    rw [hnext]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by omega, h.2⟩⟩
  have hf : Module.finrank K (LinearMap.range S.f.hom) =
      if δ = j ∧ CanCancel A i j then 1 else 0 := by
    change Module.finrank K (LinearMap.range (stepMap K A i j _ δ)) = _
    rw [finrank_range_stepMap]
    refine if_congr ?_ rfl rfl
    rw [hprev]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have : Module.Finite K S.X₂ := inferInstanceAs (Module.Finite K (Fin (A δ) → K))
  have h1 := LinearMap.finrank_range_add_finrank_ker S.g.hom
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have h3 : Module.finrank K (LinearMap.range S.moduleCatToCycles) =
      Module.finrank K (LinearMap.range S.f.hom) := by
    rw [← Submodule.finrank_map_subtype_eq]
    have hc : (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
        LinearMap.range S.f.hom := by
      ext v
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [hc]
  have h4 : Module.finrank K ((stepComplex K A i j).homology δ) =
      Module.finrank K (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  have h5 : Module.finrank K S.X₂ = A δ := Module.finrank_fin_fun K
  omega

/-- Without a cancellable pair the differential of a page is zero. -/
theorem stepComplex_d_eq_zero {A : ℤ → ℕ} {i j : ℤ} (h : ¬CanCancel A i j) (x y : ℤ) :
    (stepComplex K A i j).d x y = 0 := by
  have h' : ¬(x = i ∧ y = j ∧ CanCancel A i j) := fun h' => h h'.2.2
  exact congrArg ModuleCat.ofHom (if_neg h')

/-- Pages that lose, from each to the next, the two dimensions of a cancellation. -/
theorem exists_spectralSequence_of_pages (A : ℕ → ℤ → ℕ) (i j : ℕ → ℤ)
    (hA : ∀ n δ, A (n + 1) δ = Module.finrank K ((stepComplex K (A n) (i n) (j n)).homology δ)) :
    ∃ (k : ℤ → ℤ) (E : SpectralSequence (ModuleCat.{0} K) (fun r => ComplexShape.up' (k r)) 2),
      (∀ (r : ℤ) (hr : 2 ≤ r) (δ : ℤ),
        Nonempty ((E.page r hr).X δ ≃ₗ[K] (Fin (A (r - 2).toNat δ) → K))) ∧
      ∀ N : ℕ, (∀ n, N ≤ n → ¬CanCancel (A n) (i n) (j n)) → E.CollapsesAt (N + 2) := by
  refine ⟨fun r => j (r - 2).toNat - i (r - 2).toNat,
    { page := fun r _ => stepComplex K (A (r - 2).toNat) (i (r - 2).toNat) (j (r - 2).toNat)
      iso := fun r r' δ hrr' hr => ?_ }, fun r hr δ => ⟨LinearEquiv.refl K _⟩,
    fun N hN r hr hNr x y => ?_⟩
  · let C := stepComplex K (A (r - 2).toNat) (i (r - 2).toNat) (j (r - 2).toNat)
    have hn : (r' - 2).toNat = (r - 2).toNat + 1 := by omega
    have : Module.Finite K (C.sc δ).X₂ :=
      inferInstanceAs (Module.Finite K (Fin (A (r - 2).toNat δ) → K))
    have : Module.Finite K (C.homology δ) := by
      have : Module.Finite K (C.sc δ).moduleCatLeftHomologyData.H :=
        Module.Finite.quotient K (LinearMap.range (C.sc δ).moduleCatToCycles)
      exact Module.Finite.equiv (C.sc δ).moduleCatHomologyIso.toLinearEquiv.symm
    have : Module.Free K (C.homology δ) := Module.Free.of_divisionRing K _
    exact (LinearEquiv.ofFinrankEq (R := K) (C.homology δ) (Fin (A (r' - 2).toNat δ) → K)
      (by rw [Module.finrank_fin_fun, hn, hA])).toModuleIso
  · exact stepComplex_d_eq_zero K (hN _ (by omega)) x y

/-- On the page number `n` the entries of a list from the position `2 n` on are left to cancel:
its homology has those from the position `2 (n + 1)` on. -/
theorem finrank_homology_stepComplex_drop (b : ℤ → ℕ) {e₀ : ℤ} (he₀ : b e₀ = 0) {L : List ℤ}
    (hL : Even L.length) (n : ℕ) (δ : ℤ) :
    Module.finrank K ((stepComplex K (fun e => b e + (L.drop (2 * n)).count e)
        (L.getD (2 * n) e₀) (L.getD (2 * n + 1) e₀)).homology δ) =
      b δ + (L.drop (2 * (n + 1))).count δ := by
  classical
  have key := finrank_homology_stepComplex K (fun e => b e + (L.drop (2 * n)).count e)
    (L.getD (2 * n) e₀) (L.getD (2 * n + 1) e₀) δ
  by_cases hn : 2 * n < L.length
  · have hn' : 2 * n + 1 < L.length := by obtain ⟨t, ht⟩ := hL; omega
    obtain ⟨p, hp⟩ : ∃ p, p = L.getD (2 * n) e₀ := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = L.getD (2 * n + 1) e₀ := ⟨_, rfl⟩
    rw [← hp, ← hq] at key ⊢
    have hd : L.drop (2 * n) = p :: q :: L.drop (2 * (n + 1)) := by
      rw [hp, hq, List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ hn',
        List.drop_eq_getElem_cons hn, List.drop_eq_getElem_cons hn']
      rfl
    have hc : CanCancel (fun e => b e + (L.drop (2 * n)).count e) p q := by
      refine ⟨?_, ?_, fun h => ?_⟩
      · simp [hd]
      · simp [hd, List.count_cons]
      · subst h
        simp [hd]
        omega
    have hp' : (δ = p) = (p = δ) := propext eq_comm
    have hq' : (δ = q) = (q = δ) := propext eq_comm
    simp only [hc, and_true] at key
    have hcount : (L.drop (2 * n)).count δ = (L.drop (2 * (n + 1))).count δ +
        (if q = δ then 1 else 0) + (if p = δ then 1 else 0) := by
      simp [hd, List.count_cons]
    rw [hcount] at key
    simp only [hp', hq'] at key
    omega
  · have hnil : L.drop (2 * n) = [] := List.drop_eq_nil_of_le (by omega)
    have hnil' : L.drop (2 * (n + 1)) = [] := List.drop_eq_nil_of_le (by omega)
    have hc : ¬CanCancel (fun e => b e + (L.drop (2 * n)).count e) (L.getD (2 * n) e₀)
        (L.getD (2 * n + 1) e₀) := fun h => by
      have h1 : 0 < b (L.getD (2 * n) e₀) + (L.drop (2 * n)).count (L.getD (2 * n) e₀) := h.1
      rw [List.getD_eq_default _ _ (show L.length ≤ 2 * n by omega), hnil, he₀] at h1
      simp at h1
    simp only [hc, and_false, if_false, add_zero] at key
    rw [key, hnil, hnil']

variable {K}

/-- **A spectral sequence from `M` to `N`.** If `N` is at most as large as `M` in every degree and
the total dimensions have the same parity, a spectral sequence with homogeneous differentials and
finite-dimensional pages starts at `M` and collapses to `N`. -/
theorem exists_spectralSequence (M N : ℤ → Type) [∀ δ, AddCommGroup (M δ)] [∀ δ, Module K (M δ)]
    [∀ δ, AddCommGroup (N δ)] [∀ δ, Module K (N δ)] [Module.Finite K (⨁ δ, M δ)]
    [Module.Finite K (⨁ δ, N δ)] (hle : ∀ δ, Module.finrank K (N δ) ≤ Module.finrank K (M δ))
    (hpar : Even (Module.finrank K (⨁ δ, M δ) + Module.finrank K (⨁ δ, N δ))) :
    ∃ (k : ℤ → ℤ) (E : SpectralSequence (ModuleCat.{0} K) (fun r => ComplexShape.up' (k r)) 2),
      (∀ (r : ℤ) (hr : 2 ≤ r), Module.Finite K (⨁ δ : ℤ, (E.page r hr).X δ)) ∧
      (∀ δ : ℤ, Nonempty ((E.page 2).X δ ≃ₗ[K] M δ)) ∧
      ∃ N₀ : ℤ, E.CollapsesAt N₀ ∧ ∀ (r : ℤ) (hr : 2 ≤ r), N₀ ≤ r →
        ∀ δ : ℤ, Nonempty ((E.page r hr).X δ ≃ₗ[K] N δ) := by
  classical
  have hMfin := fun δ => finite_summand K M δ
  have hNfin := fun δ => finite_summand K N δ
  obtain ⟨t, ht⟩ := exists_finset_subsingleton K M
  let a : ℤ → ℕ := fun δ => Module.finrank K (M δ)
  let b : ℤ → ℕ := fun δ => Module.finrank K (N δ)
  have hNt : ∀ δ, δ ∉ t → Subsingleton (N δ) := fun δ hδ => by
    have h0 : Module.finrank K (N δ) = 0 := by
      have := ht δ hδ
      have h1 := hle δ
      rw [Module.finrank_zero_of_subsingleton (R := K) (M := M δ)] at h1
      omega
    exact Module.finrank_zero_iff.1 h0
  rw [Module.finrank_directSum_of_subsingleton (R := K) M t ht,
    Module.finrank_directSum_of_subsingleton (R := K) N t hNt] at hpar
  let L : List ℤ := t.toList.flatMap fun δ => List.replicate (a δ - b δ) δ
  have hcount : ∀ δ, L.count δ = a δ - b δ := fun δ => by
    have h1 : L.count δ = ∑ e ∈ t, if e = δ then a e - b e else 0 := by
      simp only [L, List.count_flatMap, Function.comp_def, List.count_replicate, beq_iff_eq,
        Finset.sum_map_toList]
    rw [h1, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have := ht δ h
      simp [a, Module.finrank_zero_of_subsingleton]
  have hlen : Even L.length := by
    have h1 : L.length = ∑ δ ∈ t, (a δ - b δ) := by
      simp only [L, List.length_flatMap, List.length_replicate, Finset.sum_map_toList]
    have h2 : ∑ δ ∈ t, (a δ - b δ) + ∑ δ ∈ t, b δ = ∑ δ ∈ t, a δ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun δ _ => Nat.sub_add_cancel (hle δ)
    obtain ⟨u, hu⟩ := hpar
    refine ⟨u - ∑ δ ∈ t, b δ, ?_⟩
    simp only [a, b] at h1 h2 ⊢
    omega
  obtain ⟨e₀, he₀t⟩ := t.exists_notMem
  have he₀ : b e₀ = 0 :=
    haveI := hNt e₀ he₀t
    Module.finrank_zero_of_subsingleton
  let A : ℕ → ℤ → ℕ := fun n e => b e + (L.drop (2 * n)).count e
  obtain ⟨k, E, hE, hcol⟩ := exists_spectralSequence_of_pages K A (fun n => L.getD (2 * n) e₀)
    (fun n => L.getD (2 * n + 1) e₀)
    fun n δ => (finrank_homology_stepComplex_drop K b he₀ hlen n δ).symm
  have hA0 : ∀ δ, A 0 δ = a δ := fun δ => by
    simp only [A, mul_zero, List.drop_zero, hcount]
    exact Nat.add_sub_cancel' (hle δ)
  refine ⟨k, E, fun r hr => ?_, fun δ => ?_, (L.length : ℤ) + 2, hcol L.length fun n hn h => ?_,
    fun r hr hNr δ => ?_⟩
  · have hfinA : ∀ n δ, δ ∉ t → A n δ = 0 := fun n δ hδ => by
      have := ht δ hδ
      have h1 := ((List.drop_sublist (2 * n) L).count_le δ).trans_eq (hcount δ)
      have h2 := hle δ
      simp only [A, a, b, Module.finrank_zero_of_subsingleton (R := K) (M := M δ)] at h1 h2 ⊢
      omega
    have : ∀ δ, Module.Finite K ((E.page r hr).X δ) := fun δ =>
      Module.Finite.equiv (hE r hr δ).some.symm
    have hsub : ∀ δ, δ ∉ t → Subsingleton ((E.page r hr).X δ) := fun δ hδ => by
      refine (Module.finrank_zero_iff (R := K)).1 ?_
      rw [(hE r hr δ).some.finrank_eq, Module.finrank_fin_fun, hfinA _ δ hδ]
    let φ : (⨁ δ, (E.page r hr).X δ) →ₗ[K] ∀ δ : t, (E.page r hr).X δ.1 :=
      LinearMap.pi fun δ => DirectSum.component K ℤ _ δ.1
    refine Module.Finite.of_injective φ fun x y hxy => DFinsupp.ext fun δ => ?_
    by_cases hδ : δ ∈ t
    · exact congrFun hxy ⟨δ, hδ⟩
    · exact (hsub δ hδ).elim _ _
  · have := hMfin δ
    refine ⟨(hE 2 le_rfl δ).some.trans (LinearEquiv.ofFinrankEq _ _ ?_)⟩
    rw [Module.finrank_fin_fun, show ((2 : ℤ) - 2).toNat = 0 from rfl, hA0]
  · have h1 : 0 < b (L.getD (2 * n) e₀) + (L.drop (2 * n)).count (L.getD (2 * n) e₀) := h.1
    rw [List.getD_eq_default _ _ (show L.length ≤ 2 * n by omega),
      List.drop_eq_nil_of_le (show L.length ≤ 2 * n by omega), he₀] at h1
    simp at h1
  · have := hNfin δ
    refine ⟨(hE r hr δ).some.trans (LinearEquiv.ofFinrankEq _ _ ?_)⟩
    simp [A, b, List.drop_eq_nil_of_le (show L.length ≤ 2 * (r - 2).toNat by omega)]

end SyntheticSpectralSequence
