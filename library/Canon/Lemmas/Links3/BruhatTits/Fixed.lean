import Canon.Lemmas.BruhatTits.Vertex

/-!
# Vertices of the Bruhat–Tits tree that a group of matrices fixes

Let `R` be a discrete valuation ring with fraction field `K`. These lemmas say which vertices of
the tree of `SL₂(K)` are fixed by some groups of matrices of determinant one.

* `exists_smul_eq_of_finite`: a finite group fixes a vertex, the class of the sum of the images of
  the standard lattice.
* `eq_mk_stdLattice_of_elementary`: two elementary matrices, one upper and one lower triangular,
  whose entries off the diagonal are units of `R`, fix the standard vertex only.
* `exists_upperHom`: the additive group of `K` embeds in `SL₂(K)` as the upper triangular matrices
  with ones on the diagonal.
* `exists_smul_ne_of_upper`: these matrices have no common fixed vertex.
* `forall_smul_eq_iff_exists_gl`: a set of matrices fixes a common vertex exactly when an invertible
  matrix conjugates it into `SL₂(R)`.
* `forall_smul_edge_iff_exists_sl`: a set of matrices fixes both ends of an edge exactly when a
  matrix of determinant one conjugates it into the matrices of `SL₂(R)` whose lower left entry is
  divisible by a uniformiser.
-/

namespace Published3.BruhatTits

open BruhatTitsB Matrix
open scoped Pointwise

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A finite group of matrices of determinant one fixes a vertex of the tree. -/
theorem exists_smul_eq_of_finite (H : Subgroup (SpecialLinearGroup (Fin 2) K)) [Finite H] :
    ∃ v : Vertex R K, ∀ g ∈ H, g • v = v := by
  let N (g : H) : Submodule R (Fin 2 → K) :=
    mapMat ((g : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (stdLattice R K)
  have h1 : N 1 = stdLattice R K := mapMat_one _
  have hL : (⨆ g, N g).IsLattice K := by
    refine ⟨Submodule.fg_iSup _ fun g =>
      (isLattice_mapMat (SpecialLinearGroup.toGL g.1) isLattice_stdLattice).fg, top_unique ?_⟩
    rw [← (isLattice_stdLattice (R := R) (K := K)).span_eq_top, ← h1]
    exact Submodule.span_mono (le_iSup N 1)
  refine ⟨Vertex.mk ⟨⨆ g, N g, hL⟩, fun g hg => (Vertex.smul_mk_eq_mk_iff g _).2 ?_⟩
  refine (Submodule.map_iSup _ N).trans
    ((Equiv.mulLeft (⟨g, hg⟩ : H)).iSup_congr fun h => ?_)
  exact mapMat_mul (g : Matrix (Fin 2) (Fin 2) K)
    ((h : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (stdLattice R K)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A lattice that the matrices with rows `(1, 1)`, `(0, 1)` and `(1, 0)`, `(u, 1)` both map to
itself, where `u` is a unit of `R`, contains with a vector its coordinates on both axes. -/
theorem mem_of_mapMat_elementary_eq {L : Submodule R (Fin 2 → K)} (u : Rˣ)
    (hg : mapMat !![1, 1; 0, 1] L = L) (hh : mapMat !![1, 0; algebraMap R K u, 1] L = L) {x y : K}
    (hxy : ![x, y] ∈ L) : (![x, 0] ∈ L ∧ ![0, x] ∈ L) ∧ ![y, 0] ∈ L ∧ ![0, y] ∈ L := by
  have h1 : ∀ a b : K, ![a, b] ∈ L → ![b, 0] ∈ L := by
    intro a b hab
    have h := L.sub_mem (hg ▸ mulVec_mem_mapMat !![1, 1; 0, 1] hab) hab
    convert h using 1
    ext i
    fin_cases i <;> simp
  have h2 : ∀ a b : K, ![a, b] ∈ L → ![0, a] ∈ L := by
    intro a b hab
    have h := L.smul_mem ((u⁻¹ : Rˣ) : R)
      (L.sub_mem (hh ▸ mulVec_mem_mapMat !![1, 0; algebraMap R K u, 1] hab) hab)
    have h' : !![1, 0; algebraMap R K u, 1] *ᵥ ![a, b] - ![a, b] = ![0, algebraMap R K u * a] := by
      ext i
      fin_cases i <;> simp [mul_comm]
    rwa [h', Matrix.smul_cons, Matrix.smul_cons, smul_zero, Matrix.smul_empty, Algebra.smul_def,
      ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h
  have h3 := h2 x y hxy
  have h4 := h1 x y hxy
  exact ⟨⟨h1 0 x h3, h3⟩, h4, h2 y 0 h4⟩

/-- A vertex that the matrices with rows `(1, 1)`, `(0, 1)` and `(1, 0)`, `(u, 1)` both fix, where
`u` is a unit of `R`, is the class of the standard lattice. -/
theorem eq_mk_stdLattice_of_elementary (u : Rˣ) (g h : SpecialLinearGroup (Fin 2) K)
    (hg : (g : Matrix (Fin 2) (Fin 2) K) = !![1, 1; 0, 1])
    (hh : (h : Matrix (Fin 2) (Fin 2) K) = !![1, 0; algebraMap R K u, 1]) (v : Vertex R K)
    (hgv : g • v = v) (hhv : h • v = v) :
    v = Vertex.mk ⟨stdLattice R K, isLattice_stdLattice⟩ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨M, rfl⟩ := Vertex.exists_mk_eq v
  obtain ⟨k, hk, hk'⟩ := exists_zpow_smul_le_not_le hϖ isLattice_stdLattice M.2
  have hgL : mapMat !![1, 1; 0, 1] (algebraMap R K ϖ ^ k • M.1) = algebraMap R K ϖ ^ k • M.1 := by
    rw [← hg, mapMat_smul, (Vertex.smul_mk_eq_mk_iff g M).1 hgv]
  have hhL : mapMat !![1, 0; algebraMap R K u, 1] (algebraMap R K ϖ ^ k • M.1) =
      algebraMap R K ϖ ^ k • M.1 := by
    rw [← hh, mapMat_smul, (Vertex.smul_mk_eq_mk_iff h M).1 hhv]
  obtain ⟨v, hv, hv'⟩ := SetLike.not_le_iff_exists.1 hk'
  have hunit : ∃ i, v i ≠ 0 ∧ (v i)⁻¹ ∈ Set.range (algebraMap R K) := by
    by_contra! hcon
    refine hv' ((mem_smul_stdLattice_iff hϖ).2 fun i => ?_)
    by_cases h0 : v i = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨r, hr⟩ := mem_stdLattice.1 (hk hv) i
      have hri := hcon i h0
      rw [← hr] at hri ⊢
      obtain ⟨s, rfl⟩ := dvd_of_inv_notMem_range hϖ hri
      exact ⟨s, rfl⟩
  obtain ⟨i, hvi, r, hr⟩ := hunit
  have haxes : ![v i, 0] ∈ algebraMap R K ϖ ^ k • M.1 ∧ ![0, v i] ∈ algebraMap R K ϖ ^ k • M.1 := by
    have h := mem_of_mapMat_elementary_eq u hgL hhL (x := v 0) (y := v 1) (by
      convert hv using 1
      ext j
      fin_cases j <;> rfl)
    fin_cases i
    exacts [h.1, h.2]
  have h1 := Submodule.smul_mem _ r haxes.1
  have h2 := Submodule.smul_mem _ r haxes.2
  have hr1 : r • v i = 1 := by rw [Algebra.smul_def, hr, inv_mul_cancel₀ hvi]
  rw [Matrix.smul_cons, Matrix.smul_cons, hr1, smul_zero, Matrix.smul_empty] at h1 h2
  have hle : stdLattice R K ≤ algebraMap R K ϖ ^ k • M.1 := by
    rw [← span_pair_eq_stdLattice, Submodule.span_le]
    exact Set.pair_subset h1 h2
  refine Vertex.mk_eq_mk_iff.2 ⟨(algebraMap R K ϖ ^ k)⁻¹, inv_ne_zero (zpow_ne_zero _ hϖ'), ?_⟩
  change M.1 = (algebraMap R K ϖ ^ k)⁻¹ • stdLattice R K
  rw [le_antisymm hle hk, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hϖ'), one_smul]

variable (K) in
/-- The additive group of `K` embeds in `SL₂(K)`: a scalar `x` goes to the matrix with rows `(1, x)`
and `(0, 1)`. -/
theorem exists_upperHom : ∃ ρ : Multiplicative K →* SpecialLinearGroup (Fin 2) K,
    ∀ x : K, (ρ (Multiplicative.ofAdd x) : Matrix (Fin 2) (Fin 2) K) = !![1, x; 0, 1] := by
  refine ⟨⟨⟨fun x => ⟨!![1, x.toAdd; 0, 1], by simp⟩, ?_⟩, fun x y => ?_⟩, fun x => rfl⟩
  · exact Subtype.ext (by simp [Matrix.one_fin_two])
  · refine Subtype.ext ?_
    change !![1, x.toAdd + y.toAdd; 0, 1] = !![1, x.toAdd; 0, 1] * !![1, y.toAdd; 0, 1]
    simp [add_comm]

/-- The upper triangular matrices with ones on the diagonal have no common fixed vertex: for every
vertex there is a scalar `x` of `K` for which the matrix with rows `(1, x)` and `(0, 1)` moves it.
-/
theorem exists_smul_ne_of_upper (v : Vertex R K) :
    ∃ x : K, ∀ g : SpecialLinearGroup (Fin 2) K,
      (g : Matrix (Fin 2) (Fin 2) K) = !![1, x; 0, 1] → g • v ≠ v := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq v
  by_contra! hcon
  have hfix : ∀ x : K, mapMat !![1, x; 0, 1] L.1 = L.1 := by
    intro x
    obtain ⟨g, hg, hgL⟩ := hcon x
    rw [← hg, (Vertex.smul_mk_eq_mk_iff g L).1 hgL]
  obtain ⟨w, hw, hw1⟩ : ∃ w ∈ L.1, w 1 ≠ 0 := by
    by_contra! h0
    have h1 : Submodule.span K (L.1 : Set (Fin 2 → K)) ≤
        LinearMap.ker (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K) := Submodule.span_le.2 h0
    rw [L.2.span_eq_top] at h1
    have h2 : (Pi.single 1 1 : Fin 2 → K) ∈ LinearMap.ker (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K) :=
      h1 trivial
    simp at h2
  have haxis : ∀ y : K, ![y, 0] ∈ L.1 := by
    intro y
    have h := L.1.sub_mem (hfix (y * (w 1)⁻¹) ▸ mulVec_mem_mapMat !![1, y * (w 1)⁻¹; 0, 1] hw) hw
    convert h using 1
    ext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, hw1]
  obtain ⟨n, hn⟩ := exists_pow_smul_le hϖ L.2 (isLattice_stdLattice (R := R) (K := K))
  have h1 := mem_stdLattice.1 (hn (Submodule.smul_mem_pointwise_smul _ _ _
    (haxis (algebraMap R K ϖ ^ (-(n : ℤ) - 1))))) 0
  have h2 : algebraMap R K ϖ ^ n * algebraMap R K ϖ ^ (-(n : ℤ) - 1) = algebraMap R K ϖ ^ (-1 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hϖ']
    congr 1
    omega
  have h3 := (zpow_mem_range_iff (K := K) hϖ (-1)).1 (by simpa [h2] using h1)
  omega

/-- Matrices of determinant one have a common fixed vertex exactly when an invertible matrix `a`
conjugates them into `SL₂(R)`. -/
theorem forall_smul_eq_iff_exists_gl (S : Set (SpecialLinearGroup (Fin 2) K)) :
    (∃ v : Vertex R K, ∀ g ∈ S, g • v = v) ↔
      ∃ a : GL (Fin 2) K, ∀ g ∈ S, ∀ i j,
        (((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
          (g : Matrix (Fin 2) (Fin 2) K) * (a : Matrix (Fin 2) (Fin 2) K)) i j ∈
          Set.range (algebraMap R K) := by
  have key : ∀ (a : GL (Fin 2) K) (L : Lattice R K),
      mapMat (a : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) = L.1 →
      ∀ g : SpecialLinearGroup (Fin 2) K, g • Vertex.mk L = Vertex.mk L ↔ ∀ i j,
        (((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
          (g : Matrix (Fin 2) (Fin 2) K) * (a : Matrix (Fin 2) (Fin 2) K)) i j ∈
          Set.range (algebraMap R K) := by
    intro a L haL g
    have hdet : (((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
          (g : Matrix (Fin 2) (Fin 2) K) * (a : Matrix (Fin 2) (Fin 2) K)).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.det_one]
    have hmul : mapMat (((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
          (g : Matrix (Fin 2) (Fin 2) K) * (a : Matrix (Fin 2) (Fin 2) K)) (stdLattice R K) =
        mapMat ((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
          (mapMat (g : Matrix (Fin 2) (Fin 2) K) L.1) := by
      rw [mapMat_mul, mapMat_mul, haL]
    refine (Vertex.smul_mk_eq_mk_iff g L).trans
      (Iff.trans ?_ (mapMat_stdLattice_eq_iff (R := R) ⟨_, hdet⟩))
    refine Iff.trans ?_ (Eq.congr hmul.symm rfl)
    rw [← (mapMat_injective a⁻¹).eq_iff, ← haL, mapMat_inv_mapMat]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq v
    obtain ⟨a, ha⟩ := exists_mapMat_eq L.2
    exact ⟨a, fun g hg => (key a L ha g).1 (hv g hg)⟩
  · rintro ⟨a, ha⟩
    exact ⟨Vertex.mk ⟨_, isLattice_mapMat a isLattice_stdLattice⟩, fun g hg =>
      (key a _ rfl g).2 (ha g hg)⟩

/-- Matrices of determinant one fix both ends of a common edge exactly when a matrix `a` of
determinant one conjugates them into the matrices with entries in `R` whose lower left entry is
divisible by the uniformiser `ϖ`. -/
theorem forall_smul_edge_iff_exists_sl {ϖ : R} (hϖ : Irreducible ϖ)
    (S : Set (SpecialLinearGroup (Fin 2) K)) :
    (∃ v w : Vertex R K, (tree R K).Adj v w ∧ ∀ g ∈ S, g • v = v ∧ g • w = w) ↔
      ∃ a : SpecialLinearGroup (Fin 2) K, ∀ g ∈ S,
        (∀ i j, (a⁻¹ * g * a : SpecialLinearGroup (Fin 2) K) i j ∈ Set.range (algebraMap R K)) ∧
          (algebraMap R K ϖ)⁻¹ * (a⁻¹ * g * a : SpecialLinearGroup (Fin 2) K) 1 0 ∈
            Set.range (algebraMap R K) := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  let L₀ : Lattice R K := ⟨stdLattice R K, isLattice_stdLattice⟩
  let L₁ : Lattice R K := ⟨diagLattice ϖ 0 1, isLattice_diagLattice hϖ' 0 1⟩
  have hadj : (tree R K).Adj (Vertex.mk L₀) (Vertex.mk L₁) := by
    refine (tree_adj_mk_iff hϖ).2 ?_
    change ∃ c : K, c ≠ 0 ∧ algebraMap R K ϖ • diagLattice ϖ 0 1 < c • stdLattice R K ∧
      c • stdLattice R K < diagLattice ϖ 0 1
    rw [← diagLattice_zero_zero ϖ, exists_smul_diagLattice_between_iff hϖ]
    omega
  have hconj : ∀ (a g : SpecialLinearGroup (Fin 2) K) (v : Vertex R K),
      g • a • v = a • v ↔ (a⁻¹ * g * a) • v = v := by
    intro a g v
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  have key : ∀ a g : SpecialLinearGroup (Fin 2) K,
      (g • a • Vertex.mk L₀ = a • Vertex.mk L₀ ∧ g • a • Vertex.mk L₁ = a • Vertex.mk L₁) ↔
        (∀ i j, (a⁻¹ * g * a : SpecialLinearGroup (Fin 2) K) i j ∈ Set.range (algebraMap R K)) ∧
          (algebraMap R K ϖ)⁻¹ * (a⁻¹ * g * a : SpecialLinearGroup (Fin 2) K) 1 0 ∈
            Set.range (algebraMap R K) := by
    intro a g
    rw [hconj, hconj, Vertex.smul_mk_eq_mk_iff, Vertex.smul_mk_eq_mk_iff,
      mapMat_stdLattice_eq_iff, mapMat_diagLattice_zero_one_eq_iff hϖ']
    refine and_congr_right fun h => ⟨fun h' => h'.2.2.1, fun h' => ⟨h 0 0, ?_, h', h 1 1⟩⟩
    exact Subring.mul_mem (algebraMap R K).range ⟨ϖ, rfl⟩ (h 0 1)
  constructor
  · rintro ⟨v, w, hvw, h⟩
    obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_sl_smul_edge hϖ hvw L₀ L₁ rfl rfl
    · exact ⟨a, fun g hg => (key a g).1 (h g hg)⟩
    · exact ⟨a, fun g hg => (key a g).1 (h g hg).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, _, (smul_adj_iff a).2 hadj, fun g hg => (key a g).2 (ha g hg)⟩

end Published3.BruhatTits
