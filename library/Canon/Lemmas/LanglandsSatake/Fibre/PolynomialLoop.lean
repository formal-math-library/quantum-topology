import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwasawa
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.PolarForm
import Canon.Lemmas.LanglandsSatake.Fibre.FrameLoop
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow

/-!
# Polynomial loops

The points of the group in the Laurent polynomials are the loops whose values are polynomials in
`t` and `1 / t`.  By the Iwasawa decomposition and the normal form of unipotent loops every class
of loops modulo arcs has one; a loop of level `N` of this kind is `t ^ (-N)` times matrices of
polynomials inverse up to `t ^ (2 N)`, which make sense over the whole line.

## Main definitions

* `LanglandsSatake.laurentPolynomials`, `LanglandsSatake.polynomialLoops`.

## Main results

* `LanglandsSatake.exists_polynomialLoop_mul_arc`: every class has a polynomial loop.
* `LanglandsSatake.exists_scaledFrame_eq`: their frames.
-/

noncomputable section

open LaurentSeries LanglandsStatement Multiplicative
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace LanglandsSatake

variable (k : Type u) [Field k]

/-- The Laurent series with finitely many terms: `k[t, 1 / t]`. -/
def laurentPolynomials : Subalgebra k (LaurentSeries k) where
  carrier := {r | ∃ m : ℤ, ∀ i, m < i → r.coeff i = 0}
  mul_mem' := by
    classical
    rintro r s ⟨m, hr⟩ ⟨m', hs⟩
    refine ⟨m + m', fun i hi => ?_⟩
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨-, -, hp⟩ := Finset.mem_antidiagonal.1 hp
    rcases lt_or_ge m p.1 with h | h
    · rw [hr _ h, zero_mul]
    · rw [hs _ (by omega), mul_zero]
  add_mem' := by
    rintro r s ⟨m, hr⟩ ⟨m', hs⟩
    exact ⟨max m m', fun i hi => by
      simp [hr i ((le_max_left _ _).trans_lt hi), hs i ((le_max_right _ _).trans_lt hi)]⟩
  algebraMap_mem' c := ⟨0, fun i hi => by
    rw [HahnSeries.algebraMap_apply']
    simp [HahnSeries.coeff_single_of_ne hi.ne']⟩

variable {k}

/-- Membership in `k[t, 1 / t]`. -/
theorem mem_laurentPolynomials {r : LaurentSeries k} :
    r ∈ laurentPolynomials k ↔ ∃ m : ℤ, ∀ i, m < i → r.coeff i = 0 :=
  Iff.rfl

/-- Monomials are Laurent polynomials. -/
theorem single_mem_laurentPolynomials (i : ℤ) (c : k) :
    HahnSeries.single i c ∈ laurentPolynomials k :=
  ⟨i, fun _ h => HahnSeries.coeff_single_of_ne h.ne'⟩

/-- Series without terms below `m` and of bounded degree are scaled polynomials. -/
theorem exists_scaledSeries_eq {r : LaurentSeries k} (hr : r ∈ laurentPolynomials k) {m : ℤ}
    (hm : r ∈ degreeGE m) : ∃ p : Polynomial k, scaledSeries m p = r := by
  classical
  obtain ⟨e, he⟩ := hr
  refine ⟨∑ i ∈ Finset.range ((e - m).toNat + 1), Polynomial.monomial i (r.coeff (m + i)),
    HahnSeries.ext (funext fun d => ?_)⟩
  rw [scaledSeries_coeff]
  rcases lt_or_ge d m with hd | hd
  · rw [if_neg (by omega), hm d hd]
  rw [if_pos hd, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rw [show m + ((d - m).toNat : ℤ) = d by omega]
  · exact (he d (by omega)).symm

/-- Scaled polynomials are Laurent polynomials. -/
theorem scaledSeries_mem_laurentPolynomials (m : ℤ) (p : Polynomial k) :
    scaledSeries m p ∈ laurentPolynomials k := by
  refine ⟨m + p.natDegree, fun i hi => ?_⟩
  rw [scaledSeries_coeff, if_pos (by omega)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The loops with values Laurent polynomials: `G(k[t, 1 / t])`. -/
def polynomialLoops : Subgroup (LoopGroup k H k) :=
  (HopfAlgebra.pointsMap k H (laurentPolynomials k).val).range

/-- A loop whose matrices and those of its inverse are Laurent polynomials is polynomial. -/
theorem mem_polynomialLoops_of_matrix (ρ : MatrixRealisation k H) {g : LoopGroup k H k}
    (h : ∀ j a b, ρ.matrix g j a b ∈ laurentPolynomials k)
    (h' : ∀ j a b, ρ.matrix g⁻¹ j a b ∈ laurentPolynomials k) : g ∈ polynomialLoops k H := by
  have hinv : ∀ j a b, ρ.matrix g⁻¹ j a b =
      g.val.ofConv (HopfAlgebra.antipode k (ρ.coeff j a b)) := fun j a b => by
    have e : g = HopfAlgebra.pointsMap k H g.val.ofConv (HopfAlgebra.universalPoint k H) :=
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
    conv_lhs => rw [e, ← map_inv]
    rfl
  have hmem : ∀ a, g.val.ofConv a ∈ laurentPolynomials k := by
    intro a
    suffices hle : (⊤ : Subalgebra k H) ≤ (laurentPolynomials k).comap g.val.ofConv from
      hle (Algebra.mem_top (x := a))
    rw [← ρ.generates]
    refine Algebra.adjoin_le ?_
    simp only [Set.iUnion_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff,
      SetLike.mem_coe, Subalgebra.mem_comap]
    exact fun j a b => ⟨h j a b, hinv j a b ▸ h' j a b⟩
  obtain ⟨g', hg'⟩ := HopfAlgebra.CellDatum.exists_pointsMap_eq
    (φ := (laurentPolynomials k).val) Subtype.val_injective g fun a => ⟨⟨_, hmem a⟩, rfl⟩
  exact ⟨g', hg'⟩

/-- The matrices of a polynomial loop are Laurent polynomials. -/
theorem matrix_mem_laurentPolynomials (ρ : MatrixRealisation k H) {g : LoopGroup k H k}
    (hg : g ∈ polynomialLoops k H) (j : Fin ρ.count) (a b : Fin (ρ.size j)) :
    ρ.matrix g j a b ∈ laurentPolynomials k := by
  obtain ⟨g', rfl⟩ := hg
  exact (g'.val.ofConv (ρ.coeff j a b)).2

/-- **Every class of loops modulo arcs has a polynomial loop.** -/
theorem exists_polynomialLoop_mul_arc [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
    (g : LoopGroup k H k) :
    ∃ g₀ ∈ polynomialLoops k H, ∃ η : ArcGroup k H k,
      g = g₀ * ArcGroup.toLoopGroup k H k η := by
  classical
  have := hG.1
  have := hG.2
  obtain ⟨ι, _, D, b, F, -, -, -, hred, -⟩ := P.exists_cellDatum hG
  have := hred
  have := Fintype.ofFinite ι
  obtain ⟨n, hn, y, η, rfl⟩ := D.exists_loopUnipotent_mul b g
  obtain ⟨ν₀, hν₀, hn₀⟩ := D.exists_mem_unipotentGE b hn
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  -- a coweight below both
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ i, b.IsPos i → -(e : ℤ) ≤ D.P.root' i y := by
    refine ⟨(Finset.univ.sup fun i => (D.P.root' i y).natAbs), fun i _ => ?_⟩
    have := Finset.le_sup (f := fun i => (D.P.root' i y).natAbs) (Finset.mem_univ i)
    omega
  set ν := ν₀ - (e : ℤ) • r
  have hν : ∀ i, b.IsPos i → D.P.root' i ν ≤ D.P.root' i ν₀ ∧ D.P.root' i ν ≤ D.P.root' i y :=
    fun i hi => by
      have h1 := hr i hi
      have h2 := hν₀ i hi
      have h3 := he i hi
      have h4 : (e : ℤ) ≤ (e : ℤ) * D.P.root' i r :=
        le_mul_of_one_le_right (Int.natCast_nonneg _) h1
      simp only [ν, map_sub, map_smul, smul_eq_mul]
      omega
  set L := (Finset.univ.filter fun i => b.IsPos i).toList
  have hL : ∀ i, i ∈ L ↔ b.IsPos i := by simp [L]
  obtain ⟨a, ha, z, hz, rfl⟩ := D.exists_polarForm b (Finset.nodup_toList _) hL
    (ν := ν) (μ := y) (fun i hi => (hν i hi).2) (D.unipotentGE_le b (fun i hi => (hν i hi).1) hn₀)
  obtain ⟨η', hη'⟩ := D.tpow_unipotentGE b y hz
  refine ⟨(L.map fun i => D.x i (a i)).prod * D.tpow (ofAdd y), mul_mem (list_prod_mem ?_) ?_,
    η' * η, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨i, hi, rfl⟩
    have hai : a i ∈ laurentPolynomials k := ⟨D.P.root' i y, fun j hj => by
      by_contra hne
      exact absurd (ha i hi j hne).2 (by omega)⟩
    exact ⟨D.x i (⟨a i, hai⟩ : laurentPolynomials k), D.map_x _ i _⟩
  · have ht : ∀ e : ℤ, ((unitT k ^ e : (LaurentSeries k)ˣ) : LaurentSeries k) ∈
        laurentPolynomials k := fun e => by
      rw [coe_unitT_zpow]
      exact single_mem_laurentPolynomials _ _
    let t : Multiplicative X →* laurentPolynomials k :=
      { toFun := fun χ => ⟨HopfAlgebra.cocharacterPoint (D.P.toLinearMap.flip y) (unitT k) χ, by
          simpa [HopfAlgebra.cocharacterPoint] using ht _⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun χ χ' => Subtype.ext (map_mul _ χ χ') }
    exact ⟨D.tor t, (D.map_tor _ t).trans rfl⟩
  · rw [map_mul, hη']
    simp only [L]
    group

/-- **The frames of a polynomial loop of level `N`**: polynomial matrices, inverse up to
`t ^ (2 N)`. -/
theorem exists_scaledFrame_eq (ρ : MatrixRealisation k H) {N : ℕ} {g : LoopGroup k H k}
    (hg : g ∈ polynomialLoops k H) (hN : ρ.IsBounded N g) (j : Fin ρ.count) :
    ∃ B B' : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (Polynomial k),
      scaledFrame N B = ρ.matrix g j ∧ scaledFrame N B' = ρ.matrix g⁻¹ j ∧
        B' * B = (Polynomial.X ^ (2 * N) : Polynomial k) • 1 := by
  have hb := (ρ.isBounded_iff N).1 hN j
  choose B hB using fun a b => exists_scaledSeries_eq (matrix_mem_laurentPolynomials ρ hg j a b)
    (m := -(N : ℤ)) fun e he => hb.1 a b e he
  choose B' hB' using fun a b =>
    exists_scaledSeries_eq (matrix_mem_laurentPolynomials ρ (inv_mem hg) j a b)
      (m := -(N : ℤ)) fun e he => hb.2 a b e he
  refine ⟨Matrix.of B, Matrix.of B', Matrix.ext hB, Matrix.ext hB', ?_⟩
  refine Matrix.ext fun a c => ?_
  have hinj : Function.Injective (scaledSeries (k := k) (-(N : ℤ) + -(N : ℤ))) := fun p q h => by
    ext i
    have := congrArg (fun r : LaurentSeries k => r.coeff (-(N : ℤ) + -(N : ℤ) + i)) h
    simpa [scaledSeries_coeff] using this
  refine hinj ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, scaledSeries_mul, hB, hB']
  rw [← Matrix.mul_apply, ← ρ.matrix_mul, inv_mul_cancel]
  rw [show ρ.matrix (1 : LoopGroup k H k) j = 1 from
    HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j), Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs
  · rw [mul_one, scaledSeries_X_pow,
      show -(N : ℤ) + -(N : ℤ) + ((2 * N : ℕ) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
  · rw [mul_zero, map_zero]

end LanglandsSatake

end
