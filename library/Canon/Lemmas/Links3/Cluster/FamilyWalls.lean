import Canon.Lemmas.Cluster.Scattering.Cells
import Canon.Lemmas.Cluster.Scattering.FamilyDiagram
import Canon.Lemmas.Cluster.Scattering.SignConstant

/-!
# Every consistent family of wall functions belongs to a diagram

The functions of a consistent family depend, to each degree, only on the signs of the covectors at a
point. So the hyperplanes fall into finitely many cells to each degree, and walls on these cells
form a diagram with the given functions. This diagram is consistent.

## Main statements

* `Cluster.exists_scatteringDiagram_of_hasSignInvariance`;
* `Cluster.IsConsistentFamily.exists_scatteringDiagram`;
* `Cluster.IsConsistentFamily.of_eq`: only the values at the general points count.
-/

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- A family of series with constant term `1` that depends only on the signs of the degrees is the
family of the wall functions of a diagram. -/
theorem exists_scatteringDiagram_of_hasSignInvariance (hB : ∀ i l : ex, B i l = -B l i)
    (hinj : Function.Injective B.mulVec) {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}
    (hone : ∀ n y, PowerSeries.constantCoeff (F n y) = 1) (hsign : HasSignInvariance F) :
    ∃ 𝔇 : ScatteringDiagram B k, ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        PowerSeries.coeff j (𝔇.wallProductAt N y) = PowerSeries.coeff j (F n y) := by
  classical
  let IsCell : Wall B k → Prop := fun W => ∃ (n : ex →₀ ℕ) (hn : Finset.univ.gcd n = 1)
    (y : ι → ℝ) (hy : IsGenericOn (wallNormal n) y) (j : ℕ) (hj : 0 < j),
      cellCoeff (F n y) j ≠ 0 ∧ W = cellWall hB hinj hn hy.1 (F n y) hj
  -- equal signs give the same constants and the same cell
  have hcongr : ∀ (n : ex →₀ ℕ), Finset.univ.gcd n = 1 → ∀ (y y' : ι → ℝ),
      IsGenericOn (wallNormal n) y → IsGenericOn (wallNormal n) y' → ∀ (j : ℕ),
      (∀ ν : ex →₀ ℕ, ν.degree ≤ j * n.degree →
        SignType.sign (intPairing (wallNormal ν) y') =
          SignType.sign (intPairing (wallNormal ν) y)) →
      ∀ i, 1 ≤ i → i ≤ j → cellCoeff (F n y') i = cellCoeff (F n y) i := by
    intro n hn y y' hy hy' j h
    refine cellCoeff_congr j fun i _ hi => (hsign n hn y y' hy hy' i fun ν hν => h ν ?_).symm
    exact hν.trans (Nat.mul_le_mul_right _ hi)
  have hwallEq : ∀ (n : ex →₀ ℕ) (hn : Finset.univ.gcd n = 1) (y y' : ι → ℝ)
      (hy : IsGenericOn (wallNormal n) y) (hy' : IsGenericOn (wallNormal n) y') (j : ℕ)
      (hj : 0 < j), (∀ ν : ex →₀ ℕ, ν.degree ≤ j * n.degree →
        SignType.sign (intPairing (wallNormal ν) y') =
          SignType.sign (intPairing (wallNormal ν) y)) →
      cellWall hB hinj hn hy'.1 (F n y') hj = cellWall hB hinj hn hy.1 (F n y) hj := by
    intro n hn y y' hy hy' j hj h
    refine Wall.eq_of_data ?_ rfl ?_
    · simp only [cellWall, cellSupport, cellCovectors_congr h]
    · simp only [cellWall, hcongr n hn y y' hy hy' j h j hj le_rfl]
  -- finitely many walls to each order
  have hfin : ∀ N, {W : Wall B k | W ∈ {W | IsCell W} ∧ W.NontrivialAt N}.Finite := by
    intro N
    set box := Finset.Iic (∑ i : ex, Finsupp.single i N)
    let key : Wall B k → (ex →₀ ℕ) × Finset (ι → ℤ) × ℕ → Prop := fun W t =>
      ∃ (hn : Finset.univ.gcd t.1 = 1) (y : ι → ℝ) (hy : IsGenericOn (wallNormal t.1) y)
        (hj : 0 < t.2.2), cellCovectors ex (t.2.2 * t.1.degree) y = t.2.1 ∧
          W = cellWall hB hinj hn hy.1 (F t.1 y) hj
    set covs := ((box.image wallNormal) ∪ (box.image fun ν => -wallNormal ν)).powerset
    refine ((box ×ˢ covs ×ˢ Finset.Icc 1 N).finite_toSet.biUnion fun t _ =>
      Set.Subsingleton.finite (s := {W | key W t}) fun W hW W' hW' => ?_).subset ?_
    · obtain ⟨hn, y, hy, hj, hc, rfl⟩ := hW
      obtain ⟨_, y', hy', _, hc', rfl⟩ := hW'
      refine hwallEq t.1 hn y' y hy' hy t.2.2 hj fun ν hν => ?_
      refine sign_eq_of_mem_cellSupport hn hy' hy ?_ ν hν
      refine ⟨hy.1, ?_⟩
      rw [hc', ← hc]
      exact (mem_cellSupport_self _ hy.1).2
    · rintro W ⟨⟨n, hn, y, hy, j, hj, -, rfl⟩, i', hi', hiN, hcoeff⟩
      simp only [cellWall] at hiN hcoeff
      rw [coeff_levelSeries _ hj, if_neg hi'.ne'] at hcoeff
      obtain rfl : i' = j := by
        by_contra hne
        exact hcoeff (if_neg hne)
      have hdeg := Nat.pos_of_ne_zero fun h0 =>
        ne_zero_of_gcd_eq_one hn ((Finsupp.degree_eq_zero_iff n).1 h0)
      have hjN : i' ≤ N := le_trans (Nat.le_mul_of_pos_right _ hdeg) hiN
      refine Set.mem_iUnion₂.2 ⟨(n, cellCovectors ex (i' * n.degree) y, i'), ?_,
        hn, y, hy, hj, rfl, rfl⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
      refine ⟨mem_Iic_of_degree_le ((Nat.le_mul_of_pos_left _ hj).trans hiN), ?_, hj, hjN⟩
      rw [Finset.mem_powerset]
      intro a ha
      rw [cellCovectors, Finset.mem_image] at ha
      obtain ⟨ν, hν, rfl⟩ := ha
      have hmem := mem_Iic_of_degree_le ((Finset.mem_filter.1 hν).2.1.trans hiN)
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ν, hmem, rfl⟩)
  let 𝔇 : ScatteringDiagram B k := ⟨{W | IsCell W}, hfin⟩
  refine ⟨𝔇, fun n hn y hy N j hj => ?_⟩
  have hdeg := Nat.pos_of_ne_zero fun h0 =>
    ne_zero_of_gcd_eq_one hn ((Finsupp.degree_eq_zero_iff n).1 h0)
  set f := F n y
  set I := (Finset.Icc 1 (N / n.degree)).filter fun i => cellCoeff f i ≠ 0
  have hI : ∀ i ∈ I, 0 < i := fun i hi => (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).1
  let w : {i // i ∈ I} → Wall B k := fun i => cellWall hB hinj hn hy.1 f (hI i i.2)
  have hwinj : Function.Injective w := fun a b hab => by
    have h := congrArg (fun W : Wall B k => PowerSeries.coeff (a : ℕ) W.series) hab
    simp only [w, cellWall, coeff_levelSeries _ (hI a a.2),
      coeff_levelSeries _ (hI b b.2), if_neg (hI a a.2).ne'] at h
    refine Subtype.ext (by_contra fun hne => (Finset.mem_filter.1 a.2).2 ?_)
    simpa [hne] using h
  have hset : 𝔇.wallsAt N y = Finset.univ.image w := by
    ext W
    rw [ScatteringDiagram.mem_wallsAt]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨n', hn', y', hy', j', hj', hne, rfl⟩, hyW, i, hi, hiN, hcoeff⟩
      obtain rfl : n' = n := hy.normal_eq hn hn' hyW.1
      simp only [cellWall] at hiN hcoeff hyW
      rw [coeff_levelSeries _ hj', if_neg hi.ne'] at hcoeff
      obtain rfl : i = j' := by
        by_contra hne'
        exact hcoeff (if_neg hne')
      have hs := sign_eq_of_mem_cellSupport hn hy' hy hyW
      have hc := hcongr n' hn y' y hy' hy i hs i hi le_rfl
      exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi, (Nat.le_div_iff_mul_le hdeg).2 hiN⟩,
        by rw [hc]; exact hne⟩⟩, hwallEq n' hn y' y hy' hy i hi hs⟩
    · rintro ⟨⟨i, hiI⟩, rfl⟩
      obtain ⟨hiIcc, hne⟩ := Finset.mem_filter.1 hiI
      refine ⟨⟨n, hn, y, hy, i, hI i hiI, hne, rfl⟩, mem_cellSupport_self _ hy.1, i, hI i hiI,
        (Nat.le_div_iff_mul_le hdeg).1 (Finset.mem_Icc.1 hiIcc).2, ?_⟩
      simp only [w, cellWall, coeff_levelSeries _ (hI i hiI), if_neg (hI i hiI).ne']
      simpa using hne
  rw [ScatteringDiagram.wallProductAt, hset, Finset.prod_image hwinj.injOn,
    show (∏ a, (w a).series) = ∏ i ∈ I, levelSeries (cellCoeff f i) i from
      Finset.prod_coe_sort I fun i => levelSeries (cellCoeff f i) i,
    show (∏ i ∈ I, levelSeries (cellCoeff f i) i) =
        ∏ i ∈ Finset.Icc 1 (N / n.degree), levelSeries (cellCoeff f i) i from
      Finset.prod_filter_of_ne (p := fun i => cellCoeff f i ≠ 0) fun i _ h h0 => h (by
        rw [h0, levelSeries, map_zero, zero_mul, add_zero]),
    coeff_prod_levelSeries (hone n y) _ j ((Nat.le_div_iff_mul_le hdeg).2 hj)]

variable [DecidableEq ι] {q : kˣ} {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}

/-- Only the values of a family at the general points of the hyperplanes count. -/
theorem IsConsistentFamily.of_eq (hF : IsConsistentFamily B q F)
    {F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}
    (hone : ∀ n y, PowerSeries.constantCoeff (F' n y) = 1)
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y, IsGenericOn (wallNormal n) y →
      F' n y = F n y) : IsConsistentFamily B q F' := by
  refine ⟨hone, fun γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m => ?_⟩
  have key : ∀ {γ : ℝ → ι → ℝ} {ts : List ℝ} {n : ℝ → ex →₀ ℕ}, IsGenericPath γ →
      IsCrossingTimes γ ν.degree ts n → ts.map (crossingEvent F' γ n) =
        ts.map (crossingEvent F γ n) := by
    intro γ ts n hγ hts
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨⟨ht0, ht1⟩, hprim, -, hzero⟩ := hts.2.1 t ht
    rw [crossingEvent, h _ hprim _ (hγ.2.2.2.2 t ⟨ht0.le, ht1.le⟩ _
      (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hprim)) hzero).1]
    rfl
  rw [key hγ hts, key hγ' hts']
  exact hF.2 γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m

/-- **Every consistent family belongs to a consistent diagram**: at the general points of the
hyperplanes the functions of the family are those of the diagram. -/
theorem IsConsistentFamily.exists_scatteringDiagram (hF : IsConsistentFamily B q F)
    (hB : ∀ i l : ex, B i l = -B l i) (hinj : Function.Injective B.mulVec) :
    ∃ 𝔇 : ScatteringDiagram B k, 𝔇.IsQuantumConsistent q ∧ ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 →
      ∀ y, IsGenericOn (wallNormal n) y → 𝔇.wallFunctionAt n y = F n y := by
  obtain ⟨𝔇, h⟩ := exists_scatteringDiagram_of_hasSignInvariance hB hinj hF.1
    fun n hn y y' hy hy' j hs =>
      hF.coeff_eq_of_sign_eq hn hy hy' (fun ν hν => (hs ν hν).symm) le_rfl
  have h' : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y, IsGenericOn (wallNormal n) y →
      𝔇.wallFunctionAt n y = F n y := fun n hn y hy => by
    ext j
    rw [ScatteringDiagram.coeff_wallFunctionAt 𝔇 hn hy le_rfl, h n hn y hy _ j le_rfl]
  exact ⟨𝔇, ScatteringDiagram.isQuantumConsistent_of_isConsistentFamily hB
    (hF.of_eq 𝔇.constantCoeff_wallFunctionAt h'), h'⟩

end Cluster
