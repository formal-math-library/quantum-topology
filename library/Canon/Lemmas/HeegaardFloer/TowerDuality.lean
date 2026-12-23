/-
The bottom of the tower of transposed counts.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Canon.Lemmas.Homology.LevelDuality
import Mathlib.LinearAlgebra.Dual.Basis
import Canon.Lemmas.HeegaardFloer.TowerDuality.Basic

/-!
# The tower of the transposed counts

Counts `c` that lower the degree `M x + 2 i` of `[x, i]` by one have as transpose the counts
`c y x n`, which lower the degree `-M x + 2 i` by one; for the diagram of an oriented
three-manifold these are the counts of the oppositely oriented manifold.  Over a field a class of
the image of `π` in degree `k` is the same as a class of the folded complex with a part on the
generators of the parity of `k` and of degree at most `k`; by duality the transposed complex has
one exactly if the folded complex has a class supported in the complementary degrees.  When the
infinity homology is one copy of the Laurent polynomials, the bottom of the tower changes its sign.

## Main results

* `FloerAnalysis.GradedTower.IsGradedBy.transpose`: the transposed counts are graded by `-M`.
* `FloerAnalysis.GradedTower.isLevelTowerBottom_iff`: the bottom from the folded complex.
* `FloerAnalysis.GradedTower.isLevelTowerBottom_transpose`: **the bottom changes its sign**.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerAnalysis.GradedTower

variable {G : Type*} [Finite G]

section Ring

variable {R : Type*} [CommRing R] {c : G → G → ℤ → R} {M : G → ℤ}

omit [Finite G] in
/-- The transposed counts lower the degree `-M x + 2 i` by one. -/
theorem IsGradedBy.transpose (H : IsGradedBy c M) :
    IsGradedBy (fun x y => c y x) (fun x => -M x) where
  eq_zero_of_neg x y n hn := H.eq_zero_of_neg y x n hn
  degree_eq x y n hn := by
    have := H.degree_eq y x n hn
    omega

variable (H : IsGradedBy c M)
include H

/-- The folded differential squares to zero when that of the infinity complex does. -/
theorem folded_folded (hsq : ∀ v, (levelDifferential c Flavour.infinity.levels)
    ((levelDifferential c Flavour.infinity.levels) v) = 0) (w : G →₀ R) :
    foldedDifferential c (foldedDifferential c w) = 0 := by
  rw [← fold_lift (M := M) 0 w, ← mapDomain_fst_levelDifferential H,
    ← mapDomain_fst_levelDifferential H, hsq, map_zero]

omit H [Finite G] in
/-- Folding forgets the variable. -/
theorem fold_lowerLevel (v : G × Flavour.infinity.levels →₀ R) :
    (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) (lowerLevel R G
      Flavour.infinity.levels v) = (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels
        → G)) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    simp only [lowerLevel, Finsupp.linearCombination_single]
    rw [dif_pos (show (p.2 : ℤ) - 1 ∈ Flavour.infinity.levels from trivial)]
    simp [Finsupp.mapDomain_single]

/-- A polynomial acts on the folding of a cycle by its value at one. -/
theorem exists_smul_cycleClass (P : R[X]) (v : G × Flavour.infinity.levels →₀ R)
    (hv : (levelDifferential c Flavour.infinity.levels) v = 0) :
    ∃ (v' : G × Flavour.infinity.levels →₀ R) (hv' : (levelDifferential c Flavour.infinity.levels)
      v' = 0),
      P • cycleClass (H.commute Flavour.infinity) v hv =
          cycleClass (H.commute Flavour.infinity) v' hv' ∧
        (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) v' = P.eval 1 •
          (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) v := by
  induction P using Polynomial.induction_on generalizing v with
  | C r =>
    exact ⟨r • v, by rw [map_smul, hv, smul_zero], C_smul_cycleClass _ r v hv,
      by rw [map_smul, eval_C]⟩
  | add p q hp hq =>
    obtain ⟨a, ha, ea, fa⟩ := hp v hv
    obtain ⟨b, hb, eb, fb⟩ := hq v hv
    exact ⟨a + b, by rw [map_add, ha, hb, add_zero],
      by rw [add_smul, ea, eb, cycleClass_add], by rw [map_add, fa, fb, eval_add, add_smul]⟩
  | monomial n r ih =>
    obtain ⟨a, ha, ea, fa⟩ := ih v hv
    refine ⟨lowerLevel R G Flavour.infinity.levels a,
      by simpa using pow_apply_cycle (H.commute Flavour.infinity) ha 1, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, mul_comm _ X, mul_smul, ea,
        X_smul_cycleClass (H.commute Flavour.infinity)]
    · rw [fold_lowerLevel, fa, pow_succ, ← mul_assoc, eval_mul_X, mul_one]

/-- **One tower has one folded class**: when `HF^∞` is a copy of the Laurent polynomials, every
folded cycle is a multiple of one of them up to a boundary. -/
theorem exists_folded_generator
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[R[X]] R[T;T⁻¹]) :
    ∃ w₀, ∀ w, foldedDifferential c w = 0 →
      ∃ r : R, w - r • w₀ ∈ LinearMap.range (foldedDifferential c) := by
  classical
  obtain ⟨v₀, hv₀, he₀⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) (e.symm 1)
  refine ⟨(Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) v₀, fun w hw => ?_⟩
  -- a cycle of the infinity complex with folding `w`, from the parts of the two parities
  have hp : ∀ k : ℤ, (levelDifferential c Flavour.infinity.levels) (liftDegree M k (w.filter fun x
    => (2 : ℤ) ∣ k - M x)) = 0 := fun k =>
    differential_lift H ((Finsupp.mem_supported' R _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx)
      (folded_filter_cycle H k hw)
  set v := liftDegree M 0 (w.filter fun x => (2 : ℤ) ∣ 0 - M x) +
    liftDegree M 1 (w.filter fun x => (2 : ℤ) ∣ 1 - M x) with hv_def
  have hv : (levelDifferential c Flavour.infinity.levels) v = 0 :=
    by rw [hv_def, map_add, hp, hp, add_zero]
  have hfold : (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) v = w := by
    rw [hv_def, map_add, fold_lift, fold_lift]
    ext x
    rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases h : (2 : ℤ) ∣ 0 - M x
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow
    (e (cycleClass (H.commute Flavour.infinity) v hv))
  have key : (X ^ n : R[X]) • cycleClass (H.commute Flavour.infinity) v hv =
      P • cycleClass (H.commute Flavour.infinity) v₀ hv₀ := by
    refine e.injective ((map_smul e _ _).trans (Eq.trans ?_ (map_smul e _ _).symm))
    rw [he₀, e.apply_symm_apply, Algebra.smul_def, Algebra.smul_def,
      LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent, mul_one,
      toLaurent_X_pow, hP, mul_comm]
  obtain ⟨a, ha, ea, fa⟩ := exists_smul_cycleClass H (X ^ n) v hv
  obtain ⟨b, hb, eb, fb⟩ := exists_smul_cycleClass H P v₀ hv₀
  obtain ⟨u, hu⟩ := sub_mem_range (H.commute Flavour.infinity) (ea.symm.trans (key.trans eb))
  refine ⟨P.eval 1, (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) u, ?_⟩
  rw [← mapDomain_fst_levelDifferential H, hu, map_sub, fa, fb, hfold, eval_pow, eval_X, one_pow,
    one_smul]

end Ring

section Field

variable {K : Type*} [Field K] {c : G → G → ℤ → K} {M : G → ℤ}

/-- A class of the transposed folded complex with a part on `S` exists exactly if the folded
complex has a class supported in `S`. -/
theorem exists_transpose_iff
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) (S : Set G) :
    (∃ w, foldedDifferential (fun x y => c y x) w = 0 ∧
        w ∉ Finsupp.supported K K Sᶜ ⊔ LinearMap.range (foldedDifferential fun x y => c y x)) ↔
      ∃ z ∈ Finsupp.supported K K S, foldedDifferential c z = 0 ∧
        z ∉ LinearMap.range (foldedDifferential c) := by
  classical
  set dA := foldedDifferential fun x y => c y x
  set dB := foldedDifferential c
  let b : Module.Basis G K (G →₀ K) := Finsupp.basisSingleOne
  have he : ∀ (z : G →₀ K) x, b.toDualEquiv z (Finsupp.single x 1) = z x := fun z x => by
    rw [Module.Basis.toDualEquiv_apply,
      show Finsupp.single x (1 : K) = b x from (congrFun Finsupp.coe_basisSingleOne x).symm,
      Module.Basis.toDual_apply_left]
    rfl
  have hd : ∀ z, b.toDualEquiv (dB z) = dA.dualMap (b.toDualEquiv z) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | single y r =>
      refine b.ext fun x => ?_
      rw [show b x = Finsupp.single x (1 : K) from congrFun Finsupp.coe_basisSingleOne x, he,
        LinearMap.dualMap_apply, Module.Basis.toDualEquiv_apply,
        show Finsupp.single y r = r • b y by simp [b]]
      simp only [map_smul, LinearMap.smul_apply, Finsupp.smul_apply,
        Module.Basis.toDual_apply_right]
      rw [show b y = Finsupp.single y (1 : K) from congrFun Finsupp.coe_basisSingleOne y]
      simp only [dA, dB, b, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
        foldedDifferential_single_apply]
  have hdd : ∀ v, dA (dA v) = 0 := fun v => by
    refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
    obtain ⟨z, rfl⟩ := b.toDualEquiv.surjective φ
    rw [← LinearMap.dualMap_apply, ← hd, ← LinearMap.dualMap_apply, ← hd, hsq, map_zero,
      LinearMap.zero_apply]
  have hann : ∀ z, b.toDualEquiv z ∈ (Finsupp.supported K K Sᶜ).dualAnnihilator ↔
      z ∈ Finsupp.supported K K S := fun z => by
    rw [Submodule.mem_dualAnnihilator]
    refine ⟨fun h => (Finsupp.mem_supported' K _).2 fun x hx => ?_, fun h t ht => ?_⟩
    · rw [← he]
      exact h _ (Finsupp.single_mem_supported K 1 hx)
    · rw [← Finsupp.sum_single t, map_finsuppSum]
      refine Finset.sum_eq_zero fun x hx => ?_
      dsimp only
      rw [show Finsupp.single x (t x) = t x • Finsupp.single x (1 : K) by simp, map_smul, he,
        (Finsupp.mem_supported' K _).1 h x (ht hx), smul_zero]
  refine Iff.trans ?_ ((Homology.exists_class_iff_not_spanned b.toDualEquiv hd hdd
    (Finsupp.supported K K Sᶜ)).symm.trans (exists_congr fun z => and_congr_left' (hann z)))
  simp only [Classical.not_forall, exists_prop, not_exists, not_and]
  refine exists_congr fun w => and_congr_right fun hw => ⟨fun h v hv _ hr => h ?_, fun h h' => ?_⟩
  · exact Submodule.mem_sup.2 ⟨v, hv, w - v, hr, by abel⟩
  · obtain ⟨v, hv, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h'
    rw [map_add, hdd, add_zero] at hw
    exact h v hv hw ⟨u, by abel⟩

variable (H : IsGradedBy c M)
include H

/-- **The bottom from the folded complex**: the least degree of a folded class that has a part on
the generators of its parity and of degree at most it. -/
theorem isLevelTowerBottom_iff (a d : ℚ) :
    IsLevelTowerBottom c M a d ↔ IsLeast {q : ℚ | ∃ k : ℤ,
      (∃ w, foldedDifferential c w = 0 ∧
        w ∉ Finsupp.supported K K {x | 2 ∣ k - M x ∧ M x ≤ k}ᶜ ⊔
          LinearMap.range (foldedDifferential c)) ∧ q = k + a} d := by
  classical
  refine iff_of_eq (congrArg (IsLeast · d) (Set.ext fun q => ?_))
  constructor
  · rintro ⟨k, g, hg, hgi, hne, rfl⟩
    obtain ⟨h, hh, hπ⟩ := exists_mem_infinityPiece H hg hgi
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
    obtain rfl := (mapsToPlus_iff H v hv g).1 hπ
    refine ⟨k, ⟨(Finsupp.lmapDomain K K (Prod.fst : G × Flavour.infinity.levels → G)) v,
      by rw [← mapDomain_fst_levelDifferential H, hv, map_zero],
      fun hmem => hne 1 one_ne_zero ?_⟩, rfl⟩
    refine (C_smul_cycleClass (H.commute Flavour.plus) 1 _ _).trans
      ((cycleClass_eq_zero (H.commute Flavour.plus)).2 ?_)
    rw [one_smul]
    exact (projection_mem_range_iff H hs).2 hmem
  · rintro ⟨k, ⟨w, hw, hn⟩, rfl⟩
    set wk := w.filter fun x => (2 : ℤ) ∣ k - M x with hwk_def
    have hwk : wk ∈ Finsupp.supported K K {x | 2 ∣ k - M x} :=
      (Finsupp.mem_supported' K _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
    have hv := differential_lift H hwk (folded_filter_cycle H k hw)
    refine ⟨k, cycleClass (H.commute Flavour.plus) (plusProjection K G (liftDegree M k wk))
      (by rw [← projection_differential H, hv, map_zero]), ?_,
      Submodule.subset_span ⟨_, (mapsToPlus_iff H _ hv _).2 rfl⟩, fun r hr h0 => hn ?_, rfl⟩
    · refine cycleClass_mem_piece (H.commute Flavour.plus) ?_
      rw [← (Finsupp.filter_eq_self_iff (fun p => levelDegree M p = k) (liftDegree M k wk)).2
        fun p hp => lift_mem hwk (Finsupp.mem_support_iff.2 hp), projection_filter H]
      exact filter_mem_supported _ _
    · have h1 := (projection_mem_range_iff H (lift_mem hwk)).1 ((Submodule.smul_mem_iff _ hr).1
        ((cycleClass_eq_zero (H.commute Flavour.plus)).1
          ((C_smul_cycleClass (H.commute Flavour.plus) r _ _).symm.trans h0)))
      rw [fold_lift] at h1
      rw [← Finsupp.filter_add_filter_not w fun x => (2 : ℤ) ∣ k - M x]
      exact add_mem h1 (Submodule.mem_sup_left ((Finsupp.mem_supported' K _).2 fun x hx =>
        Finsupp.filter_apply_neg _ _ (not_not_intro (not_not.1 hx).1)))

/-- If `b` is the least degree of a folded class with a part on the generators of its parity and of
degree at most it, and there is one folded class, then `-b` is the least degree of one supported in
the generators of the opposite degree at most it. -/
theorem isLeast_supported_class
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0)
    (hone : ∃ w₀, ∀ w, foldedDifferential c w = 0 →
      ∃ r : K, w - r • w₀ ∈ LinearMap.range (foldedDifferential c)) {b : ℤ}
    (hb : IsLeast {k : ℤ | ∃ w, foldedDifferential c w = 0 ∧
      w ∉ Finsupp.supported K K {x | 2 ∣ k - M x ∧ M x ≤ k}ᶜ ⊔
        LinearMap.range (foldedDifferential c)} b) :
    IsLeast {k : ℤ | ∃ z ∈ Finsupp.supported K K {x | 2 ∣ k - -M x ∧ -M x ≤ k},
      foldedDifferential c z = 0 ∧ z ∉ LinearMap.range (foldedDifferential c)} (-b) := by
  classical
  obtain ⟨⟨w, hw, hn⟩, hmin⟩ := hb
  set u := w.filter fun x => (2 : ℤ) ∣ b - M x with hu_def
  have hup : u ∈ Finsupp.supported K K {x | 2 ∣ b - M x} :=
    (Finsupp.mem_supported' K _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
  have hu : foldedDifferential c u = 0 := folded_filter_cycle H b hw
  have hun : u ∉ Finsupp.supported K K {x | 2 ∣ b - M x ∧ M x ≤ b}ᶜ ⊔
      LinearMap.range (foldedDifferential c) := fun h => hn <| by
    rw [← Finsupp.filter_add_filter_not w fun x => (2 : ℤ) ∣ b - M x]
    exact add_mem h (Submodule.mem_sup_left ((Finsupp.mem_supported' K _).2 fun x hx =>
      Finsupp.filter_apply_neg _ _ (not_not_intro (not_not.1 hx).1)))
  constructor
  · have hlow : u ∈ Finsupp.supported K K {x | 2 ∣ b - 2 - M x ∧ M x ≤ b - 2}ᶜ ⊔
        LinearMap.range (foldedDifferential c) := by
      by_contra h
      linarith [hmin ⟨u, hu, h⟩]
    obtain ⟨t, z, ht, -, htz⟩ := exists_filter_eq_add H hup hlow
    rw [← htz, map_add, hsq, add_zero] at hu
    refine ⟨t, fun x hx => ?_, hu, fun hr => hun ?_⟩
    · obtain ⟨hx₁, hx₂ : (2 : ℤ) ∣ b - M x⟩ := ht hx
      have : ¬ M x ≤ b - 2 := fun h => hx₁ ⟨by omega, h⟩
      simp only [Set.mem_ofPred_eq]
      omega
    · exact htz ▸ Submodule.mem_sup_right (add_mem hr ⟨z, rfl⟩)
  · rintro k ⟨z, hzS, hz, hzn⟩
    by_contra hlt
    obtain ⟨w₀, hw₀⟩ := hone
    obtain ⟨r, hr⟩ := hw₀ z hz
    obtain ⟨s, hs⟩ := hw₀ u hu
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hzn (by simpa using hr)
    refine hun ?_
    rw [show u = (s / r) • z + ((u - s • w₀) - (s / r) • (z - r • w₀)) by
      rw [smul_sub, smul_smul, div_mul_cancel₀ s hr0]; abel]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ fun x hx => ?_)
      (sub_mem hs (Submodule.smul_mem _ _ hr))
    have : (2 : ℤ) ∣ k - -M x ∧ -M x ≤ k := hzS hx
    rintro ⟨-, h⟩
    omega

/-- **The bottom of the tower of the transposed counts is the negative one**: for counts over a
field whose infinity complex is a complex with one copy of the Laurent polynomials as homology. -/
theorem isLevelTowerBottom_transpose
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹]) {a d : ℚ}
    (hd : IsLevelTowerBottom c M a d) :
    IsLevelTowerBottom (fun x y => c y x) (fun x => -M x) (-a) (-d) := by
  rw [isLevelTowerBottom_iff H] at hd
  rw [isLevelTowerBottom_iff H.transpose]
  obtain ⟨⟨b, hb, rfl⟩, hmin⟩ := hd
  obtain ⟨h₁, h₂⟩ := isLeast_supported_class H (folded_folded H hsq) (exists_folded_generator H e)
    ⟨hb, fun k hk => by
      have : (b : ℚ) + a ≤ k + a := hmin ⟨k, hk, rfl⟩
      exact_mod_cast (by linarith : (b : ℚ) ≤ k)⟩
  refine ⟨⟨-b, (exists_transpose_iff (folded_folded H hsq) _).2 h₁, by push_cast; ring⟩, ?_⟩
  rintro q ⟨k, hk, rfl⟩
  have : ((-b : ℤ) : ℚ) ≤ k := by
    exact_mod_cast h₂ ((exists_transpose_iff (folded_folded H hsq) _).1 hk)
  push_cast at this
  linarith

end Field

end FloerAnalysis.GradedTower

end
