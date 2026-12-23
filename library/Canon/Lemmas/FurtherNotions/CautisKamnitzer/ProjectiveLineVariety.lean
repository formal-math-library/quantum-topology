/-
The projective line with its two charts as a smooth projective variety.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.SmoothVariety
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectiveLine

/-!
# The projective line

The projective line with the charts around its two fixed points, on which the functions are spanned
by the non-negative, the non-positive and all powers of one coordinate, is a smooth projective
variety.
-/

open AlgebraicGeometry GradedRingDiagram ProjectiveLine FurtherTheory.EquivariantSheaf

noncomputable section

namespace FurtherNotions.CautisKamnitzer

/-- Monomials with more exponents are fractions by powers of one monomial. -/
theorem isLocalizationAway_monomials {M M' : AddSubmonoid ℤ} (h : M ≤ M') {a : ℤ} (ha : a ∈ M)
    (ha' : -a ∈ M') (hn : ∀ n ∈ M', ∃ k : ℕ, n + k * a ∈ M) :
    let := (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddSubmonoid.inclusion h)).toRingHom.toAlgebra
    IsLocalization.Away (AddMonoidAlgebra.single (⟨a, ha⟩ : M) (1 : ℂ)) (AddMonoidAlgebra ℂ M') := by
  let f := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddSubmonoid.inclusion h)
  let x := AddMonoidAlgebra.single (⟨a, ha⟩ : M) (1 : ℂ)
  let := f.toRingHom.toAlgebra
  have hf (n : M) (c : ℂ) : f (AddMonoidAlgebra.single n c) =
      AddMonoidAlgebra.single (AddSubmonoid.inclusion h n) c :=
    AddMonoidAlgebra.mapDomain_single
  have hx (k : ℕ) : f (x ^ k) = AddMonoidAlgebra.single (k • AddSubmonoid.inclusion h ⟨a, ha⟩) 1 := by
    rw [map_pow, hf, AddMonoidAlgebra.single_pow, one_pow]
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {y y'} e => ⟨1, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    refine .of_mul_eq_one (AddMonoidAlgebra.single (k • ⟨-a, ha'⟩) 1) ?_
    show f (x ^ k) * _ = 1
    rw [hx, AddMonoidAlgebra.single_mul_single, one_mul, ← smul_add, AddMonoidAlgebra.one_def]
    congr 1
    exact Subtype.ext (by simp)
  · induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨(0, 1), by simp⟩
    | add p q hp hq =>
      obtain ⟨⟨b, s⟩, hb⟩ := hp
      obtain ⟨⟨c, t⟩, hc⟩ := hq
      refine ⟨(b * t.1 + c * s.1, s * t), ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add, ← hb, ← hc]
      ring
    | single n c =>
      obtain ⟨k, hk⟩ := hn n n.2
      refine ⟨(AddMonoidAlgebra.single ⟨_, hk⟩ c, ⟨x ^ k, k, rfl⟩), ?_⟩
      show _ * f (x ^ k) = f _
      rw [hx, hf, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
  · rw [show y = y' from AddMonoidAlgebra.mapDomain_injective
      (AddSubmonoid.inclusion_injective h) e]

/-- The exponents on an intersection of charts. -/
theorem mem_lineWeights_iff {S : {s : Finset (Fin 2) // s.Nonempty}} {n : ℤ} :
    n ∈ lineWeights S ↔ ((1 : Fin 2) ∉ S.1 → 0 ≤ n) ∧ ((0 : Fin 2) ∉ S.1 → n ≤ 0) :=
  Iff.rfl

/-- One of the two charts is there. -/
theorem zero_mem_or_one_mem (S : {s : Finset (Fin 2) // s.Nonempty}) :
    (0 : Fin 2) ∈ S.1 ∨ (1 : Fin 2) ∈ S.1 := by
  obtain ⟨i, hi⟩ := S.2
  fin_cases i
  exacts [Or.inl hi, Or.inr hi]

/-- The functions on a chart are smooth. -/
theorem smooth_projectiveLine (S : {s : Finset (Fin 2) // s.Nonempty}) :
    Algebra.Smooth ℂ (projectiveLine.ring S) := by
  have key {M : AddSubmonoid ℤ} {a : ℤ} (ha : a * a = 1) (hM : ∀ n, n ∈ M ↔ 0 ≤ a * n) :
      Algebra.Smooth ℂ (AddMonoidAlgebra ℂ M) := by
    let e : ℕ ≃+ M :=
      { toFun := fun k => ⟨a * k, (hM _).2 (by rw [← mul_assoc, ha]; omega)⟩
        invFun := fun n => (a * n).toNat
        left_inv := fun k => by simp [← mul_assoc, ha]
        right_inv := fun n => Subtype.ext (by
          show a * ((a * n.1).toNat : ℤ) = n
          rw [Int.toNat_of_nonneg ((hM _).1 n.2), ← mul_assoc, ha, one_mul])
        map_add' := fun k l => Subtype.ext (by simp [mul_add]) }
    have : Algebra.Smooth ℂ (Polynomial ℂ) := {}
    exact .of_equiv ((Polynomial.toFinsuppIsoAlg ℂ).trans (AddMonoidAlgebra.domCongr ℂ ℂ e))
  have h0 (T : {s : Finset (Fin 2) // s.Nonempty}) (hT : (1 : Fin 2) ∉ T.1) :
      Algebra.Smooth ℂ (AddMonoidAlgebra ℂ (lineWeights T)) :=
    key (a := 1) rfl fun n => by
      rw [mem_lineWeights_iff, one_mul]
      exact ⟨fun h => h.1 hT, fun h => ⟨fun _ => h,
        fun h' => absurd ((zero_mem_or_one_mem T).resolve_right hT) h'⟩⟩
  by_cases h1 : (1 : Fin 2) ∈ S.1
  · by_cases h0' : (0 : Fin 2) ∈ S.1
    · let T : {s : Finset (Fin 2) // s.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
      have hT : T ≤ S := Finset.singleton_subset_iff.2 h0'
      let f := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (AddSubmonoid.inclusion (monotone_lineWeights hT))
      have := h0 T (by decide)
      let := f.toRingHom.toAlgebra
      have : IsScalarTower ℂ (AddMonoidAlgebra ℂ (lineWeights T))
        (AddMonoidAlgebra ℂ (lineWeights S)) := .of_algebraMap_eq fun c => (f.commutes c).symm
      have := isLocalizationAway_monomials (monotone_lineWeights hT) (a := 1)
        ⟨fun _ => by omega, fun h => absurd (Finset.mem_singleton_self 0) h⟩
        ⟨fun h => absurd h1 h, fun _ => by omega⟩ fun n _ => ⟨n.natAbs, fun _ => by omega,
          fun h => absurd (Finset.mem_singleton_self 0) h⟩
      have := Algebra.Smooth.of_isLocalization_Away (A := AddMonoidAlgebra ℂ (lineWeights S))
        (AddMonoidAlgebra.single (⟨1, _⟩ : lineWeights T) (1 : ℂ))
      exact .comp ℂ (AddMonoidAlgebra ℂ (lineWeights T)) (AddMonoidAlgebra ℂ (lineWeights S))
    · exact key (a := -1) rfl fun n => by
        rw [mem_lineWeights_iff]
        exact ⟨fun h => by have := h.2 h0'; omega, fun h => ⟨fun h' => absurd h1 h',
          fun _ => by omega⟩⟩
  · exact h0 S h1

/-- The intersection of two opens. -/
theorem isLUB_pair_iff {U V W : {s : Finset (Fin 2) // s.Nonempty}} :
    IsLUB {U, V} W ↔ W.1 = U.1 ∪ V.1 := by
  let J : {s : Finset (Fin 2) // s.Nonempty} := ⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩
  have hJ : IsLUB {U, V} J :=
    ⟨by rintro _ (rfl | rfl); exacts [Finset.subset_union_left, Finset.subset_union_right],
      fun T hT => Finset.union_subset (hT (Set.mem_insert U {V}))
        (hT (Set.mem_insert_of_mem U (Set.mem_singleton V)))⟩
  exact ⟨fun h => congrArg Subtype.val (h.unique hJ), fun h => (Subtype.ext h : W = J) ▸ hJ⟩

/-- A smaller open is where one monomial is not zero, and so are its intersections. -/
theorem exists_exponent (U V : {s : Finset (Fin 2) // s.Nonempty}) :
    ∃ a ∈ lineWeights U, ∀ W T : {s : Finset (Fin 2) // s.Nonempty}, U ≤ W → T.1 = V.1 ∪ W.1 →
      -a ∈ lineWeights T ∧ ∀ n ∈ lineWeights T, ∃ k : ℕ, n + k * a ∈ lineWeights W := by
  have hU := zero_mem_or_one_mem U
  by_cases h1 : (1 : Fin 2) ∈ V.1 ∧ (1 : Fin 2) ∉ U.1
  · have h0 := hU.resolve_right h1.2
    refine ⟨1, ⟨fun _ => by omega, fun h => absurd h0 h⟩, fun W T hW hT => ⟨⟨fun h => ?_, by omega⟩,
      fun n _ => ⟨n.natAbs, fun _ => by omega, fun h => absurd (hW h0) h⟩⟩⟩
    exact absurd (hT ▸ Finset.mem_union_left _ h1.1) h
  by_cases h0 : (0 : Fin 2) ∈ V.1 ∧ (0 : Fin 2) ∉ U.1
  · have h1 := hU.resolve_left h0.2
    refine ⟨-1, ⟨fun h => absurd h1 h, by omega⟩, fun W T hW hT => ⟨⟨by omega, fun h => ?_⟩,
      fun n _ => ⟨n.natAbs, fun h => absurd (hW h1) h, fun _ => by omega⟩⟩⟩
    exact absurd (hT ▸ Finset.mem_union_left _ h0.1) h
  have hVU : V.1 ⊆ U.1 := fun i hi => by
    fin_cases i
    · exact by_contra fun h' => h0 ⟨hi, h'⟩
    · exact by_contra fun h' => h1 ⟨hi, h'⟩
  refine ⟨0, zero_mem _, fun W T hW hT => ⟨by simp, fun n hn => ⟨0, ?_⟩⟩⟩
  obtain rfl : T = W := Subtype.ext (hT.trans (Finset.union_eq_right.2 (hVU.trans hW)))
  simpa using hn

instance : IsSmoothVariety projectiveLine where
  finite := inferInstance
  nonempty := ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩
  exists_isLUB U V :=
    ⟨⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩, isLUB_pair_iff.2 rfl⟩
  smooth := smooth_projectiveLine
  exists_function {U V} _ := by
    obtain ⟨a, ha, key⟩ := exists_exponent U V
    refine ⟨AddMonoidAlgebra.single (⟨a, ha⟩ : lineWeights U) (1 : ℂ), fun {W T} hW hT hlub => ?_⟩
    obtain ⟨ha', hn⟩ := key W T hW (isLUB_pair_iff.1 hlub)
    have := isLocalizationAway_monomials (monotone_lineWeights hT) (monotone_lineWeights hW ha) ha' hn
    have e : projectiveLine.res hW (AddMonoidAlgebra.single (⟨a, ha⟩ : lineWeights U) (1 : ℂ)) =
      AddMonoidAlgebra.single (⟨a, monotone_lineWeights hW ha⟩ : lineWeights W) (1 : ℂ) :=
      AddMonoidAlgebra.mapDomain_single
    rwa [e]
  separated {U V W} hU hV hlub := by
    have hW := isLUB_pair_iff.1 hlub
    let S : Subalgebra ℂ (AddMonoidAlgebra ℂ (lineWeights W)) :=
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (AddSubmonoid.inclusion (monotone_lineWeights hU))).range ⊔
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (AddSubmonoid.inclusion (monotone_lineWeights hV))).range
    refine eq_top_iff.2 fun (x : AddMonoidAlgebra ℂ (lineWeights W)) _ => ?_
    show x ∈ S
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem S
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | single n c =>
      have hn : n.1 ∈ lineWeights U ∨ n.1 ∈ lineWeights V := by
        have h0 := n.2.1
        have h1 := n.2.2
        rw [hW, Finset.mem_union] at h0 h1
        by_cases hU0 : (0 : Fin 2) ∈ U.1 <;> by_cases hU1 : (1 : Fin 2) ∈ U.1 <;>
          simp only [mem_lineWeights_iff, hU0, hU1] at * <;> grind
      obtain hn | hn := hn
      · exact le_sup_left (α := Subalgebra ℂ (AddMonoidAlgebra ℂ (lineWeights W)))
          ⟨AddMonoidAlgebra.single ⟨n, hn⟩ c, AddMonoidAlgebra.mapDomain_single⟩
      · exact le_sup_right (α := Subalgebra ℂ (AddMonoidAlgebra ℂ (lineWeights W)))
          ⟨AddMonoidAlgebra.single ⟨n, hn⟩ c, AddMonoidAlgebra.mapDomain_single⟩

/-- The exponent of the ratio of two coordinates on a chart. -/
theorem ratio_mem (i j : Fin 2) : (j.val - i.val : ℤ) ∈ lineWeights (chart i) := by
  fin_cases i
  · exact ⟨fun _ => by simp, fun h => absurd (Finset.mem_singleton_self 0) h⟩
  · exact ⟨fun h => absurd (Finset.mem_singleton_self 1) h, fun _ => by fin_cases j <;> simp⟩

/-- The ratio of two coordinates on a chart. -/
def ratio (i j : Fin 2) : projectiveLine.ring (chart i) :=
  (AddMonoidAlgebra.single ⟨_, ratio_mem i j⟩ 1 : AddMonoidAlgebra ℂ (lineWeights (chart i)))

/-- Restriction keeps the monomials. -/
theorem res_ratio {i : Fin 2} (j : Fin 2) {S : {s : Finset (Fin 2) // s.Nonempty}}
    (hi : chart i ≤ S) : projectiveLine.res hi (ratio i j) =
      (AddMonoidAlgebra.single ⟨_, monotone_lineWeights hi (ratio_mem i j)⟩ 1 :
        AddMonoidAlgebra ℂ (lineWeights S)) :=
  AddMonoidAlgebra.mapDomain_single

theorem ratio_self (i : Fin 2) : ratio i i = 1 := by
  refine Eq.trans ?_ (AddMonoidAlgebra.one_def (R := ℂ) (M := lineWeights (chart i))).symm
  exact congrArg (AddMonoidAlgebra.single · 1) (Subtype.ext (sub_self _))

/-- The product of the ratios over an intersection of charts is one of them. -/
theorem exists_prod_ratio {i : Fin 2} {S : {s : Finset (Fin 2) // s.Nonempty}} (hi : chart i ≤ S) :
    ∃ j ∈ S.1, ∏ k ∈ S.1, ratio i k = ratio i j ∧ (j = i → S = chart i) := by
  have hiS : i ∈ S.1 := hi (Finset.mem_singleton_self i)
  by_cases h : S.1 = {i}
  · exact ⟨i, hiS, by rw [h, Finset.prod_singleton], fun _ => Subtype.ext h⟩
  · obtain ⟨j, hj, hji⟩ : ∃ j ∈ S.1, j ≠ i := by
      by_contra! hn
      exact h (Finset.eq_singleton_iff_unique_mem.2 ⟨hiS, hn⟩)
    have hS : S.1 = {i, j} := by
      ext k
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ => by omega, by rintro (rfl | rfl) <;> assumption⟩
    exact ⟨j, hj, by rw [hS, Finset.prod_pair hji.symm, ratio_self, one_mul],
      fun h => absurd h hji⟩

/-- The ratios of the coordinates generate the functions on a chart. -/
theorem adjoin_ratio (i : Fin 2) : Algebra.adjoin ℂ (Set.range (ratio i)) = ⊤ := by
  refine eq_top_iff.2 fun (x : AddMonoidAlgebra ℂ (lineWeights (chart i))) _ => ?_
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | single n c =>
    obtain ⟨j, k, hn⟩ : ∃ (j : Fin 2) (k : ℕ), n.1 = k * (j.val - i.val : ℤ) := by
      obtain ⟨n, h1, h0⟩ := n
      fin_cases i
      · exact ⟨1, n.toNat, by simpa using (Int.toNat_of_nonneg (h1 (by decide))).symm⟩
      · exact ⟨0, (-n).toNat, by
          have := Int.toNat_of_nonneg (neg_nonneg.2 (h0 (by decide)))
          simp [this]⟩
    have h : (AddMonoidAlgebra.single ⟨_, ratio_mem i j⟩ 1 :
        AddMonoidAlgebra ℂ (lineWeights (chart i))) ^ k = AddMonoidAlgebra.single n 1 := by
      rw [AddMonoidAlgebra.single_pow, one_pow]
      exact congrArg (AddMonoidAlgebra.single · 1) (Subtype.ext (by simp [hn]))
    have h' : AddMonoidAlgebra.single n c = c • (AddMonoidAlgebra.single n 1 :
        AddMonoidAlgebra ℂ (lineWeights (chart i))) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h', ← h]
    exact Subalgebra.smul_mem (Algebra.adjoin ℂ (Set.range (ratio i)))
      (pow_mem (Algebra.subset_adjoin (Set.mem_range_self j)) k) c

theorem finite_adjoin_ratio (i : Fin 2) :
    Module.Finite (Algebra.adjoin ℂ (Set.range (ratio i))) (projectiveLine.ring (chart i)) := by
  have key (S : Subalgebra ℂ (projectiveLine.ring (chart i))) (hS : S = ⊤) :
      Module.Finite S (projectiveLine.ring (chart i)) := by
    subst hS
    exact ⟨⟨{1}, eq_top_iff.2 fun x _ => by
      rw [Finset.coe_singleton]
      exact Submodule.mem_span_singleton.2 ⟨⟨x, Algebra.mem_top⟩, mul_one x⟩⟩⟩
  exact key _ (adjoin_ratio i)

/-- The projective line is a smooth projective variety. -/
instance : IsSmoothProjective projectiveLine where
  exists_ratio := by
    refine ⟨ratio, ratio_self, fun i j k S hi hj => ?_, fun i S hi => ?_, fun i => ?_⟩
    · rw [res_ratio, res_ratio, res_ratio]
      refine (AddMonoidAlgebra.single_mul_single ..).trans ?_
      rw [one_mul]
      exact congrArg (AddMonoidAlgebra.single · 1) (Subtype.ext (by simp))
    · obtain ⟨j, hj, hprod, hj'⟩ := exists_prod_ratio hi
      rw [hprod]
      have hiS : i ∈ S.1 := hi (Finset.mem_singleton_self i)
      by_cases hji : j = i
      · obtain rfl := hj' hji
        subst hji
        exact isLocalizationAway_monomials le_rfl (ratio_mem j j) (by simp) fun n hn =>
          ⟨0, by simpa using hn⟩
      · refine isLocalizationAway_monomials (monotone_lineWeights hi) (ratio_mem i j)
          ⟨fun h => ?_, fun h => ?_⟩ fun n _ => ⟨n.natAbs, fun h => ?_, fun h => ?_⟩
        · obtain rfl | rfl : i = 1 ∨ j = 1 := by omega
          exacts [absurd hiS h, absurd hj h]
        · obtain rfl | rfl : i = 0 ∨ j = 0 := by omega
          exacts [absurd hiS h, absurd hj h]
        · obtain rfl : i = 0 := by
            by_contra hi
            exact h (Finset.mem_singleton.2 (by omega))
          obtain rfl : j = 1 := by omega
          simpa using neg_le_iff_add_nonneg.1 (neg_abs_le n)
        · obtain rfl : i = 1 := by
            by_contra hi
            exact h (Finset.mem_singleton.2 (by omega))
          obtain rfl : j = 0 := by omega
          simpa using le_abs_self n
    · exact finite_adjoin_ratio i

end FurtherNotions.CautisKamnitzer

end
