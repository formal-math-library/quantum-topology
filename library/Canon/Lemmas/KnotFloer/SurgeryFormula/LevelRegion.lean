/-
Maps from a complex of pairs of a generator and a level to the regions of a knot complex.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.ALG.LevelPieces
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.SURG.HookInvariance
import Canon.Lemmas.KnotFloer.SurgeryFormula.InfinityMap

/-!
# From the plus complex of a surgery to the regions of a knot complex

The generators of one structure of a large surgery form a complex over `F₂[U]` all whose levels
`j - i` are equal to a number `s`.  A map over `F₂[U]` from it to a knot complex whose terms
`U ^ k · v` have `A v - k ≤ s` gives chain maps from its plus complex, on the pairs `[x, i]` with
`i ≥ 0`, to the quotient complex of every region `S` closed upwards that meets the diagonal
`(a, a + s)` in `a ≥ 0`, commuting with `U`.

## Main definitions

* `KnotFloer.SurgeryFormula.regionMap f A s S`: the map to the region.

## Main results

* `KnotFloer.SurgeryFormula.regionMap_comp_levelDifferential`: it is a chain map.
* `KnotFloer.SurgeryFormula.regionMap_comp_lowerLevel`: it commutes with `U`.
* `KnotFloer.SurgeryFormula.regionMap_apply`: its coefficients.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Surgery

variable {G X : Type*}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev R : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- The levels `i ≥ 0` of a plus complex. -/
abbrev plusLevels : Set ℤ := Set.Ici 0

/-- The coefficient of an element read at a place, wherever it is. -/
theorem toInfinity_apply_eq (a : ℤ) (v : G →₀ R) (q : G × ℤ) :
    toInfinity a v q = if q.2 ≤ a then (v q.1).coeff (single 0 (a - q.2).toNat) else 0 := by
  split_ifs with h
  · rw [← toInfinity_apply a v q.1]
    congr
    refine Prod.ext rfl ?_
    simp only
    omega
  · by_contra hne
    obtain ⟨m, -, hm⟩ := exists_of_mem_support_toInfinity (Finsupp.mem_support_iff.2 hne)
    omega

/-- An entry of the map of full complexes is a coefficient. -/
theorem infinityMap_apply (f : (X →₀ R) →ₗ[R] (G →₀ R)) (p : X × ℤ) (q : G × ℤ) :
    infinityMap f (single p 1) q =
      if q.2 ≤ p.2 then (f (single p.1 1) q.1).coeff (single 0 (p.2 - q.2).toNat) else 0 := by
  rw [infinityMap_single, toInfinity_apply_eq]

/-- An induced map between two complexes commutes with the powers of `U`. -/
theorem infinityShift_comp_infinityMap' (f : (X →₀ R) →ₗ[R] (G →₀ R)) (s : ℤ) :
    infinityShift G s ∘ₗ infinityMap f = infinityMap f ∘ₗ infinityShift X s := by
  refine lhom_ext_one fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    show infinityShift X s (single p 1) = single (p.1, p.2 - s) 1 by simp [infinityShift],
    infinityMap_single, infinityMap_single, infinityShift_toInfinity]

/-- The terms `U ^ k · v` of `f` have `A v - k ≤ s`. -/
def HasLevelLE (f : (X →₀ R) →ₗ[R] (G →₀ R)) (A : G → ℤ) (s : ℤ) : Prop :=
  ∀ x v, ∀ m ∈ (f (single x 1) v).support, A v - (m 0 : ℤ) ≤ s

/-- A map of bounded level does not raise the levels of the plane, its source lying on the
diagonal at height `s`. -/
theorem HasLevelLE.level_le {f : (X →₀ R) →ₗ[R] (G →₀ R)} {A : G → ℤ} {s : ℤ}
    (h : HasLevelLE f A s) (p : X × ℤ) {q : G × ℤ}
    (hq : q ∈ (infinityMap f (single p 1)).support) :
    (q.2, q.2 + A q.1) ≤ (p.2, p.2 + s) := by
  rw [infinityMap_single] at hq
  obtain ⟨m, hm, e⟩ := exists_of_mem_support_toInfinity hq
  have := h p.1 q.1 m hm
  simp only [Prod.mk_le_mk]
  omega

/-- The pairs of a generator and a level `i ≥ 0`, as the basis elements on the diagonal at height
`s` in a region that meets it there in `i ≥ 0`. -/
def diagonalEquiv {s : ℤ} {S : Set (ℤ × ℤ)} (hS : ∀ a, (a, a + s) ∈ S ↔ 0 ≤ a) :
    X × plusLevels ≃ {p : X × ℤ // (p.2, p.2 + s) ∈ S} where
  toFun p := ⟨(p.1, p.2), (hS _).2 p.2.2⟩
  invFun p := (p.1.1, ⟨p.1.2, (hS _).1 p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map from the pairs `[x, i]`, `i ≥ 0`, to the span of the region `S` given by `f`: it sends
`[x, i]` to the sum of the `[v, i - k]` of the region over the terms `U ^ k · v` of `f x`. -/
def regionMap (f : (X →₀ R) →ₗ[R] (G →₀ R)) (A : G → ℤ) (S : Set (ℤ × ℤ)) :
    (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (regionBasis A S →₀ ZMod 2) :=
  lsubtypeDomain (regionBasis A S) ∘ₗ infinityMap f ∘ₗ
    lmapDomain (ZMod 2) (ZMod 2) fun p : X × plusLevels => (p.1, (p.2 : ℤ))

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {K : Type*} [CommRing K] {L : Set ℤ}
    {c : G → G → ℤ → K} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : K)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

variable {f : (X →₀ R) →ₗ[R] (G →₀ R)} {A : G → ℤ} {s : ℤ} {S : Set (ℤ × ℤ)}

/-- The coefficients of the map to a region. -/
theorem regionMap_apply (x : X) (i : plusLevels) (q : regionBasis A S) :
    regionMap f A S (single (x, i) 1) q =
      if q.1.2 ≤ i then (f (single x 1) q.1.1).coeff (single 0 ((i : ℤ) - q.1.2).toNat) else 0 := by
  rw [regionMap, LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
  exact infinityMap_apply f (x, (i : ℤ)) q.1

/-- The map to a region is the component of the map of full complexes on the region. -/
theorem regionMap_eq (hS : ∀ a, (a, a + s) ∈ S ↔ 0 ≤ a) :
    regionMap f A S = levelComponent (fun p : X × ℤ => (p.2, p.2 + s))
        (fun q : G × ℤ => (q.2, q.2 + A q.1)) S (infinityMap f) ∘ₗ
      lmapDomain (ZMod 2) (ZMod 2) (diagonalEquiv hS) := by
  refine lhom_ext_one fun p => Finsupp.ext fun q => ?_
  refine ((regionMap_apply p.1 p.2 q).trans ((infinityMap_apply f _ _).symm.trans
    (levelComponent_single (A := fun p : X × ℤ => (p.2, p.2 + s))
      (B := fun q : G × ℤ => (q.2, q.2 + A q.1)) (infinityMap f) (diagonalEquiv hS p) q).symm)).trans
    (congrArg (fun u => levelComponent (fun p : X × ℤ => (p.2, p.2 + s))
      (fun q : G × ℤ => (q.2, q.2 + A q.1)) S (infinityMap f) u q) ?_)
  exact mapDomain_single.symm

/-- The plus differential of counts `c` is the component of the map of full complexes of the
polynomials with these counts as coefficients. -/
theorem levelDifferential_eq [Finite X] {δ : (X →₀ R) →ₗ[R] (X →₀ R)}
    {c : X → X → ℤ → ZMod 2} (hc : ∀ x y (k : ℕ), c x y k = (δ (single x 1) y).coeff (single 0 k))
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hS : ∀ a, (a, a + s) ∈ S ↔ 0 ≤ a) :
    lmapDomain (ZMod 2) (ZMod 2) (diagonalEquiv hS) ∘ₗ levelDifferential c plusLevels =
      levelComponent (fun p : X × ℤ => (p.2, p.2 + s)) (fun p : X × ℤ => (p.2, p.2 + s)) S
          (infinityMap δ) ∘ₗ
        lmapDomain (ZMod 2) (ZMod 2) (diagonalEquiv (X := X) hS) := by
  have hfin : ∀ x y, ∀ i ∈ plusLevels, {k : ℤ | k ∈ plusLevels ∧ c x y (i - k) ≠ 0}.Finite :=
    fun x y i _ => (Set.finite_Icc 0 i).subset fun k hk =>
      ⟨hk.1, not_lt.1 fun h => hk.2 (hneg _ _ _ (by omega))⟩
  refine lhom_ext_one fun ⟨x, i⟩ => Finsupp.ext fun q => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, lmapDomain_apply,
    mapDomain_single, levelComponent_single]
  obtain ⟨⟨y, k⟩, rfl⟩ := (diagonalEquiv hS).surjective q
  rw [mapDomain_apply (diagonalEquiv hS).injective, infinityMap_apply,
    levelDifferential_single_apply hfin, one_mul]
  simp only [diagonalEquiv, Equiv.coe_fn_mk]
  by_cases h : (k : ℤ) ≤ i
  · refine Eq.trans ?_ (if_pos h).symm
    rw [← hc, Int.toNat_of_nonneg (show 0 ≤ (i : ℤ) - k by omega)]
  · exact (hneg _ _ _ (by omega)).trans (if_neg h).symm

/-- The variable of the pairs is the component of multiplication by `U`. -/
theorem lowerLevel_eq (hS : ∀ a, (a, a + s) ∈ S ↔ 0 ≤ a) :
    lmapDomain (ZMod 2) (ZMod 2) (diagonalEquiv hS) ∘ₗ lowerLevel (ZMod 2) X plusLevels =
      levelComponent (fun p : X × ℤ => (p.2, p.2 + s)) (fun p : X × ℤ => (p.2, p.2 + s)) S
          (infinityShift X 1) ∘ₗ
        lmapDomain (ZMod 2) (ZMod 2) (diagonalEquiv (X := X) hS) := by
  classical
  refine lhom_ext_one fun ⟨x, i⟩ => Finsupp.ext fun q => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, lmapDomain_apply,
    mapDomain_single, levelComponent_single]
  obtain ⟨⟨y, k⟩, rfl⟩ := (diagonalEquiv hS).surjective q
  rw [mapDomain_apply (diagonalEquiv hS).injective]
  simp only [infinityShift, lmapDomain_apply, mapDomain_single, lowerLevel,
    linearCombination_single, one_smul, diagonalEquiv, Equiv.coe_fn_mk]
  by_cases h : (i : ℤ) - 1 ∈ plusLevels
  · rw [dif_pos h]
    simp only [single_apply, Prod.mk.injEq, Subtype.ext_iff]
  · rw [dif_neg h, Finsupp.zero_apply, single_eq_of_ne]
    intro e
    have e2 : (k : ℤ) = i - 1 := congrArg Prod.snd e
    exact h (e2 ▸ k.2)

/-- The differential of a region is the component of that of the full complex. -/
theorem region_differential_eq (C : KnotComplex G) (hS : S.OrdConnected) :
    (region C S hS).differential = levelComponent (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1))
      (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityMap C.differential) := by
  refine lhom_ext_one fun p => Finsupp.ext fun q => ?_
  rw [infinityMap_eq_infinityDifferential]
  exact (projection_apply_single _ _ _ p q).trans
    (levelComponent_single (A := fun q : G × ℤ => (q.2, q.2 + C.alexander q.1))
      (B := fun q : G × ℤ => (q.2, q.2 + C.alexander q.1))
      (infinityDifferential C.differential) p q).symm

/-- The variable of a region is the component of multiplication by `U`. -/
theorem region_U_eq (C : KnotComplex G) (hS : S.OrdConnected) :
    (region C S hS).U = levelComponent (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1))
      (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityShift G 1) :=
  lhom_ext_one fun p => Finsupp.ext fun q => (projection_apply_single _ _ _ p q).trans
    (levelComponent_single (A := fun q : G × ℤ => (q.2, q.2 + C.alexander q.1))
      (B := fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) (infinityShift G 1) p q).symm

variable [Finite X] {C : KnotComplex G} {δ : (X →₀ R) →ₗ[R] (X →₀ R)}
  {c : X → X → ℤ → ZMod 2}

/-- **The map to a region is a chain map** from the plus complex. -/
theorem regionMap_comp_levelDifferential (hSc : S.OrdConnected)
    (hS : ∀ a, (a, a + s) ∈ S ↔ 0 ≤ a) (hf : HasLevelLE f C.alexander s)
    (hc : ∀ x y (k : ℕ), c x y k = (δ (single x 1) y).coeff (single 0 k))
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hfd : f ∘ₗ δ = C.differential ∘ₗ f) :
    regionMap f C.alexander S ∘ₗ levelDifferential c plusLevels =
      (region C S hSc).differential ∘ₗ regionMap f C.alexander S := by
  rw [regionMap_eq hS, region_differential_eq]
  have key : levelComponent (fun p : X × ℤ => (p.2, p.2 + s))
        (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityMap f) ∘ₗ
      levelComponent (fun p : X × ℤ => (p.2, p.2 + s)) (fun p : X × ℤ => (p.2, p.2 + s)) S
        (infinityMap δ) =
      levelComponent (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1))
        (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityMap C.differential) ∘ₗ
      levelComponent (fun p : X × ℤ => (p.2, p.2 + s))
        (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityMap f) := by
    rw [← levelComponent_comp (hC := hSc), ← levelComponent_comp (hC := hSc), ← infinityMap_comp,
      ← infinityMap_comp, hfd]
    · exact fun p q hq => hf.level_le p hq
    · exact fun p q hq => by
        rw [infinityMap_eq_infinityDifferential] at hq
        exact (C.mem_support_infinityDifferential hq).1
    · intro p q hq
      rw [infinityMap_single] at hq
      obtain ⟨m, -, e⟩ := exists_of_mem_support_toInfinity hq
      simp only [Prod.mk_le_mk]
      omega
    · exact fun p q hq => hf.level_le p hq
  exact LinearMap.ext fun v =>
    (congrArg (levelComponent (fun p : X × ℤ => (p.2, p.2 + s))
      (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityMap f))
        (LinearMap.congr_fun (levelDifferential_eq (δ := δ) hc hneg hS) v)).trans
      (LinearMap.congr_fun key _)

omit [Finite X] in
/-- The map to a region commutes with `U`. -/
theorem regionMap_comp_lowerLevel (hSc : S.OrdConnected) (hS : ∀ a, (a, a + s) ∈ S ↔ 0 ≤ a)
    (hf : HasLevelLE f C.alexander s) :
    regionMap f C.alexander S ∘ₗ lowerLevel (ZMod 2) X plusLevels =
      (region C S hSc).U ∘ₗ regionMap f C.alexander S := by
  rw [regionMap_eq hS, region_U_eq]
  have key : levelComponent (fun p : X × ℤ => (p.2, p.2 + s))
        (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityMap f) ∘ₗ
      levelComponent (fun p : X × ℤ => (p.2, p.2 + s)) (fun p : X × ℤ => (p.2, p.2 + s)) S
        (infinityShift X 1) =
      levelComponent (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1))
        (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityShift G 1) ∘ₗ
      levelComponent (fun p : X × ℤ => (p.2, p.2 + s))
        (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityMap f) := by
    rw [← levelComponent_comp (hC := hSc), ← levelComponent_comp (hC := hSc),
      infinityShift_comp_infinityMap']
    · exact fun p q hq => hf.level_le p hq
    · exact fun p q hq => level_le_of_infinityShift_ne_zero _ (mem_support_iff.1 hq)
    · intro p q hq
      simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hq
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
      simp only [Prod.mk_le_mk]
      omega
    · exact fun p q hq => hf.level_le p hq
  exact LinearMap.ext fun v =>
    (congrArg (levelComponent (fun p : X × ℤ => (p.2, p.2 + s))
      (fun q : G × ℤ => (q.2, q.2 + C.alexander q.1)) S (infinityMap f))
        (LinearMap.congr_fun (lowerLevel_eq (X := X) hS) v)).trans
      (LinearMap.congr_fun key _)

omit [Finite X] in
/-- The map to a region is homogeneous when the terms of `f` are. -/
theorem isHomogeneous_regionMap {M : X → ℤ} {e : ℤ}
    (hM : ∀ x v, ∀ m ∈ (f (single x 1) v).support, C.maslov v - 2 * (m 0 : ℤ) = M x + e) :
    IsHomogeneous (fun p : X × plusLevels => levelDegree M p)
      (fun q : regionBasis C.alexander S => infinityGrading C.maslov q.1) e
      (regionMap f C.alexander S) := by
  rintro ⟨x, i⟩ q hq
  rw [mem_support_iff, regionMap_apply] at hq
  split_ifs at hq with h
  · have := hM x q.1.1 _ (MvPolynomial.mem_support_iff.2 hq)
    simp only [infinityGrading, levelDegree, single_eq_same] at this ⊢
    omega
  · exact absurd rfl hq

end KnotFloer.SurgeryFormula

end
