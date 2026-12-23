/-
The plus complex of one structure of a large surgery is the complex `A⁺ₛ` of the knot.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelRegion
import Mathlib.Data.Finset.Max

/-!
# Large surgeries and `A⁺ₛ`

The quotient complex `A⁺ₛ` has over each generator `v` one basis element for each `n ≥ 0`, at the
place `a = n + min 0 (s - A v)`.  A map of bounded level from a complex on as many generators
lowers this `n`, and its part that keeps it is given by the coefficients of `U ^ max 0 (A v - s)`,
the map onto the hook.  When that is bijective so is the map onto `A⁺ₛ`: this is the large surgery
isomorphism for the plus flavour.

## Main results

* `KnotFloer.SurgeryFormula.bijective_regionMap_aRegion`: the map onto `A⁺ₛ` is bijective.
* `KnotFloer.SurgeryFormula.exists_linearEquiv_aComplex`: the isomorphism of complexes.
* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_aComplex`: that of the homology.
* `KnotFloer.SurgeryFormula.verticalMap_comp_regionMap`,
  `KnotFloer.SurgeryFormula.shift_comp_regionMap_apply`: the maps `vₛ` and `U ^ s` after it.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Surgery

variable {G X : Type*}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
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

section Leading

variable {Y : Type*}

/-- The part at the level `n` of an element on pairs of a generator and a level. -/
def levelPart (n : plusLevels) : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2) :=
  lcomapDomain (fun x => (x, n)) fun _ _ e => congrArg Prod.fst e

/-- The entries of the part at a level. -/
theorem levelPart_apply (n : plusLevels) (v : X × plusLevels →₀ ZMod 2) (x : X) :
    levelPart n v x = v (x, n) :=
  rfl

/-- A map that lowers the level and whose part keeping it is one bijective map on every level is
bijective. -/
theorem bijective_of_leading
    (Ψ : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (Y × plusLevels →₀ ZMod 2))
    (H : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (hH : Function.Bijective H)
    (hlow : ∀ x (i : plusLevels) y (n : plusLevels), (i : ℤ) < n → Ψ (single (x, i) 1) (y, n) = 0)
    (htop : ∀ x (n : plusLevels) y, Ψ (single (x, n) 1) (y, n) = H (single x 1) y) :
    Function.Bijective Ψ := by
  classical
  have key : ∀ (n : plusLevels) (v : X × plusLevels →₀ ZMod 2),
      (∀ p, (n : ℤ) < p.2 → v p = 0) → ∀ y, Ψ v (y, n) =
        H (levelPart n v) y := by
    intro n v
    induction v using Finsupp.induction with
    | zero => intro _ y; simp
    | single_add p c w hp hc ih =>
      intro hv y
      have hwp : w p = 0 := notMem_support_iff.1 hp
      have hle : ¬ (n : ℤ) < p.2 := fun h => hc (by simpa [hwp] using hv p h)
      have hw : ∀ q, (n : ℤ) < q.2 → w q = 0 := fun q hq => by
        have hne : q ≠ p := fun e => hle (e ▸ hq)
        simpa [single_eq_of_ne hne] using hv q hq
      obtain ⟨x, i⟩ := p
      rw [map_add, Finsupp.add_apply, ih hw y, ← smul_single_one (x, i) c, map_smul,
        Finsupp.smul_apply, map_add (levelPart n), map_add,
        Finsupp.add_apply]
      congr 1
      rcases eq_or_ne i n with rfl | hne
      · rw [htop, ← Finsupp.smul_apply, ← map_smul]
        congr 2
        ext z
        simp [levelPart_apply, single_apply]
      · have hlt : (i : ℤ) < n := lt_of_le_of_ne (not_lt.1 hle) fun e => hne (Subtype.ext e)
        rw [hlow x i y n hlt, smul_zero]
        rw [show levelPart n (c • single (x, i) (1 : ZMod 2)) = 0 from Finsupp.ext fun z => by
          simp [levelPart_apply, hne]]
        simp
  refine ⟨(injective_iff_map_eq_zero Ψ).2 fun v hv => ?_, ?_⟩
  · by_contra hne
    obtain ⟨p, hp, hmax⟩ := v.support.exists_max_image (fun p => (p.2 : ℤ))
      (support_nonempty_iff.2 hne)
    have htopv : H (levelPart p.2 v) = 0 :=
      Finsupp.ext fun y => by
        rw [← key p.2 v (fun q hq => by_contra fun h =>
          (hmax q (mem_support_iff.2 h)).not_gt hq) y, hv]
        rfl
    refine mem_support_iff.1 hp ?_
    have := DFunLike.congr_fun ((map_eq_zero_iff H hH.1).1 htopv) p.1
    simpa [levelPart_apply] using this
  · suffices ∀ (N : ℕ) (w : Y × plusLevels →₀ ZMod 2),
        (∀ q, (N : ℤ) ≤ q.2 → w q = 0) → w ∈ LinearMap.range Ψ by
      intro w
      refine this (w.support.sup (fun q => (q.2 : ℤ).toNat + 1)) w fun q hq => ?_
      by_contra h
      have := Finset.le_sup (f := fun q : Y × plusLevels => (q.2 : ℤ).toNat + 1)
        (mem_support_iff.2 h)
      have h0 : 0 ≤ (q.2 : ℤ) := q.2.2
      omega
    intro N
    induction N with
    | zero =>
      intro w hw
      rw [show w = 0 from Finsupp.ext fun q => hw q q.2.2]
      exact zero_mem _
    | succ N ih =>
      intro w hw
      let n : plusLevels := ⟨N, Set.mem_Ici.2 (Int.natCast_nonneg N)⟩
      obtain ⟨u, hu⟩ := hH.2 (levelPart n w)
      let v : X × plusLevels →₀ ZMod 2 := u.mapDomain fun x => (x, n)
      have hv : ∀ p, p.2 ≠ n → v p = 0 := fun p hp =>
        mapDomain_of_notMem_range _ _ (by rintro ⟨x, rfl⟩; exact hp rfl)
      have hzero : ∀ q : Y × plusLevels, (n : ℤ) < q.2 → Ψ v q = 0 := by
        intro q hq
        rw [key q.2 v (fun p hp => hv p fun e => by rw [e] at hp; omega) q.1,
          show levelPart q.2 v = 0 from
            Finsupp.ext fun x => hv (x, q.2) fun e => by rw [show q.2 = n from e] at hq; omega]
        simp
      rw [show w = Ψ v + (w - Ψ v) from (add_sub_cancel _ _).symm]
      refine add_mem ⟨v, rfl⟩ (ih _ fun q hq => ?_)
      rw [Finsupp.sub_apply]
      obtain ⟨y, i⟩ := q
      rcases (show (N : ℤ) ≤ i from hq).eq_or_lt with e | hlt
      · obtain rfl : n = i := Subtype.ext e
        rw [key n v (fun p hp => hv p fun e => by rw [e] at hp; omega) y,
          show levelPart n v = u from
            Finsupp.ext fun x => mapDomain_apply (fun _ _ e => congrArg Prod.fst e) u x, hu]
        simp [levelPart_apply]
      · rw [hzero _ hlt, hw _ (by simp only; omega), sub_zero]

end Leading

variable {A : G → ℤ} {s : ℤ} {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)}

/-- The basis of `A⁺ₛ` as the pairs of a generator and a number `n ≥ 0`: the element with number
`n` over `v` is at the place `n + min 0 (s - A v)`. -/
def aRegionEquiv (A : G → ℤ) (s : ℤ) : regionBasis A (aRegion s) ≃ G × plusLevels where
  toFun q := (q.1.1, ⟨q.1.2 - min 0 (s - A q.1.1), by
    have h := q.2
    simp only [regionBasis, aRegion, Set.mem_ofPred_eq] at h
    simp only [Set.mem_Ici]
    omega⟩)
  invFun p := ⟨(p.1, p.2.1 + min 0 (s - A p.1)), by
    have h : 0 ≤ p.2.1 := p.2.2
    simp only [regionBasis, aRegion, Set.mem_ofPred_eq]
    omega⟩
  left_inv q := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv p := Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _))

/-- The part of `f` onto the hook of `s`: over `v` the coefficient of `U ^ max 0 (A v - s)`. -/
def hookPart (f : (X →₀ FU) →ₗ[FU] (G →₀ FU)) (A : G → ℤ) (s : ℤ) :
    (X →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun x => (f (single x 1)).sum fun v p =>
    single v (p.coeff (single 0 (A v - s).toNat))

/-- The entries of the part onto the hook. -/
theorem hookPart_single (x : X) (v : G) :
    hookPart f A s (single x 1) v = (f (single x 1) v).coeff (single 0 (A v - s).toNat) := by
  classical
  rw [hookPart, linearCombination_single, one_smul, Finsupp.sum_apply]
  refine (Finsupp.sum_eq_single v (fun w _ hw => ?_) fun _ => ?_).trans single_eq_same
  · exact single_eq_of_ne hw.symm
  · simp

/-- **A map with bijective part onto the hook is bijective onto `A⁺ₛ`.** -/
theorem bijective_regionMap_aRegion (hf : HasLevelLE f A s)
    (hH : Function.Bijective (hookPart f A s)) :
    Function.Bijective (regionMap f A (aRegion s)) := by
  let T : (regionBasis A (aRegion s) →₀ ZMod 2) ≃ₗ[ZMod 2] (G × plusLevels →₀ ZMod 2) :=
    Finsupp.domLCongr (aRegionEquiv A s)
  have hT : ∀ u v n, T u (v, n) = u ((aRegionEquiv A s).symm (v, n)) := fun u v n => by
    simp [T, Finsupp.equivMapDomain_apply]
  suffices h : Function.Bijective (T.toLinearMap ∘ₗ regionMap f A (aRegion s)) by
    rwa [LinearMap.coe_comp, LinearEquiv.coe_coe, T.bijective.of_comp_iff'] at h
  refine bijective_of_leading _ (hookPart f A s) hH (fun x i v n hlt => ?_) fun x n v => ?_
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hT, regionMap_apply]
    simp only [aRegionEquiv, Equiv.coe_fn_symm_mk]
    by_cases h : (n : ℤ) + min 0 (s - A v) ≤ i
    · refine (if_pos h).trans ?_
      by_contra hne
      have := hf x v _ (MvPolynomial.mem_support_iff.2 hne)
      simp only [single_eq_same] at this
      omega
    · exact if_neg h
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hT, regionMap_apply, hookPart_single]
    simp only [aRegionEquiv, Equiv.coe_fn_symm_mk]
    refine (if_pos (show (n : ℤ) + min 0 (s - A v) ≤ n by omega)).trans ?_
    congr 2
    omega

/-- The region of `A⁺ₛ` meets the diagonal at height `s` in `a ≥ 0`. -/
theorem mem_aRegion_diagonal (a : ℤ) : (a, a + s) ∈ aRegion s ↔ 0 ≤ a := by
  simp [aRegion]

/-- An isomorphism onto a complex on basis elements that is homogeneous and commutes with the
differentials and the variables keeps the graded homology. -/
theorem hasRelativelyGradedEquiv_of_linearEquiv {B : Type*}
    {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ} {c : ℤ} (P : GradedUComplex G)
    (Φ : (B →₀ ZMod 2) ≃ₗ[ZMod 2] P.Chain) (hd : ∀ v, Φ (δ v) = P.differential (Φ v))
    (hU : ∀ v, Φ (U v) = P.U (Φ v)) (hM : IsHomogeneous gr P.grading c Φ.toLinearMap)
    (hδ : IsHomogeneous gr gr (-1) δ) :
    HasRelativelyGradedEquiv (R := ZMod 2) (homologyPiece U δ gr)
      (homologyPiece P.U P.differential P.grading) := by
  refine hasRelativelyGradedEquiv_of_quasiIso (LinearMap.ext fun v => Φ.injective ?_)
    P.U_comp_differential hδ P.differential_homogeneous Φ.toLinearMap hd hU hM (fun v _ hv => ?_)
    fun w hw => ?_
  · simp only [Module.End.mul_apply, hd, hU]
    exact LinearMap.congr_fun P.U_comp_differential _
  · obtain ⟨e, he⟩ := hv
    refine ⟨Φ.symm e, Φ.injective ?_⟩
    rw [hd, LinearEquiv.apply_symm_apply]
    exact he
  · refine ⟨Φ.symm w, Φ.injective ?_, 0, ?_⟩
    · rw [hd, LinearEquiv.apply_symm_apply, hw, map_zero]
    · simp

variable [Finite X] {C : KnotComplex G} {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
  {c : X → X → ℤ → ZMod 2} {M : X → ℤ} {e : ℤ}

/-- **The large surgery isomorphism of complexes.**  A chain map over `F₂[U]` of bounded level
with bijective part onto the hook gives an isomorphism of the plus complex with `A⁺ₛ` that
commutes with the differentials and with `U`, homogeneous of the degree of the map. -/
theorem exists_linearEquiv_aComplex (hf : HasLevelLE f C.alexander s)
    (hc : ∀ x y (k : ℕ), c x y k = (δ (single x 1) y).coeff (single 0 k))
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hfd : f ∘ₗ δ = C.differential ∘ₗ f)
    (hH : Function.Bijective (hookPart f C.alexander s))
    (hM : ∀ x v, ∀ m ∈ (f (single x 1) v).support, C.maslov v - 2 * (m 0 : ℤ) = M x + e) :
    ∃ Φ : (X × plusLevels →₀ ZMod 2) ≃ₗ[ZMod 2] (aComplex C s).Chain,
      Φ.toLinearMap = regionMap f C.alexander (aRegion s) ∧
      Φ.toLinearMap ∘ₗ levelDifferential c plusLevels = (aComplex C s).differential ∘ₗ Φ.toLinearMap ∧
      Φ.toLinearMap ∘ₗ lowerLevel (ZMod 2) X plusLevels = (aComplex C s).U ∘ₗ Φ.toLinearMap ∧
      IsHomogeneous (fun p : X × plusLevels => levelDegree M p) (aComplex C s).grading e
        Φ.toLinearMap :=
  ⟨LinearEquiv.ofBijective _ (bijective_regionMap_aRegion hf hH), rfl,
    regionMap_comp_levelDifferential _ mem_aRegion_diagonal hf hc hneg hfd,
    regionMap_comp_lowerLevel _ mem_aRegion_diagonal hf, isHomogeneous_regionMap hM⟩

/-- **The large surgery isomorphism of the graded homology.**  A chain map over `F₂[U]` of
bounded level with bijective part onto the hook gives an isomorphism of the homology modules of
the plus complex and of `A⁺ₛ` that keeps the relative grading. -/
theorem hasRelativelyGradedEquiv_aComplex (hf : HasLevelLE f C.alexander s)
    (hc : ∀ x y (k : ℕ), c x y k = (δ (single x 1) y).coeff (single 0 k))
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hfd : f ∘ₗ δ = C.differential ∘ₗ f)
    (hH : Function.Bijective (hookPart f C.alexander s))
    (hM : ∀ x v, ∀ m ∈ (f (single x 1) v).support, C.maslov v - 2 * (m 0 : ℤ) = M x + e)
    (hδM : ∀ x y, ∀ m ∈ (δ (single x 1) y).support, M y - 2 * (m 0 : ℤ) = M x - 1) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) X plusLevels) (levelDifferential c plusLevels)
        (fun p : X × plusLevels => levelDegree M p))
      (homologyPiece (aComplex C s).U (aComplex C s).differential (aComplex C s).grading) := by
  obtain ⟨Φ, -, hΦd, hΦU, hΦM⟩ := exists_linearEquiv_aComplex hf hc hneg hfd hH hM
  refine hasRelativelyGradedEquiv_of_linearEquiv (aComplex C s) Φ
    (fun v => LinearMap.congr_fun hΦd v) (fun v => LinearMap.congr_fun hΦU v) hΦM ?_
  rintro ⟨x, i⟩ ⟨y, j⟩ hq
  rw [mem_support_iff, levelDifferential_single_apply (c := c) (L := plusLevels)
    (fun x y i _ => (Set.finite_Icc (0 : ℤ) i).subset fun k hk =>
      ⟨hk.1, not_lt.1 fun h => hk.2 (hneg x y _ (sub_neg.2 h))⟩), one_mul] at hq
  have hle : (j : ℤ) ≤ i := by
    by_contra h
    exact hq (hneg x y _ (by omega))
  rw [show (i : ℤ) - j = (((i : ℤ) - j).toNat : ℕ) by omega, hc] at hq
  have := hδM x y _ (MvPolynomial.mem_support_iff.2 hq)
  simp only [single_eq_same, levelDegree] at this ⊢
  omega

/-- The value of a projection along a power of `U`. -/
theorem projection_shift_apply (r : ℤ) (P Q : Set (G × ℤ)) (u : P →₀ ZMod 2) (q : Q)
    (h : (q.1.1, q.1.2 + r) ∈ P) :
    projection (infinityShift G r) P Q u q = u ⟨(q.1.1, q.1.2 + r), h⟩ := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, Finsupp.add_apply, hu, hw]
  | single p d =>
    rw [← smul_single_one p d, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      projection_apply_single]
    simp only [infinityShift, lmapDomain_apply, mapDomain_single, single_apply, Subtype.ext_iff,
      Prod.ext_iff]
    congr 2
    rw [eq_iff_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

omit [Finite X] in
/-- After the isomorphism, `vₛ` is the map to `B⁺` with the exponents at the first basepoint. -/
theorem verticalMap_comp_regionMap :
    (verticalMap C s).1 ∘ₗ regionMap f C.alexander (aRegion s) =
      regionMap f C.alexander bRegion := by
  refine lhom_ext_one fun ⟨x, i⟩ => Finsupp.ext fun q => ?_
  have hid : (LinearMap.id : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] _) = infinityShift G 0 :=
    lhom_ext_one fun p => by simp [infinityShift]
  have hq : (q.1.1, q.1.2 + 0) ∈ regionBasis C.alexander (aRegion s) := by
    have : 0 ≤ q.1.2 := q.2
    simp only [regionBasis, aRegion, Set.mem_ofPred_eq]
    omega
  change projection LinearMap.id _ _ (regionMap f C.alexander (aRegion s) (single (x, i) 1)) q = _
  rw [hid, projection_shift_apply 0 _ _ _ q hq, regionMap_apply, regionMap_apply]
  simp

omit [Finite X] in
/-- After the isomorphism, `U ^ s` onto `C{j ≥ 0}` sends `[x, i]` to the elements `[v, a]` with
`a + A v = i - l` for the exponents `l = k + s - A v` at the second basepoint. -/
theorem shift_comp_regionMap_apply (x : X) (i : plusLevels)
    (q : regionBasis C.alexander bRegion') :
    projection (infinityShift G s) (regionBasis C.alexander (aRegion s)) _
        (regionMap f C.alexander (aRegion s) (single (x, i) 1)) q =
      if q.1.2 + s ≤ i then (f (single x 1) q.1.1).coeff (single 0 ((i : ℤ) - q.1.2 - s).toNat)
      else 0 := by
  have hq : (q.1.1, q.1.2 + s) ∈ regionBasis C.alexander (aRegion s) := by
    have : 0 ≤ q.1.2 + C.alexander q.1.1 := q.2
    simp only [regionBasis, aRegion, Set.mem_ofPred_eq]
    omega
  rw [projection_shift_apply s _ _ _ q hq, regionMap_apply]
  simp only [sub_sub]

end KnotFloer.SurgeryFormula

end
