/-
The comparison with `A⁺` and `B⁺` from maps over `F₂[U]` on the classes of a large surgery.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.LargePlus
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.PlusComparison

/-!
# The comparison from the maps of the classes

The levels `i ≥ 0` of a copy of the diagram of the three-sphere read at `w` are `B⁺`, and read at
`z` they are `C{j ≥ 0}`: the two models.  A map over `F₂[U]` from a label onto the knot complex
gives the isomorphism with `A⁺ₛ`; after it `v` is the map with its coefficients at `w` and `U ^ s`
the one with those at `z`.  So the comparison of a cyclic cone only asks that the first map to the
copies be the coefficients at `w` and that the second, in the model, be homotopic to the flip after
the coefficients at `z`, as a sweep across `z` gives it (`exists_flip_homotopy_of_sweep`).

## Main definitions

* `KnotFloer.SurgeryFormula.copyModel`: the model of a region with an offset on each generator.
* `KnotFloer.SurgeryFormula.coeffCounts`: the coefficients of a map over `F₂[U]` as counts.

## Main results

* `KnotFloer.SurgeryFormula.verticalMap_regionMap_eq`: `v` after the large surgery map.
* `KnotFloer.SurgeryFormula.shift_regionMap_eq`: `U ^ s` after it.
* `KnotFloer.SurgeryFormula.exists_isPlusComparison`: the comparison from the class maps.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.ConeTails FloerAnalysis.FlavourLevels
  FloerAnalysis.Surgery

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

variable {G G₀ X : Type*} {A : G → ℤ} {S : Set (ℤ × ℤ)}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- The basis elements of a region that begins over each generator `v` at the place `r v`, as
the pairs of a generator of a copy and a level `i ≥ 0`. -/
def copyIndex (e₀ : G₀ ≃ G) (r : G → ℤ) (hS : ∀ v a, (v, a) ∈ regionBasis A S ↔ r v ≤ a) :
    G₀ × plusLevels ≃ regionBasis A S where
  toFun p := ⟨(e₀ p.1, (p.2 : ℤ) + r (e₀ p.1)), (hS _ _).2 (by
    have h : (0 : ℤ) ≤ p.2 := p.2.2
    omega)⟩
  invFun q := (e₀.symm q.1.1, ⟨q.1.2 - r q.1.1, by
    have h := (hS q.1.1 q.1.2).1 q.2
    show (0 : ℤ) ≤ _
    omega⟩)
  left_inv p := by simp
  right_inv q := by simp

/-- The model of such a region by the levels `i ≥ 0` of a copy. -/
def copyModel (e₀ : G₀ ≃ G) (r : G → ℤ) (hS : ∀ v a, (v, a) ∈ regionBasis A S ↔ r v ≤ a) :
    (G₀ × plusLevels →₀ ZMod 2) ≃ₗ[ZMod 2] (regionBasis A S →₀ ZMod 2) :=
  Finsupp.domLCongr (copyIndex e₀ r hS)

/-- The column begins at the place `0`. -/
theorem mem_bRegion_iff (A : G → ℤ) (v : G) (a : ℤ) :
    (v, a) ∈ regionBasis A bRegion ↔ 0 ≤ a := Iff.rfl

/-- The row begins over `v` at the place `-A v`. -/
theorem mem_bRegion'_iff (A : G → ℤ) (v : G) (a : ℤ) :
    (v, a) ∈ regionBasis A bRegion' ↔ -A v ≤ a := by
  change 0 ≤ a + A v ↔ _
  omega

/-- The entries of the model. -/
theorem copyModel_apply (e₀ : G₀ ≃ G) (r : G → ℤ)
    (hS : ∀ v a, (v, a) ∈ regionBasis A S ↔ r v ≤ a) (u : G₀ × plusLevels →₀ ZMod 2)
    (q : regionBasis A S) :
    copyModel e₀ r hS u q = u ((copyIndex e₀ r hS).symm q) := by
  simp [copyModel, Finsupp.equivMapDomain_apply]

/-- The coefficients of a map over `F₂[U]` as counts, moved by `e` on each generator: the count
of `j` at `v` is the coefficient of `U ^ (j + e v)`. -/
def coeffCounts (f : (X →₀ FU) →ₗ[FU] (G →₀ FU)) (e₀ : G₀ ≃ G) (e : G → ℤ) (x : X) (y : G₀)
    (j : ℤ) : ZMod 2 :=
  if 0 ≤ j + e (e₀ y) then (f (single x 1) (e₀ y)).coeff (single 0 (j + e (e₀ y)).toNat) else 0

/-- At `w` no count is negative. -/
theorem coeffCounts_neg (f : (X →₀ FU) →ₗ[FU] (G →₀ FU)) (e₀ : G₀ ≃ G) (x : X) (y : G₀) (j : ℤ)
    (hj : j < 0) : coeffCounts f e₀ (fun _ => 0) x y j = 0 :=
  if_neg (by simp only; omega)

/-- At `z` none is, for a map of level at most `s`. -/
theorem coeffCounts_shift_neg {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} {s : ℤ} (hf : HasLevelLE f A s)
    (e₀ : G₀ ≃ G) (x : X) (y : G₀) (j : ℤ) (hj : j < 0) :
    coeffCounts f e₀ (fun v => A v - s) x y j = 0 := by
  by_contra hne
  rw [coeffCounts] at hne
  split_ifs at hne with h
  · have := hf x (e₀ y) _ (MvPolynomial.mem_support_iff.2 hne)
    simp only [single_eq_same] at this
    omega
  · exact hne rfl

variable {C : KnotComplex G} {s : ℤ} {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)}

/-- **`v` after the large surgery map** is given by the coefficients at `w`. -/
theorem verticalMap_regionMap_eq [Finite G₀] (e₀ : G₀ ≃ G)
    (u : X × plusLevels →₀ ZMod 2) :
    (verticalMap C s).1 (regionMap f C.alexander (aRegion s) u) =
      copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
        (levelMap (coeffCounts f e₀ fun _ => 0) plusLevels u) := by
  rw [← LinearMap.comp_apply, verticalMap_comp_regionMap]
  refine LinearMap.congr_fun (g := (copyModel e₀ (fun _ => 0)
    (mem_bRegion_iff C.alexander)).toLinearMap ∘ₗ levelMap _ _) (Counts.ext_entries
      fun ⟨x, i⟩ q => ?_) u
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, copyModel_apply,
    show (copyIndex e₀ _ _).symm q = (e₀.symm q.1.1, ⟨q.1.2 - 0, _⟩) from rfl,
    levelMap_single_apply (isSummable_of_bddBelow (coeffCounts_neg f e₀) bddBelow_Ici),
    one_mul, regionMap_apply, coeffCounts, e₀.apply_symm_apply]
  refine if_congr (by simp only [sub_zero]; omega) ?_ rfl
  simp

/-- **`U ^ s` after the large surgery map** is given by the coefficients at `z`. -/
theorem shift_regionMap_eq [Finite G₀] (hf : HasLevelLE f C.alexander s) (e₀ : G₀ ≃ G)
    (u : X × plusLevels →₀ ZMod 2) :
    projection (infinityShift G s) (regionBasis C.alexander (aRegion s)) _
        (regionMap f C.alexander (aRegion s) u) =
      copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)
        (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u) := by
  refine LinearMap.congr_fun (f := projection (infinityShift G s) _ _ ∘ₗ regionMap f _ _)
    (g := (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).toLinearMap ∘ₗ
      levelMap _ _) (Counts.ext_entries fun ⟨x, i⟩ q => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, copyModel_apply,
    show (copyIndex e₀ _ _).symm q = (e₀.symm q.1.1, ⟨q.1.2 - -C.alexander q.1.1, _⟩) from rfl,
    levelMap_single_apply (isSummable_of_bddBelow (coeffCounts_shift_neg hf e₀) bddBelow_Ici),
    one_mul, shift_comp_regionMap_apply, coeffCounts, e₀.apply_symm_apply]
  refine if_congr (by simp only; omega) ?_ rfl
  congr 3
  simp only
  omega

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

/-- The differential of a copy becomes that of `B⁺`. -/
theorem copyModel_levelDifferential [Finite G₀] (e₀ : G₀ ≃ G) {c₀ : G₀ → G₀ → ℤ → ZMod 2}
    (hneg : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (u : G₀ × plusLevels →₀ ZMod 2) :
    copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
        (levelDifferential c₀ plusLevels u) =
      (bComplex C).differential (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) u) := by
  refine LinearMap.congr_fun
    (f := (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).toLinearMap ∘ₗ
      levelDifferential c₀ _)
    (g := (bComplex C).differential ∘ₗ
      (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).toLinearMap)
    (Counts.ext_entries fun ⟨x, i⟩ q => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, copyModel_apply,
    show copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (single (x, i) 1) =
      single (copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (x, i)) 1 from
        Finsupp.domLCongr_single _ _ _,
    show (copyIndex e₀ _ _).symm q = (e₀.symm q.1.1, ⟨q.1.2 - 0, _⟩) from rfl,
    levelDifferential_single_apply (c := c₀) (L := plusLevels)
      (fun x y i _ => (Set.finite_Icc (0 : ℤ) i).subset fun k hk =>
        ⟨hk.1, not_lt.1 fun h => hk.2 (hneg x y _ (sub_neg.2 h))⟩),
    one_mul, projection_apply_single, ← infinityMap_eq_infinityDifferential, infinityMap_apply]
  simp only [copyIndex, Equiv.coe_fn_mk, add_zero, sub_zero]
  split_ifs with h
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (i : ℤ) - q.1.2 = j := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hj, hc₀, e₀.apply_symm_apply, Int.toNat_natCast]
  · exact hneg _ _ _ (by omega)

/-- The variable of a copy becomes that of `B⁺`. -/
theorem copyModel_lowerLevel (e₀ : G₀ ≃ G) (u : G₀ × plusLevels →₀ ZMod 2) :
    copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
        (lowerLevel (ZMod 2) G₀ plusLevels u) =
      (bComplex C).U (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) u) := by
  classical
  refine LinearMap.congr_fun
    (f := (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).toLinearMap ∘ₗ
      lowerLevel (ZMod 2) G₀ _)
    (g := (bComplex C).U ∘ₗ
      (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).toLinearMap)
    (Counts.ext_entries fun ⟨x, i⟩ q => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, copyModel_apply,
    show copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (single (x, i) 1) =
      single (copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (x, i)) 1 from
        Finsupp.domLCongr_single _ _ _,
    projection_apply_single]
  obtain ⟨⟨y, k⟩, rfl⟩ := (copyIndex e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).surjective q
  rw [Equiv.symm_apply_apply]
  simp only [copyIndex, Equiv.coe_fn_mk, infinityShift, lmapDomain_apply, mapDomain_single,
    lowerLevel, linearCombination_single, one_smul, add_zero]
  by_cases h : (i : ℤ) - 1 ∈ plusLevels
  · rw [dif_pos h]
    simp only [single_apply, Prod.mk.injEq, Subtype.ext_iff, e₀.apply_eq_iff_eq]
  · rw [dif_neg h, Finsupp.zero_apply, single_eq_of_ne]
    intro e
    exact h ((show (k : ℤ) = i - 1 from congrArg Prod.snd e) ▸ k.2)

/-- The model of `B⁺` is homogeneous when the degrees agree on the generators. -/
theorem isHomogeneous_copyModel {e₀ : G₀ ≃ G} {g : G₀ → ℤ} {c t : ℤ}
    (h : ∀ y, C.maslov (e₀ y) + t = g y + c) :
    IsHomogeneous (levelDegree g) (fun q => (bComplex C).grading q + t) c
      (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).toLinearMap := by
  rintro ⟨y, i⟩ q hq
  rw [mem_support_iff, LinearEquiv.coe_coe, copyModel, Finsupp.domLCongr_single] at hq
  obtain ⟨rfl, -⟩ := single_apply_ne_zero.1 hq
  have := h y
  simp only [copyIndex, Equiv.coe_fn_mk, levelDegree, infinityGrading]
  omega

section Labels

variable [Finite G₀] {e₀ : G₀ ≃ G} {fv fh : X → G₀ → ℤ → ZMod 2}

/-- The map to a copy with the coefficients at `w` is `v` after the large surgery map. -/
theorem verticalMap_regionMap_add_eq_zero
    (hfv : ∀ x y j, fv x y j = coeffCounts f e₀ (fun _ => 0) x y j)
    (u : X × plusLevels →₀ ZMod 2) :
    (verticalMap C s).1 (regionMap f C.alexander (aRegion s) u) +
      copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap fv plusLevels u) = 0 := by
  rw [show fv = coeffCounts f e₀ fun _ => 0 from funext₃ hfv, verticalMap_regionMap_eq e₀]
  exact ZModModule.add_self _

/-- A homotopy from the flip after the coefficients at `z` is one from `h` after the large
surgery map. -/
theorem horizontalMap_regionMap_add (hC : HasFlipEquivalence C) (hf : HasLevelLE f C.alexander s)
    {d : Module.End (ZMod 2) (X × plusLevels →₀ ZMod 2)}
    {H : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
    (hH : ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
        (mem_bRegion'_iff C.alexander)
          (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u)) +
        copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap fh plusLevels u) =
      H (d u) + (bComplex C).differential (H u))
    (u : X × plusLevels →₀ ZMod 2) :
    (horizontalMap C s hC).1 (regionMap f C.alexander (aRegion s) u) +
        copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap fh plusLevels u) =
      H (d u) + (bComplex C).differential (H u) := by
  have h := shift_regionMap_eq hf e₀ u
  rw [show (horizontalMap C s hC).1 (regionMap f C.alexander (aRegion s) u) =
      (flipEquivalence C hC).1 (projection (infinityShift G s)
        (regionBasis C.alexander (aRegion s)) (regionBasis C.alexander bRegion')
        (regionMap f C.alexander (aRegion s) u)) from rfl, h]
  exact hH u

end Labels

variable {G₂ : Type*} [Finite G₂] [Finite G₀] {c₀ : G₀ → G₀ → ℤ → ZMod 2}
  {c₂ : G₂ → G₂ → ℤ → ZMod 2} {lab : G₂ → ℤ} {fv fh : G₂ → G₀ → ℤ → ZMod 2} {m : ℕ} {step : ℤ}
  {gr' : G₂ ⊕ G₀ × ZMod m → ℤ} {hC : HasFlipEquivalence C} {sh : ℤ → ℤ} {s : ℤ → ℤ}
  {c M N' : ℤ}

/-- **The comparison from the maps of the classes.**  For every label of the window a chain map
over `F₂[U]` to the knot complex, of level at most the label, bijective onto the hook and of one
degree; the first map to the copies is its coefficients at `w` and the second is, in the model of
`B⁺`, homotopic to the flip after those at `z`. -/
theorem exists_isPlusComparison (e₀ : G₀ ≃ G)
    (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (hneg₂ : ∀ x y j, j < 0 → c₂ x y j = 0)
    (f : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU))
    (hlev : ∀ k ∈ Set.Ico M N', HasLevelLE (f k) C.alexander (s k))
    (hhook : ∀ k ∈ Set.Ico M N', Function.Bijective (hookPart (f k) C.alexander (s k)))
    (δ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] ({x // lab x = k} →₀ FU))
    (hδ : ∀ k ∈ Set.Ico M N', ∀ (x y : {x // lab x = k}) (j : ℕ),
      c₂ x y j = (δ k (single x 1) y).coeff (single 0 j))
    (hfd : ∀ k ∈ Set.Ico M N', f k ∘ₗ δ k = C.differential ∘ₗ f k)
    (hdeg : ∀ k ∈ Set.Ico M N', ∀ x v, ∀ μ ∈ (f k (single x 1) v).support,
      C.maslov v - 2 * (μ 0 : ℤ) + sh k = gr' (Sum.inl x.1) + c)
    (hcopy : ∀ t ∈ Set.Ico (M + step) N', ∀ y,
      C.maslov (e₀ y) + sh t - 1 = gr' (Sum.inr (y, (t : ZMod m))) + c)
    (hfv : ∀ k ∈ Set.Ico M N', ∀ (x : {x // lab x = k}) y j,
      fv x y j = coeffCounts (f k) e₀ (fun _ => 0) x y j)
    (hh : ∀ k ∈ Set.Ico M N',
      ∃ H : ({x // lab x = k} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree fun x : {x // lab x = k} => gr' (Sum.inl x.1))
          (bComplex C).grading (c + 1 - sh (k + step)) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander) (levelMap
              (coeffCounts (f k) e₀ fun v => C.alexander v - s k) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
              (levelMap (fun x : {x // lab x = k} => fh x) plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) plusLevels u) +
            (bComplex C).differential (H u)) :
    ∃ Φ Kv Kh, IsPlusComparison (s := s) hC sh c₀ c₂ lab fv fh step gr' c M N' Φ
      (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)) Kv Kh := by
  set Φ₀ := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) with hΦ₀
  set Φ : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (aComplex C (s k)).Chain := fun k => regionMap (f k) C.alexander (aRegion (s k)) with hΦ
  have hh' : ∀ k, ∃ H : ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (bComplex C).Chain, ∀ hk : k ∈ Set.Ico M N', H = (hh k hk).choose := fun k =>
    if hk : k ∈ Set.Ico M N' then ⟨(hh k hk).choose, fun _ => rfl⟩ else ⟨0, fun h => absurd h hk⟩
  choose H hH using hh'
  refine ⟨Φ, fun _ => 0, H, ?_⟩
  constructor
  · exact fun k hk => bijective_regionMap_aRegion (hlev k hk) (hhook k hk)
  · exact fun k hk => LinearMap.congr_fun (regionMap_comp_levelDifferential _ mem_aRegion_diagonal
      (hlev k hk) (hδ k hk) (fun x y => hneg₂ x y) (hfd k hk))
  · exact fun k hk =>
      LinearMap.congr_fun (regionMap_comp_lowerLevel _ mem_aRegion_diagonal (hlev k hk))
  · exact copyModel_levelDifferential e₀ hneg₀ hc₀
  · exact copyModel_lowerLevel e₀
  · exact fun k _ u => (map_zero _).symm
  all_goals intro k hk
  · intro u
    rw [hH k hk]
    exact (hh k hk).choose_spec.1 u
  · intro u
    exact (verticalMap_regionMap_add_eq_zero (hfv k hk) u).trans
      ((congrArg (0 + ·) (map_zero _)).trans (add_zero _)).symm
  · intro u
    rw [hH k hk]
    exact horizontalMap_regionMap_add hC (hlev k hk) (hh k hk).choose_spec.2.2 u
  · intro p q hq
    have := isHomogeneous_regionMap (M := fun x : {x // lab x = k} => gr' (Sum.inl x.1))
      (e := c - sh k) (fun x v μ hμ => by
        have := hdeg k hk x v μ hμ
        omega) p q hq
    simp only [shiftGrading, Sum.elim_inl, levelDegree] at this ⊢
    omega
  · intro p q hq
    have := isHomogeneous_copyModel (C := C) (g := fun y => gr' (Sum.inr (y, (k : ZMod m))))
      (c := c) (t := sh k - 1) (fun y => by
        have := hcopy k hk y
        omega) p q hq
    exact (add_sub_assoc _ _ _).trans this
  · exact fun p q hq => absurd hq (by simp)
  · intro p q hq
    rw [hH k hk] at hq
    have := (hh k hk).choose_spec.2.1 p q hq
    simp only [shiftGrading, Sum.elim_inr, levelDegree] at this ⊢
    omega

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
