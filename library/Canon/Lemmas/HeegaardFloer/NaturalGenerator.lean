/-
Homogeneous generators and the natural map from the hat group to the plus group.
-/
import Canon.HeegaardFloer.PlusGenerator
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

/-!
# The homogeneous generators and the natural map

A cycle of the hat complex, at the level zero, is a cycle of the plus complex; this is the natural
map `ĤF → HF⁺`.  Where `HF⁺` over the integers is infinite cyclic the homogeneous generators are
the classes of one degree that this map carries to one of the two generators.

## Main result

* `HeegaardFloer.AnalyticDiagram.exists_isHomogeneousGenerator_iff`.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer.PolynomialHomology FloerAnalysis.FlavourLevels

noncomputable section

namespace HeegaardFloer.AnalyticDiagram

section Shift

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

variable {R G : Type*} [CommRing R] {L L' : Set ℤ} {c : G → G → ℤ → R}

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- The shift of a basis element whose new level is one of the target. -/
private theorem levelShift_single (e : ℤ) (x : G) (i : L) (r : R) (h : (i : ℤ) + e ∈ L') :
    levelShift R G e L L' (Finsupp.single (x, i) r) =
      Finsupp.single (x, ⟨(i : ℤ) + e, h⟩) r := by
  simp only [levelShift, Finsupp.linearCombination_single]
  rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Multiplication by `U` is the shift of the levels by `-1`. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- The coefficients of the differential of a basis element, where no level is negative. -/
private theorem levelDifferential_single_apply [Finite G]
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : ∀ i ∈ L, 0 ≤ i) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    have hfin : ((Set.univ : Set G) ×ˢ Set.Icc (0 : ℤ) (i : ℤ)).Finite :=
      Set.finite_univ.prod (Set.finite_Icc _ _)
    have hinj : Function.Injective (fun p : G × L => (p.1, (p.2 : ℤ))) := fun a b h =>
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
    refine (hfin.preimage hinj.injOn).subset fun p hp => ?_
    have hle : (p.2 : ℤ) ≤ i := by
      by_contra h
      have h0 : c x p.1 ((i : ℤ) - p.2) = 0 := hneg _ _ _ (by omega)
      exact Function.mem_support.1 hp (by simp only [h0, Finsupp.single_zero])
    exact ⟨Set.mem_univ _, hL _ p.2.2, hle⟩
  have hd : levelDifferential c L (Finsupp.single (x, i) r) =
      r • ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) := by
    rw [levelDifferential]
    exact Finsupp.linearCombination_single ..
  have he : (∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, k) =
      c x y ((i : ℤ) - k) := by
    have h1 := (Finsupp.applyAddHom (y, k) : (G × L →₀ R) →+ R).map_finsum hs
    refine Eq.trans h1 ?_
    refine (finsum_eq_single _ (y, k) fun p hp => ?_).trans ?_
    · change (Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) : G × L →₀ R) (y, k) = 0
      exact Finsupp.single_eq_of_ne hp.symm
    · change (Finsupp.single (y, k) (c x y ((i : ℤ) - k)) : G × L →₀ R) (y, k) = _
      exact Finsupp.single_eq_same
  rw [hd, Finsupp.smul_apply, he, smul_eq_mul]

/-- The shift of the levels is a chain map when it loses no arrow. -/
private theorem levelShift_levelDifferential [Finite G]
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : ∀ i ∈ L, 0 ≤ i) (hL' : ∀ i ∈ L', 0 ≤ i) (e : ℤ)
    (h : ∀ i ∈ L, ∀ k ∈ L', k ≤ i + e → k - e ∈ L ∧ i + e ∈ L') (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    by_cases hk : (k : ℤ) ≤ i + e
    · obtain ⟨h1, h2⟩ := h i i.2 k k.2 hk
      rw [levelShift_apply, dif_pos h1, levelShift_single e x i r h2,
        levelDifferential_single_apply hneg hL, levelDifferential_single_apply hneg hL']
      exact congrArg (fun n => r * c x y n)
        (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - (k : ℤ) by omega)
    · have hl : levelShift R G e L L' (levelDifferential c L (Finsupp.single (x, i) r)) (y, k) =
          0 := by
        rw [levelShift_apply]
        by_cases h1 : (k : ℤ) - e ∈ L
        · have h0 : c x y ((i : ℤ) - ((⟨(k : ℤ) - e, h1⟩ : L) : ℤ)) = 0 :=
            hneg _ _ _ (show (i : ℤ) - ((k : ℤ) - e) < 0 by omega)
          rw [dif_pos h1, levelDifferential_single_apply hneg hL, h0, mul_zero]
        · exact dif_neg h1
      have hr : levelDifferential c L' (levelShift R G e L L' (Finsupp.single (x, i) r)) (y, k) =
          0 := by
        by_cases h2 : (i : ℤ) + e ∈ L'
        · have h0 : c x y (((⟨(i : ℤ) + e, h2⟩ : L') : ℤ) - (k : ℤ)) = 0 :=
            hneg _ _ _ (show (i : ℤ) + e - (k : ℤ) < 0 by omega)
          rw [levelShift_single e x i r h2, levelDifferential_single_apply hneg hL', h0, mul_zero]
        · have hz : levelShift R G e L L' (Finsupp.single (x, i) r) = 0 := by
            simp only [levelShift, Finsupp.linearCombination_single]
            rw [dif_neg h2, smul_zero]
          rw [hz, map_zero, Finsupp.zero_apply]
      exact hl.trans hr.symm

/-- `U` is zero on the hat complex. -/
private theorem lowerLevel_hat (v : G × Flavour.hat.levels →₀ R) :
    lowerLevel R G Flavour.hat.levels v = 0 := by
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  have h : ¬ ((k : ℤ) - -1 ∈ Flavour.hat.levels) := fun h => by
    have hk : (k : ℤ) = 0 := k.2
    have h' : (k : ℤ) - -1 = 0 := h
    omega
  rw [lowerLevel_eq, levelShift_apply, dif_neg h, Finsupp.zero_apply]

/-- `U` is zero on the level zero of the plus complex. -/
private theorem lowerLevel_levelShift (v : G × Flavour.hat.levels →₀ R) :
    lowerLevel R G Flavour.plus.levels
      (levelShift R G 0 Flavour.hat.levels Flavour.plus.levels v) = 0 := by
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  have hk : (0 : ℤ) ≤ k := k.2
  have h1 : (k : ℤ) - -1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ (k : ℤ) - -1 by omega
  have h2 : ¬ (((⟨(k : ℤ) - -1, h1⟩ : Flavour.plus.levels) : ℤ) - 0 ∈ Flavour.hat.levels) :=
    fun h => by
      have h' : (k : ℤ) - -1 - 0 = 0 := h
      omega
  rw [lowerLevel_eq, levelShift_apply, dif_pos h1, levelShift_apply, dif_neg h2,
    Finsupp.zero_apply]

/-- `U` commutes with the differentials of the hat and the plus complex. -/
private theorem commute_hat_plus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ∧
      Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  have hH : ∀ v, lowerLevel R G Flavour.hat.levels (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c Flavour.hat.levels (lowerLevel R G Flavour.hat.levels v) := fun v => by
    rw [lowerLevel_hat, lowerLevel_hat, map_zero]
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have hP : ∀ v, lowerLevel R G Flavour.plus.levels (levelDifferential c Flavour.plus.levels v) =
      levelDifferential c Flavour.plus.levels (lowerLevel R G Flavour.plus.levels v) := fun v => by
    rw [lowerLevel_eq]
    exact levelShift_levelDifferential hneg (fun i hi => (mP i).1 hi) (fun i hi => (mP i).1 hi)
      (-1) (fun i hi k hk hki => by
        simp only [mP] at hi hk ⊢
        omega) v
  exact ⟨LinearMap.ext hH, LinearMap.ext hP⟩

end Shift

section Levels

variable {G : Type*} {c : G → G → ℤ → ℤ}

/-- The map `ĤF → HF⁺` is the natural one: it sends the class of a cycle to the class of the same
chain at the level zero. -/
def IsNaturalHatPlus
    (π : levelHomology c Flavour.hat.levels →+ levelHomology c Flavour.plus.levels) : Prop :=
  ∀ v w, (Module.AEval'.of _).symm w.1 =
      IsHomogeneousGenerator.inclusion ((Module.AEval'.of _).symm v.1) →
    π (Submodule.Quotient.mk v) = Submodule.Quotient.mk w

/-- The class is that of a cycle whose generators are all in relation. -/
def HasRelatedCycle (r : G → G → Prop) (h : levelHomology c Flavour.hat.levels) : Prop :=
  ∃ v, Submodule.Quotient.mk v = h ∧
    ∀ p ∈ ((Module.AEval'.of _).symm v.1).support, ∀ p' ∈ ((Module.AEval'.of _).symm v.1).support,
      r p.1 p'.1

/-- The inclusion of the level zero is the shift of the levels by zero. -/
theorem inclusion_eq_levelShift (v : G × Flavour.hat.levels →₀ ℤ) :
    IsHomogeneousGenerator.inclusion v =
      levelShift ℤ G 0 Flavour.hat.levels Flavour.plus.levels v := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => exact Finsupp.mapDomain_zero.trans (map_zero _).symm
  | add v w hv hw =>
    exact Finsupp.mapDomain_add.trans ((congrArg₂ _ hv hw).trans (map_add _ _ _).symm)
  | single p s =>
    obtain ⟨x, k, hk⟩ := p
    obtain rfl : k = 0 := hk
    have h0 : (0 : ℤ) + 0 ∈ Flavour.plus.levels := le_refl (0 : ℤ)
    rw [IsHomogeneousGenerator.inclusion, Finsupp.mapDomain_single, levelShift,
      Finsupp.linearCombination_single, dif_pos h0, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

/-- The natural map exists; where the plus group is infinite cyclic, the classes in the definition
of the homogeneous generators are those of a cycle of one degree that it carries to a generator. -/
theorem exists_isNaturalHatPlus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (r : G → G → Prop) :
    ∃ π : levelHomology c Flavour.hat.levels →+ levelHomology c Flavour.plus.levels,
      IsNaturalHatPlus π ∧ ∀ (e : levelHomology c Flavour.plus.levels ≃+ ℤ) h,
        IsHomogeneousGenerator.model c r h ↔ HasRelatedCycle r h ∧ IsUnit (e (π h)) := by
  obtain ⟨hH, hP⟩ := commute_hat_plus (R := ℤ) hneg
  let ι := levelShift ℤ G 0 Flavour.hat.levels Flavour.plus.levels
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have hι : ∀ v, ι (levelDifferential c _ v) = levelDifferential c _ (ι v) :=
    fun v => levelShift_levelDifferential (L := Flavour.hat.levels) (L' := Flavour.plus.levels)
      hneg (fun i hi => ((mH i).1 hi).ge) (fun i hi => (mP i).1 hi) 0 (fun i hi k hk hki => by
        simp only [mH, mP] at hi hk ⊢
        omega) v
  have hcyc : ∀ v, levelDifferential c _ v = 0 → levelDifferential c _ (ι v) = 0 :=
    fun v hv => by rw [← hι, hv, map_zero]
  have hH' : ∀ v, lowerLevel ℤ G Flavour.hat.levels (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c Flavour.hat.levels (lowerLevel ℤ G Flavour.hat.levels v) :=
    fun v => LinearMap.congr_fun hH v
  have hP' : ∀ v, lowerLevel ℤ G Flavour.plus.levels (levelDifferential c Flavour.plus.levels v) =
      levelDifferential c Flavour.plus.levels (lowerLevel ℤ G Flavour.plus.levels v) :=
    fun v => LinearMap.congr_fun hP v
  first
    | have hmap := FloerAnalysis.PolynomialHomology.exists_map hH hP ι hcyc
    | have hmap := FloerAnalysis.PolynomialHomology.exists_map hH.symm hP.symm ι hcyc
    | have hmap := FloerAnalysis.PolynomialHomology.exists_map hH' hP' ι hcyc
    | have hmap := FloerAnalysis.PolynomialHomology.exists_map (fun v => (hH' v).symm)
        (fun v => (hP' v).symm) ι hcyc
  obtain ⟨π, hπ⟩ := hmap (fun v => ⟨_, (hι v).symm⟩) fun v _ => ⟨0, by
      simp only [ι, lowerLevel_hat, lowerLevel_levelShift, map_zero, sub_self]⟩
  have hgen : ∀ (e : levelHomology c Flavour.plus.levels ≃+ ℤ) (a : levelHomology c _),
      (∀ g, ∃ k : ℤ, Polynomial.C k • a = g) ↔ IsUnit (e a) := fun e a => by
    have hC : ∀ k : ℤ, e (Polynomial.C k • a) = k * e a := fun k => by
      rw [eq_intCast Polynomial.C k, Int.cast_smul_eq_zsmul, map_zsmul, smul_eq_mul]
    refine ⟨fun h => ?_, fun ⟨u, hu⟩ g => ⟨e g * ↑u⁻¹, e.injective ?_⟩⟩
    · obtain ⟨k, hk⟩ := h (e.symm 1)
      exact IsUnit.of_mul_eq_one k (by rw [mul_comm, ← hC, hk, AddEquiv.apply_symm_apply])
    · rw [hC, ← hu, mul_assoc, Units.inv_mul, mul_one]
  have hnat : IsNaturalHatPlus (c := c) π.toAddMonoidHom := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
    simp only [LinearEquiv.symm_apply_apply, inclusion_eq_levelShift] at h
    subst h
    exact hπ v ((mem_stableCycles hH).1 hv)
  refine ⟨_, hnat, fun e h => ⟨?_, ?_⟩⟩
  · rintro ⟨v, w, rfl, hvw, hr, hg⟩
    exact ⟨⟨v, rfl, hr⟩, by rw [hnat v w hvw]; exact (hgen e _).1 hg⟩
  · rintro ⟨⟨⟨v, hv⟩, rfl, hr⟩, he⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
    have hw := (mem_stableCycles hP).2 (hcyc v ((mem_stableCycles hH).1 hv))
    have hvw : (Module.AEval'.of (lowerLevel ℤ G _)).symm (Module.AEval'.of _ (ι v)) =
        IsHomogeneousGenerator.inclusion
          ((Module.AEval'.of (lowerLevel ℤ G _)).symm (Module.AEval'.of _ v)) := by
      simp only [LinearEquiv.symm_apply_apply, inclusion_eq_levelShift, ι]
    rw [hnat ⟨_, hv⟩ ⟨_, hw⟩ hvw] at he
    exact ⟨⟨_, hv⟩, ⟨_, hw⟩, rfl, hvw, hr, (hgen e _).2 he⟩

end Levels

open Set

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- **The notion of the source**: where `HF⁺` is infinite cyclic, as for the structure of the fibres
of a fibred manifold, the homogeneous generators are the hat classes of one degree that the natural
map `ĤF → HF⁺` carries to one of its two generators.  Two generators have one degree when a class
of disks joins them whose index is twice its multiplicity at the basepoint. -/
theorem exists_isHomogeneousGenerator_iff (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G] :
    ∃ π : D.integralHomology or J Flavour.hat G →+ D.integralHomology or J Flavour.plus G,
      IsNaturalHatPlus π ∧ ∀ (e : D.integralHomology or J Flavour.plus G ≃+ ℤ) h,
        D.IsHomogeneousGenerator or J G h ↔
          HasRelatedCycle (fun x y : G => ∃ (φ : WhitneyClass (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (x.1 : D.SymProduct) y.1) (n : ℤ),
              HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
                D.basepoint φ n ∧
              HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ
                (2 * n)) h ∧ IsUnit (e (π h)) :=
  exists_isNaturalHatPlus (G := G) (fun _ _ _ hn => if_pos hn) _

end HeegaardFloer.AnalyticDiagram
