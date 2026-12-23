/-
The homogeneous class that generates the plus group over the field with two elements is unique.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction

/-!
# Uniqueness of the homogeneous generator modulo two

Let the differential of the plus complex over the field with two elements change the parity of the
generators.  When one homogeneous class of level zero generates the plus homology, a class of the
other parity is zero there, so the map from the classes of level zero to the plus homology is
injective on the homogeneous ones.  Hence the homogeneous class that goes to the generator is
unique.

## Main results

* `FurtherProofs.ContactClass.levelDifferential_filter`: the parts of one parity.
* `FurtherProofs.ContactClass.eq_of_isHomogeneousGenerator`: uniqueness.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open HeegaardFloer.PolynomialHomology HeegaardFloer.AnalyticDiagram
open ContactCurves.CobordismReduction
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Levels

variable {R : Type*} [CommRing R] {G : Type*} {L L' L'' : Set ℤ} {c : G → G → ℤ → R}

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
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

/-- Coefficients without negative exponents meet finitely many levels of a set bounded below. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨b, hb⟩ := hL
  exact (Set.finite_Icc b i).subset fun k hk =>
    ⟨hb hk.1, not_lt.1 fun h => hk.2 (hneg _ _ _ (by omega))⟩

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

/-- The shift of a generator whose new level is in the target. -/
private theorem levelShift_single {e : ℤ} {q : G × L} {q' : G × L'} (h₁ : q.1 = q'.1)
    (h₂ : (q.2 : ℤ) + e = q'.2) (r : R) :
    levelShift R G e L L' (Finsupp.single q r) = Finsupp.single q' r := by
  have h : (q.2 : ℤ) + e ∈ L' := by rw [h₂]; exact q'.2.2
  have hq : (q.1, (⟨(q.2 : ℤ) + e, h⟩ : L')) = q' := Prod.ext h₁ (Subtype.ext h₂)
  rw [levelShift, Finsupp.linearCombination_single, dif_pos h, hq, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- The shift of a generator whose new level is not in the target. -/
private theorem levelShift_single_of_notMem {e : ℤ} {q : G × L} (h : (q.2 : ℤ) + e ∉ L') (r : R) :
    levelShift R G e L L' (Finsupp.single q r) = 0 := by
  rw [levelShift, Finsupp.linearCombination_single, dif_neg h, smul_zero]

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single q r =>
    obtain ⟨u, i⟩ := q
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [levelShift_single (q := (u, i)) (q' := (u, k)) rfl he, dif_pos hk, hi]
      by_cases hu : u = x
      · subst hu
        simp
      · simp [Finsupp.single_apply, hu]
    · refine Eq.trans (b := 0) ?_ ?_
      · by_cases h : (i : ℤ) + e ∈ L'
        · rw [levelShift_single (q := (u, i)) (q' := (u, ⟨(i : ℤ) + e, h⟩)) rfl rfl]
          exact Finsupp.single_eq_of_ne' fun h' =>
            he (congrArg (fun q : G × L' => (q.2 : ℤ)) h')
        · rw [levelShift_single_of_notMem (q := (u, i)) h, Finsupp.zero_apply]
      · by_cases h : (k : ℤ) - e ∈ L
        · rw [dif_pos h]
          refine (Finsupp.single_eq_of_ne' fun h' => he ?_).symm
          have : (i : ℤ) = k - e := congrArg (fun q : G × L => (q.2 : ℤ)) h'
          omega
        · rw [dif_neg h]

open Classical in
/-- A coordinate of a chain shifted twice. -/
private theorem levelShift_levelShift_apply (e e' : ℤ) (v : G × L →₀ R) (x : G) (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0
      else 0 := by
  by_cases h : (k : ℤ) - e' ∈ L'
  · rw [levelShift_apply, dif_pos h, if_pos h]
    exact levelShift_apply _ _ _ _
  · rw [levelShift_apply, dif_neg h, if_neg h]

/-- A shift commutes with the differentials when the levels fit. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (hL : ∀ i ∈ L, ∀ k ∈ L', k ≤ i + e → (k - e ∈ L ↔ i + e ∈ L')) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single q r =>
    obtain ⟨x, i⟩ := q
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have hl : levelShift R G e L L' (levelDifferential c L (Finsupp.single (x, i) r)) (y, k) =
        if (k : ℤ) - e ∈ L then r * c x y ((i : ℤ) + e - k) else 0 := by
      rw [levelShift_apply]
      by_cases h : (k : ℤ) - e ∈ L
      · rw [dif_pos h, if_pos h, levelDifferential_single_apply hfin]
        exact congrArg (fun n => r * c x y n) (show (i : ℤ) - (k - e) = i + e - k by ring)
      · rw [dif_neg h, if_neg h]
    have hr : levelDifferential c L' (levelShift R G e L L' (Finsupp.single (x, i) r)) (y, k) =
        if (i : ℤ) + e ∈ L' then r * c x y ((i : ℤ) + e - k) else 0 := by
      by_cases h : (i : ℤ) + e ∈ L'
      · rw [levelShift_single (q := (x, i)) (q' := (x, ⟨(i : ℤ) + e, h⟩)) rfl rfl, if_pos h]
        exact levelDifferential_single_apply hfin' _ _ _ _ _
      · rw [levelShift_single_of_notMem (q := (x, i)) h, map_zero, if_neg h, Finsupp.zero_apply]
    rw [hl, hr]
    by_cases h : (k : ℤ) ≤ i + e
    · exact if_congr (hL i i.2 k k.2 h) rfl rfl
    · have hc : c x y ((i : ℤ) + e - k) = 0 := hneg _ _ _ (by omega)
      simp only [hc, mul_zero, ite_self]

/-- The map that lowers the level is a shift. -/
private theorem lowerLevel_eq_levelShift : lowerLevel R G L = levelShift R G (-1) L L := by
  unfold lowerLevel levelShift
  rfl

/-- The map that lowers the level commutes with the differential when the levels fit. -/
private theorem commute_lowerLevel_of_levels [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hL : ∀ i ∈ L, ∀ k ∈ L, k ≤ i + -1 → (k - -1 ∈ L ↔ i + -1 ∈ L)) :
    Commute (lowerLevel R G L) (levelDifferential c L) := by
  rw [lowerLevel_eq_levelShift]
  exact LinearMap.ext (levelShift_levelDifferential hfin hfin hneg (-1) hL)

end Levels

variable {G : Type*} [Finite G] {p : G → ℤˣ}

/-- For coefficients that change the parity of the generators, the differential carries the part
of one parity to the part of the other. -/
theorem levelDifferential_filter {R : Type*} [CommRing R] {L : Set ℤ} {c : G → G → ℤ → R}
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hp : ∀ x y n, c x y n ≠ 0 → p y = -p x) (ε : ℤˣ) (u : G × L →₀ R) :
    levelDifferential c L (u.filter fun q => p q.1 = ε) =
      (levelDifferential c L u).filter fun q => p q.1 = -ε := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add a b ha hb => simp only [Finsupp.filter_add, map_add, ha, hb]
  | single q r =>
    obtain ⟨x, i⟩ := q
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have hc : c x y (i - k) ≠ 0 → (p y = -ε ↔ p x = ε) := fun h => by rw [hp x y _ h, neg_inj]
    rw [Finsupp.filter_apply, levelDifferential_single_apply hfin]
    by_cases hx : p x = ε
    · rw [Finsupp.filter_single_of_pos (fun q : G × L => p q.1 = ε) hx,
        levelDifferential_single_apply hfin]
      split_ifs with hy
      · rfl
      · rw [not_not.1 (mt hc fun h => hy (h.2 hx)), mul_zero]
    · rw [Finsupp.filter_single_of_neg (fun q : G × L => p q.1 = ε) hx, map_zero]
      split_ifs with hy
      · rw [not_not.1 (mt hc fun h => hx (h.1 hy)), mul_zero]
        rfl
      · rfl

omit [Finite G] in
/-- A shift of levels carries the part of one parity to the part of that parity. -/
theorem levelShift_filter {R : Type*} [CommRing R] {L L' : Set ℤ} (k : ℤ) (ε : ℤˣ)
    (u : G × L →₀ R) :
    levelShift R G k L L' (u.filter fun q => p q.1 = ε) =
      (levelShift R G k L L' u).filter fun q => p q.1 = ε := by
  classical
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  simp only [Finsupp.filter_apply, levelShift_apply]
  split_ifs <;> rfl

/-- **The homogeneous class that generates the plus homology is unique** over the field with two
elements, when the differential changes the parity of the generators. -/
theorem eq_of_isHomogeneousGenerator {c : G → G → ℤ → ZMod 2}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hp : ∀ x y n, c x y n ≠ 0 → p y = -p x)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    {r : G → G → Prop} (hr : ∀ x y, r x y → p x = p y)
    {g g' : levelHomology c Flavour.hat.levels} (hg : IsHomogeneousGenerator.model c r g)
    (hg' : IsHomogeneousGenerator.model c r g') : g = g' := by
  classical
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have hfH := fun x y i (_ : i ∈ Flavour.hat.levels) =>
    finite_of_bddBelow (c := c) (L := Flavour.hat.levels) hneg
      ⟨0, fun k hk => ((mH k).1 hk).ge⟩ x y i
  have hfP := fun x y i (_ : i ∈ Flavour.plus.levels) =>
    finite_of_bddBelow (c := c) (L := Flavour.plus.levels) hneg
      ⟨0, fun k hk => (mP k).1 hk⟩ x y i
  have hcomm := commute_lowerLevel_of_levels (c := c) (L := Flavour.plus.levels) hfP hneg
    fun i hi k hk h => by simp only [mP] at hi hk ⊢; omega
  set δ := levelDifferential c Flavour.plus.levels
  set δ₀ := levelDifferential c Flavour.hat.levels
  set ι := levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels
  set ρ := levelShift (ZMod 2) G 0 Flavour.plus.levels Flavour.hat.levels
  set U := lowerLevel (ZMod 2) G Flavour.plus.levels
  set V := levelShift (ZMod 2) G 1 Flavour.plus.levels Flavour.plus.levels
  have hcomm₀ := commute_lowerLevel_of_levels (c := c) (L := Flavour.hat.levels) hfH hneg
    fun i hi k hk h => by simp only [mH] at hi hk ⊢; omega
  have hι : ∀ v, ι (δ₀ v) = δ (ι v) := levelShift_levelDifferential hfH hfP hneg 0
    fun i hi k hk h => by simp only [mH, mP] at hi hk ⊢; omega
  have hU : ∀ u, U u = levelShift (ZMod 2) G (-1) _ _ u := fun u =>
    LinearMap.congr_fun lowerLevel_eq_levelShift u
  have hUι : ∀ v, U (ι v) = 0 := fun v => Finsupp.ext fun ⟨x, k⟩ => by
    rw [hU, levelShift_levelShift_apply]
    have := k.2
    simp only [mH, mP] at this ⊢
    split_ifs
    · omega
    all_goals rfl
  have hUV : ∀ u, U (V u) = u := fun u => Finsupp.ext fun ⟨x, k⟩ => by
    rw [hU, levelShift_levelShift_apply]
    have := k.2
    simp only [mP] at this ⊢
    rw [if_pos (by omega), dif_pos (by omega)]
    exact congrArg u (Prod.ext rfl (Subtype.ext (show (k : ℤ) - -1 - 1 = k by ring)))
  have hρι : ∀ v, ρ (ι v) = v := fun u => Finsupp.ext fun ⟨x, k⟩ => by
    rw [levelShift_levelShift_apply]
    have := k.2
    simp only [mP, mH] at this ⊢
    rw [if_pos (by omega), dif_pos (by omega)]
    exact congrArg u (Prod.ext rfl (Subtype.ext (show (k : ℤ) - 0 - 0 = k by ring)))
  have hιρ : ∀ {u}, U u = 0 → ι (ρ u) = u := fun {u} hu => Finsupp.ext fun ⟨x, k⟩ => by
    rw [levelShift_levelShift_apply]
    have := k.2
    simp only [mP, mH] at this ⊢
    by_cases hk : (k : ℤ) = 0
    · rw [if_pos (by omega), dif_pos (by omega)]
      exact congrArg u (Prod.ext rfl (Subtype.ext (show (k : ℤ) - 0 - 0 = k by ring)))
    · rw [if_neg (by omega)]
      have h := DFunLike.congr_fun hu (x, ⟨(k : ℤ) - 1, (mP _).2 (by omega)⟩)
      rw [hU, levelShift_apply, dif_pos ((mP _).2 (by dsimp only; omega))] at h
      refine h.symm.trans (congrArg u (Prod.ext rfl (Subtype.ext ?_)))
      exact show (k : ℤ) - 1 - -1 = k by ring
  -- a class with its cycle and the plus homology at the chains
  have data : ∀ {g}, IsHomogeneousGenerator.model c r g → ∃ (v : G × Flavour.hat.levels →₀ ZMod 2)
      (hv : δ₀ v = 0) (e : ℤˣ), cycleClass hcomm₀ v hv = g ∧
        (∀ q ∈ v.support, p q.1 = e) ∧
        ∀ u, δ u = 0 → u ∈ LinearMap.range δ ∨ u - ι v ∈ LinearMap.range δ := by
    rintro g ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, hr', hgen⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
    simp only [LinearEquiv.symm_apply_apply] at hvw hr'
    have hw0 := (mem_stableCycles hcomm).1 hw
    obtain ⟨e, he⟩ : ∃ e, ∀ q ∈ v.support, p q.1 = e := by
      rcases v.support.eq_empty_or_nonempty with h | ⟨q, hq⟩
      · exact ⟨1, by simp [h]⟩
      · exact ⟨p q.1, fun q' hq' => hr _ _ (hr' q' hq' q hq)⟩
    obtain rfl : w = ι v := by
      refine hvw.trans ?_
      generalize v = t
      induction t using Finsupp.induction_linear with
      | zero => exact Finsupp.mapDomain_zero.trans (map_zero ι).symm
      | add a b ha hb =>
        rw [map_add ι, ← ha, ← hb]
        exact Finsupp.mapDomain_add
      | single q s =>
        refine Finsupp.mapDomain_single.trans (Eq.symm ?_)
        exact levelShift_single (R := ZMod 2) (L := Flavour.hat.levels)
          (L' := Flavour.plus.levels) (e := 0) (q := q) (q' := (q.1, ⟨0, (mP 0).2 le_rfl⟩))
          rfl ((add_zero _).trans ((mH _).1 q.2.2)) s
    refine ⟨v, (mem_stableCycles hcomm₀).1 hv, e, rfl, he, fun u hu => ?_⟩
    obtain ⟨k, hk⟩ := hgen (cycleClass hcomm u hu)
    obtain rfl | rfl : k = 0 ∨ k = 1 := (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) k
    · refine Or.inl ((cycleClass_eq_zero hcomm (hv := hu)).1 (hk.symm.trans ?_))
      rw [map_zero, zero_smul]
      rfl
    · refine Or.inr (PolynomialHomology.sub_mem_range hcomm (hv := hu) (hw := hw0)
        (hk.symm.trans ?_))
      rw [map_one, one_smul]
      rfl
  -- the parts of a homogeneous chain of level zero
  have hpart : ∀ (t : G × Flavour.hat.levels →₀ ZMod 2) (e : ℤˣ), (∀ q ∈ t.support, p q.1 = e) →
      (ι t).filter (fun q => p q.1 = e) = ι t ∧ (ι t).filter (fun q => p q.1 = -e) = 0 :=
    fun t e ht => by
    constructor
    · rw [← levelShift_filter]
      exact congrArg ι ((Finsupp.filter_eq_self_iff _ _).2 fun q hq =>
        ht q (Finsupp.mem_support_iff.2 hq))
    · rw [← levelShift_filter]
      refine (congrArg ι ((Finsupp.filter_eq_zero_iff _ _).2 fun q hq => ?_)).trans (map_zero ι)
      by_contra h
      exact units_ne_neg_self e ((ht q (Finsupp.mem_support_iff.2 h)).symm.trans hq)
  -- a homogeneous chain of level zero that is a boundary is one in level zero
  have key : ∀ (v t : G × Flavour.hat.levels →₀ ZMod 2) (e : ℤˣ), (∀ q ∈ v.support, p q.1 = e) →
      (∀ q ∈ t.support, p q.1 = e) →
      (∀ u, δ u = 0 → u ∈ LinearMap.range δ ∨ u - ι v ∈ LinearMap.range δ) →
      ι t ∈ LinearMap.range δ → t ∈ LinearMap.range δ₀ := by
    rintro v t e hv ht hgen ⟨u, hu⟩
    -- only the part of the other parity counts
    obtain ⟨u, hu, hue⟩ : ∃ u, δ u = ι t ∧ u.filter (fun q => p q.1 = -e) = u :=
      ⟨u.filter fun q => p q.1 = -e, by
        rw [levelDifferential_filter hfP hp, neg_neg]
        exact (congrArg _ hu).trans (hpart t e ht).1,
        (Finsupp.filter_eq_self_iff _ _).2 fun q hq => by
          by_contra h
          exact hq (Finsupp.filter_apply_neg _ _ h)⟩
    have hUcyc : δ (U u) = 0 := by
      rw [← Module.End.mul_apply, ← hcomm.eq, Module.End.mul_apply, hu]
      exact hUι t
    have hUe : (U u).filter (fun q => p q.1 = -e) = U u := by
      rw [hU, ← levelShift_filter, hue]
    obtain ⟨y, hy⟩ : U u ∈ LinearMap.range δ := by
      rcases hgen (U u) hUcyc with h | ⟨b, hb⟩
      · exact h
      · refine ⟨b.filter fun q => p q.1 = e, ?_⟩
        rw [levelDifferential_filter hfP hp]
        refine (congrArg _ hb).trans ?_
        rw [sub_eq_add_neg, Finsupp.filter_add, Finsupp.filter_neg, (hpart v e hv).2, hUe, neg_zero,
          add_zero]
    -- what is left of the chain lies in level zero
    have hUw : U (u - δ (V y)) = 0 := by
      rw [map_sub, ← Module.End.mul_apply U, hcomm.eq, Module.End.mul_apply, hUV, hy, sub_self]
    refine ⟨ρ (u - δ (V y)), ?_⟩
    have hδ : δ (u - δ (V y)) = ι t := by
      rw [map_sub δ, hu, ← LinearMap.comp_apply, hsq, LinearMap.zero_apply, sub_zero]
    rw [← hρι (δ₀ _), hι, hιρ hUw, hδ, hρι]
  obtain ⟨v, hv, e, rfl, he, hgen⟩ := data hg
  obtain ⟨v', hv', e', rfl, he', hgen'⟩ := data hg'
  have hcyc : ∀ v, δ₀ v = 0 → δ (ι v) = 0 := fun v hv => by rw [← hι, hv, map_zero]
  obtain ⟨u, hu⟩ : ι v - ι v' ∈ LinearMap.range δ := by
    rcases hgen' (ι v) (hcyc v hv) with h | h
    · rcases hgen (ι v') (hcyc v' hv') with h' | h'
      · exact sub_mem h h'
      · rw [← neg_sub]
        exact neg_mem h'
    · exact h
  by_cases hee : e' = e
  · subst hee
    refine cycleClass_eq _ (key v (v - v') e' he (fun q hq => ?_) hgen ⟨u, by rw [hu, map_sub]⟩)
    rcases Finset.mem_union.1 (Finsupp.support_sub hq) with h | h
    exacts [he q h, he' q h]
  -- cycles of different parities are boundaries
  obtain rfl : e' = -e := Int.units_ne_iff_eq_neg.1 hee
  have h₁ := levelDifferential_filter hfP hp (-e) u
  have h₂ := levelDifferential_filter hfP hp e u
  have hu' : levelDifferential c Flavour.plus.levels u = ι v - ι v' := hu
  have h₃ := (hpart v' (-e) he').2
  rw [neg_neg] at h₁ h₃
  rw [hu', Finsupp.filter_sub, (hpart v e he).1, h₃, sub_zero] at h₁
  rw [hu', Finsupp.filter_sub, (hpart v e he).2, (hpart v' (-e) he').1, zero_sub] at h₂
  exact ((cycleClass_eq_zero _).2 (key v v e he he hgen ⟨_, h₁⟩)).trans
    ((cycleClass_eq_zero _).2 (key v' v' (-e) he' he' hgen'
      (neg_neg (ι v') ▸ neg_mem ⟨_, h₂⟩))).symm

end FurtherProofs.ContactClass

end
