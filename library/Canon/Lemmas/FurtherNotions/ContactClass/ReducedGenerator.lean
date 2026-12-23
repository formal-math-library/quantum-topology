/-
The homogeneous classes that generate the plus group have one reduction modulo two.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.HomogeneousGenerator
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusUnique

/-!
# One reduction of the homogeneous generators

Let the differential of the plus complex over the integers change the parity of the generators.
When a homogeneous class of level zero generates the plus homology, every other such class is a
multiple of it.  Two such classes are then multiples of each other, so they have the same reduction
modulo two, whatever cyclic group the plus homology is.

## Main definitions

* `FurtherNotions.ContactClass.GeneratesPlus`: the cycles of level zero that generate the plus homology.

## Main results

* `FurtherNotions.ContactClass.GeneratesPlus.exists_eq_sub_smul`: the multiple, for cycles.
* `FurtherNotions.ContactClass.exists_smul_eq_of_isHomogeneousGenerator`: the multiple.
* `FurtherNotions.ContactClass.eq_of_isModTwoReduction`: the reduction.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open HeegaardFloer.PolynomialHomology HeegaardFloer.AnalyticDiagram
open ContactCurves.CobordismReduction FurtherProofs.ContactClass
open scoped Polynomial

namespace FurtherNotions.ContactClass

section Levels

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} {c : G → G → ℤ → R}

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
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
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

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- `U` commutes with the differential on levels that are bounded below and have no gaps. -/
private theorem commute_lowerLevel [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hL : BddBelow L) (h : ∀ i ∈ L, ∀ k ∈ L, k < i → i + -1 ∈ L ∧ k - -1 ∈ L) :
    Commute (lowerLevel R G L) (levelDifferential c L) := by
  have hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
    fun x y i _ => finite_of_bddBelow hneg hL x y i
  rw [lowerLevel_eq]
  change levelShift R G (-1) L L ∘ₗ levelDifferential c L =
    levelDifferential c L ∘ₗ levelShift R G (-1) L L
  refine Finsupp.lhom_ext fun q r => Finsupp.ext fun s => ?_
  obtain ⟨x, i⟩ := q
  obtain ⟨y, k⟩ := s
  have e : (i : ℤ) - ((k : ℤ) - -1) = (i : ℤ) + -1 - (k : ℤ) := by omega
  have h0 : ¬((i : ℤ) + -1 ∈ L ∧ (k : ℤ) - -1 ∈ L) → c x y ((i : ℤ) + -1 - (k : ℤ)) = 0 := by
    intro h'
    have h2 : ¬((k : ℤ) < (i : ℤ)) := fun hlt => h' (h i i.2 k k.2 hlt)
    exact hneg _ _ _ (by omega)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, levelShift_apply]
  by_cases hi : (i : ℤ) + -1 ∈ L
  · rw [levelShift_single (e := -1) (q := (x, i)) (q' := (x, (⟨(i : ℤ) + -1, hi⟩ : L))) rfl rfl r]
    by_cases hk : (k : ℤ) - -1 ∈ L
    · rw [dif_pos hk, levelDifferential_single_apply hfin, levelDifferential_single_apply hfin]
      change r * c x y ((i : ℤ) - ((k : ℤ) - -1)) = r * c x y ((i : ℤ) + -1 - (k : ℤ))
      rw [e]
    · rw [dif_neg hk, levelDifferential_single_apply hfin]
      change 0 = r * c x y ((i : ℤ) + -1 - (k : ℤ))
      rw [h0 fun h' => hk h'.2, mul_zero]
  · rw [levelShift_single_of_notMem (e := -1) (q := (x, i)) hi r, map_zero, Finsupp.zero_apply]
    by_cases hk : (k : ℤ) - -1 ∈ L
    · rw [dif_pos hk, levelDifferential_single_apply hfin]
      change r * c x y ((i : ℤ) - ((k : ℤ) - -1)) = 0
      rw [e, h0 fun h' => hi h'.1, mul_zero]
    · rw [dif_neg hk]

/-- The levels of hat and of `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨bddBelow_singleton, bddBelow_Ici⟩

/-- On hat and on `+` the variable commutes with the differential, with no bound on the
multiplicities. -/
private theorem commute_hat_plus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ∧
      Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  refine ⟨commute_lowerLevel hneg bddBelow_levels.1 fun i hi k hk h => ?_,
    commute_lowerLevel hneg bddBelow_levels.2 fun i hi k hk h => ?_⟩
  · have hi' : i = 0 := Set.mem_singleton_iff.1 hi
    have hk' : k = 0 := Set.mem_singleton_iff.1 hk
    exfalso
    omega
  · have hk' : 0 ≤ k := Set.mem_Ici.1 hk
    exact ⟨Set.mem_Ici.2 (show (0 : ℤ) ≤ i + -1 by omega),
      Set.mem_Ici.2 (show (0 : ℤ) ≤ k - -1 by omega)⟩

end Levels

variable {G : Type*} [Finite G] {p : G → ℤˣ} {c : G → G → ℤ → ℤ} {r : G → G → Prop}

omit [Finite G] in
/-- A shift of the levels commutes with taking the part of one parity. -/
private theorem filter_levelShift {L L' : Set ℤ} (k : ℤ) (ε : ℤˣ) (u : G × L →₀ ℤ) :
    ((levelShift ℤ G k L L' u).filter fun q => p q.1 = ε) =
      levelShift ℤ G k L L' (u.filter fun q => p q.1 = ε) := by
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  simp only [Finsupp.filter_apply, levelShift_apply]
  split_ifs <;> rfl

omit [Finite G] in
/-- The part of one parity of a chain of level zero all of whose generators have one parity. -/
theorem filter_hatPlus {v : G × Flavour.hat.levels →₀ ℤ} {e : ℤˣ} (hv : ∀ q ∈ v.support, p q.1 = e)
    (ε : ℤˣ) : ((hatPlus G v).filter fun q => p q.1 = ε) = if e = ε then hatPlus G v else 0 := by
  rw [show hatPlus G v =
    levelShift ℤ G 0 Flavour.hat.levels Flavour.plus.levels v from rfl,
    filter_levelShift]
  split_ifs with h
  · exact congrArg _ ((Finsupp.filter_eq_self_iff _ _).2 fun q hq =>
      (hv q (Finsupp.mem_support_iff.2 hq)).trans h)
  · refine (congrArg _ ((Finsupp.filter_eq_zero_iff _ _).2 fun q hq => ?_)).trans (map_zero _)
    by_contra h0
    exact h ((hv q (Finsupp.mem_support_iff.2 h0)).symm.trans hq)

variable (c) in
/-- Every cycle of the plus complex is homologous to a multiple of `v` at the level zero. -/
def GeneratesPlus (v : G × Flavour.hat.levels →₀ ℤ) : Prop :=
  ∀ u, levelDifferential c Flavour.plus.levels u = 0 → ∃ (k : ℤ) (b : _),
    levelDifferential c Flavour.plus.levels b = u - k • hatPlus G v

/-- The cycles of a homogeneous class that generates the plus homology. -/
theorem exists_generatesPlus (hneg : ∀ x y n, n < 0 → c x y n = 0)
    {g : levelHomology c Flavour.hat.levels} (hg : IsHomogeneousGenerator.model c r g) :
    ∃ (v : G × Flavour.hat.levels →₀ ℤ) (hv : levelDifferential c Flavour.hat.levels v = 0),
      cycleClass (commute_hat_plus hneg).1 v hv = g ∧
        (∀ q ∈ v.support, ∀ q' ∈ v.support, r q.1 q'.1) ∧ GeneratesPlus c v := by
  have hcomm := commute_hat_plus (R := ℤ) hneg
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, hr, hgen⟩ := hg
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw hr
  have hw0 := (mem_stableCycles hcomm.2).1 hw
  obtain rfl : w = hatPlus G v := hvw.trans (inclusion_eq v)
  refine ⟨v, (mem_stableCycles hcomm.1).1 hv, rfl, hr, fun u hu => ?_⟩
  obtain ⟨k, hk⟩ := hgen (cycleClass hcomm.2 u hu)
  replace hk : Polynomial.C k • cycleClass hcomm.2 _ hw0 = cycleClass hcomm.2 u hu := hk
  rw [C_smul_cycleClass] at hk
  exact ⟨k, FloerAnalysis.PolynomialHomology.sub_mem_range hcomm.2 hk.symm⟩

/-- **A cycle that generates the plus homology has the others as multiples**, up to boundaries of
the hat complex, when some cycle of their parity generates it, too. -/
theorem GeneratesPlus.exists_eq_sub_smul (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hp : ∀ x y n, c x y n ≠ 0 → p y = -p x)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    {v v' w : G × Flavour.hat.levels →₀ ℤ} {e e' : ℤˣ} (hgen : GeneratesPlus c v)
    (he : ∀ q ∈ v.support, p q.1 = e) (hgen' : GeneratesPlus c w)
    (hw : ∀ q ∈ w.support, p q.1 = e') (he' : ∀ q ∈ v'.support, p q.1 = e')
    (hv' : levelDifferential c Flavour.hat.levels v' = 0) :
    ∃ (k : ℤ) (s : _), levelDifferential c Flavour.hat.levels s = v' - k • v := by
  classical
  have hcomm := commute_hat_plus (R := ℤ) hneg
  have hfin := fun x y i (_ : i ∈ Flavour.plus.levels) =>
    finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i
  have filt := fun ε u => levelDifferential_filter hfin hp ε u
  -- a multiple of the first cycle has the second one's parity and class in the plus homology
  obtain ⟨k, b, hb, ht⟩ : ∃ (k : ℤ) (b : _),
      levelDifferential c Flavour.plus.levels b = hatPlus G (v' - k • v) ∧
        ∀ q ∈ (v' - k • v).support, p q.1 = e' := by
    obtain ⟨k, b, hb⟩ := hgen (hatPlus G v') ((levelDifferential_eq_zero_iff hneg v').2 hv')
    by_cases hee : e = e'
    · subst hee
      refine ⟨k, b, by rw [hb, map_sub, map_zsmul], fun q hq => ?_⟩
      rcases Finset.mem_union.1 (Finsupp.support_sub hq) with h | h
      exacts [he' q h, he q (Finsupp.support_smul h)]
    · refine ⟨0, b.filter fun q => p q.1 = -e', ?_, by simpa using he'⟩
      rw [filt, neg_neg, hb, Finsupp.filter_sub, Finsupp.filter_smul, filter_hatPlus he',
        filter_hatPlus he, if_pos rfl, if_neg hee, smul_zero, sub_zero, zero_smul, sub_zero]
  -- only the part of the other parity counts in the chain
  obtain ⟨b, hb, hbe⟩ : ∃ b, levelDifferential c Flavour.plus.levels b = hatPlus G (v' - k • v) ∧
      (b.filter fun q => p q.1 = -e') = b :=
    ⟨b.filter fun q => p q.1 = -e', by rw [filt, neg_neg, hb, filter_hatPlus ht, if_pos rfl],
      (Finsupp.filter_eq_self_iff _ _).2 fun q hq => by
        by_contra h
        exact hq (Finsupp.filter_apply_neg _ _ h)⟩
  -- `U` carries it to a boundary, so up to a boundary it lies in level zero
  have hU : ∀ u, levelDifferential c Flavour.plus.levels (lowerLevel ℤ G Flavour.plus.levels u) =
      lowerLevel ℤ G Flavour.plus.levels (levelDifferential c Flavour.plus.levels u) := fun u =>
    (LinearMap.congr_fun hcomm.2 u).symm
  obtain ⟨m, d, hd⟩ := hgen' (lowerLevel ℤ G Flavour.plus.levels b) (by
    rw [hU, hb, lowerLevel_hatPlus])
  obtain ⟨y, hy⟩ := exists_lowerLevel_eq (d.filter fun q => p q.1 = e')
  have hUb : levelDifferential c Flavour.plus.levels (lowerLevel ℤ G Flavour.plus.levels y) =
      lowerLevel ℤ G Flavour.plus.levels b := by
    have h1 : ((lowerLevel ℤ G Flavour.plus.levels b).filter fun q => p q.1 = -e') =
        lowerLevel ℤ G Flavour.plus.levels b := by
      rw [lowerLevel_eq, filter_levelShift, hbe]
    rw [hy, filt, hd, Finsupp.filter_sub, Finsupp.filter_smul, filter_hatPlus hw,
      if_neg (units_ne_neg_self e'), smul_zero, sub_zero, h1]
  obtain ⟨s, hs⟩ := exists_hatPlus_eq (w := b - levelDifferential c Flavour.plus.levels y) (by
    rw [map_sub, ← hU, hUb, sub_self])
  refine ⟨k, s, hatPlus_injective ?_⟩
  rw [hatPlus_levelDifferential hneg, hs, map_sub, hb, ← LinearMap.comp_apply, hsq,
    LinearMap.zero_apply, sub_zero]

/-- **A homogeneous class that generates the plus homology has all others as multiples**, when the
differential changes the parity of the generators. -/
theorem exists_smul_eq_of_isHomogeneousGenerator (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hp : ∀ x y n, c x y n ≠ 0 → p y = -p x)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (hr : ∀ x y, r x y → p x = p y) {g g' : levelHomology c Flavour.hat.levels}
    (hg : IsHomogeneousGenerator.model c r g) (hg' : IsHomogeneousGenerator.model c r g') :
    ∃ k : ℤ, Polynomial.C k • g = g' := by
  have hcomm := commute_hat_plus (R := ℤ) hneg
  have key : ∀ {v : G × Flavour.hat.levels →₀ ℤ}, (∀ q ∈ v.support, ∀ q' ∈ v.support,
      r q.1 q'.1) → ∃ e, ∀ q ∈ v.support, p q.1 = e := fun {v} h => by
    rcases v.support.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨p q.1, fun q' hq' => hr _ _ (h q' hq' q hq)⟩
  obtain ⟨v, hv, rfl, h, hgen⟩ := exists_generatesPlus hneg hg
  obtain ⟨v', hv', rfl, h', hgen'⟩ := exists_generatesPlus hneg hg'
  obtain ⟨e, he⟩ := key h
  obtain ⟨e', he'⟩ := key h'
  obtain ⟨k, s, hs⟩ := hgen.exists_eq_sub_smul hneg hp hsq he hgen' he' he' hv'
  exact ⟨k, (C_smul_cycleClass hcomm.1 k hv).trans
    (cycleClass_eq hcomm.1 ⟨-s, by rw [map_neg, hs, neg_sub]⟩)⟩

/-- **The homogeneous classes that generate the plus homology have one reduction modulo two**, when
the coefficients reduce. -/
theorem eq_of_isModTwoReduction {c₂ : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hp : ∀ x y n, c x y n ≠ 0 → p y = -p x)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (hr : ∀ x y, r x y → p x = p y) {h h' : levelHomology c Flavour.hat.levels}
    (hh : IsHomogeneousGenerator.model c r h) (hh' : IsHomogeneousGenerator.model c r h')
    {g g' : levelHomology c₂ Flavour.hat.levels} (hg : IsModTwoReduction h g)
    (hg' : IsModTwoReduction h' g') : g = g' := by
  -- a multiple reduces to the multiple
  have key : ∀ {h h' : levelHomology c Flavour.hat.levels}
      {g g' : levelHomology c₂ Flavour.hat.levels} {k : ℤ}, Polynomial.C k • h = h' →
        IsModTwoReduction h g → IsModTwoReduction h' g' →
          g' = Polynomial.C (k : ZMod 2) • g := by
    rintro _ _ _ g' k rfl ⟨v, w, rfl, hw, rfl⟩ hg'
    refine (existsUnique_isModTwoReduction_hat hc _).unique hg'
      ⟨Polynomial.C k • v, Polynomial.C (k : ZMod 2) • w, rfl, ?_, rfl⟩
    refine Finsupp.ext fun q => ?_
    simp [hw]
  obtain ⟨k, hk⟩ := exists_smul_eq_of_isHomogeneousGenerator hneg hp hsq hr hh hh'
  obtain ⟨l, hl⟩ := exists_smul_eq_of_isHomogeneousGenerator hneg hp hsq hr hh' hh
  have h1 := key hk hg hg'
  have h2 := key hl hg' hg
  generalize (k : ZMod 2) = a at h1
  obtain rfl | rfl : a = 0 ∨ a = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  · rw [map_zero, zero_smul] at h1
    rw [h2, h1, smul_zero]
  · rw [h1, map_one, one_smul]

end FurtherNotions.ContactClass
