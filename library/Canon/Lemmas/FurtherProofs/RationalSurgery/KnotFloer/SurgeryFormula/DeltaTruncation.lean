/-
The kernels of powers of the variable on levels are the levels below a bound.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.DeltaLevels

/-!
# Truncated levels

The kernel of `U ^ n` in a complex of the levels `i ≥ 0` is spanned by the levels `0 ≤ i < n`, so
a statement on intervals of levels is one on the kernels of the powers of the variable.

## Main results

* `SurgeryFormula.hasRelativelyGradedEquiv_deltaPiece_of_surjective`: a complex mapping onto the
  kernel with acyclic kernel.
* `SurgeryFormula.hasRelativelyGradedEquiv_deltaPiece_of_basis`: a basis of the kernel.
* `SurgeryFormula.hasRelativelyGradedEquiv_deltaPiece_levels`: the levels below `n`.
* `SurgeryFormula.pow_eq_zero_iff_levelIncl`: an isomorphism carries them onto such a kernel.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology
open FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower
  FloerAnalysis.FlavourLevels
open scoped Polynomial

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {B B₀ : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U₀ δ₀ : Module.End (ZMod 2) (B₀ →₀ ZMod 2)} {gr : B → ℤ} {gr₀ : B₀ → ℤ}

/-- A complex mapping onto the kernel of `U ^ n` with acyclic kernel carries its homology. -/
theorem hasRelativelyGradedEquiv_deltaPiece_of_surjective (P : IsPlusComplex U δ gr) (n : ℕ)
    (hc : Commute U₀ δ₀) (hhom : IsHomogeneous gr₀ gr₀ (-1) δ₀) (hsq : ∀ v, δ₀ (δ₀ v) = 0)
    {c : ℤ} (f : (B₀ →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)) (hmem : ∀ v, (U ^ n) (f v) = 0)
    (honto : ∀ w, (U ^ n) w = 0 → ∃ v, f v = w) (hfd : ∀ v, f (δ₀ v) = δ (f v))
    (hfU : ∀ v, f (U₀ v) = U (f v)) (hf : IsHomogeneous gr₀ gr c f)
    (hker : ∀ v, f v = 0 → δ₀ v = 0 → ∃ t, f t = 0 ∧ δ₀ t = v) :
    HasRelativelyGradedEquiv (R := ZMod 2) (homologyPiece U₀ δ₀ gr₀)
      (deltaPiece P.commute gr n) := by
  let g : (B₀ →₀ ZMod 2) →ₗ[ZMod 2] LinearMap.ker (U ^ n) := f.codRestrict _ hmem
  have hgd : ∀ v, g (δ₀ v) = deltaD P.commute n (g v) := fun v => Subtype.ext (hfd v)
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map hc (commute_delta P.commute n) g
    (fun v hv => by rw [← hgd, hv, map_zero]) (fun v => ⟨g v, (hgd v).symm⟩) fun v _ => by
      rw [show g (U₀ v) = deltaU U n (g v) from Subtype.ext (hfU v), sub_self]
      exact zero_mem _
  have hΦeq : ∀ v hv w hw, g v = w → Φ (cycleClass hc v hv) =
      cycleClass (commute_delta P.commute n) w hw := fun v hv w hw h => by
    subst h
    exact hΦ v hv
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx => by
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hc x
    rw [hΦ, cycleClass_eq_zero] at hx
    obtain ⟨u, hu⟩ := hx
    obtain ⟨u', hu'⟩ := honto u u.2
    obtain ⟨t, -, ht⟩ := hker (v - δ₀ u') (by
      rw [map_sub, hfd, hu', sub_eq_zero]
      exact (congrArg Subtype.val hu).symm) (by rw [map_sub, hv, hsq, sub_zero])
    exact (cycleClass_eq_zero hc).2 ⟨u' + t, by rw [map_add, ht, add_sub_cancel]⟩
  have hsurj : Function.Surjective Φ := fun y => by
    obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq (commute_delta P.commute n) y
    obtain ⟨v, hv⟩ := honto w w.2
    obtain ⟨t, ht, htd⟩ := hker (δ₀ v) (by
      rw [hfd, hv]
      exact congrArg Subtype.val hw) (hsq v)
    exact ⟨cycleClass hc (v - t) (by rw [map_sub, htd, sub_self]),
      hΦeq _ _ _ _ (Subtype.ext (show f (v - t) = w by rw [map_sub, ht, sub_zero, hv]))⟩
  refine ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩, c, fun k x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece hc hx
    exact ⟨g v, by rw [← hgd, hv, map_zero], apply_mem_supported hf hs, (hΦ v hv).symm⟩
  · rintro ⟨w, hw, hs, hwx⟩
    obtain ⟨v, hvs, hv⟩ := exists_homogeneous_preimage hf hs (e := k) rfl (honto w w.2)
    obtain ⟨t, ht, htd⟩ := hker (δ₀ v) (by
      rw [hfd, hv]
      exact congrArg Subtype.val hw) (hsq v)
    have hdt : δ₀ (t.filter (gr₀ · = k)) = δ₀ v := by
      rw [← SurgeryFormula.filter_apply hhom, htd]
      exact filter_eq_of_mem_supported (apply_mem_supported hhom hvs)
    have hft : f (t.filter (gr₀ · = k)) = 0 := by
      rw [← SurgeryFormula.filter_apply hf, ht, filter_zero]
    have hx : x = cycleClass hc (v - t.filter (gr₀ · = k))
        (by rw [map_sub, hdt, sub_self]) := by
      refine (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).injective ?_
      rw [← hwx]
      exact (hΦeq _ _ _ _ (Subtype.ext (show f _ = (w : B →₀ ZMod 2) by
        rw [map_sub, hft, sub_zero, hv]))).symm
    rw [hx]
    exact cycleClass_mem_piece hc (sub_mem hvs (filter_mem_degree t k))

/-- A set of basis elements spanning the kernel of `U ^ n` carries its homology. -/
theorem hasRelativelyGradedEquiv_deltaPiece_of_basis (P : IsPlusComplex U δ gr) (n : ℕ)
    (hc : Commute U₀ δ₀) (ι : B₀ → B) (hι : Function.Injective ι) (hgr : ∀ b, gr (ι b) = gr₀ b)
    (hU : ∀ v, mapDomain ι (U₀ v) = U (mapDomain ι v))
    (hδ : ∀ v, mapDomain ι (δ₀ v) = δ (mapDomain ι v))
    (hker : ∀ v : B →₀ ZMod 2, (U ^ n) v = 0 ↔ ∀ b ∉ Set.range ι, v b = 0) :
    HasRelativelyGradedEquiv (R := ZMod 2) (homologyPiece U₀ δ₀ gr₀)
      (deltaPiece P.commute gr n) := by
  have hinj : Function.Injective (mapDomain ι : (B₀ →₀ ZMod 2) → B →₀ ZMod 2) :=
    mapDomain_injective hι
  refine hasRelativelyGradedEquiv_deltaPiece_of_surjective P n hc (fun a q hq => ?_)
    (fun v => hinj (by rw [hδ, hδ, P.sq_zero, mapDomain_zero])) (c := 0)
    (lmapDomain (ZMod 2) (ZMod 2) ι)
    (fun v => (hker _).2 fun b hb => mapDomain_of_notMem_range v b hb)
    (fun w hw => ⟨w.comapDomain ι hι.injOn, mapDomain_comapDomain ι hι w fun b hb =>
      by_contra fun h => mem_support_iff.1 hb ((hker w).1 hw b h)⟩)
    hδ hU (fun a q hq => ?_) fun v hv _ => ⟨0, map_zero _, ?_⟩
  · rw [← hgr q, ← hgr a]
    refine P.differential_homogeneous (ι a) (ι q) ?_
    rw [mem_support_iff, ← mapDomain_single, ← hδ, mapDomain_apply hι]
    exact mem_support_iff.1 hq
  · rw [lmapDomain_apply, mapDomain_single] at hq
    obtain rfl := Finset.mem_singleton.1 (support_single_subset hq)
    simp [hgr]
  · rw [map_zero]
    exact (hinj (hv.trans mapDomain_zero.symm)).symm

open Classical in
/-- A coordinate of `U` times a chain. -/
private theorem lowerLevel_coord {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ}
    (v : G × L →₀ R) (x : G) (k : L) :
    lowerLevel R G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) - 1 = k
    · have hk : (k : ℤ) + 1 ∈ L := by rw [← he, sub_add_cancel]; exact i.2
      have hi : (i : ℤ) - 1 ∈ L := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) - 1, hi⟩ : L) = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) + 1, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) + 1 = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) + 1 ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) + 1, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) + 1 = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L => (p.2 : ℤ)) h').symm
      · simp

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

omit [Finite G] in
/-- A power of the variable of the plus levels reads the levels above. -/
theorem lowerLevel_pow_apply (n : ℕ) (v : G × Flavour.plus.levels →₀ ZMod 2) (x : G)
    (k j : Flavour.plus.levels) (hj : (j : ℤ) = (k : ℤ) + n) :
    ((lowerLevel (ZMod 2) G Flavour.plus.levels) ^ n) v (x, k) = v (x, j) := by
  induction n generalizing v j with
  | zero =>
    obtain rfl : j = k := Subtype.ext (by simpa using hj)
    rfl
  | succ m ih =>
    have hk : (0 : ℤ) ≤ k := k.2
    rw [pow_succ, Module.End.mul_apply,
      ih _ ⟨(k : ℤ) + m, show (0 : ℤ) ≤ (k : ℤ) + m by omega⟩ rfl, lowerLevel_coord,
      dif_pos (show (k : ℤ) + m + 1 ∈ Flavour.plus.levels from
        show (0 : ℤ) ≤ (k : ℤ) + m + 1 by omega)]
    congr 2
    exact Subtype.ext (show (k : ℤ) + m + 1 = j by omega)

/-- A level below `n` as a level of the flavour `+`. -/
def levelPlace (G : Type*) (n : ℕ) (p : G × Set.Ico (0 : ℤ) n) : G × Flavour.plus.levels :=
  (p.1, ⟨p.2, p.2.2.1⟩)

/-- The levels below `n` in those of the flavour `+`. -/
def levelIncl (G : Type*) (n : ℕ) :
    (G × Set.Ico (0 : ℤ) n →₀ ZMod 2) →ₗ[ZMod 2] (G × Flavour.plus.levels →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) (levelPlace G n)

omit [Finite G] in
/-- Distinct levels have distinct places. -/
theorem levelPlace_injective (n : ℕ) : Function.Injective (levelPlace G n) := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg (fun r => (r.2 : ℤ)) h :))

omit [Finite G] in
/-- The places are those of level below `n`. -/
theorem mem_range_levelPlace {n : ℕ} {p : G × Flavour.plus.levels} :
    p ∈ Set.range (levelPlace G n) ↔ (p.2 : ℤ) < n :=
  ⟨fun ⟨q, hq⟩ => hq ▸ q.2.2.2, fun h => ⟨(p.1, ⟨p.2, p.2.2, h⟩), rfl⟩⟩

omit [Finite G] in
/-- The inclusion of the levels below `n` commutes with `U`. -/
theorem levelIncl_lowerLevel (n : ℕ) (v : G × Set.Ico (0 : ℤ) n →₀ ZMod 2) :
    levelIncl G n (lowerLevel (ZMod 2) G (Set.Ico (0 : ℤ) n) v) =
      lowerLevel (ZMod 2) G Flavour.plus.levels (levelIncl G n v) := by
  suffices h : levelIncl G n ∘ₗ lowerLevel (ZMod 2) G (Set.Ico (0 : ℤ) n) =
      lowerLevel (ZMod 2) G Flavour.plus.levels ∘ₗ levelIncl G n from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨x, i, hi, hin⟩ := p
  simp only [LinearMap.comp_apply, lsingle_apply, levelIncl, levelPlace, lmapDomain_apply,
    mapDomain_single, lowerLevel, linearCombination_single, one_smul]
  by_cases h1 : i - 1 ∈ Set.Ico (0 : ℤ) n
  · rw [dif_pos h1, dif_pos (show i - 1 ∈ Flavour.plus.levels from h1.1), mapDomain_single]
    rfl
  · rw [dif_neg h1, mapDomain_zero,
      dif_neg (show ¬ i - 1 ∈ Flavour.plus.levels from fun h2 => h1 ⟨h2, by omega⟩)]

omit [Finite G] in
/-- It commutes with a map given by counts that vanish for negative multiplicities. -/
theorem levelIncl_levelMap {G' : Type*} [Finite G'] {c : G → G' → ℤ → ZMod 2}
    (hneg : ∀ x y k, k < 0 → c x y k = 0) (n : ℕ) (v : G × Set.Ico (0 : ℤ) n →₀ ZMod 2) :
    levelIncl G' n (levelMap c (Set.Ico (0 : ℤ) n) v) =
      levelMap c Flavour.plus.levels (levelIncl G n v) := by
  classical
  suffices h : levelIncl G' n ∘ₗ levelMap c (Set.Ico (0 : ℤ) n) =
      levelMap c Flavour.plus.levels ∘ₗ levelIncl G n from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
  obtain ⟨x, i⟩ := p
  obtain ⟨y, k⟩ := q
  simp only [LinearMap.comp_apply, lsingle_apply, levelIncl, lmapDomain_apply, mapDomain_single]
  have hin : (i : ℤ) < n := i.2.2
  rw [show levelPlace G n (x, i) = (x, (⟨i, i.2.1⟩ : Flavour.plus.levels)) from rfl,
    levelMap_single_apply (isSummable_of_bddBelow hneg
      (show BddBelow Flavour.plus.levels from bddBelow_Ici))]
  by_cases hk : (k : ℤ) < n
  · rw [show ((y, k) : G' × Flavour.plus.levels) = levelPlace G' n (y, ⟨k, k.2, hk⟩) from rfl,
      mapDomain_apply (levelPlace_injective n),
      levelMap_single_apply (isSummable_of_bddBelow hneg bddBelow_Ico)]
  · rw [mapDomain_of_notMem_range _ _ fun h => hk (mem_range_levelPlace.1 h),
      hneg x y _ (show (i : ℤ) - (k : ℤ) < 0 by omega), mul_zero]

omit [Finite G] in
/-- The kernel of `U ^ n` is where the levels from `n` on vanish. -/
theorem lowerLevel_pow_eq_zero (n : ℕ) (v : G × Flavour.plus.levels →₀ ZMod 2) :
    ((lowerLevel (ZMod 2) G Flavour.plus.levels) ^ n) v = 0 ↔
      ∀ p ∉ Set.range (levelPlace G n), v p = 0 := by
  refine ⟨fun hv p hp => ?_, fun hv => ?_⟩
  · obtain ⟨x, j⟩ := p
    have hj : (n : ℤ) ≤ j := not_lt.1 fun h => hp (mem_range_levelPlace.2 h)
    rw [← lowerLevel_pow_apply n v x ⟨(j : ℤ) - n, show (0 : ℤ) ≤ (j : ℤ) - n by omega⟩ j (by simp),
      hv]
    rfl
  · refine Finsupp.ext fun ⟨x, k⟩ => ?_
    have hk : (0 : ℤ) ≤ k := k.2
    rw [lowerLevel_pow_apply n v x k ⟨(k : ℤ) + n, show (0 : ℤ) ≤ (k : ℤ) + n by omega⟩ rfl]
    exact hv _ fun h => absurd (mem_range_levelPlace.1 h) (show ¬ (k : ℤ) + n < n by omega)

omit [Finite G] in
/-- An isomorphism with a complex over `F₂[U]` carries the levels below `n` onto the kernel of
`U ^ n`. -/
theorem pow_eq_zero_iff_levelIncl {B' : Type*} {U' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
    (Φ : (G × Flavour.plus.levels →₀ ZMod 2) ≃ₗ[ZMod 2] (B' →₀ ZMod 2))
    (hU : ∀ u, Φ (lowerLevel (ZMod 2) G Flavour.plus.levels u) = U' (Φ u)) (n : ℕ)
    (w : B' →₀ ZMod 2) : (U' ^ n) w = 0 ↔ ∃ u, Φ (levelIncl G n u) = w := by
  have hpow : ∀ (j : ℕ) u,
      Φ (((lowerLevel (ZMod 2) G Flavour.plus.levels) ^ j) u) = (U' ^ j) (Φ u) := by
    intro j
    induction j with
    | zero => exact fun u => rfl
    | succ j ih =>
      intro u
      rw [pow_succ, Module.End.mul_apply, ih, hU, pow_succ, Module.End.mul_apply]
  obtain ⟨v, rfl⟩ := Φ.surjective w
  rw [← hpow, LinearEquiv.map_eq_zero_iff, lowerLevel_pow_eq_zero]
  refine ⟨fun h => ⟨v.comapDomain _ (levelPlace_injective n).injOn, ?_⟩, fun ⟨u, hu⟩ p hp => ?_⟩
  · exact congrArg Φ (mapDomain_comapDomain _ (levelPlace_injective n) v fun b hb =>
      by_contra fun hr => mem_support_iff.1 hb (h b hr))
  · rw [← Φ.injective hu]
    exact mapDomain_of_notMem_range u p hp

/-- **The kernel of `U ^ n` is the levels below `n`.** -/
theorem hasRelativelyGradedEquiv_deltaPiece_levels (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0)
    (n : ℕ) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) G (Set.Ico (0 : ℤ) n))
        (levelDifferential c (Set.Ico (0 : ℤ) n)) (levelDegree M))
      (deltaPiece (isPlusComplex_levels H hsq).commute (levelDegree M) n) := by
  refine hasRelativelyGradedEquiv_deltaPiece_of_basis (isPlusComplex_levels H hsq) n
    (U₀ := lowerLevel (ZMod 2) G (Set.Ico (0 : ℤ) n))
    ?_ (levelPlace G n) (levelPlace_injective n) (fun _ => rfl) (levelIncl_lowerLevel n)
    (levelIncl_levelMap H.eq_zero_of_neg n) (lowerLevel_pow_eq_zero n)
  refine LinearMap.ext fun v => mapDomain_injective (levelPlace_injective n) ?_
  simp only [Module.End.mul_apply]
  change levelIncl G n _ = levelIncl G n _
  rw [levelIncl_lowerLevel, show levelDifferential c (Set.Ico (0 : ℤ) n) =
      levelMap c (Set.Ico (0 : ℤ) n) from rfl, levelIncl_levelMap H.eq_zero_of_neg,
    levelIncl_levelMap H.eq_zero_of_neg, levelIncl_lowerLevel, ← Module.End.mul_apply,
    ← Module.End.mul_apply, ← show levelDifferential c Flavour.plus.levels =
      levelMap c Flavour.plus.levels from rfl, (H.commute Flavour.plus).eq]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
