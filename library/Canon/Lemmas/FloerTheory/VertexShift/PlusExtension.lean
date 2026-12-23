/-
Maps of minus complexes extend to the plus complexes.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.FiniteCone
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.HeegaardFloer.GradedTower
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedHomology

/-!
# From the minus complex to the plus complex

A map of minus complexes that commutes with `U` is given by coefficients, read off at the top
level, and these give a map of the complexes of every flavour.  Identities between composites pass
along, so an equivariant homotopy equivalence of degree `k` gives an isomorphism of `HF⁺` that
raises degrees by `k`.  Degrees of `HF⁺` are bounded below, so two isomorphisms with different
shifts exist only between modules that vanish.

## Main definitions

* `FloerTheory.VertexShift.topCoefficient`: the coefficients of a map of minus complexes.

## Main results

* `FloerTheory.VertexShift.eq_levelMap_topCoefficient`: they give the map.
* `FloerTheory.VertexShift.exists_plusEquiv`: the isomorphism of `HF⁺`.
* `FloerTheory.VertexShift.eq_of_plusEquiv`: the shift is unique.
-/

open FloerAnalysis FloerAnalysis.FlavourLevels HeegaardFloer HeegaardFloer.PolynomialHomology
open KnotFloer (IsHomogeneous)
open scoped Polynomial

noncomputable section

namespace FloerTheory.VertexShift

variable {G G' G'' : Type*}

/-- The top level of the minus flavour. -/
def topLevel : Flavour.minus.levels :=
  ⟨-1, by change _ < (0 : ℤ); norm_num⟩

/-- The coefficient at `n ≥ 0` of a map of minus complexes: that of `[y, -1 - n]` in the image of
`[x, -1]`. -/
def topCoefficient
    (φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2))
    (x : G) (y : G') (n : ℤ) : ZMod 2 :=
  if h : 0 ≤ n then
    φ (Finsupp.single (x, topLevel) 1) (y, ⟨-1 - n, by change _ < (0 : ℤ); omega⟩)
  else 0

/-- Finitely many coefficients occur, none at a negative multiplicity. -/
theorem hasFiniteSupport_topCoefficient
    (φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)) :
    HasFiniteSupport (topCoefficient φ) where
  neg x y n hn := by rw [topCoefficient, dif_neg (by omega)]
  finite x y := by
    refine ((φ (Finsupp.single (x, topLevel) 1)).support.finite_toSet.image
      fun p => -1 - (p.2 : ℤ)).subset fun n hn => ?_
    rw [Set.mem_ofPred_eq, topCoefficient] at hn
    split_ifs at hn with h
    · exact ⟨(y, ⟨-1 - n, by change _ < (0 : ℤ); omega⟩), Finsupp.mem_support_iff.2 hn,
        sub_sub_cancel _ _⟩
    · exact absurd rfl hn

/-- The image of a top level shows the coefficients. -/
theorem levelMap_top_apply [Finite G'] {a : G → G' → ℤ → ZMod 2} (ha : HasFiniteSupport a)
    (x : G) (y : G') {n : ℤ} (hn : 0 ≤ n) :
    levelMap a Flavour.minus.levels (Finsupp.single (x, topLevel) 1)
      (y, ⟨-1 - n, by change _ < (0 : ℤ); omega⟩) = a x y n := by
  rw [levelMap_single_apply (ha.isSummable _), one_mul]
  congr 1
  simp [topLevel]

/-- **The coefficients give the map**: a map that commutes with `U` is the map of its
coefficients. -/
theorem eq_levelMap_topCoefficient [Finite G']
    {φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)}
    (hU : φ ∘ₗ lowerLevel (ZMod 2) G Flavour.minus.levels =
      lowerLevel (ZMod 2) G' Flavour.minus.levels ∘ₗ φ) :
    φ = levelMap (topCoefficient φ) Flavour.minus.levels := by
  have ha := hasFiniteSupport_topCoefficient φ
  have top : ∀ x, φ (Finsupp.single (x, topLevel) 1) =
      levelMap (topCoefficient φ) Flavour.minus.levels (Finsupp.single (x, topLevel) 1) := by
    intro x
    refine Finsupp.ext fun ⟨y, j, hj⟩ => ?_
    have hj' : j < 0 := hj
    obtain ⟨n, hn, rfl⟩ : ∃ n, 0 ≤ n ∧ j = -1 - n := ⟨-1 - j, by omega, by ring⟩
    rw [levelMap_top_apply ha x y hn, topCoefficient, dif_pos hn]
  refine Finsupp.lhom_ext' fun ⟨x, j, hj⟩ => LinearMap.ext_ring ?_
  have hj' : j < 0 := hj
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -1 - (m : ℤ) := ⟨(-1 - j).toNat, by omega⟩
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← InvolutiveCobordism.lowerLevel_pow_top x m]
  clear hj hj'
  induction m with
  | zero => exact top x
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ← LinearMap.comp_apply φ, hU, LinearMap.comp_apply,
      ih, lowerLevel_levelMap _ (ha.isSummable _) ha.neg]

/-- Equal maps of minus complexes have equal coefficients. -/
theorem eq_of_levelMap_minus [Finite G'] {a b : G → G' → ℤ → ZMod 2} (ha : HasFiniteSupport a)
    (hb : HasFiniteSupport b)
    (h : levelMap a Flavour.minus.levels = levelMap b Flavour.minus.levels) : a = b := by
  refine funext fun x => funext fun y => funext fun n => ?_
  rcases lt_or_ge n 0 with hn | hn
  · rw [ha.neg x y n hn, hb.neg x y n hn]
  · rw [← levelMap_top_apply ha x y hn, h, levelMap_top_apply hb x y hn]

/-- The composite on the levels of a flavour, as maps. -/
theorem levelMap_comp_levelMap [Finite G'] [Finite G''] {a : G → G' → ℤ → ZMod 2}
    {b : G' → G'' → ℤ → ZMod 2} (ha : HasFiniteSupport a) (hb : HasFiniteSupport b)
    (f : Flavour) :
    levelMap b f.levels ∘ₗ levelMap a f.levels = levelMap (convolve a b) f.levels :=
  LinearMap.ext (levelMap_levelMap ha hb f)

/-- The coefficients of the identity. -/
theorem levelMap_id_coefficient (L : Set ℤ) :
    levelMap (pointCoefficient fun x y : G => y = x) L =
      (LinearMap.id : (G × L →₀ ZMod 2) →ₗ[ZMod 2] (G × L →₀ ZMod 2)) := by
  rw [levelMap_pointCoefficient_equiv (Equiv.refl G) (by simp) L]
  exact Finsupp.lmapDomain_id (ZMod 2) (ZMod 2)

/-- The identity has finitely many coefficients. -/
theorem hasFiniteSupport_id_coefficient :
    HasFiniteSupport (pointCoefficient fun x y : G => y = x) where
  neg x y n hn := if_neg fun h => absurd h.1 (by omega)
  finite x y := (Set.finite_singleton 0).subset fun n hn => by
    by_contra h
    exact hn (if_neg fun e => h e.1)

/-- Homogeneity passes from the minus complexes to every flavour. -/
theorem isHomogeneous_levelMap_topCoefficient [Finite G'] {M : G → ℤ} {M' : G' → ℤ} {k : ℤ}
    {φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)}
    (hφ : IsHomogeneous (levelDegree M) (levelDegree M') k φ) (L : Set ℤ) :
    IsHomogeneous (levelDegree M) (levelDegree M') k (levelMap (topCoefficient φ) L) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hq
  rw [Finsupp.mem_support_iff, levelMap_single_apply
    ((hasFiniteSupport_topCoefficient φ).isSummable _), one_mul, topCoefficient] at hq
  split_ifs at hq with h
  · have := hφ (x, topLevel) (y, _) (Finsupp.mem_support_iff.2 hq)
    simp only [levelDegree, topLevel] at this ⊢
    omega
  · exact absurd rfl hq

variable {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {M : G → ℤ} {M' : G' → ℤ}

/-- A chain map stays one on every flavour. -/
theorem levelMap_topCoefficient_comm [Finite G] [Finite G'] (hc : HasFiniteSupport c)
    (hc' : HasFiniteSupport c')
    {φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)}
    (hφ : IsEquivariantChainMap (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelMap c Flavour.minus.levels) (lowerLevel (ZMod 2) G' Flavour.minus.levels)
      (levelMap c' Flavour.minus.levels) φ) (f : Flavour) :
    levelMap (topCoefficient φ) f.levels ∘ₗ levelMap c f.levels =
      levelMap c' f.levels ∘ₗ levelMap (topCoefficient φ) f.levels := by
  have ha := hasFiniteSupport_topCoefficient φ
  have e := eq_levelMap_topCoefficient hφ.1
  rw [levelMap_comp_levelMap hc ha, levelMap_comp_levelMap ha hc',
    eq_of_levelMap_minus (hc.convolve ha) (ha.convolve hc')
      (by rw [← levelMap_comp_levelMap hc ha, ← levelMap_comp_levelMap ha hc', ← e]; exact hφ.2)]

/-- A homotopy from a composite to the identity stays one on every flavour. -/
theorem levelMap_topCoefficient_homotopy [Finite G] [Finite G'] (hc : HasFiniteSupport c)
    {φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)}
    {ψ : (G' × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G × Flavour.minus.levels →₀ ZMod 2)}
    (hφ : φ ∘ₗ lowerLevel (ZMod 2) G Flavour.minus.levels =
      lowerLevel (ZMod 2) G' Flavour.minus.levels ∘ₗ φ)
    (hψ : ψ ∘ₗ lowerLevel (ZMod 2) G' Flavour.minus.levels =
      lowerLevel (ZMod 2) G Flavour.minus.levels ∘ₗ ψ)
    (h : AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelMap c Flavour.minus.levels) (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelMap c Flavour.minus.levels) (ψ ∘ₗ φ) LinearMap.id) :
    ∃ b : G → G → ℤ → ZMod 2, ∀ (f : Flavour) (v : G × f.levels →₀ ZMod 2),
      levelMap (topCoefficient ψ) f.levels (levelMap (topCoefficient φ) f.levels v) =
        v + (levelMap c f.levels (levelMap b f.levels v) +
          levelMap b f.levels (levelMap c f.levels v)) := by
  obtain ⟨-, -, H, hH, he⟩ := h
  have ha := hasFiniteSupport_topCoefficient φ
  have hb := hasFiniteSupport_topCoefficient ψ
  have hh := hasFiniteSupport_topCoefficient H
  have h1 := hasFiniteSupport_id_coefficient (G := G)
  have hsum := (hh.convolve hc).add (hc.convolve hh)
  have key : convolve (topCoefficient φ) (topCoefficient ψ) =
      (pointCoefficient fun x y : G => y = x) +
        (convolve (topCoefficient H) c + convolve c (topCoefficient H)) := by
    refine eq_of_levelMap_minus (ha.convolve hb) (h1.add hsum) ?_
    rw [levelMap_add (h1.isSummable _) (hsum.isSummable _),
      levelMap_add ((hh.convolve hc).isSummable _) ((hc.convolve hh).isSummable _),
      levelMap_id_coefficient, ← levelMap_comp_levelMap ha hb, ← levelMap_comp_levelMap hh hc,
      ← levelMap_comp_levelMap hc hh, ← eq_levelMap_topCoefficient hφ,
      ← eq_levelMap_topCoefficient hψ, ← eq_levelMap_topCoefficient hH, ← he]
    abel
  refine ⟨topCoefficient H, fun f v => ?_⟩
  rw [levelMap_levelMap ha hb, key, levelMap_add (h1.isSummable _) (hsum.isSummable _),
    levelMap_add ((hh.convolve hc).isSummable _) ((hc.convolve hh).isSummable _),
    levelMap_id_coefficient, ← levelMap_comp_levelMap hh hc, ← levelMap_comp_levelMap hc hh]
  rfl

/-- **The isomorphism of `HF⁺`**: an equivariant homotopy equivalence of minus complexes of degree
`k` gives one that raises degrees by `k`. -/
theorem exists_plusEquiv [Finite G] [Finite G'] (H : GradedTower.IsGradedBy c M)
    (H' : GradedTower.IsGradedBy c' M')
    {φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)}
    {ψ : (G' × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G × Flavour.minus.levels →₀ ZMod 2)}
    (hinv : IsEquivariantHomotopyInverse (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (lowerLevel (ZMod 2) G' Flavour.minus.levels)
      (levelDifferential c' Flavour.minus.levels) φ ψ)
    {k : ℤ} (hk : IsHomogeneous (levelDegree M) (levelDegree M') k φ) :
    ∃ Φ : levelHomology c plusPairLevels ≃ₗ[(ZMod 2)[X]] levelHomology c' plusPairLevels,
      ∀ q a, a ∈ levelPlusPiece c M q ↔ Φ a ∈ levelPlusPiece c' M' (q + k) := by
  obtain ⟨hφ, hψ, hl, hr⟩ := hinv
  have hc : HasFiniteSupport c := ⟨H.eq_zero_of_neg, H.finite⟩
  have hc' : HasFiniteSupport c' := ⟨H'.eq_zero_of_neg, H'.finite⟩
  have ha := hasFiniteSupport_topCoefficient φ
  have eφ := levelMap_topCoefficient_comm hc hc' hφ Flavour.plus
  have eψ := levelMap_topCoefficient_comm hc' hc hψ Flavour.plus
  obtain ⟨b, hb⟩ := levelMap_topCoefficient_homotopy hc hφ.1 hψ.1 hl
  obtain ⟨b', hb'⟩ := levelMap_topCoefficient_homotopy hc' hψ.1 hφ.1 hr
  refine KnotFloer.SurgeryFormula.exists_gradedEquiv_of_quasiIso (H.commute Flavour.plus)
    (H'.commute Flavour.plus) ?_ ?_ (levelMap (topCoefficient φ) Flavour.plus.levels)
    (fun v => LinearMap.congr_fun eφ v)
    (fun v => (lowerLevel_levelMap _ (ha.isSummable _) ha.neg v).symm)
    (isHomogeneous_levelMap_topCoefficient hk _) (fun v hv ⟨w, hw⟩ => ?_) fun w hw => ?_
  · intro p q hq
    have := H.lowersByOne _ p q (Finsupp.mem_support_iff.1 hq)
    omega
  · intro p q hq
    have := H'.lowersByOne _ p q (Finsupp.mem_support_iff.1 hq)
    omega
  · refine ⟨levelMap (topCoefficient ψ) _ w + levelMap b _ v, ?_⟩
    change levelMap c _ _ = v
    replace hw : levelMap c' Flavour.plus.levels w = _ := hw
    replace hv : levelMap c Flavour.plus.levels v = 0 := hv
    have := LinearMap.congr_fun eψ w
    simp only [LinearMap.comp_apply] at this
    rw [map_add, ← this, hw, hb, hv, map_zero, add_zero, add_assoc, ZModModule.add_self, add_zero]
  · replace hw : levelMap c' Flavour.plus.levels w = 0 := hw
    refine ⟨levelMap (topCoefficient ψ) _ w, ?_, levelMap b' _ w, ?_⟩
    · change levelMap c _ _ = 0
      have := LinearMap.congr_fun eψ w
      simp only [LinearMap.comp_apply] at this
      rw [← this, hw, map_zero]
    · change levelMap c' _ _ = _
      rw [hb', hw, map_zero, add_zero, add_sub_cancel_left]

/-- Some degree carries a class that is not zero, when the homology is not zero. -/
theorem exists_levelPlusPiece_ne_zero [Finite G] (H : GradedTower.IsGradedBy c M)
    (h : Nontrivial (levelHomology c plusPairLevels)) :
    ∃ q, ∃ a ∈ levelPlusPiece c M q, a ≠ 0 := by
  classical
  have hU : Commute (lowerLevel (ZMod 2) G plusPairLevels)
      (levelDifferential c plusPairLevels) := H.commute Flavour.plus
  have hδ : IsHomogeneous (levelDegree M) (levelDegree M) (-1)
      (levelDifferential c plusPairLevels) := fun p q hq => by
    have := H.lowersByOne _ p q (Finsupp.mem_support_iff.1 hq)
    omega
  obtain ⟨a, ha⟩ := exists_ne (0 : levelHomology c plusPairLevels)
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hU a
  by_contra hall
  push Not at hall
  have hpart : ∀ q, v.filter (levelDegree M · = q) ∈
      LinearMap.range (levelDifferential c plusPairLevels) := fun q => by
    have hq : levelDifferential c plusPairLevels (v.filter (levelDegree M · = q)) = 0 := by
      rw [← KnotFloer.SurgeryFormula.filter_apply hδ, hv, Finsupp.filter_zero]
    refine (cycleClass_eq_zero hU (hv := hq)).1 (hall q _ ?_)
    refine cycleClass_mem_piece hU fun p hp => ?_
    rw [Finset.mem_coe, Finsupp.support_filter] at hp
    exact (Finset.mem_filter.1 hp).2
  refine ha ((cycleClass_eq_zero hU).2 ?_)
  rw [show v = ∑ q ∈ v.support.image (levelDegree M), v.filter (levelDegree M · = q) from
    Finsupp.ext fun p => by
      rw [Finsupp.finsetSum_apply]
      by_cases hp : p ∈ v.support
      · rw [Finset.sum_eq_single_of_mem (levelDegree M p) (Finset.mem_image_of_mem _ hp)
          fun q _ hq => Finsupp.filter_apply_neg (levelDegree M · = q) _ (Ne.symm hq),
          Finsupp.filter_apply_pos (levelDegree M · = levelDegree M p) _ rfl]
      · rw [Finsupp.notMem_support_iff.1 hp]
        exact (Finset.sum_eq_zero fun q _ => by
          rw [Finsupp.filter_apply, Finsupp.notMem_support_iff.1 hp, ite_self]).symm]
  exact Submodule.sum_mem _ fun q _ => hpart q

/-- Below the degrees of the generators there are no classes. -/
theorem levelPlusPiece_eq_zero_of_lt (H : GradedTower.IsGradedBy c M) [Finite G] {q : ℤ}
    (hq : ∀ x, q < M x) {a : levelHomology c plusPairLevels} (ha : a ∈ levelPlusPiece c M q) :
    a = 0 := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.plus) ha
  obtain rfl : v = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun p hp => by
    have e : levelDegree M p = q := hs hp
    have h0 : 0 ≤ (p.2 : ℤ) := p.2.2
    have := hq p.1
    simp only [levelDegree] at e
    omega)
  exact (cycleClass_eq_zero _).2 (zero_mem _)

/-- **One shift**: two isomorphisms of plus homologies that shift the degrees by `k` and `k'`
have `k = k'`, unless the homology is zero. -/
theorem eq_of_plusEquiv [Finite G] (H : GradedTower.IsGradedBy c M)
    (h : Nontrivial (levelHomology c plusPairLevels))
    (Φ Φ' : levelHomology c plusPairLevels ≃ₗ[(ZMod 2)[X]] levelHomology c' plusPairLevels)
    {k k' : ℤ} (hΦ : ∀ q a, a ∈ levelPlusPiece c M q ↔ Φ a ∈ levelPlusPiece c' M' (q + k))
    (hΦ' : ∀ q a, a ∈ levelPlusPiece c M q ↔ Φ' a ∈ levelPlusPiece c' M' (q + k')) :
    k = k' := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : levelHomology c plusPairLevels)
  have : Nonempty G := by
    obtain ⟨q, a, ha, hne⟩ := exists_levelPlusPiece_ne_zero H h
    by_contra hG
    exact hne (levelPlusPiece_eq_zero_of_lt H (fun x => absurd ⟨x⟩ hG) ha)
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min M
  have hbdd : ∀ q, (∃ a ∈ levelPlusPiece c M q, a ≠ 0) → M x₀ ≤ q := fun q ⟨a, ha, hne⟩ => by
    by_contra hlt
    exact hne (levelPlusPiece_eq_zero_of_lt H (fun x => lt_of_lt_of_le (not_le.1 hlt) (hx₀ x)) ha)
  obtain ⟨q₀, ⟨a, ha, hne⟩, hmin⟩ :=
    Int.exists_least_of_bdd ⟨M x₀, hbdd⟩ (exists_levelPlusPiece_ne_zero H h)
  have h1 := hmin (q₀ + k - k') ⟨Φ'.symm (Φ a), (hΦ' _ _).2 (by
    rw [LinearEquiv.apply_symm_apply, sub_add_cancel]; exact (hΦ _ _).1 ha), by simpa using hne⟩
  have h2 := hmin (q₀ + k' - k) ⟨Φ.symm (Φ' a), (hΦ _ _).2 (by
    rw [LinearEquiv.apply_symm_apply, sub_add_cancel]; exact (hΦ' _ _).1 ha), by simpa using hne⟩
  omega

end FloerTheory.VertexShift

end
