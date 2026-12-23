/-
The parts of one degree of hat classes and the maps that shift them.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Homogeneous

/-!
# Parts of one degree

When the differential of a hat complex lowers the degree by one modulo `N`, the pairs of one degree
in a cycle form a cycle, and the homology has a projection to the classes of each degree.  A class
is homogeneous exactly when one projection keeps it.  Maps that commute with the projections, up to
a shift of the degree, compose and have inverses of the same kind.

## Main definitions

* `FurtherProofs.OpenBook.LowersByOne`: coefficients of a differential of degree minus one.
* `FurtherProofs.OpenBook.homologyPart`: the projection to the classes of one degree.
* `FurtherProofs.OpenBook.ShiftsParts`: maps that carry parts to parts.

## Main results

* `FurtherProofs.OpenBook.isHomogeneousModulo_iff`: homogeneous classes.
* `FurtherProofs.OpenBook.ShiftsParts.of_inducesOnHomology`: maps induced by uniform shifts.
* `FurtherProofs.OpenBook.ShiftsParts.symm`, `FurtherProofs.OpenBook.ShiftsParts.comp`.
-/

open HeegaardFloer FloerAnalysis PolynomialHomology
open ContactCurves.CobordismReduction (commute_lowerLevel_hat lowerLevel_hat_eq_zero)
open scoped Polynomial

noncomputable section

namespace FurtherProofs.OpenBook

variable {R : Type*} [CommRing R] {G G' G'' : Type*} {L : Set ℤ} {M : G → ℤ} {M' : G' → ℤ}
  {M'' : G'' → ℤ} {N : ℕ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {c'' : G'' → G'' → ℤ → R}

/-- The non-zero coefficients shift the degree by `s` modulo `N`. -/
def ShiftsModulo (M : G → ℤ) (M' : G' → ℤ) (N : ℕ) (s : ℤ) (d : G → G' → ℤ → R) : Prop :=
  ∀ x y n, d x y n ≠ 0 → M' y - 2 * n ≡ M x + s [ZMOD (N : ℤ)]

/-- The part of a chain on the pairs of degree `k` modulo `N`. -/
def chainPart (M : G → ℤ) (N : ℕ) (k : ℤ) : (G × L →₀ R) →ₗ[R] (G × L →₀ R) where
  toFun v := v.filter fun p => levelDegree M p ≡ k [ZMOD (N : ℤ)]
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

/-- A map of coefficients that shift the degree carries parts to parts. -/
theorem ShiftsModulo.levelMap_chainPart {d : G → G' → ℤ → R} {s : ℤ}
    (h : ShiftsModulo M M' N s d) (k : ℤ) (v : G × L →₀ R) :
    levelMap d L (chainPart M N k v) = chainPart M' N (k + s) (levelMap d L v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    have hdeg : ∀ q ∈ (levelMap d L (Finsupp.single p r)).support,
        levelDegree M' q ≡ levelDegree M p + s [ZMOD (N : ℤ)] := fun q hq => by
      obtain ⟨p', hp', hne⟩ := exists_of_mem_support_levelMap hq
      obtain rfl := (Finsupp.mem_support_single _ _ _).1 hp' |>.1
      have h1 := (h _ _ _ hne).add_right (2 * (p'.2 : ℤ))
      simp only [levelDegree]
      convert h1 using 1 <;> ring
    change levelMap d L (Finsupp.filter _ _) = Finsupp.filter _ _
    by_cases hp : levelDegree M p ≡ k [ZMOD (N : ℤ)]
    · rw [Finsupp.filter_single_of_pos (fun q => levelDegree M q ≡ k [ZMOD (N : ℤ)]) hp]
      refine ((Finsupp.filter_eq_self_iff _ _).2 fun q hq => ?_).symm
      exact (hdeg q (Finsupp.mem_support_iff.2 hq)).trans (hp.add_right s)
    · rw [Finsupp.filter_single_of_neg (fun q => levelDegree M q ≡ k [ZMOD (N : ℤ)]) hp, map_zero]
      refine ((Finsupp.filter_eq_zero_iff _ _).2 fun q hq => ?_).symm
      by_contra h0
      exact hp (Int.ModEq.add_right_cancel' s
        ((hdeg q (Finsupp.mem_support_iff.2 h0)).symm.trans hq))

/-- The differential with coefficients `c` lowers the degree by one modulo `N`. -/
abbrev LowersByOne (M : G → ℤ) (N : ℕ) (c : G → G → ℤ → R) : Prop :=
  ShiftsModulo M M N (-1) c

/-- The class of a hat cycle. -/
def hatClass (c : G → G → ℤ → R) (v : G × Flavour.hat.levels →₀ R)
    (hv : levelDifferential c Flavour.hat.levels v = 0) : levelHomology c Flavour.hat.levels :=
  cycleClass (commute_lowerLevel_hat c) v hv

/-- Every hat class is the class of a cycle. -/
theorem exists_hatClass_eq (e : levelHomology c Flavour.hat.levels) : ∃ v hv, hatClass c v hv = e :=
  exists_cycleClass_eq (commute_lowerLevel_hat c) e

/-- Equal cycles have equal classes. -/
theorem hatClass_congr {v w : G × Flavour.hat.levels →₀ R} (h : v = w)
    {hv : levelDifferential c Flavour.hat.levels v = 0}
    {hw : levelDifferential c Flavour.hat.levels w = 0} : hatClass c v hv = hatClass c w hw := by
  subst h
  rfl

/-- A linear map of hat chains that carries cycles to cycles and boundaries to boundaries induces a
map of the homology. -/
theorem exists_hatHomology_map
    (f : (G × Flavour.hat.levels →₀ R) →ₗ[R] (G' × Flavour.hat.levels →₀ R))
    (hf : ∀ v, levelDifferential c _ v = 0 → levelDifferential c' _ (f v) = 0)
    (hf' : ∀ u, f (levelDifferential c _ u) ∈ LinearMap.range (levelDifferential c' _)) :
    ∃ m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels,
      ∀ v hv, m (hatClass c v hv) = hatClass c' (f v) (hf v hv) := by
  let g : Module.AEval' (lowerLevel R G Flavour.hat.levels) →ₗ[R[X]]
      Module.AEval' (lowerLevel R G' Flavour.hat.levels) :=
    LinearMap.ofAEval _ ((Module.AEval'.of _).toLinearMap ∘ₗ f) fun v => by
      simp [lowerLevel_hat_eq_zero, Module.AEval'.X_smul_of]
  have hcyc : ∀ w ∈ stableCycles (lowerLevel R G Flavour.hat.levels) (levelDifferential c _),
      g w ∈ stableCycles (lowerLevel R G' Flavour.hat.levels) (levelDifferential c' _) := by
    intro w hw
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective w
    exact (mem_stableCycles (commute_lowerLevel_hat c')).2
      (hf v ((mem_stableCycles (commute_lowerLevel_hat c)).1 hw))
  refine ⟨Submodule.mapQ _ _ ((g.domRestrict _).codRestrict _ fun w => hcyc w.1 w.2)
    fun w hw => ?_, fun v hv => rfl⟩
  obtain ⟨v, hv⟩ := (Module.AEval'.of _).surjective w.1
  have hw' : w.1 ∈ Submodule.span R[X] (Module.AEval'.of (lowerLevel R G Flavour.hat.levels) ''
    (LinearMap.range (levelDifferential c Flavour.hat.levels) : Set _)) := hw
  rw [← hv, mem_span_range (commute_lowerLevel_hat c)] at hw'
  obtain ⟨u, rfl⟩ := hw'
  change g w.1 ∈ Submodule.span R[X] (Module.AEval'.of (lowerLevel R G' Flavour.hat.levels) ''
    (LinearMap.range (levelDifferential c' Flavour.hat.levels) : Set _))
  rw [← hv]
  exact (mem_span_range (commute_lowerLevel_hat c')).2 (hf' u)

/-- The part of a cycle is a cycle. -/
theorem LowersByOne.levelDifferential_chainPart (hc : LowersByOne M N c) (k : ℤ)
    {v : G × Flavour.hat.levels →₀ R} (hv : levelDifferential c _ v = 0) :
    levelDifferential c _ (chainPart M N k v) = 0 :=
  (hc.levelMap_chainPart k v).trans ((congrArg (chainPart M N (k + -1)) hv).trans (map_zero _))

/-- The projections of the hat homology to the classes of degree `k` modulo `N` exist. -/
theorem LowersByOne.exists_homologyPart (hc : LowersByOne M N c) (k : ℤ) :
    ∃ m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c Flavour.hat.levels,
      ∀ v hv, m (hatClass c v hv) =
        hatClass c (chainPart M N k v) (hc.levelDifferential_chainPart k hv) :=
  exists_hatHomology_map (chainPart M N k) (fun _ hv => hc.levelDifferential_chainPart k hv)
    fun u => ⟨chainPart M N (k + 1) u, (hc.levelMap_chainPart (k + 1) u).trans (by
      rw [add_neg_cancel_right]
      rfl)⟩

/-- The projection of the hat homology to the classes of degree `k` modulo `N`. -/
def homologyPart (hc : LowersByOne M N c) (k : ℤ) :
    levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c Flavour.hat.levels :=
  (hc.exists_homologyPart k).choose

/-- The part of the class of a cycle is the class of its part. -/
theorem homologyPart_hatClass (hc : LowersByOne M N c) (k : ℤ)
    (v : G × Flavour.hat.levels →₀ R) (hv : levelDifferential c _ v = 0) :
    homologyPart hc k (hatClass c v hv) =
      hatClass c (chainPart M N k v) (hc.levelDifferential_chainPart k hv) :=
  (hc.exists_homologyPart k).choose_spec v hv

/-- **A class is homogeneous** exactly when one of the projections keeps it. -/
theorem isHomogeneousModulo_iff (hc : LowersByOne M N c)
    {e : levelHomology c Flavour.hat.levels} :
    IsHomogeneousModulo M N e ↔ ∃ k, homologyPart hc k e = e := by
  constructor
  · rintro ⟨k, v, hv, hk, rfl⟩
    have hv0 := (mem_stableCycles (commute_lowerLevel_hat c)).1 hv
    refine ⟨k, (homologyPart_hatClass hc k v hv0).trans (hatClass_congr (hw := hv0) ?_)⟩
    exact (Finsupp.filter_eq_self_iff _ _).2 fun q hq => hk q (Finsupp.mem_support_iff.2 hq)
  · rintro ⟨k, hk⟩
    obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq e
    exact ⟨k, chainPart M N k v, (mem_stableCycles (commute_lowerLevel_hat c)).2
      (hc.levelDifferential_chainPart k hv), fun p hp => (Finset.mem_filter.1 hp).2,
      (homologyPart_hatClass hc k v hv).symm.trans hk⟩

/-- The map of homology carries the parts of a class to the parts of its image, of degrees shifted
by one number. -/
def ShiftsParts (hc : LowersByOne M N c) (hc' : LowersByOne M' N c')
    (m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels) : Prop :=
  ∃ s : ℤ, ∀ k e, m (homologyPart hc k e) = homologyPart hc' (k + s) (m e)

variable {hc : LowersByOne M N c} {hc' : LowersByOne M' N c'} {hc'' : LowersByOne M'' N c''}
  {m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels}

/-- Such maps keep homogeneous classes. -/
theorem ShiftsParts.isHomogeneousModulo (h : ShiftsParts hc hc' m)
    {e : levelHomology c Flavour.hat.levels} (he : IsHomogeneousModulo M N e) :
    IsHomogeneousModulo M' N (m e) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨k, hk⟩ := (isHomogeneousModulo_iff hc).1 he
  exact (isHomogeneousModulo_iff hc').2 ⟨k + s, by rw [← hs, hk]⟩

/-- The negative of such a map is one. -/
theorem ShiftsParts.neg (h : ShiftsParts hc hc' m) : ShiftsParts hc hc' (-m) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun k e => by simp [hs]⟩

/-- Composites of such maps are such maps. -/
theorem ShiftsParts.comp
    {m' : levelHomology c' Flavour.hat.levels →ₗ[R[X]] levelHomology c'' Flavour.hat.levels}
    (h' : ShiftsParts hc' hc'' m') (h : ShiftsParts hc hc' m) : ShiftsParts hc hc'' (m' ∘ₗ m) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  exact ⟨s + s', fun k e => by simp [hs, hs', add_assoc]⟩

/-- The inverse of such an isomorphism is one. -/
theorem ShiftsParts.symm
    {m : levelHomology c Flavour.hat.levels ≃ₗ[R[X]] levelHomology c' Flavour.hat.levels}
    (h : ShiftsParts hc hc' m.toLinearMap) : ShiftsParts hc' hc m.symm.toLinearMap := by
  obtain ⟨s, hs⟩ := h
  refine ⟨-s, fun k e => m.injective ?_⟩
  have := hs (k + -s) (m.symm e)
  simpa using this.symm

/-- **Maps induced by coefficients that shift the degree** carry parts to parts. -/
theorem ShiftsParts.of_inducesOnHomology {d : G → G' → ℤ → R} {s : ℤ}
    (hm : InducesOnHomology (levelMap d Flavour.hat.levels) m) (hd : ShiftsModulo M M' N s d) :
    ShiftsParts hc hc' m := by
  refine ⟨s, fun k e => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq e
  have key : ∀ (w : G × Flavour.hat.levels →₀ R) (hw : levelDifferential c _ w = 0),
      ∃ hw', m (hatClass c w hw) = hatClass c' (levelMap d _ w) hw' := fun w hw => by
    obtain ⟨h1, h2⟩ := hm.2.2 w ((mem_stableCycles (commute_lowerLevel_hat c)).2 hw)
    exact ⟨(mem_stableCycles (commute_lowerLevel_hat c')).1 h1, h2⟩
  obtain ⟨hv₂, h₂⟩ := key _ (hc.levelDifferential_chainPart k hv)
  obtain ⟨hv₃, h₃⟩ := key v hv
  rw [homologyPart_hatClass, h₂, h₃, homologyPart_hatClass]
  exact hatClass_congr (hd.levelMap_chainPart k v)

/-- The identity carries parts for one choice of degrees to those for another with the same
differences. -/
theorem ShiftsParts.id {M₁ : G → ℤ} {hc₁ : LowersByOne M₁ N c}
    (hM : ∀ x y, M₁ x - M₁ y = M x - M y) : ShiftsParts hc hc₁ LinearMap.id := by
  have key : ∃ s : ℤ, ∀ x, M₁ x = M x + s := by
    rcases isEmpty_or_nonempty G with h0 | ⟨⟨x⟩⟩
    · exact ⟨0, fun x => h0.elim x⟩
    · exact ⟨M₁ x - M x, fun y => by have := hM y x; omega⟩
  obtain ⟨s, hs⟩ := key
  refine ⟨s, fun k e => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq e
  change homologyPart hc k (hatClass c v hv) = homologyPart hc₁ (k + s) (hatClass c v hv)
  rw [homologyPart_hatClass, homologyPart_hatClass]
  refine hatClass_congr (Finsupp.ext fun p => ?_)
  have h1 : levelDegree M₁ p ≡ k + s [ZMOD (N : ℤ)] ↔ levelDegree M p ≡ k [ZMOD (N : ℤ)] := by
    have : levelDegree M₁ p = levelDegree M p + s := by
      simp only [levelDegree, hs]
      ring
    rw [this]
    exact ⟨Int.ModEq.add_right_cancel' s, Int.ModEq.add_right s⟩
  change Finsupp.filter _ v p = Finsupp.filter _ v p
  simp only [Finsupp.filter_apply, h1]

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
