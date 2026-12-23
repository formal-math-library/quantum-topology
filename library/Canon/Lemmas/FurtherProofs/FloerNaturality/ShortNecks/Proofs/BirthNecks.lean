/-
Exchanges of upper circles near short necks that have a left inverse.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.MarkedSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckBirth
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CentredNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.DiscTranslations
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovedDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.SewnMulti
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShrunkNecks
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TurnedBounds

/-!
# Births near short necks

Let a disc of a surface be replaced by a torus with two circles that cross once, and let the upper
one then be exchanged for a thin translate of the lower one.  On a surface with a short neck the map
of this exchange has a left inverse up to homotopy, whatever related upper circles the families have
off the disc.

## Main definitions

* `FurtherProofs.FloerNaturality.middleSets`: the generators of a triple whose second family has
  the lower circles.

## Main results

* `FurtherProofs.FloerNaturality.IsMatched.squeezed`: a disc that is squeezed before a marking.
* `FurtherProofs.FloerNaturality.exists_birthNeck`: the exchanges have a left inverse.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Algebra

variable {R M M' N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup N] [Module R N]
  {U δ : Module.End R M} {U' δ' : Module.End R M'} {V ε : Module.End R N} {φ : M →ₗ[R] M'}

/-- A map that has an inverse on the left after a homotopy equivalence has one. -/
theorem HasLeftInverse.of_comp_right {e : N →ₗ[R] M}
    (he : HasHomotopyInverse V ε U δ e) (hφ : IsEquivariantChainMap U δ U' δ' φ)
    (h : HasLeftInverse V ε U' δ' (φ ∘ₗ e)) : HasLeftInverse U δ U' δ' φ := by
  obtain ⟨k, he, hk, h₁, h₂⟩ := he
  obtain ⟨ψ, hψ, h⟩ := h
  refine ⟨e ∘ₗ ψ, he.comp hψ, ?_⟩
  have h₃ := ((h.comp_right hk).comp_left he).trans h₂
  have h₄ := ((h₂.comp_left hφ).comp_left hψ).comp_left he
  exact h₄.symm.trans h₃

end Algebra

variable {D : MultiDiagram 3} {m : Fin D.k} {S : ∀ a b, Set (D.Generator a b)}

variable (m S) in
/-- The generators of a triple whose second family has the lower circles. -/
def middleSets : ∀ i j, Set (D.Generator i j)
  | 0, 1 => swapSet (S 1 0)
  | 0, 2 => torsionGenerators D m 0 2
  | 1, 2 => S 1 2
  | _, _ => ∅

/-- **Bounds of low domains** for lower circles and two related families of upper ones. -/
theorem IsSideSetting.exists_lowBounds (H : IsSideSetting D m .minus {1} {0, 2} S) :
    (∀ i j, i < j → ∀ x ∈ middleSets m S i j, ∀ y, Nonempty (D.DiscClass x y) →
      y ∈ middleSets m S i j) ∧ ∃ n, HasLowTriangleBound D (middleSets m S) n ∧
        ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (middleSets m S i j) n := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hs := fun b hb => (H.strong (mem_Iio.2 neg_one_lt_zero) 1 rfl b hb).mono le_sup_right
    subset_rfl subset_rfl
  have hV : ∀ i j (hij : i < j), IsClassClosed (D.pair i j hij.ne) (middleSets m S i j) ∧
      HasDomainGuard D (blockDomains D {0, 2}) ∅ (middleSets m S i j) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    exacts [⟨isClassClosed_swap h10 (H.closed 1 rfl 0 (by simp) h10),
      hasDomainGuard_swap h10 (hs 0 (by simp))⟩, ⟨isClassClosed_torsionGenerators m h02,
        H.upper.hasBlockGuard H.one h02 (by simp) (by simp) ∅⟩,
      ⟨H.closed 1 rfl 2 (by simp) h12, hs 2 (by simp)⟩]
  exact ⟨fun i j hij x hx y hxy => ((hV i j hij).1 x y hxy).1 hx, exists_lowBounds_of_guards H.one
    (exists_hasLowTriangleBound_of_last H.one m H.upper.isBlock (by simp) (by simp)
      (fun v hv => (swapGenerator_mem_torsionGenerators_iff m (by decide)).1 hv)
      (hasDomainGuard_swap h12 (hs 2 (by simp)))) fun i j hij => (hV i j hij).2⟩

section Neck

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {T : MarkedCircles} {c : BoundaryCoordinates D.Surface 1}
  {U : TripleSetup Δ J K (middleSets m S) T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- **An exchange near a long neck** has a left inverse for some regular paths. -/
theorem IsSideSetting.exists_hasLeftInverse (H : IsSideSetting D m .minus {1} {0, 2} S)
    (h : IsNeckTriple U B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hs : HasSplitTriangles U hc hdis K' Θ)
    (hd : HasSplitDiscs U hc hdis J' Θ) (hT : T.IsThinTriple) (hρ : ρ < 2 * T.radius) {f : Flavour}
    {S₁ : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2)}
    {S₃ : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 0)}
    (h₁ : AreAbove hc hdis T.isTorusSystem (S 1 2) S₁)
    (h₃ : AreAbove hc hdis T.isTorusSystem (S 1 0) S₃)
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m f .minus f S₁
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0) S₃) :
    ∃ P Q, Δ'.IsRegularPath 3 1 2 (by decide) P ∧ Δ'.IsRegularPath 3 1 0 (by decide) Q ∧
      ∀ φ, IsUpperMap Δ' m f H'.ne.2.1 P Q φ → HasLeftInverse (lowerLevel (ZMod 2) S₁ f.levels)
        (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f S₁ P)
        (lowerLevel (ZMod 2) S₃ f.levels)
        (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f S₃ Q) φ := by
  have hk := H.one
  have i12 : (1 : Fin 3) ≠ 2 := by decide
  have i20 : (2 : Fin 3) ≠ 0 := by decide
  obtain ⟨q, hq, hq'⟩ := hT.exists_crossing i12
  obtain ⟨θ, hθ⟩ := H.upper.exists_isTopGenerator hk i20 (by simp) (by simp)
    (isRegularPath_reverse (U.regular_path 0 2 (by decide)))
  have hJ := U.regular_path 1 2 (by decide)
  have hJ' := isRegularPath_reverse (U.regular_path 0 1 (by decide))
  obtain ⟨σ, hσ⟩ := (H.of_minus f).exists_isUpperMap (hjl := i20) (by simp) (by simp) hJ hJ'
  have hinv := (H.of_minus f).hasInverseAt_upper rfl (by simp) (by simp) hJ hJ' hσ
  obtain ⟨hV, n, hn, hn'⟩ := H.exists_lowBounds
  obtain ⟨p₁, hp₁, p₂, hp₂, key⟩ := eventually_prod_iff.1 (h.eventually_hasLeftInverse hs hd hT hk
    hρ hn hn' hV rfl hθ hq h₁ h₃ ((H.of_minus f).product_upper Δ rfl (by simp) (by simp) i20) H')
  obtain ⟨R, hR, hR₁⟩ := ((frequently_isRegularPath Δ' (by decide)
    (h.path 0 1 (by decide))).and_eventually hp₁).exists
  obtain ⟨P, hP, hP₂, k⟩ := ((frequently_isRegularPath Δ' i12
    (h.path 1 2 (by decide))).and_eventually (hp₂.and (eventually_hasCountsAbove h hd
      hT.hasSimpleDiscs hT.hasOldDiscs hk hρ.le (by decide) hn' (hT.neg_one_le_discIndex 1 2)
        (hV 1 2 (by decide)) m))).exists
  refine ⟨P, fun s => R (1 - s), hP, isRegularPath_reverse hR, fun φ hφ => ?_⟩
  have hb := h₁.bijective_lift hq hq'
  exact .of_comp_right (.of_bijective
    (k.isEquivariantChainMap h₁ hq hq' (hT.discIndex_self 1 2 q) f)
      ⟨Finsupp.mapDomain_injective (hb.1.prodMap injective_id),
        Finsupp.mapDomain_surjective (hb.2.prodMap surjective_id)⟩)
    (hφ.areHomotopicAt H' hP (isRegularPath_reverse hR) hφ).1 (key hR₁ hP₂ hR hP σ φ hσ hinv hφ)

end Neck

/-- Maps that correspond to one with an inverse on the left have one. -/
theorem IsReadOn.hasLeftInverse {n : ℕ} {M : MultiDiagram n} {Z : MarkedSurface M.Surface}
    {a b r s : Fin n} {m : Fin M.k} {f : Flavour} {S : Set (M.Generator a b)}
    {T : Set (M.Generator r s)} (hab : a ≠ b) (hrs : r ≠ s) {P R : MarkedPath Z}
    {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T × f.levels →₀ ZMod 2)}
    {ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M Z r s '' T × f.levels →₀ ZMod 2)} (h : IsReadOn Z φ ψ)
    (H : HasLeftInverse (lowerLevel (ZMod 2) (markedPoint M Z a b '' S) f.levels)
      (pathDifferential (D := markedMulti M Z) m f (markedPoint M Z a b '' S) P)
      (lowerLevel (ZMod 2) (markedPoint M Z r s '' T) f.levels)
      (pathDifferential (D := markedMulti M Z) m f (markedPoint M Z r s '' T) R) ψ) :
    HasLeftInverse (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount (D := M.pair a b hab) m S Z P) f.levels)
      (lowerLevel (ZMod 2) T f.levels)
      (levelDifferential (markedCount (D := M.pair r s hrs) m T Z R) f.levels) φ := by
  obtain ⟨χ, hχ, e⟩ := H
  have hS := isEquivariantChainMap_relabel (R := ZMod 2) (L := f.levels)
    ((markedPoint M Z a b).image S) (a := markedCount (D := M.pair a b hab) m S Z P)
    (b := restrictCoeff (Associativity.discs (D := markedMulti M Z) m P) (markedPoint M Z a b '' S)
      (markedPoint M Z a b '' S)) fun _ _ _ => rfl
  have hT := isEquivariantChainMap_relabel (R := ZMod 2) (L := f.levels)
    ((markedPoint M Z r s).image T) (a := markedCount (D := M.pair r s hrs) m T Z R)
    (b := restrictCoeff (Associativity.discs (D := markedMulti M Z) m R) (markedPoint M Z r s '' T)
      (markedPoint M Z r s '' T)) fun _ _ _ => rfl
  refine .of_comp (hχ.comp hT) (.of_bijective hS (bijective_relabel _)) ?_
  have := e.comp_right hS
  rw [LinearMap.comp_assoc, h] at this
  exact this

/-- **A disc that is squeezed before** is carried to a smaller one. -/
theorem IsMatched.squeezed {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {Z : MarkedSurface X} {c c₀ : BoundaryCoordinates X 1} {c₁ c' : BoundaryCoordinates Z.Carrier 1}
    (h : IsMatched c c₁ Z.map) (hc : IsShrunkCoordinate c c₀ (1 / 2)) {t : ℝ} (ht : 0 ≤ t)
    (hc' : IsShrunkCoordinate c' c₁ (Real.exp (-t))) :
    IsMatched c c' (stretchedSurface c₀ hc.target₀ Z t).map := by
  have hs := (exists_stretchFlow c₀ hc.target₀ (a := 2) (b := 3) two_pos (by norm_num)
    (by norm_num)).choose_spec.choose_spec
  have hexp := Real.exp_pos (-t)
  have key : ∀ x ∈ (c.coord 0).source, (stretchedSurface c₀ hc.target₀ Z t).map x ∈
      (c₁.coord 0).source ∧ c₁.coord 0 ((stretchedSurface c₀ hc.target₀ Z t).map x) =
        Real.exp (-t) * c.coord 0 x := fun x hx => by
    obtain ⟨h1, h2⟩ := (hc.mem_source x).1 hx
    have h3 := hs.2.2.2.2.2.1 t ht x h1 (by linarith)
    have h4 : discStretch c₀ hc.target₀ t x ∈ (c.coord 0).source := by
      refine (hc.mem_source _).2 ⟨(hs.2.2.2.2.1 t x h1).1, ?_⟩
      refine (congrArg norm h3).trans_lt ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp.le]
      nlinarith [norm_nonneg (c₀.coord 0 x), Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
    refine ⟨h.mem_source _ h4, (h.coord_eq _ h4).trans ?_⟩
    have h5 := (hc.coord_eq _ h4).symm.trans (h3.trans (congrArg _ (hc.coord_eq x hx)))
    refine mul_left_cancel₀ (show ((1 / 2 : ℝ) : ℂ) ≠ 0 by norm_num) (h5.trans ?_)
    ring
  have hsrc : ∀ x ∈ (c.coord 0).source, (stretchedSurface c₀ hc.target₀ Z t).map x ∈
      (c'.coord 0).source := fun x hx => by
    obtain ⟨h1, h2⟩ := key x hx
    refine (hc'.mem_source _).2 ⟨h1, ?_⟩
    have h3 := hc.target ▸ (c.coord 0).map_source hx
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp.le, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 h3) hexp
  refine ⟨hc.target, hc'.target, hsrc, fun x hx => ?_⟩
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hexp.ne')
    ((hc'.coord_eq _ (hsrc x hx)).symm.trans (key x hx).2)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2))

variable {N hc} in
/-- **Exchanges with a left inverse**, on a multi-diagram that is equal to that of a marked surface
of the model. -/
theorem exists_hasLeftInverse_of_eq {δ : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ}
    {Z : MarkedSurface D.Surface} {X : MarkedSurface (N.model hc hδ).Surface} {W : MultiDiagram 3}
    (e : markedMulti (N.model hc hδ) X = W) {m₁ : Fin W.k} (hm : HEq m m₁)
    {o : ∀ i j, (markedMulti D Z).Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W.Generator i j}
    (ho : ∀ i j x p hp, HEq (o i j (markedPoint D Z i j x) p hp).1
      (markedPoint (N.model hc hδ) X i j (overGenerator hc.target
        (disjoint_source_of_shrunk hc N.disjoint) hδ x hp)).1) (Δ₁ : MultiAnalyticData W)
    {f : Flavour} {S' : ∀ a b, Set ((N.model hc hδ).Generator a b)}
    (h₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (S 1 2) (S' 1 2))
    (h₃ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (S 1 0) (S' 1 0))
    (hS' : IsTopCorner (N.model hc hδ) m f S' 1 (show (2 : Fin 3) ≠ 0 by decide))
    (H : ∀ (S₁ : Set (W.Generator 1 2)) (S₃ : Set (W.Generator 1 0)),
      (∀ y p hp, o 1 2 y p hp ∈ S₁ ↔ y ∈ markedPoint D Z 1 2 '' S 1 2) →
      (∀ y p hp, o 1 0 y p hp ∈ S₃ ↔ y ∈ markedPoint D Z 1 0 '' S 1 0) →
      IsProductSetting W m₁ f .minus f S₁ (torsionGenerators W m₁ 2 0) S₃ →
      ∃ P Q, Δ₁.IsRegularPath 3 1 2 (by decide) P ∧ Δ₁.IsRegularPath 3 1 0 (by decide) Q ∧
        ∀ φ, IsUpperMap Δ₁ m₁ f (show (2 : Fin 3) ≠ 0 by decide) P Q φ → HasLeftInverse
          (lowerLevel (ZMod 2) S₁ f.levels) (pathDifferential m₁ f S₁ P)
          (lowerLevel (ZMod 2) S₃ f.levels) (pathDifferential m₁ f S₃ Q) φ) :
    ∃ (Δ' : MultiAnalyticData (N.model hc hδ)) (P Q : MarkedPath (M := N.model hc hδ) X),
      (markedMultiData X Δ').IsRegularPath 3 1 2 (by decide) P ∧
      (markedMultiData X Δ').IsRegularPath 3 1 0 (by decide) Q ∧
      ∀ φ, IsTurnRule (M := N.model hc hδ) (i := 1) (show (2 : Fin 3) ≠ 0 by decide)
          m f (S' 1 2) (S' 1 0) X Δ' P Q φ →
        HasLeftInverse (lowerLevel (ZMod 2) (S' 1 2) f.levels) (levelDifferential
          (markedCount (D := (N.model hc hδ).pair 1 2 (by decide)) m (S' 1 2) X P) f.levels)
          (lowerLevel (ZMod 2) (S' 1 0) f.levels) (levelDifferential
          (markedCount (D := (N.model hc hδ).pair 1 0 (by decide)) m (S' 1 0) X Q) f.levels) φ := by
  subst e
  obtain rfl := eq_of_heq hm
  obtain ⟨Δ', rfl⟩ := exists_markedMultiData_eq X Δ₁
  have ho := fun i j x p hp => Subtype.ext (eq_of_heq (ho i j x p hp))
  obtain ⟨P, Q, hP, hQ, key⟩ := H _ _ (h₁.mem_image_markedPoint_iff (ho 1 2))
    (h₃.mem_image_markedPoint_iff (ho 1 0)) (hS'.product X)
  exact ⟨Δ', P, Q, hP, hQ, fun φ ⟨ψ, hψ, hφ⟩ => hφ.hasLeftInverse _ _ (key ψ hψ)⟩

/-- **Births near short necks**: exchanges of one upper circle of a torus with a thin translate of
the lower one have a left inverse. -/
theorem exists_birthNeck (H : IsSideSetting D m .minus {1} {0, 2} S) {Δ : MultiAnalyticData D}
    (hΔ : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ SymmetricProductSpace.points x, a ∈ (c.coord 0).source) → x ∈ Δ.nearDiagonal) :
    ∃ T : MarkedCircles, T.IsThinTriple ∧ ∀ {f : Flavour}
      {S' : ∀ a b, Set ((N.model hc T.isTorusSystem).Generator a b)},
      AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) T.isTorusSystem (S 1 2)
        (S' 1 2) →
      AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) T.isTorusSystem (S 1 0)
        (S' 1 0) →
      IsTopCorner (N.model hc T.isTorusSystem) m f S' 1 (show (2 : Fin 3) ≠ 0 by decide) →
      ∃ (X : MarkedSurface (N.model hc T.isTorusSystem).Surface)
        (Δ' : MultiAnalyticData (N.model hc T.isTorusSystem))
        (P Q : MarkedPath (M := N.model hc T.isTorusSystem) X),
        (markedMultiData X Δ').IsRegularPath 3 1 2 (by decide) P ∧
        (markedMultiData X Δ').IsRegularPath 3 1 0 (by decide) Q ∧
        ∀ φ, IsTurnRule (M := N.model hc T.isTorusSystem) (i := 1) (show (2 : Fin 3) ≠ 0 by decide)
            m f (S' 1 2) (S' 1 0) X Δ' P Q φ →
          HasLeftInverse (lowerLevel (ZMod 2) (S' 1 2) f.levels) (levelDifferential
            (markedCount (D := (N.model hc T.isTorusSystem).pair 1 2 (by decide)) m (S' 1 2) X P)
              f.levels) (lowerLevel (ZMod 2) (S' 1 0) f.levels) (levelDifferential
            (markedCount (D := (N.model hc T.isTorusSystem).pair 1 0 (by decide)) m (S' 1 0) X Q)
              f.levels) φ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨φ, -, -, hfix, hval, hφ⟩ := exists_discTranslation N.coord N.target
  obtain ⟨Z, hZ⟩ : ∃ Z : MarkedSurface D.Surface, (N.pair h01).IsKeptBy Z :=
    ⟨.refl D.Surface, fun x _ u => by
      have : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (MarkedSurface.refl D.Surface).map x =
        ContinuousLinearMap.id ℝ ℂ := mfderiv_id
      rw [this]
      rfl⟩
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData Z Δ) (show (0 : Fin 3) ≠ 2 by decide)
  have H₁ := H.marked Z
  obtain ⟨-, n, hn, hn'⟩ := H₁.exists_lowBounds
  obtain ⟨F, hF, key⟩ := exists_finite_splitNecks H₁.one hn hn' hP hQ
  obtain ⟨p, ⟨hp1, hpF⟩, hp⟩ := ((eventually_centre_notMem N Z hF).and
    (nhdsWithin_le_nhds hval)).exists
  have hτ : IsDiscTranslation N.coord p (φ p) := ⟨hφ p, hfix p, hp⟩
  have hdis := disjoint_source_of_shrunk hc N.disjoint
  let N₀ : MultiPlace D := ⟨c, hc.target, hdis⟩
  obtain ⟨N', hp', -, hN'⟩ := exists_movedPlace (N := N₀) hc hZ hp1
  obtain ⟨c₂, hc₂, hpt⟩ := exists_isShrunkCoordinate N'.coord N'.target (l := 1 / 2) (by norm_num)
    (by norm_num)
  have hsrc : ∀ y ∈ (c₂.coord 0).source, Z.map.symm y ∈ (c.coord 0).source := fun y hy => by
    obtain ⟨hy, hy2⟩ := (hc₂.mem_source y).1 hy
    obtain ⟨x, hx⟩ : ∃ x, φ p x = Z.map.symm y := (φ p).surjective _
    have hxy : (markedThrough ⟨D.Surface, φ p, hτ.1⟩ Z).map.symm y = x :=
      (congrArg (φ p).symm hx.symm).trans ((φ p).symm_apply_apply x)
    have hxc : x ∈ (c.coord 0).source := hxy ▸ (hN' _ hτ).symm.mem_source _ hy
    have hxc' : c.coord 0 x = N'.coord.coord 0 y := hxy ▸ (hN' _ hτ).symm.coord_eq _ hy
    obtain ⟨hxN, -⟩ := (hc.mem_source x).1 hxc
    have h1 : ‖N.coord.coord 0 x‖ < 1 := by
      rw [hc.coord_eq x hxc, hxc', norm_mul]
      norm_num
      linarith
    obtain ⟨h2, h3⟩ := hτ.coord_eq x hxN (h1.trans one_lt_two)
    rw [← hx]
    refine (hc.mem_source _).2 ⟨h2, ?_⟩
    rw [h3]
    exact (norm_add_le _ _).trans_lt (by linarith)
  let N₂ : MultiPlace (markedMulti D Z) := ⟨c₂, hc₂.target,
    N'.disjoint.mono_left fun x hx => ((hc₂.mem_source x).1 hx).1⟩
  obtain ⟨T, N₁, J, K, hT, ⟨r, hr, hr₁⟩, rfl, rfl, hS⟩ := key N₂
    (isQuiet_moved (M := N₀) (hij := h01) hΔ hsrc) (hpt ▸ hp' ▸ hpF)
  obtain ⟨U, hU, B, C, O, hev⟩ := hS _ ⟨rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨ρ, hev⟩ := hev.exists
  obtain ⟨t, hρ, χ, c', hc', hdis', β, Δ₁, J', K', Θ, hneck, hd, hs⟩ := hev.exists
  have hc₁ : IsShrunkCoordinate c' N₁.coord (t ^ 20) := hU ▸ hneck.shrunk
  have hcN := isShrunkCoordinate_trans (isShrunkCoordinate_trans hc₂ hr₁) hc₁
  obtain ⟨s, hs0, e⟩ : ∃ s, 0 ≤ s ∧ Real.exp (-s) = 1 / 2 * r * t ^ 20 :=
    ⟨-Real.log (1 / 2 * r * t ^ 20), neg_nonneg.2 (Real.log_nonpos hcN.pos.le hcN.le_one), by
      rw [neg_neg, Real.exp_log hcN.pos]⟩
  let Y : MarkedSurface D.Surface := stretchedSurface N.coord hc.target₀ ⟨D.Surface, φ p, hτ.1⟩ s
  have hY : ∀ x ∈ circleUnion D ∪ range D.w, Y.map x = x := fun x hx => by
    have hx : x ∉ (N.coord.coord 0).source := fun h => disjoint_left.1 N.disjoint h hx
    exact (congrArg (φ p) ((exists_stretchFlow N.coord hc.target₀ (a := 2) (b := 3) two_pos
      (by norm_num) (by norm_num)).choose_spec.choose_spec.2.2.1 s x (.inl hx))).trans
        (hfix p x (.inl hx))
  have hm := IsMatched.squeezed (Z := markedThrough ⟨D.Surface, φ p, hτ.1⟩ Z) (hN' _ hτ) hc hs0
    (e ▸ hcN)
  exact ⟨T, hT, fun a₁ a₃ hS' => ⟨_, exists_hasLeftInverse_of_eq
    (markedMulti_sewnMarking hc.target hdis T.isTorusSystem Y.isOrientationPreservingOn hY hm
      (disjoint_source_of_shrunk hc₁ N₁.disjoint)) HEq.rfl
    (fun i j x p hp => heq_of_eq (markedPoint_overGenerator hc.target hdis T.isTorusSystem
      Y.isOrientationPreservingOn hY hm (disjoint_source_of_shrunk hc₁ N₁.disjoint) x hp).symm) Δ₁
    a₁ a₃ hS' fun _ _ b₁ b₃ H' => H₁.exists_hasLeftInverse hneck hs hd hT hρ b₁ b₃ H'⟩⟩

end FurtherProofs.FloerNaturality
