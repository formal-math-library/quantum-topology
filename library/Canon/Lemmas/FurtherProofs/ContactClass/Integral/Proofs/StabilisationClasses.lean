/-
Lemmas only: the map of a stretched stabilisation over the integers.
-/
import Canon.Lemmas.FloerTheory.Naturality.StabilisationEdge
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.MatchingMap
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.KeepsClass

/-!
# Stabilisations over the integers

When the signed counts off the basepoint between the generators `x × {c}` of a stretched
stabilisation are those between the `x`, the map `[x, i] ↦ [x × {c}, i]` is an isomorphism of chain
complexes over the integers in the hat flavour, which restricts to the subcomplexes on sets of
generators `x` and the sets of their partners.

## Main results

* `FurtherProofs.ContactClass.exists_bijective_inducesOnHomology_of_levels`: bijections that keep
  the coefficients between the levels of a flavour.
* `FurtherProofs.ContactClass.exists_inducesOnHomology_of_appendsCrossing`: the isomorphism of a
  stabilisation.
* `FurtherProofs.ContactClass.restrictsTo_of_appendsCrossing`: it restricts to subcomplexes.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Algebra

variable {R G G' : Type*} [CommRing R] {L : Set ℤ}

/-- The map that sends a generator to its partner on the same level is given by coefficients. -/
theorem levelMap_ite_eq_lmapDomain (e : G ≃ G') {r : G → G' → Prop} (hr : ∀ x y, r x y ↔ y = e x)
    {c : G → G' → ℤ → R} (h1 : ∀ x y, r x y → c x y 0 = 1)
    (h0 : ∀ x y n, ¬(n = 0 ∧ r x y) → c x y n = 0) :
    levelMap c L = Finsupp.lmapDomain R R (Prod.map e id : G × L → G' × L) := by
  refine Finsupp.lhom_ext fun p t => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, levelMap,
    Finsupp.linearCombination_single, finsum_eq_single _ (e p.1, p.2)]
  · simp [h1 p.1 _ ((hr _ _).2 rfl), Prod.map]
  · rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero]
    refine h0 _ _ _ ?_
    rintro ⟨hj, hy⟩
    exact hne (Prod.ext ((hr _ _).1 hy) (Subtype.ext (sub_eq_zero.1 hj).symm))

/-- A bijection of generators that keeps the coefficients of the differentials between the levels
induces an isomorphism of homology modules. -/
theorem exists_bijective_inducesOnHomology_of_levels (e : G ≃ G') {cG : G → G → ℤ → R}
    {cG' : G' → G' → ℤ → R}
    (hc : ∀ x y, ∀ i ∈ L, ∀ j ∈ L, cG' (e x) (e y) (i - j) = cG x y (i - j)) :
    ∃ m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L,
      InducesOnHomology (Finsupp.lmapDomain R R (Prod.map e id : G × L → G' × L)) m ∧
        Bijective m := by
  let c₀ : G' → G' → ℤ → R := fun x y => cG (e.symm x) (e.symm y)
  obtain ⟨m₀, hm₀, -⟩ :=
    FloerTheory.NaturalityStabilisation.exists_bijective_inducesOnHomology_equiv e
      (cG := cG) (cG' := c₀) (fun x y k => by simp [c₀]) L
  have h : levelDifferential cG' L = levelDifferential c₀ L := by
    refine Finsupp.lhom_ext fun p t => ?_
    simp only [levelDifferential, Finsupp.linearCombination_single]
    refine congrArg (t • ·) (finsum_congr fun q => congrArg _ ?_)
    simpa [c₀] using hc (e.symm p.1) (e.symm q.1) p.2 p.2.2 q.2 q.2.2
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := cG) (cG' := cG') (h ▸ hm₀.1) hm₀.2.1
  refine ⟨m, hm, FloerTheory.InducesOnHomology.bijective_of_bijective hm ?_⟩
  convert (Finsupp.domLCongr (R := R) (M := R) (e.prodCongr (Equiv.refl L))).bijective using 1
  funext v
  simp [Finsupp.equivMapDomain_eq_mapDomain]

end Algebra

variable {X : BasedThreeManifold} {s : X.SpinClass} {D D' : AnalyticDiagram X.orientation}
  {J : D.StructurePath} {J' : D'.StructurePath} {K : StabilisationDatum D J}
  {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- **The map of a stabilisation over the integers.**  When the signed counts off the basepoint
between the generators with the crossing appended are the old ones, appending the crossing induces
an isomorphism. -/
theorem exists_inducesOnHomology_of_appendsCrossing (hp : K.IsPlacedBy ε D' J' h)
    {or : D.Orientations} {or' : D'.Orientations}
    (hc : ∀ (x y : D.spinGenerators s) (x' y' : D'.spinGenerators s),
      K.AppendsCrossing ε h x.1.1 x'.1.1 → K.AppendsCrossing ε h y.1.1 y'.1.1 →
        orientedCount or' J' x' y' 0 = orientedCount or J x y 0)
    {c : D.spinGenerators s → D'.spinGenerators s → ℤ → ℤ}
    (h1 : ∀ x y, K.AppendsCrossing ε h x.1.1 y.1.1 → c x y 0 = 1)
    (h0 : ∀ x y n, ¬(n = 0 ∧ K.AppendsCrossing ε h x.1.1 y.1.1) → c x y n = 0) :
    ∃ F : D.integralHomology or J Flavour.hat (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D'.integralHomology or' J' Flavour.hat (D'.spinGenerators s),
      InducesOnHomology (cG := orientedCount or J) (cG' := orientedCount or' J')
        (levelMap c Flavour.hat.levels) F.toLinearMap := by
  obtain ⟨e₀, he₀⟩ := FloerTheory.NaturalityStabilisation.exists_generatorEquiv hp
  let e : D.spinGenerators s ≃ D'.spinGenerators s := e₀.subtypeEquiv fun x =>
    FurtherProofs.CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he₀ x _).2 rfl)
  have he : ∀ (x : D.spinGenerators s) (y : D'.spinGenerators s),
      K.AppendsCrossing ε h x.1.1 y.1.1 ↔ y = e x := fun x y =>
    (he₀ x.1 y.1).trans ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
  obtain ⟨F, hF, hb⟩ := exists_bijective_inducesOnHomology_of_levels (L := Flavour.hat.levels) e
    (cG := orientedCount or J) (cG' := orientedCount or' J') fun x y i hi j hj => by
      rw [show i = 0 from hi, show j = 0 from hj, sub_zero]
      exact hc x y _ _ ((he x _).2 rfl) ((he y _).2 rfl)
  exact ⟨.ofBijective F hb, (levelMap_ite_eq_lmapDomain e he h1 h0).symm ▸ hF⟩

/-- **The isomorphism of a stabilisation restricts to subcomplexes**, on sets of generators that
correspond. -/
theorem restrictsTo_of_appendsCrossing (hp : K.IsPlacedBy ε D' J' h) {or : D.Orientations}
    {or' : D'.Orientations} {c : D.spinGenerators s → D'.spinGenerators s → ℤ → ℤ}
    (h1 : ∀ x y, K.AppendsCrossing ε h x.1.1 y.1.1 → c x y 0 = 1)
    (h0 : ∀ x y n, ¬(n = 0 ∧ K.AppendsCrossing ε h x.1.1 y.1.1) → c x y n = 0)
    {F : D.integralHomology or J Flavour.hat (D.spinGenerators s) ≃ₗ[ℤ[X]]
      D'.integralHomology or' J' Flavour.hat (D'.spinGenerators s)}
    (hF : InducesOnHomology (cG := orientedCount or J) (cG' := orientedCount or' J')
      (levelMap c Flavour.hat.levels) F.toLinearMap) {ι : Type*} [Preorder ι]
    {T : ι → Set (D.spinGenerators s)} {T' : ι → Set (D'.spinGenerators s)} (hT : Monotone T)
    (hT' : Monotone T')
    (hTT : ∀ i x y, K.AppendsCrossing ε h x.1.1 y.1.1 → (x ∈ T i ↔ y ∈ T' i)) :
    RestrictsTo T T' F := by
  have := AnalyticBridge.finite_generator D'
  obtain ⟨e₀, he₀⟩ := FloerTheory.NaturalityStabilisation.exists_generatorEquiv hp
  let e : D.spinGenerators s ≃ D'.spinGenerators s := e₀.subtypeEquiv fun x =>
    FurtherProofs.CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he₀ x _).2 rfl)
  have he : ∀ x, K.AppendsCrossing ε _ x.1.1 (e x).1.1 := fun x => (he₀ x.1 _).2 rfl
  have hne : ∀ x y, c x y 0 ≠ 0 → K.AppendsCrossing ε _ x.1.1 y.1.1 := fun x y hxy =>
    by_contra fun hn => hxy (h0 x y 0 fun h => hn h.2)
  refine restrictsTo_of_triangular hF (fun x y n hn => h0 x y n fun h => hn.ne h.1)
    (fun x => (h1 x _ (he x)).symm ▸ isUnit_one) (wt := fun _ => (0 : ℕ))
    (fun x y hxy => .inl (Subtype.ext ((he₀ x.1 y.1).1 (hne x y hxy)))) hT hT'
    (fun i x hx y hy => by_contra fun hxy => hy ((hTT i x y (hne x y hxy)).1 hx))
    fun i x hx => (hTT i x _ (he x)).2 hx

end FurtherProofs.ContactClass

end
