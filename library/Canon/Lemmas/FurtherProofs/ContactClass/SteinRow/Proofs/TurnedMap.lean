/-
Lemmas only: the triangle map of a turned two-handle, and when it is not zero.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.SubordinateClass
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.TopProducts
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusGenerator
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedPaths
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.GeneratorImage
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckCancellation
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ReadingMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepCoefficients

/-!
# The map of a turned two-handle

The upper circles of the two diagrams of a turned two-handle are in subordinate position, so every
regular path between them has a top generator.  The count of the triangles with it in the middle
corner is a chain map, which does not depend on the choices on homology.  If some product in the
triple is not zero, neither is this map, and then it is not zero at the classes that go to a
generator of the plus group.

## Main results

* `FurtherProofs.ContactClass.exists_carriedOutput`,
  `FurtherProofs.ContactClass.exists_turnedOutput`: the map as a product in the triple.
* `FurtherProofs.ContactClass.exists_isMap_turned`: the map, and when it is not zero.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (rightProduct discs)
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.FlavourLevels (restrictCoeff IsClassClosed)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

/-- The coefficients of a chain map of the levels from zero on commute with the differentials. -/
theorem convolve_eq_of_comp_plus {R G G' : Type*} [CommRing R] [Finite G] [Finite G']
    {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hf : ∀ x y n, n < 0 → f x y n = 0)
    (h : levelMap f Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels =
      levelDifferential c' Flavour.plus.levels ∘ₗ levelMap f Flavour.plus.levels) :
    FlavourLevels.convolve f c' = FlavourLevels.convolve c f :=
  FlavourLevels.eq_of_levelMap_plus_eq (fun x y _ => FlavourLevels.convolve_of_neg _ _ x y)
    (fun x y _ => FlavourLevels.convolve_of_neg _ _ x y)
    ((FlavourLevels.levelMap_comp_hat_plus hf hc').2.symm.trans
      (h.symm.trans (FlavourLevels.levelMap_comp_hat_plus hc hf).2))

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (hd : 0 < D₀.genus + 1 - 1) (hd' : 0 < D.genus + 1 - 1)

/-- The generators of the second diagram, with the discs and triangles that count for the map of a
turned two-handle, are those that the surfaces carry there from the outer pair of its triple. -/
theorem exists_carriedOutput : ∃ e : (univ : Set ((triple σ.toTripleData hd).Generator 0 2)) ≃
      (univ : Set D.Generator), (∀ v, Carries σ.surfaceEquiv.1 v.1.1 (e v).1.1) ∧
    (∀ v w k, levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (e v).1.1 (e w).1.1 k =
        discs (D := triple σ.toTripleData hd) (i := 0) (j := 2) 0 σ.output v.1 w.1 k) ∧
    ∀ L θ (G₀ : Set D₀.Generator) x y n, σ.coefficient L θ G₀ univ x y n =
      rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0 L θ x.1
        (e.symm y).1 n := by
  have hd' := pos_of_turnedTwoHandle' σ
  obtain ⟨E, hE⟩ := exists_carriedGenerators (P := pointed D hd')
    (Q := (triple σ.toTripleData hd).pair 0 2 (by decide)) (backwards σ)
    (range_backwards_lower σ hd hd') (range_backwards_upper σ hd hd')
  let e : (univ : Set ((triple σ.toTripleData hd).Generator 0 2)) ≃ (univ : Set D.Generator) :=
    (Equiv.Set.univ _).trans (E.symm.trans (Equiv.Set.univ _).symm)
  have he : ∀ v, Carries σ.surfaceEquiv.1 v.1.1 (e v).1.1 := fun v => by
    have := (hE (E.symm v.1)).symm
    rw [E.apply_symm_apply] at this
    exact this
  refine ⟨e, he, fun v w k => ?_, fun L θ G₀ x y n => ?_⟩
  · have hs := σ.surfaceEquiv.2.1
    have inj : ∀ {n : ℕ} {S : Type} {a : Fin n → Circle → S},
        (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) → Injective (range ∘ a) :=
      fun ha => Transport.injective_range_of_disjoint ha
    have inj' : ∀ {n : ℕ} {a : Fin n → Circle → D₀.Surface},
        (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) →
          Injective fun i => range (σ.surfaceEquiv.1 ∘ a i) := fun ha i j hij => by
      refine inj ha (σ.surfaceEquiv.1.injective.image_injective ?_)
      simpa only [comp_apply, ← range_comp] using hij
    obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq
      (inj' ((triple σ.toTripleData hd).isCurveFamily_curve 0).disjoint)
      (inj (pointed D hd').lower_disjoint) hs.1
    obtain ⟨ρ, hρ⟩ := Transport.exists_equiv_of_range_eq
      (inj' ((triple σ.toTripleData hd).isCurveFamily_curve 2).disjoint)
      (inj (pointed D hd').upper_disjoint) hs.2.1
    rw [← hs.2.2.2.1]
    exact levelCount_of_carries (Fin.equiv_iff_eq.1 ⟨τ⟩) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2 σ.intertwines
      (fun i => (hτ i).trans (range_comp _ _)) (fun i => (hρ i).trans (range_comp _ _)) (he v)
      (he w) _ k
  · exact finsum_carries_eq (v := (e.symm y).1) (k := σ.surfaceEquiv.1)
      (by simpa using he (e.symm y)) _

/-- The generators of the second diagram, with the discs and triangles that count for the map of a
turned two-handle, are those of the outer pair of its triple. -/
theorem exists_turnedOutput : ∃ e : (univ : Set ((triple σ.toTripleData hd).Generator 0 2)) ≃
      (univ : Set D.Generator),
    (∀ v w k, levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (e v).1.1 (e w).1.1 k =
        discs (D := triple σ.toTripleData hd) (i := 0) (j := 2) 0 σ.output v.1 w.1 k) ∧
    ∀ L θ (G₀ : Set D₀.Generator) x y n, σ.coefficient L θ G₀ univ x y n =
      rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0 L θ x.1
        (e.symm y).1 n :=
  (exists_carriedOutput σ hd).imp fun _ h => h.2

variable {hd hd'}

/-- **A turned two-handle has a map**, and this is not zero at generators of the plus group when the
triple has a product that is not zero. -/
theorem exists_isMap_turned [Fact (1 ≤ (3 : ℝ≥0∞))] (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) {G₀ : Set D₀.Generator} (hG₀ : IsClassClosed (pointed D₀ hd) G₀) :
    ∃ m : D₀.homology J₀ Flavour.hat G₀ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat univ,
      σ.IsMap G₀ univ m ∧ (HasNonzeroProduct (triple σ.toTripleData hd) 0 1 2 G₀ →
        ∀ g, IsPlusGenerator J₀ G₀ g → m g ≠ 0) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨hP, hR⟩ := isRegularPath_turned σ hd hd' hJ₀ hJ
  have hM := isAdmissible_triple σ hd
  have hs : HasSubordinatePosition ((triple σ.toTripleData hd).curve 1)
      ((triple σ.toTripleData hd).curve 2) ((triple σ.toTripleData hd).w 0) 1 :=
    hasSubordinatePosition_symm (((triple σ.toTripleData hd).isCurveFamily_curve 2).injective)
      (fun i => ⟨((triple σ.toTripleData hd).isCurveFamily_curve 1).continuous i,
        ((triple σ.toTripleData hd).isCurveFamily_curve 1).injective i⟩)
      σ.surfaceEquiv.2.2.2.2.1.2
  have ht : HasTopClass ((triple σ.toTripleData hd).pair 1 2 h12) 0 :=
    hasTopClass_of_hasSubordinatePosition rfl (hM.pair h12) 0 hs
  have H := fun {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) =>
    isProductSetting_of_isAdmissible rfl hM 0 h01 h12 h02 hG₀ hf
  obtain ⟨e, he, hσ⟩ := exists_turnedOutput σ hd
  let c' : ↥(univ : Set D.Generator) → ↥(univ : Set D.Generator) → ℤ → ZMod 2 := fun x y =>
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1
      y.1.1
  have hrel := fun f : Flavour => isEquivariantChainMap_relabel (L := f.levels) e (b := c')
    (a := restrictCoeff (discs (D := triple σ.toTripleData hd) (i := 0) (j := 2) 0 σ.output) univ
      univ) he
  have hmap := fun (f : Flavour) L θ => levelMap_eq_relabel_comp e (L := f.levels)
    (c := restrictCoeff (rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0
      L θ) G₀ univ) (hσ L θ G₀)
  -- the map of one top generator and one family
  obtain ⟨Q, hQ⟩ := exists_regularPath (tripleData σ.toTripleData hd) h12
  obtain ⟨θ, hθ⟩ := ht.exists_isTopGenerator_of_isRegularPath rfl hM hQ
  obtain ⟨L, hL⟩ := exists_trianglePaths (i := (0 : Fin 3)) (hil := h02) hP hQ hR
  have hφ : ∀ f : Flavour, IsUpperMap (tripleData σ.toTripleData hd) 0 f h12 J₀ σ.output
      (levelMap (restrictCoeff (rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1)
        (l := 2) 0 L θ) G₀ univ) f.levels) := fun f => by
    have := isUpperMap_rightProduct (m := 0) (f := f) (S₁ := G₀)
      (S₃ := (univ : Set ((triple σ.toTripleData hd).Generator 0 2))) h01 h12 hL
      (by rwa [trianglePaths_snd _ _ _ h01]) (by rwa [trianglePaths_snd _ _ _ h01])
    rwa [trianglePaths_fst _ _ _ h12, trianglePaths_top] at this
  have hchain := fun {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) =>
    ((hφ f).areHomotopicAt (H hf) hP hR (hφ f)).comp_left (hrel f)
  simp only [← hmap] at hchain
  have hhat : (-1 : ℤ) ∉ Flavour.hat.levels := fun h =>
    absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  have hplus : (-1 : ℤ) ∉ Flavour.plus.levels := fun h =>
    absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num)
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (hchain hhat).1.2 (hchain hhat).1.1
  refine ⟨m, ?_, fun hN g hg => ?_⟩
  · obtain ⟨G, hG, hG', hJ⟩ := (tripleData σ.toTripleData hd).holdsForGenericPath_isRegularPath
      hp hp' h12
    refine ⟨G, hG, hG', fun Q hQ => ?_⟩
    have hQ := hJ Q hQ
    refine ⟨ht.exists_isTopGenerator_of_isRegularPath rfl hM hQ, fun θ' hθ' T hT => ?_⟩
    obtain ⟨hne, F, hF, hF', hK⟩ := holdsForGenericTriangleFamily_isRegularFamily
      (Δ := tripleData σ.toTripleData hd) (J := trianglePaths (0 : Fin 3) 2 J₀ Q.1 σ.output)
      h01 h12 h02 hp hp' hP.path hQ.path hR.path T hT
    refine ⟨hne, F, hF, hF', fun K hKF => ?_⟩
    have h := ((hφ .hat).areHomotopicAt (H hhat) hP hR
      (isUpperMap_rightProduct h01 h12 (hK K hKF) hθ' hQ)).comp_left (hrel .hat)
    rw [← hmap] at h
    obtain ⟨m', hm'⟩ := exists_inducesOnHomology h.2.1.2 h.2.1.1
    obtain rfl := InducesOnHomology.eq_of_areEquivariantlyHomotopic hm hm' h
    exact (congrArg (InducesOnHomology · m) (hmap .hat K.1 θ')).mpr hm'
  · have : Finite D₀.Generator := AnalyticBridge.finite_generator D₀
    have : Finite D.Generator := AnalyticBridge.finite_generator D
    have : Finite G₀ := Finite.of_injective (fun x : G₀ => (x : D₀.Generator)) Subtype.val_injective
    have : Finite ↥(univ : Set D.Generator) := Finite.of_injective
      (fun x : (univ : Set D.Generator) => (x : D.Generator)) Subtype.val_injective
    obtain ⟨x, hx, hne⟩ := hN.exists_apply_notMem_range (D := triple σ.toTripleData hd)
      (Δ := tripleData σ.toTripleData hd) (hij := h01) (hjl := h12) (hil := h02) (S := G₀) rfl hM
      0 hs hG₀ hP hR (hφ .hat)
    have hf := (hasFlavour_rightProduct hL (θ := θ) (by rwa [trianglePaths_snd _ _ _ h01])
      (H hplus)).neg
    refine apply_ne_zero_of_isHomogeneousGenerator (c := fun x y : G₀ => levelCount
      SymmetricProductSpace.mk (range ∘ D₀.lower) (range ∘ D₀.upper) D₀.basepoint J₀ x.1.1 y.1.1)
      (c' := c') (fun x y n hn => if_pos hn)
      ((H hplus).fst.pathDifferential_comp rfl 0 hP).1 ?_ ?_ hm ⟨x, hx, ?_⟩ hg
    · have := ((triple σ.toTripleData hd).pair 0 2 h02).finite_generator
      have h0 := fun x y n => ((H hplus).top.inputs (m := 0) rfl hR).convolve_eq_zero
        ((triple σ.toTripleData hd).isCurveFamily_curve 0)
        ((triple σ.toTripleData hd).isCurveFamily_curve 2)
        ((triple σ.toTripleData hd).transverse 0 2 h02) x y n
      intro x y
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      exact (finsum_comp_equiv e).symm.trans ((finsum_congr fun u => Finset.sum_congr rfl fun k _ =>
        congrArg₂ (· * ·) (he x u k) (he u y _)).trans (h0 x y 1))
    · exact fun x y => congrFun (congrFun (congrFun (convolve_eq_of_comp_plus
        (fun x y n hn => if_pos hn) (fun x y n hn => if_pos hn)
        (fun x y n hn => (hσ L θ G₀ x y n).trans (hf x (e.symm y) n hn))
        (hchain hplus).1.2) x) y) 1
    · rintro ⟨u, hu⟩
      obtain ⟨u, rfl⟩ := (bijective_relabel e).2 u
      exact hne ⟨u, (bijective_relabel e).1 ((LinearMap.congr_fun (hrel .hat).2 u).trans
        (hu.trans (LinearMap.congr_fun (hmap .hat L θ) x)))⟩

variable (h) in
/-- **For generic paths every triple of a two-handle has a map**, which is not zero at generators of
the plus group when the triple has a product that is not zero. -/
theorem holdsForGenericPath_exists_isMap [Fact (1 ≤ (3 : ℝ≥0∞))]
    (D₀ : AnalyticDiagram (-X₀.orientation)) (D : AnalyticDiagram (-X.orientation))
    (s : Manifold.VectorFieldClass (𝓡 3) X₀.carrier) :
    D₀.HoldsForGenericPath fun J₀ => D.HoldsForGenericPath fun J =>
      ∀ σ : TurnedTwoHandleTriple h D₀ J₀ D J, ∃ m, σ.IsMap (D₀.spinGenerators s) univ m ∧
        (HasNonzeroProduct (triple σ.toTripleData (pos_of_turnedTwoHandle σ)) 0 1 2
          (D₀.spinGenerators s) → ∀ g, IsPlusGenerator J₀ (D₀.spinGenerators s) g → m g ≠ 0) := by
  by_cases hd : 0 < D₀.genus + 1 - 1
  · refine AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_isRegular D₀ hd) fun J₀ hJ₀ => ?_
    by_cases hd' : 0 < D.genus + 1 - 1
    · exact AnalyticDiagram.holdsForGenericPath_mono
        (AnalyticBridge.holdsForGenericPath_isRegular D hd') fun J hJ σ =>
          exists_isMap_turned σ hJ₀ hJ (isClassClosed_spinGenerators hd _)
    · exact holdsForGenericPath_of_forall D fun J σ => absurd (pos_of_turnedTwoHandle' σ) hd'
  · exact holdsForGenericPath_of_forall D₀ fun J₀ => holdsForGenericPath_of_forall D fun J σ =>
      absurd (pos_of_turnedTwoHandle σ) hd

end FurtherProofs.ContactClass

end
