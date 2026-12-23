/-
The map of a turned two-handle over the integers reduces to a map modulo two.
-/
import Canon.Lemmas.FloerTheory.Invariance.Differences.Proofs.MatchingData
import Canon.Lemmas.FloerTheory.Invariance.ModTwo.Proofs.SignedCountReduction
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedCounts
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.LiftedMap
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CarriedSigns
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.IntegralCoefficients
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedMap
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Homogeneous
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ReducedTop

/-!
# Reduction of the map of a turned two-handle

The map of a turned two-handle over the integers counts with signs the holomorphic triangles with a
top generator in the middle corner.  At regular structures signed counts reduce to counts modulo
two, and the top generator over the integers to that modulo two.  So the coefficients of the map
reduce to those of a map modulo two.

## Main results

* `FurtherProofs.OpenBook.cast_pairCount`, `FurtherProofs.OpenBook.cast_levelCount`: signed
  counts of discs and of triangles reduce.
* `FurtherProofs.OpenBook.convolve_discCount_self`: signed counts of discs square to zero.
* `FurtherProofs.OpenBook.isTopGenerator_of_isIntegralTopGenerator`: top generators reduce.
* `FurtherProofs.OpenBook.cast_middleCoefficient`: the coefficients of the map reduce.
* `FurtherProofs.OpenBook.isModTwoReduction_of_induces`: so do the values.
-/

open scoped Manifold ContDiff Topology ENNReal Polynomial
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Isotopy
  FloerAnalysis.Isotopy.LensTable FurtherProofs.ContactClass
open FarFloer.ContactIndependence (TriangleOrientation IsIntegralTopGenerator)
open FloerTheory.CorrectionTerm (reduceTwo)

noncomputable section

namespace FurtherProofs.OpenBook

/-- A finite sum of signs is the number of its terms modulo two. -/
theorem cast_finsum_of_sign {α : Type*} [Finite α] {s : α → ℤ} (hs : ∀ a, s a = 1 ∨ s a = -1) :
    ((∑ᶠ a, s a : ℤ) : ZMod 2) = Nat.card α := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Int.cast_sum, Nat.card_eq_fintype_card]
  refine (Finset.sum_congr rfl fun a _ => ?_ : _ = ∑ _ : α, (1 : ZMod 2)).trans (by simp)
  rcases hs a with h | h <;> rw [h] <;> decide

section Counts

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1)
  (m : Fin D.k) (hadm : D.IsAdmissible)

include hp hp' hk hadm

/-- **Signed counts of discs** reduce to counts modulo two. -/
theorem cast_pairCount {P : D.PathOn} (h : Δ.IsRegularPath p i j hij P)
    (o : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))) (x y : D.Generator i j) (n : ℤ) :
    (pairCount Δ hij o P (D.w m) x y n : ZMod 2) = levelCount SymmetricProductSpace.mk
      (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P x.1 y.1 n := by
  have hz := (D.pair i j hij).w_notMem m
  have hfin := Δ.finite_levelDisc hp hp' hk m hadm hij
    (FurtherTheory.FloerNaturality.isGoodPath_of_isRegularPath Δ hp hp' hij (hadm.pair hij) h) x y n
  rw [pairCount_eq_signedDiscs Δ hij hk m hadm hp hp' h o]
  rcases lt_or_ge n 0 with hn | hn
  · have : IsEmpty (DiscLevels.LevelDisc (D.curve i) (D.curve j) (D.w m) P x y n) :=
      ⟨fun t => hn.not_ge (Δ.disc_nonneg_basepoint m hij h.path x y t.1 n t.2)⟩
    exact (congrArg Int.cast (finsum_of_isEmpty _)).trans
      (Int.cast_zero.trans (DiscLevels.count_of_neg x y hn).symm)
  · refine Eq.trans ?_ (DiscLevels.levelCount_eq_natCard (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.transverse i j hij) hz hn hfin).symm
    exact cast_finsum_of_sign fun t => FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc
      (Δ.pairData i j hij) hp hp' (fun _ hK => hK) o h.path t.1.1.2 (fun u hu => h.regular h.path x
        y u (TR.mem_moduliSpace_iff_isDisc.1 hu).1 (GLUA.exists_ne_of_isMaslovIndex
          (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.transverse i j hij) x.2 t.1.1.2
          one_ne_zero hu.2.choose hu.2.choose_spec.1)) t.1.2.2

/-- **Signed counts of triangles** reduce to counts modulo two. -/
theorem cast_levelCount {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
    (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G : Set (D.Generator i j)}
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hmem : K ∈ 𝒦)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (n : ℤ) :
    (τ.levelCount (D.w m) K x y v n : ZMod 2) = triangleLevelCount (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1 y.1 v.1 n := by
  have h := FloerNaturality.hasTriangleAntichain_of_isAdmissible hadm hij hjl hil x y v
  have := FloerTheory.TriangleLevels.finite_levelTriangle_of_antichain Δ hij hjl hil hp hp' hJij hJjl
    hJil hK hk m h n
  rw [levelCount_eq_signedTriangles Δ hij hjl hil hp hp' hJij hJjl hJil hK τ hk m h n,
    MinusTriangle.triangleLevelCount_eq_natCard (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
      fun k => ⟨D.w_notMem_circle' m i k, D.w_notMem_circle' m j k, D.w_notMem_circle' m l k⟩]
  exact cast_finsum_of_sign fun t => FarFloer.Signs.triangleSign_eq_one_or τ
    (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp' hJij hJjl hJil hK
      τ hmem t.1.1.2 t.1.2.2)

end Counts

section Square

open FloerTheory FloerTheory.Differences FlavourLevels

variable {P : PointedDiagram} {A : AnalyticData P}
  {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}

/-- **The signed counts of discs square to zero** at a regular path of analytic data. -/
theorem convolve_discCount_self [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : P.k = 1) (hJ : IsPlusRegular A J)
    (m : Fin P.k) (h : HasDomainAntichain P univ) (o : CoherentOrientation {J | A.IsPath J}
      (torus (range ∘ P.lower)) (torus (range ∘ P.upper))) :
    convolve (discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J)
      (discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J) = 0 := by
  have := P.finite_generator
  obtain ⟨õ, hõ⟩ := exists_tamedExtension o
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hT : ∀ J, A.IsPath J → FloerAnalysis.Orientation.IsTamedPath (torus (range ∘ P.lower))
      (torus (range ∘ P.upper)) J := fun J hJ => FarFloer.Signs.isTamedPath_of_isPath hJ
  have hcount : ∀ (y y' : P.Generator) (n : ℤ),
      discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J y y' n =
        tamedCount õ m J univ ⟨y, mem_univ y⟩ ⟨y', mem_univ y'⟩ n := fun y y' n =>
    (count_eq_weightCount o hJ.1 m y y' n (A.finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top
      hJ.1 hJ.2 hk m hw h (mem_univ y) (mem_univ y') n)).trans (finsum_congr fun t =>
        (FarFloer.Signs.diskSign_eq_of_sign_eq (o := o) (o' := õ) hJ.1 (hT J hJ.1)
          (fun r b hr hb => hõ _ _ r b hJ.1 hr hb) _).symm)
  funext y y' n
  refine (convolve_subtype (S := univ) fun z hz => absurd (mem_univ z) hz).trans ?_
  refine Eq.trans (finsum_congr fun z => Finset.sum_congr rfl fun k _ => ?_)
    (congrFun₃ (convolve_signedDiscs_self_eq_zero A hk hJ.1 m õ hJ.2 hT (S := univ)
      (fun _ _ _ => .rfl) h) ⟨y, mem_univ y⟩ ⟨y', mem_univ y'⟩ n)
  exact congrArg₂ (· * ·) (hcount y z.1 k) (hcount z.1 y' (n - k))

end Square

/-- **Top generators over the integers reduce** to top generators modulo two, for families in
subordinate position. -/
theorem isTopGenerator_of_isIntegralTopGenerator [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ}
    {D : MultiDiagram N} (Δ : MultiAnalyticData D) {j l : Fin N} (hjl : j ≠ l) (hk : D.k = 1)
    (m : Fin D.k) (hadm : D.IsAdmissible)
    (hs : HasSubordinatePosition (D.curve j) (D.curve l) (D.w m) 1) {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 j l hjl P)
    {o : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m)
      (Δ.pairData j l hjl).marked (V := (Δ.pairData j l hjl).nearDiagonal)
      (g := (Δ.pairData j l hjl).metric) o P θ) :
    IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) P (reduceTwo _ θ) := by
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  obtain ⟨θ₂, hθ₂⟩ := (hasTopClass_of_hasSubordinatePosition (E := D.pair j l hjl) hk
    (hadm.pair hjl) m hs).exists_isTopGenerator_of_isRegularPath hk hadm hP
  obtain ⟨t, ht⟩ := exists_isTorsionAt (P := D.pair j l hjl) hk m hθ₂
  obtain ⟨q, π, k₀, em, H, hH⟩ := exists_isOnceCrossed (B := D.pair j l hjl) hk m hs ht
  obtain ⟨T, -, hq, hq', -, -, hch, -⟩ := hH.exists_lensTable hk
  have hne : ∀ c ∉ range Sum.inl, ∀ k, T.quarter c k = none := by
    rintro (c | ⟨⟩) hc <;> [exact absurd ⟨c, rfl⟩ hc; exact hq']
  exact isTopGenerator_reduceTwo (fun x φ μ n hμ hn => by
      simpa using index_eq_lowerCount (D := D.pair j l hjl) (x := x) (y := x) (φ := φ) (μ := μ)
        (n := n) Sum.inl_injective hq hne hk hch m hμ hn)
    (cast_pairCount Δ hjl (by norm_num) ENNReal.ofNat_ne_top hk m hadm hP o)
    (convolve_discCount_self (P := D.pair j l hjl) (A := Δ.pairData j l hjl) hk
      ⟨hP.path, hP.isMinusRegular⟩ m (FlavourLevels.hasDomainAntichain_of_isAdmissible
        (hadm.pair hjl) univ) o)
    hθ hθ₂

section Reduction

variable {G G' : Type*} [Finite G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {c₂ : G → G → ℤ → ZMod 2} {c₂' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ℤ}
  {f₂ : G → G' → ℤ → ZMod 2}

/-- **Maps of hat homology whose coefficients reduce** carry reductions to reductions. -/
theorem isModTwoReduction_of_induces (hf : ∀ x y, (f x y 0 : ZMod 2) = f₂ x y 0)
    {m : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m)
    {m₂ : levelHomology c₂ Flavour.hat.levels →ₗ[(ZMod 2)[X]] levelHomology c₂' Flavour.hat.levels}
    (hm₂ : InducesOnHomology (levelMap f₂ Flavour.hat.levels) m₂)
    {a : levelHomology c Flavour.hat.levels} {g : levelHomology c₂ Flavour.hat.levels}
    (h : IsModTwoReduction a g) : IsModTwoReduction (m a) (m₂ g) := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, rfl⟩ := h
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  obtain rfl : w = ContactCurves.CobordismReduction.mapTwo _ v := hvw
  obtain ⟨hfv, e⟩ := hm.2.2 v hv
  obtain ⟨hfw, e₂⟩ := hm₂.2.2 _ hw
  refine ⟨⟨_, hfv⟩, ⟨_, hfw⟩, e.symm, ?_, e₂.symm⟩
  simp only [LinearEquiv.symm_apply_apply]
  exact (mapTwo_levelMap_hat hf v).symm

end Reduction

open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FarFloer.ContactIndependence (middleCoefficient triangleFamilies)

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (hd : 0 < D₀.genus + 1 - 1)
  (hd' : 0 < D.genus + 1 - 1) (hJ₀ : IsRegular D₀ hd J₀) (hJ : IsRegular D hd' J)
  {o₀ : D₀.Orientations} {G₀ : Set D₀.Generator} {G : Set D.Generator}

include hd' hJ₀ hJ in
/-- **The coefficients** of the map of a turned two-handle reduce. -/
theorem cast_middleCoefficient [Fact (1 ≤ (3 : ℝ≥0∞))] {J₂ : D₀.StructurePath}
    (hQ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    {K : EndomorphismFamily 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct}
    (hK : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) 0 1 2 K)
    {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct)}
    {oβ : CoherentOrientation 𝒥 (torus (range ∘ D₀.upper)) (torus (range ∘ σ.third))}
    {oγ : CoherentOrientation 𝒥' (torus (range ∘ D₀.lower)) (torus (range ∘ σ.third))}
    (τ : TriangleOrientation o₀ oβ oγ J₀ J₂ σ.output
      (triangleFamilies (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third)
        σ.marked σ.nearDiagonal σ.metric J₀ J₂ σ.output) ∅)
    (θ : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ) (x : G₀)
    (y : G) (n : ℤ) :
    (middleCoefficient τ D₀.basepoint K σ.surfaceEquiv.1 θ 1 x.1 y.1.1 n : ZMod 2) =
      σ.coefficient K (reduceTwo _ θ) G₀ G x y n := by
  classical
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨hP, hR⟩ := isRegularPath_turned σ hd hd' hJ₀ hJ
  have : Finite ↥(torus (range ∘ D₀.lower) ∩ torus (range ∘ σ.third)) :=
    ((triple σ.toTripleData hd).pair 0 2 h02).finite_generator
  obtain ⟨-, T, -, hT⟩ := id hK
  have key := fun v q n => cast_levelCount (tripleData σ.toTripleData hd) h01 h12 h02 (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top rfl 0 (isAdmissible_triple σ hd)
    (J := FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) hP hQ hR hK τ ⟨T, hT⟩ x.1 q
    v n
  unfold middleCoefficient TurnedTwoHandleTriple.coefficient
  refine ((Int.castAddHom (ZMod 2)).map_finsum (Set.toFinite _)).trans (finsum_congr fun v => ?_)
  simp only [Int.coe_castAddHom]
  split_ifs
  · rw [TurnedTwoHandleTriple.cornerSum, reduceTwo, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.sum_mapRange_index fun q => zero_mul _]
    simp only [Pi.one_apply, Units.val_one, one_mul, Finsupp.sum, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun q _ => congrArg (_ * ·) (key v q.1 _)
  · exact Int.cast_zero

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
