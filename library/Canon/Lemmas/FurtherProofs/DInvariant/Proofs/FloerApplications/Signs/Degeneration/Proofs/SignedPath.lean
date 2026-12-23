import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedPoints
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Proofs.Balanced
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.GenericGoodPaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.SignedSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Marked.Proofs.Continuation

/-!
# The signed count of full pairs and the path

Two regular paths of one choice of data on a diagram with one basepoint are joined by a generic
family.  For every system of orientations for the tamed paths its signed solutions of index zero
balance with the signed discs of the two paths over each class of index one, and the constant is
the only point of exponent zero from a generator to itself, with sign `1` or `-1`.  So the two
paths have one signed count of full pairs.  Two choices of data have a common regular path, so the
count does not depend on the data either.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.signedFull_eq_of_isPath`: two paths of one
  choice of data.
* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.signedFull_eq_of_two_data`: two choices of
  data.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

open FloerAnalysis.Continuation (IsPathJoining IsStraightJoining IsRegularMember)

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

open _root_.FarFloer.Signs _root_.FarFloer.Signs.Degeneration

variable {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The constant families of the data, and the families of a joining, are straight. -/
theorem isStraightJoining_of_family (A : AnalyticData D)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t)) :
    IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K 1 where
  tamed t := isTamedPath_of_isPath (hK t)
  eq_bot t ht := (h.eq_bot t ht).trans (h.eq_bot (-1) le_rfl).symm
  eq_top t ht := (h.eq_top t ht).trans (h.eq_top 1 le_rfl).symm
  contDiffOn := h.contDiffOn
  straightα t _ hz := TorusChart.exists_straightening_lower A.toNearlySymmetricData (hK t) hz
  straightβ t _ hz := TorusChart.exists_straightening_upper A.toNearlySymmetricData (hK t) hz

/-- A diagram with one basepoint has finitely many full pairs at a regular path. -/
theorem finite_fullPairs (hk : D.k = 1) (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular p J) (x : D.Generator) :
    Finite (FullPairs D.lower D.upper J x) := by
  have := D.finite_generator
  obtain ⟨F, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hS := A.squareInputs hp hp' hJ hr hk hw
  have := Fintype.ofFinite (Gen D.lower D.upper)
  have := finite_composite (fun y => hS.finite x y) (fun y => hS.finite y x) (ones l)
  have : Finite {t : Composable D.lower D.upper J x x // IsFull D.lower D.upper (glue t)} :=
    Finite.of_injective (β := {t : Composable D.lower D.upper J x x //
      exponent D.lower D.upper w t.2.1.1.1 + exponent D.lower D.upper w t.2.2.1.1 = ones l})
      (fun t => ⟨t.1, (exponent_glue hS t.1).trans (exponent_of_isFull hS.off t.2)⟩)
      fun s t h => Subtype.ext (congrArg (fun u => u.1) h)
  exact Finite.of_equiv _ (fullPairsEquiv x)

/-- **The signed count does not depend on the path**, among the regular paths of one choice of
data on a diagram with one basepoint. -/
theorem signedFull_eq_of_isPath (hk : D.k = 1) (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    (o : CoherentOrientation
      {J | Orientation.IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
    (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁) (x : D.Generator) :
    signedFull D.lower D.upper o J₀ x = signedFull D.lower D.upper o J₁ x := by
  have := D.finite_generator
  obtain ⟨F, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  obtain ⟨F₀, hF₀⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  have htamed : ∀ L, A.IsPath L → L ∈ {J |
      Orientation.IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
    fun L hL => isTamedPath_of_isPath hL
  have hS := isStraightJoining_of_family A hjoin hK
  have hI := htamed _ (Orientation.scaledPath_zero J₀ ▸
    isPath_scaledPath A hJ₀ (left_mem_Icc.2 zero_le_one) : A.IsPath (Orientation.complexPath D.d _))
  have hS₀ := A.squareInputs hp hp' hJ₀ hr₀ hk hw
  refine signedFull_eq_of_points D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hS₀
    (hasSignedPairs_of_isMinusRegular A hk hp hp' hJ₀ hr₀ htamed o)
    (A.squareInputs hp hp' hJ₁ hr₁ hk hw)
    (hasSignedPairs_of_isMinusRegular A hk hp hp' hJ₁ hr₁ htamed o)
    (ε := fun a b t => memberSign (a := a) (b := b) o K t.1.1 t.2.1)
    (finite_familyPoints hk A hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hw)
    (fun _ _ _ hne i _ hn => nonneg_familyPoints A hK hne (hS₀.off i) hn)
    (fun a v χ hχ => finsum_diskSign_memberSign_eq hk A hp hp' hI hF₀ hS hJ₀ hr₀ (htamed _ hJ₀)
      (fun c hc => htamed _ (isPath_scaledPath A hJ₀ hc)) hJ₁ hr₁ (htamed _ hJ₁)
      (fun c hc => htamed _ (isPath_scaledPath A hJ₁ hc)) hjoin hK hreg hχ) 0 ?_
  obtain ⟨_, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1
    (natCard_familyPoints_zero hk A hp hp' hJ₀ hr₀ hjoin hK hw x)
  have := uniqueOfSubsingleton t
  rw [finsum_unique]
  rcases memberSign_point_eq_one_or (o := o) hI hF₀ hS hjoin hK hp hp' hreg
    (default : {t : Point (familyPoints K) x x // exponent D.lower D.upper w t.1.1 = 0}).1
    with h | h
  all_goals
    rw [h]
    decide

/-- **The signed count does not depend on the data.** -/
theorem signedFull_eq_of_two_data [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1) (A A' : AnalyticData D)
    (o : CoherentOrientation
      {J | Orientation.IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J)
    (hJ' : A'.IsPath J') (hr' : D.IsMinusRegular 3 J') (x : D.Generator) :
    signedFull D.lower D.upper o J x = signedFull D.lower D.upper o J' x := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  refine A.rel_of_two_data A' (fun K => D.IsMinusRegular 3 K)
    (R := fun K K' => signedFull D.lower D.upper o K x = signedFull D.lower D.upper o K' x)
    (fun _ _ _ h h' => h.trans h')
    (fun K K' hK hK' h h' => signedFull_eq_of_isPath hk A hp ENNReal.ofNat_ne_top o hK h hK' h' x)
    (fun K K' hK hK' h h' => signedFull_eq_of_isPath hk A' hp ENNReal.ofNat_ne_top o hK h hK' h' x)
    (fun B _ => ?_) hJ hr hJ' hr'
  obtain ⟨G, hG, hGd, hGP⟩ := DoublyPointed.holdsForGenericPath_isGood
    ⟨D, ⟨0, by omega⟩, hk, D.w ⟨0, by omega⟩⟩ B
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

end FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

end
