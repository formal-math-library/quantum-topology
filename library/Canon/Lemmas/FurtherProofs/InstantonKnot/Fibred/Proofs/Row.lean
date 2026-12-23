/-
Instanton knot homology detects fibred knots, if it obeys the laws.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.GenusZeroFibre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.FibredClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.Induction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.Knot
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.LineTheory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rows.Fibred
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.TopSummand
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.DualCurves

/-!
# Fibred knots

The summand of instanton knot homology in the degree of the genus is a line if and only if the knot
is fibred.  A fibred knot has a closure that fibres over the circle, with the capped fibre, and
there the summand is a line.  For the other direction the closure by the exterior of a Seifert
surface of least genus serves: instanton homology detects that it fibres, and with it the exterior.

## Main results

* `FurtherProofs.InstantonKnot.isFibred_iff_of_hasSameSummands`
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP Sutured

/-- A surface of genus at least two on which a closed curve is odd is a connected fibre with dual
curves. -/
theorem IsOddSurface.isConnectedFibre {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {w : Set N} {E : N → ℂ} {g : ℕ} (h : IsOddSurface w E g) (hg : 2 ≤ g) :
    IsConnectedFibre E := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, -⟩ := exists_isCollar h.contMDiff h.norm_eq_one
    h.mfderiv_ne_zero (isConnected_iff_connectedSpace.2 h.isOfType.connectedSpace)
  exact hJ.isConnectedFibre h.toIsCircleMap
    (hasDualCurves_of_two_le (h.isOfType.of_homeomorph hJ.nonempty_homeomorph.some.symm) hg)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The summands on a closure along a torus**: the operator of the torus does not matter, and the
capped Seifert surface can be replaced by any map of its class. -/
theorem khi_eq_of_isOddSurface (L : Laws) {D : KnotData K} (hg : D.geometry.closure.genus = 1)
    (h : IsOddSurface D.curve D.geometry.closure.dual 1) {E : D.geometry.Y → ℂ} (hE : IsCircleMap E)
    (hc : SameClassOn univ E D.geometry.cappedDual) (i : ℤ) :
    D.khi i = End.maxGenEigenspace (D.orientations.muOfMap E) ((2 * i : ℤ) : ℂ) ⊓
      End.maxGenEigenspace D.orientations.muPoint 2 := by
  have := connectedSpace_knotClosure D.geometry
  have h1 : D.orientations.muOfMap D.geometry.cappedDual = D.orientations.muOfMap E :=
    (L.isAdditive_mu (A := .ofKnotData D) D.orientations).eq_of_sameClassOn hE
      (isCircleMap_cappedDual D.geometry) hc
  have h2 : End.maxGenEigenspace D.orientations.muPoint 2 ≤
      End.maxGenEigenspace (D.orientations.muOfMap D.geometry.closure.dual) 0 :=
    (IsNull.mk h.toIsCircleMap (.inr h)).maxGenEigenspace_le L (A := .ofKnotData D) D.orientations
  have h3 : 2 * ((D.geometry.closure.genus : ℤ) : ℂ) - 2 = 0 := by rw [hg]; norm_num
  rw [khi_eq]
  show End.maxGenEigenspace (D.orientations.muOfMap D.geometry.closure.dual)
    (2 * ((D.geometry.closure.genus : ℤ) : ℂ) - 2) ⊓ End.maxGenEigenspace D.orientations.muPoint 2 ⊓
      End.maxGenEigenspace (D.orientations.muOfMap D.geometry.cappedDual) (2 * (i : ℂ)) = _
  rw [h3, inf_eq_right.2 h2, h1, inf_comm]
  push_cast
  rfl

/-- The complexity of a closed surface of genus `g + 1`. -/
theorem IsOddSurface.complexity_eq {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {w : Set N} {E : N → ℂ} {g : ℕ}
    (h : IsOddSurface w E (g + 1)) : complexity E = 2 * g := by
  rw [complexity, h.isOfType.eulerCharacteristic_eq_of_compact.2]
  push_cast
  ring

/-- **The top summand of a fibred knot** of positive genus is a line: it is enough that a closure
fibres over the circle with the capped Seifert surface as fibre. -/
theorem finrank_khi_genus_eq_one (L : Laws)
    (hI : ∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)))
    {D₀ : KnotData K} (h₀ : IsOddSurface D₀.curve D₀.geometry.cappedDual (Knot.genus K + 1))
    (hne : D₀.khi (Knot.genus K) ≠ ⊥) (hK : 0 < Knot.genus K) {G : KnotClosure K} {w : Set G.Y}
    {E : G.Y → ℂ} {g : ℕ} (hG : G.closure.genus = 1) (hM : Disjoint w (range G.closure.inclM))
    (h1 : IsOddSurface w G.closure.dual 1) (h2 : IsOddSurface w E (g + 1))
    (hc : SameClassOn univ E G.cappedDual) (hE : ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0) :
    finrank ℂ ↥(D₀.khi (Knot.genus K)) = 1 := by
  have := connectedSpace_knotClosure G
  have hbot {D D' : KnotData K} {i : ℤ} (h : D.khi i = ⊥) : D'.khi i = ⊥ := by
    rw [← Submodule.subsingleton_iff_eq_bot] at h ⊢
    exact (hI D' D i).some.toEquiv.subsingleton
  -- the genus is at most that of the fibre
  have key {a : FloerData G.orientation w} (d : OrientationData a) (i : ℤ) :
      KnotData.khi ⟨G, w, h1.isOddCurve, hM, a, d, _, rfl⟩ i =
        End.maxGenEigenspace (d.muOfMap E) ((2 * i : ℤ) : ℂ) ⊓ End.maxGenEigenspace d.muPoint 2 :=
    khi_eq_of_isOddSurface L (D := ⟨G, w, h1.isOddCurve, hM, a, d, _, rfl⟩) hG h1
      h2.toIsCircleMap hc i
  have hle : Knot.genus K ≤ g := by
    obtain ⟨a, ⟨d⟩⟩ := L.exists_data (h2.marked G.orientation)
    by_contra! h3
    refine hne (hbot (D := ⟨G, w, h1.isOddCurve, hM, a, d, _, rfl⟩) (by_contra fun h4 => ?_))
    obtain ⟨k, hk, hz⟩ := L.exists_eq_two_mul (A := h2.marked G.orientation) h2 d
      fun h5 => h4 ((key d _).trans h5)
    have h5 : (Knot.genus K : ℤ) = k := by
      have h6 : (2 * (Knot.genus K : ℤ) : ℤ) = 2 * k := by exact_mod_cast hz
      omega
    have := (abs_lt.1 hk).2
    push_cast at this
    omega
  -- the summand of the fibre is a line
  obtain ⟨⟨κ, hκ, hκE⟩, hl⟩ := L.exists_isWeight_of_mfderiv_ne_zero G.orientation
    (h2.isConnectedFibre (by omega)) h2.isOdd hE
  rw [h2.complexity_eq] at hκE hl
  obtain ⟨-, _, _, a, d, x, hx0, hx2, hx⟩ := hκ
  let D : KnotData K := ⟨G, w, h1.isOddCurve, hM, a, d, _, rfl⟩
  have h3 : D.khi g ≠ ⊥ := (key d g).symm ▸ (Submodule.ne_bot_iff _).2
    ⟨x, ⟨hκE ▸ hx _ h2.toIsCircleMap, hx2⟩, hx0⟩
  obtain h4 : g = Knot.genus K := hle.antisymm' (by
    by_contra! h5
    exact h3 (hbot (khi_eq_bot L h₀ (lt_abs.2 (.inl (by exact_mod_cast h5))))))
  have : FiniteDimensional ℂ d.homology :=
    Marked.finiteDimensional_homology (A := h2.marked G.orientation) d
  have h5 : FiniteDimensional ℂ ↥(D.khi g) := FiniteDimensional.finiteDimensional_submodule _
  rw [← (hI D D₀ _).some.finrank_eq, ← h4]
  exact le_antisymm ((key d g).symm ▸ hl _ _ h2 d) (Submodule.one_le_finrank_iff.2 h3)

/-- **Every knot has a closure that shows whether it is fibred.** -/
theorem exists_isVisibleClosure_isFibred
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (G : KnotClosure K) (w : Set G.Y) (E : G.Y → ℂ), IsVisibleClosure G w E (Knot.genus K) ∧
      (IsFibredMap E → Knot.IsFibred K) := by
  obtain ⟨k, F, τ, P, φ, L, T, ψ, hX, hT, ho, hF, hS, hg, hFg, hψ, rfl⟩ :=
    exists_isSurfaceExterior_of_knot K
  exact ⟨mapClosure _ hψ, _, _, (isVisibleClosure_seifertClosure hX hT ho hF hS hg hFg).map hψ,
    fun h => (Knot.isFibred_mapDiffeo_iff L ψ).2 (isFibred_of_closedAngle T hX hT h)⟩

/-- **A knot is fibred if the top summand is a line,** if the genus is positive. -/
theorem isFibred_of_finrank_khi_eq_one (L : Laws) (hD : DualityLaw)
    (hI : ∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)))
    {D₀ : KnotData K} (hK : 0 < Knot.genus K) (h : finrank ℂ ↥(D₀.khi (Knot.genus K)) = 1) :
    Knot.IsFibred K := by
  obtain ⟨G, w, E, hG, hf⟩ := exists_isVisibleClosure_isFibred K
  obtain ⟨a, b, hV⟩ := hG.visible hK _ (L.isLineTheory hD).isInductive
  refine hf ((hV G.orientation w hG.isOddSurface.isOdd).2 ?_)
  rw [hG.isOddSurface.complexity_eq]
  intro θ g hθ _ _ a d
  let D : KnotData K := ⟨G, w, hG.isOddSurface_dual.isOddCurve, hG.disjoint_inclM, a, d, _, rfl⟩
  have h1 := khi_eq_of_isOddSurface L (D := D) hG.genus_eq_one hG.isOddSurface_dual
    hG.isOddSurface.toIsCircleMap hG.sameClassOn (Knot.genus K)
  have h2 := (hI D D₀ (Knot.genus K)).some.finrank_eq
  rw [h1, h] at h2
  exact h2.le

/-- **Instanton knot homology of a trivial knot** lies in degree zero, where it is a line. -/
theorem finrank_khi_genus_eq_one_of_genus_eq_zero (L : Laws)
    (hI : ∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)))
    (hspan : ∀ D : KnotData K, D.knotHomology ≤ ⨆ i, D.khi i)
    {D₀ : KnotData K} (h₀ : IsOddSurface D₀.curve D₀.geometry.cappedDual (Knot.genus K + 1))
    (hK : Knot.genus K = 0) : finrank ℂ ↥(D₀.khi (Knot.genus K)) = 1 := by
  obtain ⟨D, hD⟩ := exists_finrank_suturedHomology_eq_one L hK
  refine (hI D D₀ _).some.finrank_eq.symm.trans (.trans
    (congrArg (fun V : Submodule ℂ D.orientations.homology => finrank ℂ ↥V) ?_) hD)
  refine ((le_iSup _ _).trans (GaugeAnalysis.iSup_khi_le D)).antisymm
    ((hspan D).trans (iSup_le fun i => ?_))
  by_cases hi : i = Knot.genus K
  · rw [hi]
  · have := Submodule.subsingleton_iff_eq_bot.2
      (khi_eq_bot L h₀ (i := i) (by rw [hK] at hi ⊢; exact abs_pos.2 hi))
    exact (Submodule.subsingleton_iff_eq_bot.1
      (hI D D₀ i).some.toEquiv.subsingleton).le.trans bot_le

/-- The highest summand of a fibred knot is a line, if the genus is positive. -/
theorem finrank_khi_genus_eq_one_of_isFibred (L : Laws)
    (hI : ∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)))
    {D₀ : KnotData K} (h₀ : IsOddSurface D₀.curve D₀.geometry.cappedDual (Knot.genus K + 1))
    (hne : D₀.khi (Knot.genus K) ≠ ⊥) (hK : 0 < Knot.genus K) (hf : Knot.IsFibred K) :
    finrank ℂ ↥(D₀.khi (Knot.genus K)) = 1 := by
  obtain ⟨G, w, E, g, hG, hM, h1, h2, hc, hE⟩ := exists_fibred_closure hf
  exact finrank_khi_genus_eq_one L hI h₀ hne hK hG hM h1 h2 hc hE

/-- **Fibred knots** are those whose highest summand of instanton knot homology is a line, if the
closures of the knot have the same summands for the grading by the capped Seifert surface and for
the trivial one. -/
theorem isFibred_iff_of_hasSameSummands (L : Laws) (hD : DualityLaw)
    (hI : ∀ D D' : KnotData K, (Marked.ofKnotData D).HasSameSummands (.ofKnotData D') L ∧
      (Marked.ofKnotData D).ungraded.HasSameSummands (Marked.ofKnotData D').ungraded L) :
    Nonempty (KnotData K) ∧
      (∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i))) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧ iSupIndep D.khi ∧
          (Knot.IsFibred K ↔
            ∃ d : ℤ, finrank ℂ ↥(D.khi d) = 1 ∧ ∀ i : ℤ, d < i → D.khi i = ⊥) := by
  obtain ⟨D₀, h₀⟩ := exists_knotData_genus L K
  have h1 (D D' : KnotData K) (i : ℤ) := nonempty_khi_equiv (hI D D').1 i
  have h2 := suturedHomology_le_iSup_khi_of_hasSameSummands hI
  have hne := khi_genus_ne_bot L h1 h2 h₀
  refine isFibred_iff_of_laws L h1 h2 h₀ hne ?_
  rcases Nat.eq_zero_or_pos (Knot.genus K) with hK | hK
  · exact iff_of_true (FarFloer.FibredDetection.isFibred_of_genus_eq_zero K hK)
      (finrank_khi_genus_eq_one_of_genus_eq_zero L h1 h2 h₀ hK)
  · exact ⟨finrank_khi_genus_eq_one_of_isFibred L h1 h₀ hne hK,
      isFibred_of_finrank_khi_eq_one L hD h1 hK⟩

end FurtherProofs.InstantonKnot

end
