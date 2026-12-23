/-
Products of families of circles and one more handle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.CarriedProducts
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.NeckPairings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CarriedModels
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.DiscTranslations
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovedDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.QuietData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThinMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedSurface
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinAdmissible
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinNecks
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelAdmissible

/-!
# Products and one more handle

An admissible triple of families of circles is stabilised at a small disc in the region of the
basepoint: the lower circle of the torus for the first family, the upper circle for the second one
and a nearby copy of it for the third one.  The stabilised triple has a product of classes that is
not zero exactly when the given triple has one.

## Main results

* `FurtherProofs.ContactClass.exists_hasNonzeroProduct_model_iff`: the statement.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open FloerTheory.AbsoluteGrading (isPreconnected_coord_source)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Quiet data for a disc** that lies in a larger one. -/
theorem exists_isQuiet {n : ℕ} {D : MultiDiagram n} {L M : MultiPlace D}
    (hM : IsShrunkCoordinate M.coord L.coord (1 / 2)) : ∃ Δ : MultiAnalyticData D,
      ∀ i j (hij : i ≠ j), (M.pair hij).IsQuiet (Δ.pairData i j hij) := by
  obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  have h01 := zero_ne_one_index D
  let i₀ : Fin n := ⟨0, zero_lt_two.trans_le D.two_le⟩
  have hfin : Δ.marked.Finite := (hJ i₀ i₀).1.1
  have hoff : ∀ i k t, D.curve i k t ∉ Δ.marked ∪ (L.pair h01).closedDisc := by
    rintro i k t (hx | hx)
    · exact disjoint_left.1 (hJ i i).1.2.1 hx (mem_iUnion.2 ⟨k, .inl ⟨t, rfl⟩⟩)
    · exact disjoint_left.1 L.disjoint ((L.pair h01).closedDisc_subset hx)
        (.inl (mem_iUnion₂.2 ⟨i, k, t, rfl⟩))
  obtain ⟨Δ', -, -, -, hΔ⟩ := exists_data_between D (hJ i₀ i₀).1.2.2.2.2.2.2 hfin Δ.w_mem
    Δ.meetsEveryRegion (hfin.isClosed.union (L.pair h01).isClosed_closedDisc) subset_union_left hoff
    isOpen_univ (subset_univ _) fun _ _ => mem_univ _
  exact ⟨Δ', fun i j hij x ⟨a, ha, haM⟩ => hΔ x ⟨a, ha, .inr
    (NeckPlace.source_subset_closedDisc (M := L.pair h01) (N := M.pair h01) hM haM)⟩⟩

/-- Multi-diagrams that are carried to admissible ones are admissible. -/
theorem isAdmissible_of_isCarriedMulti {n n₁ : ℕ} {M : MultiDiagram n} {M₁ : MultiDiagram n₁}
    {ι : Fin n → Fin n₁} (hι : Injective ι) {Φ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M₁.Surface}
    (hΦ : IsOrientationPreservingOn Φ univ) (h : IsCarriedMulti M M₁ ι Φ) (h₁ : M₁.IsAdmissible) :
    M.IsAdmissible := by
  refine isAdmissible_of_marked ⟨M₁.Surface, Φ, hΦ⟩ ?_
  have hU : ∀ i, (⋃ k, range (Φ ∘ M.curve i k)) = ⋃ k, range (M₁.curve (ι i) k) := fun i => by
    rw [← sUnion_range, h.curve i, sUnion_range]
    rfl
  have hall : (⋃ i, ⋃ k, range (Φ ∘ M.curve i k)) = ⋃ i, ⋃ k, range (M₁.curve i k) :=
    (iUnion_congr hU).trans (h.surjective.iUnion_comp fun i => ⋃ k, range (M₁.curve i k))
  have hw : range (Φ ∘ M.w) = range M₁.w := by
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨Fin.cast (h.one.trans h.one'.symm) m, (h.w m _).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨Fin.cast (h.one'.trans h.one.symm) m, h.w _ m⟩
  intro φ hφ hne
  have hper : M₁.IsMultiPeriodicDomain φ := fun i₁ => by
    obtain ⟨i, rfl⟩ := h.surjective i₁
    have hrest : (⋃ j ∈ {j | j ≠ i}, ⋃ k, range (Φ ∘ M.curve j k)) =
        ⋃ j ∈ {j | j ≠ ι i}, ⋃ k, range (M₁.curve j k) := by
      ext x
      simp only [mem_iUnion₂, mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, hx⟩
        exact ⟨ι j, hι.ne hj, hU j ▸ hx⟩
      · rintro ⟨j₁, hj, hx⟩
        obtain ⟨j, rfl⟩ := h.surjective j₁
        exact ⟨j, fun e => hj (congrArg ι e), (hU j).symm ▸ hx⟩
    have h1 := hφ i
    change Manifold3.IsPeriodicDomain univ (⋃ k, range (Φ ∘ M.curve i k))
      (⋃ j ∈ {j | j ≠ i}, ⋃ k, range (Φ ∘ M.curve j k)) (range (Φ ∘ M.w)) φ at h1
    rwa [hU, hrest, hw] at h1
  exact hall ▸ h₁ φ hper (hall ▸ hne)

/-- The points to which those of `s` are carried. -/
theorem setOf_carries_eq_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d d' : ℕ}
    {A : Set (SymmetricProductSpace X d)} {B : Set (SymmetricProductSpace Y d')} {Φ : X → Y}
    (e : A ≃ B) (he : ∀ x, Carries Φ x.1 (e x).1) (s : Set A) :
    {y : B | ∃ x ∈ s, Carries Φ x.1 y.1} = e '' s := by
  ext y
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, Subtype.ext ((he x).unique hy)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, he x⟩

/-- **Products and one more handle** near the basepoint. -/
theorem exists_hasNonzeroProduct_model_iff [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3}
    (hk : D.k = 1) (hD : D.IsAdmissible) {L M N : MultiPlace D}
    (hM : IsShrunkCoordinate M.coord L.coord (1 / 2))
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) {c : BoundaryCoordinates D.Surface 1}
    (hc : IsShrunkCoordinate c N.coord (1 / 2))
    (hw : ∀ m, D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (N.coord.point 0)) :
    ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hδ : IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper]),
      IsTorusMotion σ ∧ (N.model hc hδ).IsAdmissible ∧
      ∀ S S', IsClassClosed (D.pair 0 1 (by decide)) S →
        IsClassClosed ((N.model hc hδ).pair 0 1 (by decide)) S' →
        AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ S S' →
        (HasNonzeroProduct D 0 1 2 S ↔ HasNonzeroProduct (N.model hc hδ) 0 1 2 S') := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have he : Injective ![(1 : Fin 3), 2, 0] := by decide
  obtain ⟨Δ, hΔ⟩ := exists_isQuiet hM
  let Z : MarkedSurface D.Surface := .refl D.Surface
  have hZ : (M.pair h01).IsKeptBy Z := NeckPlace.isKeptBy_refl
  let E := turnedTriple (markedMulti D Z)
  let ΔE : MultiAnalyticData E := (markedMultiData Z Δ).face _ he D.two_le
  obtain ⟨P, hP⟩ := exists_regularPath ΔE (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨Q, hQ⟩ := exists_regularPath ΔE (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨J, K, F, hJP, hJQ, hF, key⟩ := exists_finite_thinNecks (D := E) (V := fun _ _ => ∅)
    (N := 0) ΔE hk (fun x hx => absurd hx (notMem_empty x))
    (fun i j hij x hx => absurd hx (notMem_empty x)) hP hQ
  obtain ⟨φ, -, -, hid, hev, hor⟩ := exists_discTranslation M.coord M.target
  obtain ⟨p, ⟨hp1, hpF⟩, hp⟩ :=
    ((eventually_centre_notMem M Z hF).and (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hτ : IsDiscTranslation M.coord p (φ p) := ⟨hor p, hid p, hp⟩
  obtain ⟨N', hp', hsrc, hN'⟩ := exists_movedPlace hN hZ hp1
  obtain ⟨T, S, r, hT, hr, hSp, hS⟩ := key N'.turn.coord ⟨N'.turn.target, N'.turn.disjoint,
    isQuiet_moved (hΔ 0 1 h01) hsrc⟩ (hp' ▸ hpF)
  obtain ⟨B, C, O, hev'⟩ := hS S
  obtain ⟨ρ, hev'⟩ := hev'.exists
  obtain ⟨t, hρ, χ, c', hc', hdis', β, Δ', J', K', Θ, hneck, -, -⟩ := hev'.exists
  let N₁ : MultiPlace E := ⟨S.coord, S.target, S.disjoint⟩
  have hl : t ^ 20 ≤ 1 / 2 :=
    (pow_le_of_le_one hneck.pos.le (by linarith [hneck.lt_half]) (by norm_num)).trans
      hneck.lt_half.le
  obtain ⟨σ, ρ', hσ, hδ, -, hρ', h0, h1, h2⟩ := exists_upperMotion hT
  have hfix : ∀ x ∈ circleUnion D ∪ range D.w, φ p x = x := fun x hx =>
    hτ.eq_self x (.inl fun h => disjoint_left.1 M.disjoint h hx)
  obtain ⟨Φ, hΦ, hold, hnew, -⟩ := exists_turnedSurface N hc hδ hτ.1 hfix (hN' _ hτ)
    (N₁ := N₁.unturn) hr hneck.shrunk hl hρ'
  have hρδ : ∀ i, ρ' '' range ((![torusLower, torusUpper, σ ∘ torusUpper] :
      Fin 3 → Circle → AngleTorus) i) = range (T.circle (![2, 0, 1] i)) := fun i => by
    fin_cases i
    exacts [h2, h0, h1]
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  have hcar : IsCarriedMulti D E ![2, 0, 1] Z.map :=
    ⟨by decide, rfl, hk, hk, fun i => by fin_cases i <;> rfl, fun m m' => congrArg (Z.map ∘ D.w)
      (Subsingleton.elim m m')⟩
  have hcar' := hcar.model (hc := hc.target) (hc' := hc')
    (hdis := disjoint_source_of_shrunk hc N.disjoint) (hdis' := hdis') (hδ := hδ)
    (hδ' := T.isTorusSystem) hold hnew hρδ
  have hE : E.IsAdmissible := isAdmissible_face (isAdmissible_markedMulti hD Z) he D.two_le
  have hE' : (modelMultiDiagram E c' hc' hdis' T.isTorusSystem).IsAdmissible := by
    obtain ⟨h, R, q, hh, hh', hq, rfl⟩ := hT.exists_eq
    exact isAdmissible_modelMultiDiagram hc' hdis' _ hE (isAdmissible_thinDiagram hh hh' hq)
  have hM' := isAdmissible_of_isCarriedMulti (by decide) hΦ hcar' hE'
  refine ⟨σ, hδ, hσ, hM', fun s s' hs hs' hss => ?_⟩
  obtain ⟨-, e, he, -⟩ := hcar'.exists_data hΦ Δ'
  have hs₁ : {y | ∃ x ∈ s, Carries Z.map x.1 y.1} = markedPoint D Z 0 1 '' s :=
    setOf_carries_eq_image _ (carries_markedPoint Z) s
  refine (hasNonzeroProduct_iff_of_isCarriedMulti (M₁ := E) (ι := ![2, 0, 1]) (by decide)
    Z.isOrientationPreservingOn hcar hD (by decide) (by decide) (by decide) hs).symm.trans
      (Iff.trans (hasNonzeroProduct_neck_iff hneck hT hk hρ (fun m => ?_) hE hE' ?_ ?_).symm
        (hasNonzeroProduct_iff_of_isCarriedMulti (l := 2) (by decide) hΦ hcar' hM' (by decide)
          (by decide) (by decide) hs'))
  · have hp₀ : (M.coord.coord 0).symm p ∈ (M.coord.coord 0).source :=
      (M.coord.coord 0).map_target (M.target ▸ mem_ball_zero_iff.2 (by linarith))
    have hsub := (isPreconnected_coord_source M.target).subset_connectedComponentIn hp₀
      fun x hx h => disjoint_left.1 M.disjoint hx (.inl h)
    have h : D.w m ∈ connectedComponentIn (circleUnion D)ᶜ ((M.coord.coord 0).symm p) :=
      (connectedComponentIn_eq (hsub ((hN.mem_source _).1 (N.coord.point_mem 0)).1)).symm ▸ hw m
    rw [hSp.trans hp', circleUnion_turnedTriple]
    exact h
  · have hmem : ∀ i p, ρ' p ∈ range (T.circle (![2, 0, 1] i)) → p ∈ range ((![torusLower,
        torusUpper, σ ∘ torusUpper] : Fin 3 → Circle → AngleTorus) i) := fun i p hp =>
      ρ'.injective.mem_set_image.1 (hρδ i ▸ hp)
    have h : AreAbove (D := E) (i := 2) (j := 0) hc' hdis' T.isTorusSystem
        (markedPoint D Z 0 1 '' s) (e 0 1 '' s') :=
      AreAbove.carried (D' := E) (i' := 2) (j' := 0) hss (markedPoint D Z 0 1) (e 0 1)
        (ρ := ρ'.toEquiv) (fun p hp => ⟨hmem 0 p hp.1, hmem 1 p hp.2⟩) fun x p hp hp' =>
          Subtype.ext ((he 0 1 _).unique (carries_overGenerator (D' := E) (i' := 2) (j' := 0)
            (y := markedPoint D Z 0 1 x) hold hnew (carries_markedPoint Z x) hp hp'))
    exact (setOf_carries_eq_image _ (he 0 1) s').symm ▸ hs₁.symm ▸ h
  · exact hs₁.symm ▸ isClassClosed_image_markedPoint hs Z

end FurtherProofs.ContactClass

end
