/-
Homotopic curves on closed surfaces that do not separate are isotopic.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transitivity
import Canon.Bridge.Proofs.Surface.InnerTrivial
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Completion

/-!
# Homotopic curves that do not separate

On a closed oriented surface a curve that is homotopic to a simple closed curve that does not
separate, or to its reverse, is carried to it by an isotopy.  After a diffeomorphism the second
curve is a circle of a necklace.  As long as the first one returns to a circle of the necklace, an
isotopy makes it cross the necklace less often; in the end it runs along the circle.

## Main results

* `InstantonKnot.isConnected_compl_core`: the circles of a necklace do not separate.
* `InstantonKnot.exists_reaches_range_eq_core`: a curve homotopic to a circle of a necklace.
* `InstantonKnot.exists_isSmoothlyIsotopicToId_image_range_eq`: curves that do not separate.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Canon
open Surface (LoopHomotopic)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → F}

omit [T2Space F] in
/-- An isotopy moves a curve within its free homotopy class. -/
theorem loopHomotopic_of_reaches {P : Set F} {β γ : SimpleClosedCurve (𝓡 2) F}
    (h : Necklace.Reaches P β γ) : LoopHomotopic β γ := by
  obtain ⟨g, ⟨G, -, hG, -, -, -, -, h0, h1⟩, hg⟩ := h
  exact ⟨fun q => G (q.1, β q.2), hG.continuous.comp
    (continuous_fst.prodMk (β.contMDiff_toFun.continuous.comp continuous_snd)), fun _ => h0 _,
    fun _ => (h1 _).trans (hg _).symm, fun s t => congrArg (fun x => G (s, x)) (β.periodic t)⟩

/-- A curve with finitely many crossings that is homotopic to a circle of a necklace is carried to
this circle by an isotopy. -/
theorem exists_reaches_range_eq_core [IsManifold (𝓡 2) ∞ F] (N : Necklace F n)
    (hp : IsCoveringMap p) (hsurj : Surjective p) (i : ZMod n) {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.IsPosition (N.cores ∅) β) (h : LoopHomotopic (fun s => N.band i (s, 0)) β) :
    ∃ γ, Necklace.Reaches (N.cores ∅) β γ ∧ γ.range = N.core i := by
  have hmem (x : F) : x ∉ N.cores ∅ := by simp [Necklace.cores]
  induction hk : N.crossingCount (N.cores ∅) β using Nat.strong_induction_on generalizing β with
  | h k ih =>
  subst hk
  by_cases hr : ∃ j m t, N.IsReturn β j m t
  · -- an isotopy removes crossings
    obtain ⟨j, m, t, hr⟩ := hr
    obtain ⟨γ, h1, hγ, hlt⟩ := Necklace.exists_fewer_of_return hβ (fun t ht => absurd ht (hmem _))
      hr (.inl (hmem _))
    obtain ⟨δ, h2, hδ⟩ := ih _ hlt hγ (h.trans (loopHomotopic_of_reaches h1)) rfl
    exact ⟨δ, h1.trans h2, hδ⟩
  · -- the homotopy is lifted to the covering
    obtain ⟨C, d, hC, hpC, hd, hpd, hCd⟩ := N.exists_line hp hsurj i
    obtain ⟨H, hH, hH0, hH1, hHp⟩ := h
    let L := hp.liftHomotopy ⟨fun q : I × ℝ => H (q.1, q.2), by fun_prop⟩ ⟨C, hC⟩ fun s =>
      (hH0 s).trans (hpC s).symm
    have hL : ∀ q : I × ℝ, p (L q) = H (q.1, q.2) := congrFun (hp.liftHomotopy_lifts _ _ _)
    have hL0 : ∀ s, L (0, s) = C s := hp.liftHomotopy_zero _ _ _
    have hLd : (fun q : I × ℝ => L (q.1, q.2 + 1)) = fun q => d (L q) :=
      hp.eq_of_comp_eq (by fun_prop) (hd.comp L.continuous)
        (funext fun q => (hL _).trans ((hHp _ _).trans ((hL q).symm.trans (hpd _).symm))) (0, 0)
        ((hL0 _).trans ((hCd 0).trans (congrArg d (hL0 0).symm)))
    -- the curve crosses the necklace like the circle
    obtain ⟨t, ht, ht', hev, hcr⟩ := Necklace.events_of_no_return hp (J := fun _ => False) hC hpC
      (b := fun s => L (1, s)) (by fun_prop) (fun s => (hL _).trans (hH1 s)) hd hpd hCd
      (fun s => congrFun hLd (1, s)) hβ (fun s => by simp [hmem]) (fun s hs => absurd hs (hmem _))
      fun j m t h => absurd ⟨j, m, t, h⟩ hr
    exact Necklace.exists_reaches_core (notMem_empty i) ht ht' hev fun c =>
      .inl ⟨(hcr c).2 id, hmem _⟩

/-- The circles of a necklace do not separate the surface. -/
theorem isConnected_compl_core (N : Necklace F n) (i : ZMod n) : IsConnected (N.core i)ᶜ := by
  -- the quarters
  let ε : Bool → ℝ := fun x => bif x then 1 else -1
  let Q : Bool → Bool → Set F := fun x y =>
    {z | 0 < ε x * N.height (N.plane i) z ∧ 0 < ε y * N.height (!N.plane i) z}
  have hQ x y : IsPreconnected (Q x y) ∧ {z | 0 ≤ ε x * N.height (N.plane i) z ∧
      0 ≤ ε y * N.height (!N.plane i) z} ⊆ closure (Q x y) := by
    obtain ⟨q, h1, h2⟩ : ∃ q, Q x y = N.quarter q ∧ {z | 0 ≤ ε x * N.height (N.plane i) z ∧
        0 ≤ ε y * N.height (!N.plane i) z} = N.closedQuarter q := by
      cases h : N.plane i
      · exact ⟨(x, y), by simp [Q, h, Necklace.quarter, ε], by simp [Necklace.closedQuarter, ε]⟩
      · exact ⟨(y, x), by simp [Q, h, Necklace.quarter, and_comm, ε], by
          simp [Necklace.closedQuarter, and_comm, ε]⟩
    have hd : IsDiscModel (N.model q) (N.quarter q) (N.closedQuarter q) := N.isDiscModel q
    have hc := closure_ball (0 : ℂ) one_ne_zero
    rw [h1, h2, ← hd.image_ball, ← hd.image_closedBall, ← hc]
    exact ⟨(convex_ball _ _).isPreconnected.image _
      (hd.continuousOn.mono Metric.ball_subset_closedBall), (hc ▸ hd.continuousOn).image_closure⟩
  -- fibres of the bands of the next two circles join them
  have hε x : Real.sin (2 * Real.pi * (ε x / 4)) = ε x := by
    rw [show 2 * Real.pi * (ε x / 4) = ε x * (Real.pi / 2) by ring]
    cases x <;> simp [ε]
  have hs {a : ℝ} {x} (h : SignType.sign a = SignType.sign (ε x)) : 0 < ε x * a := by
    cases x <;> simpa [ε, sign_eq_one_iff, sign_eq_neg_one_iff] using h
  have hL j x : IsPreconnected (range fun t => N.band j (ε x / 4, t)) :=
    isPreconnected_range ((N.isAnnularBand j).contMDiff.continuous.comp (by fun_prop))
  have h1 x y : N.band (i + 1) (ε x / 4, ε y) ∈ Q x y := by
    have h := N.sign_height_not (i + 1) (ε x / 4) (ε y)
    have h' := N.sign_height (i + 1) (ε x / 4) (ε y)
    rw [N.plane_add_one, hε, Bool.not_not] at h
    rw [N.plane_add_one] at h'
    exact ⟨hs h, hs h'⟩
  have h2 x y : N.band (i + 1 + 1) (ε y / 4, ε x) ∈ Q x y := by
    have h := N.sign_height (i + 1 + 1) (ε y / 4) (ε x)
    have h' := N.sign_height_not (i + 1 + 1) (ε y / 4) (ε x)
    rw [N.plane_add_one, N.plane_add_one, Bool.not_not] at h h'
    rw [hε] at h'
    exact ⟨hs h, hs h'⟩
  have hA y : IsPreconnected (Q true y ∪ (range fun t => N.band (i + 1 + 1) (ε y / 4, t)) ∪
      Q false y) :=
    .union _ (.inr ⟨ε false, rfl⟩) (h2 false y)
      (.union _ (h2 true y) ⟨ε true, rfl⟩ (hQ _ _).1 (hL _ _)) (hQ _ _).1
  have hB := IsPreconnected.union (N.band (i + 1) (ε true / 4, ε false)) (by exact .inr ⟨_, rfl⟩)
    (by exact .inl (.inl (h1 true false))) (.union (N.band (i + 1) (ε true / 4, ε true))
      (by exact .inl (.inl (h1 true true))) (by exact ⟨_, rfl⟩) (hA true) (hL (i + 1) true))
    (hA false)
  -- they avoid the circle
  have hQi x y : Q x y ⊆ (N.core i)ᶜ := fun z hz h => by simpa [N.height_eq_zero h] using hz.1
  have hLi {j} (hj : j ≠ i) x : (range fun t => N.band j (ε x / 4, t)) ⊆ (N.core i)ᶜ := by
    rintro _ ⟨t, rfl⟩ h
    refine absurd (hε x) ?_
    rw [Necklace.sin_two_pi_mul_eq_zero_iff.2]
    · cases x <;> simp [ε]
    · rcases N.mem_band_iff.1 h with ⟨-, h⟩ | ⟨⟨m, hm⟩, -⟩ | ⟨⟨m, hm⟩, -⟩
      exacts [absurd h.symm hj, ⟨m, .inl hm⟩, ⟨m, .inr hm⟩]
  have hj1 : i + 1 ≠ i := fun h => by simpa [h] using N.plane_add_one i
  have hj2 : i + 1 + 1 ≠ i := fun h => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).1 (by
      push_cast
      linear_combination h))
    have := N.four_le
    omega
  refine ⟨⟨_, hQi _ _ (h1 true true)⟩, hB.subset_closure ?_ fun z _ => ?_⟩
  · simp only [union_subset_iff, hQi, hLi hj1, hLi hj2, and_self]
  · obtain ⟨x, hx⟩ : ∃ x, 0 ≤ ε x * N.height (N.plane i) z :=
      (le_total 0 (N.height (N.plane i) z)).elim (fun h => ⟨true, by simpa [ε]⟩)
        fun h => ⟨false, by simpa [ε]⟩
    obtain ⟨y, hy⟩ : ∃ y, 0 ≤ ε y * N.height (!N.plane i) z :=
      (le_total 0 (N.height (!N.plane i) z)).elim (fun h => ⟨true, by simpa [ε]⟩)
        fun h => ⟨false, by simpa [ε]⟩
    refine closure_mono ?_ ((hQ x y).2 ⟨hx, hy⟩)
    intro w hw
    cases x <;> cases y <;> simp only [mem_union, hw, true_or, or_true]

/-- On a surface that is diffeomorphic to one with a necklace, an isotopy carries each curve that is
homotopic to a curve that does not separate, or to its reverse, to this curve. -/
theorem exists_image_range_eq {F S : Type} [TopologicalSpace F] [T2Space F]
    [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {n : ℕ} (N : Necklace F n)
    (o : ManifoldOrientation (𝓡 2) F) (D₀ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {γ β : SimpleClosedCurve (𝓡 2) S}
    (hγ : IsConnected γ.rangeᶜ)
    (h : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic β.toFun fun t => γ (ε * t)) :
    ∃ f : S → S, IsSmoothlyIsotopicToId (𝓡 2) ∅ f ∧ f '' β.range = γ.range := by
  -- the first curve becomes a circle of the necklace
  let c : SimpleClosedCurve (𝓡 2) F := (N.isAnnularBand 0).parallel 0
  obtain ⟨T, hT, hTc⟩ := exists_isTwistGenerated_image_eq o (x := fun _ : Fin 1 => c)
    (y := fun _ => γ.mapDiffeomorph D₀)
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, by
      rw [iUnion_const]; exact isConnected_compl_core N 0⟩
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, by
      rw [iUnion_const, SimpleClosedCurve.range_mapDiffeomorph,
        ← image_compl_eq (f := D₀) D₀.bijective]
      exact hγ.image _ D₀.continuous.continuousOn⟩
  obtain ⟨T', hT', hl, hr⟩ := hT.exists_inverse
  let D : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ F := D₀.trans ⟨⟨T, T', hl, hr⟩, hT.contMDiff, hT'.contMDiff⟩
  have hD : (γ.mapDiffeomorph D).range = c.range := by
    rw [← hTc 0, SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph,
      ← image_comp]
    rfl
  obtain ⟨u, hu, huc⟩ := SimpleClosedCurve.exists_eq_reparam hD.ge
  -- the other curve, with a new parameter, is homotopic to the circle
  obtain ⟨ε, hε, H, hH, hH0, hH1, hHp⟩ := h
  obtain ⟨β', hβ', hβt⟩ : ∃ β' : SimpleClosedCurve (𝓡 2) S, β'.range = β.range ∧
      ∀ t, β' t = β (ε * t) := by
    rcases hε with rfl | rfl
    · exact ⟨β, rfl, fun t => by rw [one_mul]⟩
    · exact ⟨_, β.range_reparam SimpleClosedCurve.isParameterChange_neg, fun t => by
        rw [neg_one_mul]; rfl⟩
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  have hβc : LoopHomotopic (fun t => N.band 0 (t, 0))
      ((β'.mapDiffeomorph D).reparam u hu).toFun := by
    refine LoopHomotopic.symm ⟨fun p => D (H (p.1, ε * u p.2)), ?_, fun t => ?_, fun t => ?_,
      fun s t => ?_⟩
    · exact D.continuous.comp (hH.comp (by have := hu.contDiff.continuous; fun_prop))
    · exact congrArg D ((hH0 _).trans (hβt _).symm)
    · have h1 : ε * (ε * u t) = u t := by rcases hε with rfl | rfl <;> ring
      exact (congrArg D ((hH1 _).trans (congrArg γ.toFun h1))).trans (congrFun huc t)
    · have h1 : H (s, ε * u (t + 1)) = H (s, ε * u t + ε * d) := by rw [hud, mul_add]
      refine congrArg D (h1.trans ?_)
      have h2 : Periodic (fun t => H (s, t)) 1 := hHp s
      rcases hε with rfl | rfl <;> rcases hd with rfl | rfl
      · simpa using h2 (1 * u t)
      · simpa [sub_eq_add_neg] using h2.sub_eq (1 * u t)
      · simpa [sub_eq_add_neg] using h2.sub_eq (-1 * u t)
      · simpa using h2 (-1 * u t)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hsurj, _, _⟩ := exists_simplyConnected_covering (X := F) fun x =>
    let ⟨W, hW, h⟩ := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) F x
    ⟨W, hW, fun a l hl => h l (.refl a) (fun t => hl ⟨t, rfl⟩) fun t => l.source ▸ hl ⟨0, rfl⟩⟩
  obtain ⟨β₁, h1, hpos⟩ := N.exists_reaches_isPosition o (S := ∅)
    (β := (β'.mapDiffeomorph D).reparam u hu) fun t ht => by simp at ht
  obtain ⟨β₂, h2, hf⟩ := exists_reaches_range_eq_core N hp hsurj 0 hpos
    (hβc.trans (loopHomotopic_of_reaches h1))
  obtain ⟨f, ⟨K, K', hK, hK', hKl, hKr, -, hK0, hK1⟩, hfβ⟩ := h1.trans h2
  have hD' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun q : ℝ × S => (q.1, D q.2) :=
    contMDiff_fst.prodMk (D.contMDiff.comp contMDiff_snd)
  refine ⟨fun x => D.symm (f (D x)), ⟨fun q => D.symm (K (q.1, D q.2)),
    fun q => D.symm (K' (q.1, D q.2)), D.symm.contMDiff.comp (hK.comp hD'),
    D.symm.contMDiff.comp (hK'.comp hD'), fun t x => ?_, fun t x => ?_, fun t x hx => hx.elim,
    fun x => ?_, fun x => by simp only [hK1]⟩, ?_⟩
  iterate 3 simp only [D.apply_symm_apply, hKl, hKr, hK0, D.symm_apply_apply]
  replace hf : f '' (D '' β.range) = D '' γ.range := by
    rw [← hβ', ← SimpleClosedCurve.range_mapDiffeomorph, ← SimpleClosedCurve.range_mapDiffeomorph,
      hD, ← (β'.mapDiffeomorph D).range_reparam hu]
    exact (range_comp f _).symm.trans ((congrArg range (funext hfβ)).symm.trans hf)
  calc (fun x => D.symm (f (D x))) '' β.range = D.symm '' (f '' (D '' β.range)) := by
        simp only [image_image]
    _ = γ.range := by simp only [hf, image_image, D.symm_apply_apply, image_id']

/-- On a closed oriented surface a curve that does not separate is the image, under an isotopy, of
every curve that is homotopic to it or to its reverse. -/
theorem exists_isSmoothlyIsotopicToId_image_range_eq (S : ClosedOrientedManifold 2) {g : ℕ}
    (hg : 1 ≤ g) (hS : IsSurfaceOfType g 0 S.carrier)
    {γ β : SimpleClosedCurve (𝓡 2) S.carrier} (hγ : IsConnected γ.rangeᶜ)
    (h : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic β.toFun fun t => γ (ε * t)) :
    ∃ f : S.carrier → S.carrier, IsSmoothlyIsotopicToId (𝓡 2) ∅ f ∧ f '' β.range = γ.range :=
  have : ConnectedSpace (HandlebodyProfile.Surface g) :=
    (StandardSurface.isSurfaceOfType g).connectedSpace
  let ⟨D₀, _⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hS
  let ⟨N⟩ := StandardSurface.exists_necklace hg
  exists_image_range_eq N (StandardCollar.orientation g) D₀ hγ h

end FurtherProofs.InstantonKnot
