/-
The stages of two diagrams with one basepoint lead by moves which keep it to a common stage.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStagesMoved
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramSide
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Stages.CommonStage

/-!
# A common stage at a point

Two Heegaard diagrams of a connected three-manifold with their basepoints at one point `w` are
diagrams of small unknots through `w` in one chart about `w`.  From two stages at an unknot moves
forwards lead to a common stage.  The isotopies among them keep the unknot, so they move `w`
inside the chart, where translations bring it back.

## Main results

* `FurtherProofs.KuperbergFramed.exists_common_ofDiagram`: from the stages of two diagrams at `w`
  moves forwards which keep `w` lead to one stage.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.MOV.Stage HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M} {L : Set M.carrier}
  {p w : M.carrier}

/-- Moves of one family of circles keep the point. -/
theorem IsFamilyStep.isAtPoint (h : IsFamilyStep A B) (hA : A.IsAtPoint p) : B.IsAtPoint p := by
  obtain ⟨-, e, he, hw, -⟩ := h
  rwa [IsAtPoint, ← hw, ← image_comp, he]

/-- Moves forwards which keep the point of a stage lead to stages at this point. -/
theorem isAtPoint_of_reflTransGen (h : Relation.ReflTransGen (IsForwardStep {w}) A B)
    (hA : A.IsAtPoint w) : B.IsAtPoint w := by
  induction h with
  | refl => exact hA
  | tail _ hs ih =>
    rcases hs with h | h | h
    exacts [h.isAtPoint ih, h.isAtPoint ih, h.isAtPoint_iff.2 ih]

/-- Moves of one family of circles are carried along by a diffeomorphism. -/
theorem IsFamilyStep.moved {F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier} (h : IsFamilyStep A B)
    (hF : Canon.IsOrientationPreserving M.orientation M.orientation F) :
    IsFamilyStep (A.moved F hF) (B.moved F hF) := by
  obtain ⟨hs, e, he, hrest⟩ := h
  exact ⟨congrArg (F '' ·) hs, e, congrArg (F ∘ ·) he, hrest⟩

variable {χ : EuclideanSpace ℝ (Fin 3) → M.carrier} {R : ℝ}
  {T : EuclideanSpace ℝ (Fin 3) → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- The translation which takes the centre of the chart to itself moves no stage. -/
theorem moved_centre (hinj : Injective χ)
    (hT : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
      fun p : EuclideanSpace ℝ (Fin 3) × M.carrier => T p.1 p.2)
    (hT0 : ∀ x, T 0 x = x) (A : Stage M) :
    A.moved _ (isSmoothlyIsotopicRefl_translation hT hT0 (-invFun χ (χ 0))).2 = A :=
  moved_eq_self _ fun x => by rw [leftInverse_invFun hinj, neg_zero, hT0]

/-- **Moves forwards which keep a set in a chart become moves which keep the centre**, when every
stage is carried by the translation of the chart which takes its basepoint to the centre. -/
theorem exists_reflTransGen_moved (h : Relation.ReflTransGen (IsForwardStep L) A B)
    (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ) (hinj : Injective χ)
    (hT : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
      fun p : EuclideanSpace ℝ (Fin 3) × M.carrier => T p.1 p.2)
    (hT0 : ∀ x, T 0 x = x)
    (hTR : ∀ v, ‖v‖ ≤ R → ∀ q, ‖q‖ ≤ R → T v (χ q) = χ (q + v))
    (hL : L ⊆ χ '' closedBall 0 R) (hL0 : χ 0 ∈ L) (hA : A.IsAtPoint (χ 0)) :
    ∃ q ∈ L, B.IsAtPoint q ∧ Relation.ReflTransGen (IsForwardStep {χ 0}) A
      (B.moved _ (isSmoothlyIsotopicRefl_translation hT hT0 (-invFun χ q)).2) := by
  induction h with
  | refl => exact ⟨χ 0, hL0, hA, by rw [moved_centre hinj hT hT0]⟩
  | tail _ hs ih =>
    obtain ⟨p, hp, hX, hj⟩ := ih
    rcases hs with hc | hc | hc
    · obtain ⟨q, hq, hY⟩ := hc.exists_isAtPoint hX hp
      exact ⟨q, hq, hY, hj.tail (.inl (hc.moved hχ hinj hT hTR hL hX hp hY _ _))⟩
    · exact ⟨p, hp, hc.isAtPoint hX, hj.tail (.inr (.inl (hc.moved _)))⟩
    · exact ⟨p, hp, hc.isAtPoint_iff.2 hX, hj.tail (.inr (.inr (hc.moved _)))⟩

variable {D D' : PointedDiagram} {H₁ H₂ H₁' H₂' : Set M.carrier} {ι : D.Surface → M.carrier}
  {ι' : D'.Surface → M.carrier}

/-- **From two diagrams with one basepoint moves forwards lead to one stage.**  The stages of two
diagrams of a connected manifold with their basepoints at `w` lead to a common one by isotopies
of the manifold which keep `w`, moves of one family of circles off `w`, and stabilisations off
`w`. -/
theorem exists_common_ofDiagram [ConnectedSpace M.carrier] (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram
      (_root_.Manifold.Orientation.ofOther M.orientation) D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hk' : D'.k = 1)
    (hD' : HeegaardFloer.IsComplexHeegaardDiagram
      (_root_.Manifold.Orientation.ofOther M.orientation) D'.genus D'.k H₁' H₂'
      (fun i => ι' ∘ D'.lower (Fin.cast D'.genus_add_k_sub_one i))
      (fun i => ι' ∘ D'.upper (Fin.cast D'.genus_add_k_sub_one i)) (ι' ∘ D'.w) ι')
    (hw : ∀ i, ι (D.w i) = w) (hw' : ∀ i, ι' (D'.w i) = w) :
    ∃ E, Relation.ReflTransGen (IsForwardStep {w}) (ofDiagram hk hD) E ∧
      Relation.ReflTransGen (IsForwardStep {w}) (ofDiagram hk' hD') E := by
  have hi : ∀ {k : ℕ}, k = 1 → Nonempty (Fin k) := fun h => ⟨⟨0, h ▸ one_pos⟩⟩
  obtain ⟨i₀⟩ := hi hk
  obtain ⟨i₀'⟩ := hi hk'
  -- the chart about the point, and the two small unknots in it
  obtain ⟨χ, hχ, hχinj, -, -, -, hχ0, -⟩ :=
    exists_isKnotDiagram_smallUnknot_within hk hD fun _ => Filter.univ_mem
  obtain rfl : χ 0 = w := (hχ0 i₀).trans (hw i₀)
  set U := χ '' ball 0 1
  have hU : IsOpen U := hχ.isOpenMap _ isOpen_ball
  have hUc : IsPreconnected U :=
    (convex_ball _ _).isPreconnected.image _ hχ.contMDiff.continuous.continuousOn
  have hN : U ∈ 𝓝 (χ 0) := hU.mem_nhds (mem_image_of_mem χ (mem_ball_self one_pos))
  obtain ⟨ψ, hψ, hinj, z, ho, hψU, hψ0, hK⟩ :=
    exists_isKnotDiagram_smallUnknot_within hk hD (N := U) fun i => by rw [hw i]; exact hN
  obtain ⟨ψ', hψ', hinj', z', ho', hψU', hψ0', hK'⟩ :=
    exists_isKnotDiagram_smallUnknot_within hk' hD' (N := U) fun i => by rw [hw' i]; exact hN
  set K := smallUnknot ψ hψ hinj
  set K' := smallUnknot ψ' hψ' hinj'
  have hrange : ∀ {f : EuclideanSpace ℝ (Fin 3) → M.carrier}
      (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f),
      (smallUnknot f hf hfi).carrier ⊆ range f := fun {f} hf hfi => by
    rw [Knot.Link.carrier_eq_range]
    rintro - ⟨t, rfl⟩
    exact ⟨_, (smallUnknot_apply (hψ := hf) (hinj := hfi) 0 t).symm⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨU, hΨw, hside, hpl⟩ := exists_family_isKnotSide_isKnotPlaced hk hD hK hU
    fun x hx => hψU (hrange hψ hinj (hK.carrier_inter.ge hx).1)
  obtain ⟨Ψ', hΨ', hΨ0', hΨU', hΨw', hside', hpl'⟩ :=
    exists_family_isKnotSide_isKnotPlaced hk' hD' hK' hU
      fun x hx => hψU' (hrange hψ' hinj' (hK'.carrier_inter.ge hx).1)
  obtain ⟨G, hG, hG0, hGU, hG1, hGK⟩ :=
    exists_family_smallUnknot hU hUc hψ' hinj' ho' hψ hinj ho hψU' hψU
  -- the stages at the unknot
  have hgo := isOrientationPreserving_of_family hG hG0
  have hside'' := hside'.map (G 1) hgo
  have hpl'' := hpl'.map (G 1) hgo
  rw [hGK, image_image] at hside'' hpl''
  obtain ⟨T, hT, hT0, hTR⟩ := _root_.Manifold.exists_chartTranslations hχ hχinj 1
  have hkeep : ∀ Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, (∀ x ∉ U, Φ x = x) → Φ '' U = U := by
    refine fun Φ hΦ => subset_antisymm ?_ fun x hx => ?_
    · rintro - ⟨x, hx, rfl⟩
      by_contra h
      exact h ((Φ.injective (hΦ _ h)).symm ▸ hx)
    · obtain ⟨y, rfl⟩ := Φ.surjective x
      exact mem_image_of_mem Φ (by_contra fun h => h (hΦ y h ▸ hx))
  have hat : ∀ {E : PointedDiagram} {e : E.Surface → M.carrier}, E.k = 1 →
      (∀ i, e (E.w i) = χ 0) → e '' range E.w = {χ 0} := fun {E e} hE he => by
    obtain ⟨i⟩ := hi hE
    exact subset_antisymm (by rintro - ⟨-, ⟨j, rfl⟩, rfl⟩; exact he j)
      (singleton_subset_iff.2 ⟨_, mem_range_self i, he i⟩)
  have start : ∀ {A B : Stage M}, IsCarriedKeeping U A B → A.IsAtPoint (χ 0) →
      B.IsAtPoint (χ 0) → Relation.ReflTransGen (IsForwardStep {χ 0}) A B := fun {A B} h hA hB => by
    obtain ⟨q, -, hq, hj⟩ := exists_reflTransGen_moved (.single (.inl h)) hχ hχinj hT hT0 hTR
      (image_mono ball_subset_closedBall) (mem_of_mem_nhds hN) hA
    obtain rfl := hB.eq hq
    rwa [moved_centre hχinj hT hT0] at hj
  have hA : IsCarriedKeeping U (ofDiagram hk hD) (hpl.stage hside.isOpen) :=
    ⟨Ψ, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞, hΨ, hΨ0, fun t => hkeep _ (hΨU t),
      ⟨isOrientationPreservingOn_refl D, rfl, rfl, image_id _⟩, rfl, rfl⟩
  have hA' : IsCarriedKeeping U (ofDiagram hk' hD') (hpl''.stage hside''.isOpen) :=
    ⟨fun t => (Ψ' t).trans (G t), Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞,
      hG.comp (contMDiff_fst.prodMk hΨ'), fun x => (congrArg (G 0) (hΨ0' x)).trans (hG0 x),
      fun t => hkeep _ fun x hx => (congrArg (G t) (hΨU' t x hx)).trans (hGU t x hx),
      ⟨isOrientationPreservingOn_refl D', rfl, rfl, image_id _⟩, rfl, rfl⟩
  have hB : (hpl.stage hside.isOpen).IsAtPoint (χ 0) :=
    hat hk fun i => (hΨw i).trans (hw i)
  have hB' : (hpl''.stage hside''.isOpen).IsAtPoint (χ 0) := hat hk' fun i => by
    show G 1 (Ψ' 1 (ι' (D'.w i))) = χ 0
    rw [hΨw' i, ← hψ0' i, hG1, hψ0 i₀, hw i₀]
  have hKL : range ((smallUnknot ψ hψ hinj).toCircle 0) ⊆ χ '' closedBall 0 1 := by
    rw [Knot.Link.range_toCircle, ← K.carrier_eq_range]
    exact (hrange hψ hinj).trans (hψU.trans (image_mono ball_subset_closedBall))
  have hK0 : χ 0 ∈ range ((smallUnknot ψ hψ hinj).toCircle 0) := by
    refine ⟨Circle.exp 0, ?_⟩
    rw [Knot.Link.toCircle_exp, smallUnknot_apply, show unknotCurve 0 = 0 from ?_, hψ0 i₀, hw i₀]
    ext i
    fin_cases i <;> simp [unknotCurve]
  -- the common stage
  obtain ⟨E, hE, hE'⟩ := exists_common_atKnot (K.isSmoothEmbedding_toCircle 0) hside hside''
    (A := hpl.stage hside.isOpen) (B := hpl''.stage hside''.isOpen) ⟨rfl, _, hpl⟩ ⟨rfl, _, hpl''⟩
  obtain ⟨q, -, hq, hj⟩ := exists_reflTransGen_moved hE hχ hχinj hT hT0 hTR hKL hK0 hB
  obtain ⟨q', -, hq', hj'⟩ := exists_reflTransGen_moved hE' hχ hχinj hT hT0 hTR hKL hK0 hB'
  obtain rfl := hq.eq hq'
  exact ⟨_, (start hA (hat hk hw) hB).trans hj, (start hA' (hat hk' hw') hB').trans hj'⟩

end FurtherProofs.KuperbergFramed

end
