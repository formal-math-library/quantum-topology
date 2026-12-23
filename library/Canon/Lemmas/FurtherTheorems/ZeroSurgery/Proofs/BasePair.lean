/-
Sheets of a filling with one curve in each part of the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.BaseSheet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ConnectedTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CoreSutures
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CountStep
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FillingParts
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MatchedFilling
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.PartClass
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalSheetOffDiscs
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.WideCap

/-!
# Sheets of a filling with one curve in each part of the edge

A class of a piece that vanishes on its one filled suture, without vanishing, extends to the
filling.  If that is taut with onto germs, it has a sheet with one curve in each part of the edge,
off the two discs that the filling adds, and this sheet gives one of the piece.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsBasePair`

## Main results

* `FurtherTheorems.ZeroSurgery.IsBasePair.conj`
* `FurtherTheorems.ZeroSurgery.exists_isBasePair`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}
  {C : ℝ}

/-- A sheet `α` of the filling with one curve in each part of the edge, minus one near the two
discs, and the map `φ₁` on the piece that differs from it by the turn `u₁`, which is zero on the
core. -/
structure IsBasePair (ι : N → M) (P : Piece N) (Q : Piece M) (c : Circle × ℝ → N)
    (f : Bool → ℂ → M) (α : M → ℂ) (φ₁ : N → ℂ) (u₁ : N → ℝ) : Prop where
  isSheet : Q.IsSheet α
  sphereFree : SphereFree (Q.sheet α)
  hasOneCurve : HasOneCurve Q 0 α
  turning : ∀ x ∈ Q.sutures, ((∀ y ∈ connectedComponentIn Q.sutures x, α y ≠ 1) →
      ∀ y ∈ connectedComponentIn Q.sutures x, α y = -1) ∧
    ∃ (h : connectedComponentIn Q.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
      ∀ t, (Circle.exp (θ t) : ℂ) = α (h.symm (Circle.exp t))
  cap : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ᶠ x in 𝓝 (f b w), α x = -1
  continuousOn : ContinuousOn u₁ P.side
  eq_zero : ∀ y ∈ coreEdge P c, u₁ y = 0
  apply_eq : ∀ x ∈ P.side, φ₁ x = α (ι x) * (Circle.exp (2 * π * u₁ x) : ℂ)
  eqOn_edge : EqOn φ₁ (edgeMap ι c α) P.edge

variable {α : M → ℂ} {φ₁ : N → ℂ} {u₁ : N → ℝ}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- With a band of width zero the outer parts of the edge are its two parts. -/
theorem outerPart_zero (b : Bool) : outerPart Q 0 b = Q.part b := by
  ext x
  cases b <;> simp [outerPart, Piece.part, Piece.rPlus, Piece.rMinus, Piece.edge, Piece.sideSign]

/-- The conjugates are such a pair. -/
theorem IsBasePair.conj (h : IsBasePair ι P Q c f α φ₁ u₁) :
    IsBasePair ι P Q c f (fun x => starRingEnd ℂ (α x)) (fun y => starRingEnd ℂ (φ₁ y))
      fun y => -u₁ y where
  isSheet := h.isSheet.conj
  sphereFree := by
    convert h.sphereFree using 1
    ext x
    refine and_congr_right fun _ => ?_
    rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  hasOneCurve := h.hasOneCurve.conj
  turning := turning_conj h.turning
  cap b w hw := (h.cap b w hw).mono fun x hx => by rw [hx]; simp
  continuousOn := h.continuousOn.neg
  eq_zero y hy := by rw [h.eq_zero y hy, neg_zero]
  apply_eq y hy := by
    rw [h.apply_eq y hy, map_mul, mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]
  eqOn_edge y hy := by
    simp only [h.eqOn_edge hy, edgeMap]
    split_ifs <;> simp

variable [T2Space N] [T2Space M] [CompactSpace N] [CompactSpace M] [IsManifold (𝓡 3) ∞ N]
  [IsManifold (𝓡 3) ∞ M]

omit [CompactSpace N] in
/-- A class off the filled suture gives one of the filling that is not zero on `R₊`. -/
theorem exists_class_filling (hQ : IsFilling ι γ P Q) (hG : IsGermOnto Q.height Q.sign)
    (hoff : HasClassOffFilled P) :
    ∃ β : M → Circle, ContinuousOn β Q.side ∧ ¬ HasLiftOn β Q.rPlus := by
  obtain ⟨g, hg, hgf, hgs⟩ := hoff
  obtain ⟨β, hβ, hβg⟩ := hQ.exists_extension hg hgf
  refine ⟨β, hβ, fun hl => hgs ?_⟩
  obtain ⟨θ, hθ, hθβ⟩ :=
    hasLiftOn_side_of_isGroupoidOnto (isGroupoidOnto_parts_of_isGermOnto Q hG).2 hβ hl
  have hι (x) (hx : x ∈ P.side) : ι x ∈ Q.side := hQ.subset (mem_image_of_mem ι hx)
  exact ⟨θ ∘ ι, hθ.comp (continuousOn_injOn_side hQ).1 hι, fun x hx =>
    (hθβ _ (hι x hx)).trans (hβg x hx)⟩

/-- **Vertical sheets.** -/
theorem exists_isBasePair (oM : ManifoldOrientation (𝓡 3) M) (hQt : Q.IsTaut)
    (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f) (hm : IsMatched ι P Q c f C)
    (hG : IsGermOnto Q.height Q.sign) (hoff : HasClassOffFilled P) :
    ∃ (α : M → ℂ) (φ₁ : N → ℂ) (u₁ : N → ℝ) (δ : ℝ), IsBasePair ι P Q c f α φ₁ u₁ ∧
      Q.IsStraight α δ ∧ P.IsSheet φ₁ ∧ Q.IsTurningOnSutures α ∧
      2 * eulerCharacteristic ↥(Q.sheet α) = (Q.rim α ∩ Q.sutures).ncard := by
  obtain ⟨β, hβ, hβl⟩ := exists_class_filling hQ hG hoff
  obtain ⟨g, hg, hg1, hgt, hgs, hgc, hgl, hgT, hgm⟩ := exists_connectedTurn hQ.filled hβ hβl
  obtain ⟨hιc, hιi⟩ := continuousOn_injOn_side hQ
  choose F hFc hFi hF1 hFs using hc.exists_wideCap hQ
  have hI : Icc (-1 : ℝ) 1 ⊆ Icc (-2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hend (b) : ι (c (1, Piece.sideSign b)) ∈ f b '' closedBall 0 1 := by
    obtain ⟨v, hv, hvz⟩ :=
      (hc.rim_cap b).ge ⟨_, ⟨(1, Piece.sideSign b), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
    exact ⟨v, sphere_subset_closedBall hv, hvz⟩
  have hcs (t) (ht : t ∈ Icc (-1 : ℝ) 1) : c (1, t) ∈ P.side :=
    Piece.edge_subset_side (hc.mapsTo (mk_mem_prod trivial (hI ht)))
  have hcc : ContinuousOn (fun t => ι (c (1, t))) (Icc (-1) 1) :=
    hιc.comp (hc.continuousOn.comp (by fun_prop) fun t ht => mk_mem_prod trivial (hI ht)) hcs
  have hmt : MapsTo (fun t : ℝ => 2 * t - 1) (Icc 0 1) (Icc (-1) 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨α, δ, hα, hs, hαg, hα1, hlp, hlm, hsc, hrp, hrm, ⟨θ, hθ, hθα, hθe⟩, hχ⟩ :=
    exists_verticalSheet (.ofOther oM) hQt hG hQ.filled
      ⟨β, hβ.mono fun x hx => hx.1.ge, hβl⟩ hg hg1 hgt hgs hgc hgl
      (hFc true) (hFi true) (fun w hw => by simpa [Piece.sideSign] using hFs true w hw)
      (hFc false) (hFi false) (fun w hw => by simpa [Piece.sideSign] using hFs false w hw)
      (p := fun t => ι (c (1, 2 * t - 1))) (hcc.comp (by fun_prop) hmt)
      (fun t ht => hQ.subset (mem_image_of_mem ι (hcs _ (hmt ht)))) (by
        rw [hF1]
        simpa [Piece.sideSign] using hend false) (by
        rw [hF1, show 2 * (1 : ℝ) - 1 = Piece.sideSign true by
          simp only [Piece.sideSign]; norm_num]
        exact hend true)
  have hα1' (b) (w) (hw : w ∈ closedBall (0 : ℂ) 1) : ∀ᶠ x in 𝓝 (f b w), α x = -1 := by
    rw [hF1, hF1] at hα1
    exact hα1.filter_mono (nhds_le_nhdsSet (by
      cases b
      exacts [.inr (mem_image_of_mem _ hw), .inl (mem_image_of_mem _ hw)]))
  have hmt' : MapsTo (fun t : ℝ => (t + 1) / 2) (Icc (-1) 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨W, hW, hW0, hWα⟩ := exists_annulusTurn hQ hc hα.contMDiff hα.norm_eq_one hα1'
    (θ := fun t => θ ((t + 1) / 2)) (hθ.comp (by fun_prop) hmt') (fun t ht => by
      rw [hθα _ (hmt' ht)]
      ring_nf) (by norm_num [hθe])
  obtain ⟨φ₁, u₁, hφ₁, hu₁, hu₁W, hφ₁α, hφ₁e⟩ := exists_isSheet_edgeMap hQ hc hm hα
    (fun b w hw => (hα1' b w hw).self_of_nhds) hW hWα
  have hS (x) : EqOn α g (connectedComponentIn Q.sutures x) := fun y hy =>
    hαg (connectedComponentIn_subset _ _ hy)
  obtain ⟨x₀, hx₀, hx₀p⟩ := hrp.nonempty
  refine ⟨α, φ₁, u₁, δ, ⟨hα, fun x hx => ⟨fun g => hα.height_ne_zero_of_sphere
    (hsc.isPreconnected.subset_connectedComponentIn hx subset_rfl ⟨hx₀.1.ge, hx₀.2⟩) g hx₀.1⟩,
    ⟨fun b => ?_, fun b => ?_⟩, fun x hx => ⟨fun h y hy => ?_, ?_⟩, hα1', hu₁.continuousOn,
    fun y hy => (hu₁W hy.1).trans (hW0 y hy), hφ₁α, hφ₁e⟩, hs, hφ₁, hgT.congr hαg, hχ⟩
  · have h1 : {x ∈ outerPart Q 0 b | α x = 1} = Q.rim α ∩ Q.part b := Set.ext fun x =>
      ⟨fun h => ⟨⟨h.1.1, h.2⟩, (outerPart_zero b).le h.1⟩,
        fun h => ⟨(outerPart_zero b).ge h.2, h.1.2⟩⟩
    rw [h1]
    cases b
    exacts [hrm.isPreconnected, hrp.isPreconnected]
  · rw [outerPart_zero]
    cases b
    exacts [hlm, hlp]
  · rw [hS x hy]
    exact (hgm x hx).1 (fun z hz => hS x hz ▸ h z hz) y hy
  · obtain ⟨c, θ, h1, h2, h3⟩ := (hgm x hx).2
    exact ⟨c, θ, h1, h2, fun t => (h3 t).trans (hS x (c.symm _).2).symm⟩

end FurtherTheorems.ZeroSurgery
