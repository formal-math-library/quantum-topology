/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Boxes
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Fit
import Canon.Lemmas.FurtherTheorems.GraphHQFT.StabilisedIso

/-!
# Fitting boxes for a coupon inserted in an arc

A coupon is inserted in an arc of a coloured cobordism.  The boxes of the graph without the coupon
and of the graph with the coupon can be chosen so that both end in the tiles of given frames and
that the arc has the same middle as one of its pieces.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_fits_stabilise`: such boxes.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open FurtherTheorems.GraphHQFT (unitTile)
open FurtherTheorems.GraphHQFT.Thickening
open scoped Manifold Topology ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

/-- **Ends are moved to other tiles** by one map for all ends that fit the same tiles. -/
theorem Tiles.exists_move (T T₀ : Tiles M.toMarkedSurface) : ∃ E : M.M → M.M,
    ∀ {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o), r.FitsTiles T₀ →
      ∃ (F : P.Iso P) (t : M.EndIso P o), t.FitsTiles T ∧ (∀ m, t.toFun m = r.toFun (E m)) ∧
        F.KeepsColours ∧ (r.Carries t (.refl M rfl) F.toDiffeomorph
          fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h) ∧
        ∀ {N : ColouredSurface S φ} (s : N.EndIso P (!o)), s.Carries s (.refl N rfl) F.toDiffeomorph
          fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h := by
  obtain ⟨E, hE, H⟩ := T.exists_diffeomorph T₀
  refine ⟨E, fun {P o} r hr => ?_⟩
  obtain ⟨F, t, ht, ha, -, hm, hi, h₁, h₂⟩ := H r
  have h₃ : ∀ m, t.toFun m = r.toFun (E m) := fun m => congrArg
    (fun d : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface P.space o).M => endIncl P.space o (d m)) ht
  refine ⟨F, t, fun m => ?_, h₃, fun p q b b' hb γ γ' h₄ => ?_, h₁, h₂⟩
  · have h₅ : t.tip m = r.tip m := by
      rw [r.tip_eq_map t F.toGraphIso (ColouredSurface.EndIso.carries_iff.1 h₁).1 m, ha]
      rfl
    filter_upwards [hE m, hr m] with q h₆ h₇
    rw [h₃, h₆, h₇, h₅]
  · obtain rfl : b' = b := hb.trans (congrArg (fun e : _ ≃ _ => e b) ha)
    obtain rfl : q = p := Subtype.ext ((F.eq_of_mapsTrack h₄).trans (F.eq_of_mapsTrack (hm γ)).symm)
    obtain rfl := F.mapsTrack_unique h₄ (hm γ)
    exact ⟨rfl, hi _ _ _⟩

/-- Ends with the same squares fit the same tiles. -/
theorem ColouredSurface.EndIso.FitsTiles.of_arc_eq {P P' : ColouredXGraph S φ} {o : Bool}
    {s : M.EndIso P o} {s' : M.EndIso P' o} {T : Tiles M.toMarkedSurface} (h : s.FitsTiles T)
    (j : P.space.W → P'.space.W) (hj : ∀ m, s'.toFun m = j (s.toFun m))
    (f : Fin P.graph.arcs × Bool → Fin P'.graph.arcs × Bool)
    (hf : ∀ a s z, j (P.graph.arc a.1 (s, level a.2, z)) =
      P'.graph.arc (f a).1 (s, level (f a).2, z)) : s'.FitsTiles T := fun m => by
  have hm : s'.tip m = f (s.tip m) := P'.graph.end_injective ((s'.toFun_mark m).symm.trans
    ((hj m).trans ((congrArg j (s.toFun_mark m)).trans (hf _ _ _))))
  filter_upwards [h m] with q hq
  rw [hj, hq, hf, hm]

namespace ColouredCobordism

/-- **The boxes of a graph with an inserted coupon and of the graph without it** can be chosen so
that they end in given tiles and that the arc has the same middle as the piece that ends in the
coupon. -/
theorem exists_fits_stabilise (P : ColouredCobordism M N) {Γ : RibbonGraph P.space}
    (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) (s t)
    (hst : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) (a : Frame M) (b : Frame N) :
    ∃ (P' : ColouredCobordism M N) (Γ' : RibbonGraph P'.space) (J' : P'.graph.Insertion Γ')
      (h' : Disjoint P'.points Γ'.support), ∃ s' t',
      P.Same P' ∧ Same ⟨P.toColouredXGraph.stabilise J h, s, t⟩
        ⟨P'.toColouredXGraph.stabilise J' h', s', t'⟩ ∧
      P'.CarriesEnds ⟨P'.toColouredXGraph.stabilise J' h', s', t'⟩ id
        (fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) ∧
      P'.source.Fits a ∧ P'.target.Fits b ∧ s'.Fits a ∧ t'.Fits b ∧
      ∀ z ∈ Icc (-1 : ℝ) 1,
        Γ'.arc (J'.piece true) (1 / 2, 1 / 2, z) = P'.graph.arc J'.whole (1 / 2, 1 / 2, z) := by
  -- the boxes
  obtain ⟨R', hR', hs, hB⟩ := exists_narrowing_notMem Γ (finite_boundaryPoints _).isClosed
    Γ.end_notMem
  obtain ⟨R, J', hJa, hJc, hJb, hJb', hends, hmid⟩ := J.exists_rebox R' hR' hs
  have h' : Disjoint P.points R'.rebox.graph.support := R'.rebox.sameStrata.support_eq ▸ h
  have hends' : ∀ (a : Fin P.graph.arcs × Bool) (s z : ℝ), R.graph.arc a.1 (s, level a.2, z) =
      R'.rebox.graph.arc (J.half a).1 (s, level (J.half a).2, z) := fun a s z => by
    obtain ⟨b, hb, H⟩ := hends a
    exact H _ (by simpa using hb)
  -- the coloured graphs
  let Q : ColouredXGraph S φ :=
    P.toColouredXGraph.pullback (P.toXGraph.isoWithBoxes R.sameStrata).symm
  let F : P.toColouredXGraph.Iso Q := (P.toColouredXGraph.pullbackIso _).symm
  have hF : F.KeepsColours := (ColouredXGraph.keepsColours_pullbackIso _ _).symm
  obtain ⟨g, hg, hga, hgc⟩ := P.toXGraph.exists_iso_stabilise J h R.sameStrata.support_eq
    R'.rebox.sameStrata J' h'
  obtain ⟨F', hF', hk⟩ := hF.exists_stabilise J h J' h' g hg
    (fun r => (congrFun hJa _).trans (congrArg J.arc (DFunLike.congr_fun hga r)))
    (fun c => by
      rw [hgc, hJc]
      cases c <;> rfl)
  have hd : ∀ w : P.space.W, F'.toDiffeomorph w = w := fun w =>
    (congrArg (fun g : (P.toXGraph.stabilise J h).Iso _ => g.toDiffeomorph w) hF').trans (hg w)
  -- their ends
  obtain ⟨s₁, t₁, H⟩ := P.exists_carriesEnds F
    (fun o => .refl (𝓡 2) (endSurface P.space o).M _)
    (fun o => ManifoldOrientation.isPreserving_id (endSurface P.space o).orientation)
    (fun o => image_id (endSurface P.space o).basepoints) fun _ _ => rfl
  obtain ⟨s₁', t₁', H'⟩ := (ColouredCobordism.mk (P.stabilise J h) s t).exists_carriesEnds F'
    (fun o => .refl (𝓡 2) (endSurface P.space o).M _)
    (fun o => ManifoldOrientation.isPreserving_id (endSurface P.space o).orientation)
    (fun o => image_id (endSurface P.space o).basepoints) fun _ _ => (hd _).symm
  have hs₁ : ∀ m, s₁'.toFun m = s₁.toFun m := fun m =>
    (H'.1.1 m).trans ((hd _).trans ((hst.1.1 m).trans (H.1.1 m).symm))
  have ht₁ : ∀ m, t₁'.toFun m = t₁.toFun m := fun m =>
    (H'.2.1 m).trans ((hd _).trans ((hst.2.1 m).trans (H.2.1 m).symm))
  have c₁ := ColouredSurface.EndIso.Carries.of_keepsColours hF hk H.1 H'.1 hst.1 (i := id) hs₁
  have c₂ := ColouredSurface.EndIso.Carries.of_keepsColours hF hk H.2 H'.2 hst.2 (i := id) ht₁
  have hQ : ∀ {K : ColouredSurface S φ} {o : Bool} (r : K.EndIso Q o), ∃ T, r.FitsTiles T :=
    fun r => r.exists_tiles fun m q hq ⟨p, hp, e⟩ => hB (J.half (r.tip m)).1 (J.half (r.tip m)).2
      (fun c top hc => by
        obtain ⟨c, top, hc⟩ := (J.exists_half_mem_iff _).1 ⟨c, top, hc⟩
        exact r.tip_notMem m c top hc) q hq
      (hends' (r.tip m) q.1 q.2 ▸ e ▸ r.toFun_mem_boundaryPoints hp)
  -- the ends are moved to the tiles of the frames
  obtain ⟨T, hT⟩ := hQ s₁
  obtain ⟨T', hT'⟩ := hQ t₁
  obtain ⟨E, hE⟩ := a.toTiles.exists_move T
  obtain ⟨E', hE'⟩ := b.toTiles.exists_move T'
  obtain ⟨F₁, s₂, hs₂, h₁, k₁, d₁, e₁⟩ := hE s₁ hT
  obtain ⟨F₂, t₂, ht₂, h₂, k₂, d₂, e₂⟩ := hE' t₁ hT'
  obtain ⟨F₁', s₂', hs₂', h₁', k₁', d₁', e₁'⟩ := hE s₁' (hT.of_arc_eq id hs₁ J.half hends')
  obtain ⟨F₂', t₂', ht₂', h₂', k₂', d₂', e₂'⟩ := hE' t₁' (hT'.of_arc_eq id ht₁ J.half hends')
  have hw : J'.whole = J.whole := (congrFun hJa _).trans (congrArg (fun a => J.arc a.1) hJb)
  have hp : J'.piece true = J.piece true :=
    congrArg₂ (fun (a : Fin Γ.arcs × Bool) r => bif a.2 == true then a.1 else r) hJb hJb'
  refine ⟨⟨Q, s₂, t₂⟩, R'.rebox.graph, J', h', s₂', t₂',
    Same.trans (Q := ⟨Q, s₁, t₁⟩) ⟨F, H⟩
      (Same.trans (Q := ⟨Q, s₂, t₁⟩) ⟨F₁, d₁, e₁ _⟩ ⟨F₂, e₂ _, d₂⟩),
    Same.trans (Q := ⟨Q.stabilise J' h', s₁', t₁'⟩) ⟨F', H'⟩
      (Same.trans (Q := ⟨Q.stabilise J' h', s₂', t₁'⟩) ⟨F₁', d₁', e₁' _⟩ ⟨F₂', e₂' _, d₂'⟩),
    ⟨.of_keepsColours k₁ k₁' d₁ d₁' c₁ fun m => ?_, .of_keepsColours k₂ k₂' d₂ d₂' c₂ fun m => ?_⟩,
    hs₂, ht₂, hs₂', ht₂', fun z hz => ?_⟩
  · exact (h₁' m).trans ((hs₁ _).trans (h₁ m).symm)
  · exact (h₂' m).trans ((ht₁ _).trans (h₂ m).symm)
  · exact (congrArg (fun r => R'.rebox.graph.arc r (1 / 2, 1 / 2, z)) hp).trans
      ((hmid z hz).trans (congrArg (fun r => R.graph.arc r (1 / 2, 1 / 2, z)) hw.symm))

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
