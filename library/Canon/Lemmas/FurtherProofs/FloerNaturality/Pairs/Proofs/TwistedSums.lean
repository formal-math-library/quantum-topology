/-
Twists about the circle of a cut act trivially on the complexes of a pair with this circle on both
sides.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.RightMorphism
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnTuples
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ThinGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TorusTwist
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.TorusTwists

/-!
# Twists and births

A pair of handlebodies gets one more handle on both sides, over which the circle of a cut bounds. A
twist about this circle acts on the complexes of the new pair. It is isotopic to a twist of a torus
in the place of a disc, off the lower circle of the torus and a thin circle over it. These are
circles of the two handlebodies. So the twist acts as the identifications of the complexes, and
births do not see it.

## Main results

* `FurtherProofs.FloerNaturality.exists_isPairSetting_quiet`: circles of a pair off a disc.
* `FurtherProofs.FloerNaturality.exists_isPairSetting_thin`: circles of the new pair.
* `FurtherProofs.FloerNaturality.pairMap_of_isTwist`: twists act as the identifications.
* `FurtherProofs.FloerNaturality.rightHom_comp_pairMap_of_isTwist`: births absorb twists.
-/

open CategoryTheory Set Function Metric Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} {M N : NeckPlace E}

/-- **Circles of a pair off a disc**, with data that are standard there. -/
theorem exists_isPairSetting_quiet (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) (P : BodyPair F) :
    ∃ c : Fin 3 → CircleFamily E, IsPairSetting d m P .minus c {0} {1, 2} ∧
      (∀ i, N.Misses (c i)) ∧
      ∃ (h : AreFamilies E c) (Δ : MultiAnalyticData h.multi), N.IsQuietSet Δ.nearDiagonal := by
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings P hk
  obtain ⟨a, b, h⟩ := exists_isGuardedSetting hk hχ.choose_spec.2.apply_realClass
    (bodyCircles_spec hk hd P.exists_lower).1 (bodyCircles_spec hk hd P.exists_upper).1
  obtain ⟨R, hR, -, H⟩ := hasReferences_isPairSetting hk hd (P := P)
  obtain ⟨p, hp, -⟩ := ((H .minus a a b b (h.lower 0 rfl) (h.upper 1 rfl)).1 ⟨χ, hχ, h⟩).exists
  obtain ⟨Φ, hΦ, hoff⟩ := exists_isotopy_closedDisc M hp.choose_spec.2.areFamilies.isDiagramFamily
  obtain ⟨X, hX, hX'⟩ := exists_motion (K := univ) (Φ := Φ) ⟨hΦ.contMDiff, hΦ.apply_zero,
    fun _ _ h => (h (mem_univ _)).elim, fun t x hx => hΦ.eq_of_notMem t x fun h =>
      disjoint_left.1 M.disjoint h.1 (.inr hx)⟩
  have hs := (carries_pair_of_isTrivial hk hd hX').setting hp
  have hoff' : ∀ i k t, X.family (![a, b, p.2] i) k t ∉ M.closedDisc := fun i k t h =>
    hoff i k t ((DFunLike.congr_fun hX _).symm ▸ h)
  obtain ⟨Δ, hΔ⟩ := exists_data_closedDisc M hs.choose_spec.2.areFamilies hoff'
  exact ⟨_, hs, fun i k t ht => hoff' i k t (NeckPlace.source_subset_closedDisc hN ht), _, Δ,
    fun x ⟨a, ha, haN⟩ => hΔ x ⟨a, ha, NeckPlace.source_subset_closedDisc hN haN⟩⟩

variable {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'} {β : Diffeo F K.base} {f : Flavour}
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
  (hN : IsShrunkCoordinate N.coord M.coord (1 / 2))
include hk hd hd' hK hβ hN

/-- **Circles of a pair with one more handle on both sides**: circles off the disc with the lower
circle of the torus and a thin circle over it. -/
theorem exists_isPairSetting_thin (P : BodyPair F) :
    ∃ (a : Fin 3 → CircleFamily E) (H : AreFamilies E a) (Δ : MultiAnalyticData H.multi)
      (S : Set (H.multi.Generator 0 1)) (B : ℕ), (∀ i, N.Misses (a i)) ∧
      N.IsQuietSet Δ.nearDiagonal ∧
      FlavourLevels.IsClassClosed (H.multi.pair 0 1 (by decide)) S ∧
      HasLowDomainBound (H.multi.pair 0 1 (by decide)) S B ∧
      IsPairSetting (E := N.model hc) d' m (BodyPair.sum K (BodyPair.move β P)) .minus
        ![N.addCircle hc (a 0) torusLower, N.addCircle hc (a 1) (thinLower (1 / 8))] {0} {1} ∧
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m
        (BodyPair.sum K (BodyPair.move β P)).lower) (N.addCircle hc (a 0) torusLower) ∧
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m
        (BodyPair.sum K (BodyPair.move β P)).upper) (N.addCircle hc (a 1) (thinLower (1 / 8))) ∧
      ∀ x ∈ torus (range ∘ N.addCircle hc (a 0) torusLower) ∩
          torus (range ∘ N.addCircle hc (a 1) (thinLower (1 / 8))),
        x ∈ pairTuples (E := N.model hc) d' m (BodyPair.sum K (BodyPair.move β P))
            (N.addCircle hc (a 0) torusLower) (N.addCircle hc (a 1) (thinLower (1 / 8))) ↔
          ∃ y ∈ S, ∃ e, x = gluePoint (oldMap c) (y.1, newMap c e) := by
  -- circles of the pair off the disc
  obtain ⟨a, ⟨χ, hχ, hset⟩, ha, H, Δ, hΔ⟩ := exists_isPairSetting_quiet hk hd hN P
  obtain ⟨_, hS⟩ := (isSidedClass_isPairSetting hk hd).isSided (f := .minus) ⟨χ, hχ, hset⟩
  obtain ⟨B, hB⟩ := NeckTriangles.exists_hasLowDomainBound (E := H.multi.pair 0 1 (by decide)) hk
    (hasShiftedDomainOrder hk _ (hS.strong (mem_Iio.2 neg_one_lt_zero) 0 rfl 1 (.inl rfl)))
  -- with one more circle
  have h0 : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨q, _, hq⟩ := exists_thinMarks h0 le_rfl 1
  obtain ⟨R, hR, -⟩ := (hq univ Filter.univ_mem).exists
  have hδ : IsTorusSystem (thinTriple (1 / 8)) := (thinCircles h0 le_rfl hR).isTorusSystem
  have hδ' : AreTorusGuarded (thinTriple (1 / 8)) := areTorusGuarded_thinTriple h0 le_rfl hR
  obtain ⟨χ', hχχ', hχ', -⟩ := exists_isPairingOver hc hk hK hβ hχ
  have hl : ∀ i, AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) (a i) →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m
        (BodyPair.sum K (BodyPair.move β P)).lower) (N.addCircle hc (a i) torusLower) := fun i =>
    N.areEquivalentFamilies_addCut hc hk hd hd' hK hβ P.exists_lower (ha i) (H.isDiagramFamily i)
      isTorusMotion_refl
  obtain ⟨σ, hσ, e, -⟩ := exists_lowerMotion (h := 1 / 8) (by norm_num [abs_of_pos])
  have hu : ∀ i, AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) (a i) →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m
        (BodyPair.sum K (BodyPair.move β P)).upper) (N.addCircle hc (a i) (thinLower (1 / 8))) :=
    fun i => e ▸ N.areEquivalentFamilies_addCut hc hk hd hd' hK hβ P.exists_upper (ha i)
      (H.isDiagramFamily i) hσ
  refine ⟨a, H, Δ, _, B, ha, hΔ, hS.closed 0 rfl 1 (.inl rfl) (by decide), hB, ?_,
    hl 0 (hset.lower 0 rfl), hu 1 (hset.upper 1 (.inl rfl)), fun x hx => ?_⟩
  · have he : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by decide
    refine ⟨χ', hχ', ?_⟩
    have := (hset.comp he le_rfl (T₁ := {0}) (T₁' := {1}) (by simp) (by simp)).addCircle N hc
      (a₀' := bodyCircles (E := N.model hc) d' m (BodyPair.sum K (BodyPair.move β P)).lower)
      (b₀' := bodyCircles (E := N.model hc) d' m (BodyPair.sum K (BodyPair.move β P)).upper)
      (fun i => ha _) hχχ' (isTorusSystem_comp hδ he) (hδ'.comp he) ?_ ?_
    · convert this using 1
      exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · rintro _ rfl h
      exact hl 0 h
    · rintro _ rfl h
      exact hu 1 h
  have hdis : Disjoint (c.coord 0).source (circleUnion H.multi ∪ range H.multi.w) :=
    disjoint_left.2 fun x hx hx' => by
      have hs := ((hc.mem_source x).1 hx).1
      rcases hx' with hx' | hx'
      · obtain ⟨i, j, t, rfl⟩ := mem_iUnion₂.1 hx'
        exact ha i j t hs
      · exact disjoint_left.1 N.disjoint hs (.inr hx')
  have key : ∀ (y : H.multi.Generator 0 1) {e : AngleTorus},
      e ∈ range (thinTriple (1 / 8) 0) ∩ range (thinTriple (1 / 8) 1) → _ := fun y e he =>
    mem_pairTuples_addCircle_iff hc hk hd hd' hK hβ (.inl rfl) H ha h0 le_rfl (i := 0) (j := 1)
      (by decide) (hset.lower 0 rfl) (hset.upper 1 (.inl rfl)) (hl 0 (hset.lower 0 rfl))
      (hu 1 (hset.upper 1 (.inl rfl))) y.2 he
  constructor
  · intro h
    obtain ⟨y, e, he, hy⟩ := exists_eq_overGenerator hc.target hdis hδ
      (⟨x, hx⟩ : (modelMultiDiagram H.multi c hc.target hdis hδ).Generator 0 1)
    obtain rfl : x = gluePoint (oldMap c) (y.1, newMap c e) := congrArg Subtype.val hy
    exact ⟨y, (key y he).1 h, e, rfl⟩
  · rintro ⟨y, hy, e, rfl⟩
    exact (key y ⟨mem_range_of_gluePoint_mem_torus (hc := hc.target) (hdis := hdis) hδ (i := 0)
      y.2.1 hx.1, mem_range_of_gluePoint_mem_torus (hc := hc.target) (hdis := hdis) hδ (i := 1)
      y.2.2 hx.2⟩).2 hy

variable {t : Diffeo F' F'} (ht : K.IsTwist t) {P : BodyPair F}
  (h : BodyPair.move t (.sum K (.move β P)) = .sum K (.move β P))
include ht

/-- **Twists about the circle of a cut act trivially** on the complexes of a pair that has this
circle on both sides. -/
theorem pairMap_of_isTwist
    (v v' : PairVertex (E := N.model hc) d' m f (.sum K (.move β P))) :
    pairMap (E := N.model hc) hk hd' h v v' =
      vertexIso (isSidedClass_isPairSetting (E := N.model hc) hk hd')
        (hasReferences_isPairSetting (E := N.model hc) hk hd') v v' := by
  have hw : E.w m ∉ (c.coord 0).source := fun h =>
    disjoint_left.1 N.disjoint ((hc.mem_source _).1 h).1 (.inr ⟨m, rfl⟩)
  obtain ⟨φ, hφ, g, hflat, hg, hfg⟩ := ht.exists_torusTwist hc.target hw hd' hK
  obtain ⟨s, rfl⟩ : ∃ s : Diffeo F' F', t = s.trans g := ⟨t.trans g.symm, Diffeo.ext fun x =>
    (g.toDiffeomorph.apply_symm_apply (t x)).symm⟩
  have hs : ∀ x, s (d' x) = d' (extendTorusDiffeomorph hφ hc.target x) := fun x =>
    g.toDiffeomorph.injective (hfg x)
  have hgP : ∀ P : BodyPair F', BodyPair.move g P = P := bodyPairs.move_of_isTrivial g hg
  have hsP : BodyPair.move s (BodyPair.sum K (BodyPair.move β P)) =
      BodyPair.sum K (BodyPair.move β P) :=
    (hgP _).symm.trans ((bodyPairs.move_trans s g _).symm.trans h)
  rw [← pairMap_trans (E := N.model hc) hk hd' hsP (hgP _) h v v v',
    pairMap_of_isTrivial (E := N.model hc) hk hd' hg (hgP _)]
  refine Eq.trans (congrArg (· ≪≫ _) ?_) (vertexIso_trans _ _ v v v')
  obtain ⟨a, H, Δ, S, B, ha, hΔ, hS, hB, hset, hl, hu, hmem⟩ :=
    exists_isPairSetting_thin (hc := hc) hk hd hd' hK hβ hN P
  exact moveIso_torusTwist (isSidedClass_isPairSetting (E := N.model hc) hk hd')
    (hasReferences_isPairSetting (E := N.model hc) hk hd') hφ hflat hk
    (carries_pair (E := N.model hc) hk hd' (apply_readMotion (E := N.model hc) hk hd' s) hsP)
    (Diffeomorph.ext fun x => d'.injective
      ((apply_readMotion (E := N.model hc) hk hd' s x).symm.trans (hs x))) H ha hΔ hS hB hset hl hu
    hmem v v

/-- **Births absorb twists** about the circle of the cut. -/
theorem rightHom_comp_pairMap_of_isTwist [Fact (1 ≤ (3 : ℝ≥0∞))] {Q : BodyPair F'}
    (hQ : Q.IsExchange (.sum K (.move β P))) (v : PairVertex (E := N.model hc) d' m f Q)
    (w : PairVertex (E := N.model hc) d' m f (.sum K (.move β P))) :
    rightHom (E := N.model hc) hk hd' hQ v w ≫ (pairMap (E := N.model hc) hk hd' h w w).hom =
      rightHom (E := N.model hc) hk hd' hQ v w :=
  (congrArg (rightHom (E := N.model hc) hk hd' hQ v w ≫ ·) (congrArg Iso.hom
    ((pairMap_of_isTwist hk hd hd' hK hβ hN ht h w w).trans (vertexIso_self _ _ w)))).trans
      (Category.comp_id _)

end FurtherProofs.FloerNaturality

end
