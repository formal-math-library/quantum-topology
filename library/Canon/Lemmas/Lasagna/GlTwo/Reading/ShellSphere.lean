/-
The value of the reading of a shell between links of the sphere.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellValue
import Canon.Lemmas.Lasagna.GlTwo.Reading.Value

/-!
# The value of a shell in the sphere

The mirrors of the two links of a shell over a cobordism `S : L → M` are `L` and `M` put in the
sphere.  Between these identifications the value of the reading of the shell is the map of `S`, up
to a sign, and exactly for a product.

## Main results

* `IsShellOver.isImage_refl_inner`, `IsShellOver.isImage_refl_outer`: the two identifications.
* `IsShellOver.exists_sphereValue_eq`: the value.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

open CappedSystem (slabPath slabPath_zero slabPath_one slabPath_eq slabHeight contDiff_slabHeight)

/-- The mirror conjugate of the identity is the identity. -/
theorem mirrorConj_refl :
    mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞) = Diffeomorph.refl (𝓡 3) S3 ∞ :=
  Diffeomorph.ext fun x => by simp

namespace IsShellOver

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} (h : IsShellOver E r S)
include h

/-- At and below the first rest the levels are seen as the mirror of the inner link by the
similarity that undoes the scaling. -/
theorem isImage_level_inner {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (p : P) {t : ℝ}
    (ht : -1 < t) (htr : t ≤ -21 / 32) {N : SpaceLink}
    (hN : ((h.system P).family ∅).IsLevelLink (p, t) N) :
    RoundLink.IsImage (similarity 0 (shellScale t)⁻¹ (inv_pos.2 (shellScale_pos ht))) N.round
      (mirrorRound K) := by
  have hpt : ∀ x, mirrorSphere (similarity 0 (shellScale t)⁻¹ (inv_pos.2 (shellScale_pos ht))
      (Knot.stereoInv x)) = skyPoint ((shellScale t)⁻¹ • x) := fun x => by simp [skyPoint_eq]
  have hcar : ∀ x, x ∈ N.2.carrier ↔ shellMap r (x, t) ∈ E.surface.carrier := fun x => by
    rw [hN.1]
    exact (h.mem_family_empty_iff (p, t) x).trans (and_iff_right ht)
  refine isImage_of_seen (E.ball ()) (carrier_subset_diagramRegion E) (E.crosses' ())
    (preserves_similarity _ _) (fun x => ?_) fun i s => ?_
  · rw [hpt, hcar, h.shellMap_mem_iff_of_le (z := (x, t)) htr, h.skyPoint_mem_inner_iff]
  set x := N.2 i s
  have hS : shellMap r (x, t) ∈ E.surface.carrier := (hcar x).1 (mem_iUnion.2 ⟨i, s, rfl⟩)
  obtain ⟨U, g, hg, hU⟩ := exists_diagramEquation E hS
  have hF : ∀ᶠ x' in 𝓝 x, (h.reading P).toFun (p, (x', t)) = (E.ball ()).sphereMap
      (mirrorSphere (similarity 0 (shellScale t)⁻¹ (inv_pos.2 (shellScale_pos ht))
        (Knot.stereoInv x'))) := Eventually.of_forall fun x' => by
    rw [hpt, show (E.ball ()).sphereMap (skyPoint ((shellScale t)⁻¹ • x')) =
      r • (skyPoint ((shellScale t)⁻¹ • x') : EuclideanSpace ℝ (Fin 4)) from
        h.ball_eq _ (sphere_subset_closedBall (skyPoint _).2)]
    show shellMap r (x', t) = _
    simp [shellMap, shellTime_of_le htr]
  have hreg := (h.isLevel_rest p ht (Or.inl htr)).isRegular
  have hE : ((h.system P).family ∅).IsEquation _ ((h.reading P).pulled g) :=
    ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩
  have hq : ((p, t), x) ∈ ({q : (P × ℝ) × R3 | Reading.spacePoint q ∈ (h.reading P).dom ∧
      (h.reading P).toFun (Reading.spacePoint q) ∈ U} ∩ (h.reading P).toConed.familyDom ∅ ×ˢ univ) ∩
        ⋂ i ∈ (∅ : Finset Unit),
          {q | (h.reading P).toConed.eta q.1.1 / 2 < (h.reading P).toConed.away i q} :=
    ⟨⟨⟨ht, hU⟩, hreg.1, mem_univ _⟩, mem_iInter₂.2 fun i hi => absurd hi (Finset.notMem_empty i)⟩
  have hsur := hreg.2 _ _ hE x ⟨hq, (Set.ext_iff.1 hN.1 x).1 (mem_iUnion.2 ⟨i, s, rfl⟩)⟩
  obtain ⟨a, ha⟩ := hsur (1, 0)
  obtain ⟨b, hb⟩ := hsur (0, 1)
  simp only at ha hb
  refine ⟨U, g, hg, ?_, a, b, ?_, ?_, hN.2 _ _ hE i s hq a b ha hb⟩
  · rw [← hF.self_of_nhds]
    exact hU
  · rw [(h.reading P).fderiv_comp_seen hg (show (p, (x, t)) ∈ (h.reading P).dom from ht) hU hF, ha]
    rfl
  · rw [(h.reading P).fderiv_comp_seen hg (show (p, (x, t)) ∈ (h.reading P).dom from ht) hU hF, hb]
    rfl

/-- The mirror of the inner link is the inner link of space put in the sphere. -/
theorem isImage_refl_inner (hK : IsSkyImage K L) :
    RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) L.round (mirrorRound K) := by
  convert h.isImage_level_inner (0 : ℝ) (t := -3 / 4) (by norm_num) (by norm_num)
    (h.isLevelLink_inner hK 0 ⟨le_rfl, by norm_num⟩) using 1
  simp only [shellScale_of_ge le_rfl, inv_one, similarity_zero_one]

/-- The mirror of the outer link is the outer link of space put in the sphere. -/
theorem isImage_refl_outer (hT : IsSkyImage T M) :
    RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) M.round (mirrorRound T) :=
  mirrorConj_refl ▸ (h.reading ℝ).isImage_output 0 one_pos
    (h.isLevelLink_outer hT (0 : ℝ) (by norm_num))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {k : Type}
  [Field k] {A : SpaceTheory k}

omit h in
/-- The heights of a slab lie between its ends. -/
theorem slabHeight_mem {a b : ℝ} (hab : a ≤ b) (u : ℝ) : slabHeight a b u ∈ Icc a b := by
  obtain ⟨h0, h1⟩ := restProfile_mem_Icc u
  simp only [slabHeight]
  constructor <;> nlinarith [sub_nonneg.2 hab]

omit [FiniteDimensional ℝ P] in
/-- The slab up the cone carries a class of the mirror of the inner link to itself. -/
theorem pathMap_sectClass (hK : IsSkyImage K L) (Bs : SphereTheory A) {p : P} {a : ℝ}
    (ha : (p, a) ∈ ((h.system P).sect ()).dom) (hle : a ≤ -3 / 4) (hlev : (h.system P).IsLevel ∅ (p, a))
    (hlink : ((h.system P).family ∅).IsLevelLink (p, a) ((h.system P).sectLink ha))
    (h₀ : (h.system P).IsLevel ∅ (p, -3 / 4)) (n : ℤ) (v : Bs.space (mirrorRound K) n) :
    A.pathMap ((h.system P).isTransversal_slabPath hle hlev h₀)
        (by rw [slabPath_zero]; exact hlink)
        (by rw [slabPath_one]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩) n
        ((h.reading P).ends.sectClass Bs ha n v) =
      Bs.chart L n ((Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl _) L.round (mirrorRound K)
        (h.isImage_refl_inner hK) n).symm v) := by
  have ha1 : -1 < a := ha.1
  have hmem : ∀ u, -1 < slabHeight a (-3 / 4) u ∧ slabHeight a (-3 / 4) u ≤ -21 / 32 := fun u =>
    ⟨lt_of_lt_of_le ha1 (slabHeight_mem hle u).1, by linarith [(slabHeight_mem hle u).2]⟩
  set φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun u =>
    similarity 0 (shellScale (slabHeight a (-3 / 4) u))⁻¹ (inv_pos.2 (shellScale_pos (hmem u).1))
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × S3 => (φ z.1).symm z.2 :=
    contMDiff_similarity_family_symm (v := fun _ => 0) contDiff_const
      ((contDiff_shellScale.comp (contDiff_slabHeight _ _)).inv fun u =>
        (shellScale_pos (hmem u).1).ne') fun u => inv_pos.2 (shellScale_pos (hmem u).1)
  have hlevel : ∀ u, ∃ N, ((h.system P).family ∅).IsLevelLink (slabPath p a (-3 / 4) u) N ∧
      RoundLink.IsImage (φ u) N.round (mirrorRound K) := fun u => by
    rw [congrFun (slabPath_eq p a (-3 / 4)) u]
    obtain ⟨N, hN⟩ :=
      LevelFamily.exists_isLevelLink (h.isLevel_rest p (hmem u).1 (Or.inl (hmem u).2)).isRegular
    exact ⟨N, hN, h.isImage_level_inner p (hmem u).1 (hmem u).2 hN⟩
  have hc : a < -1 + (h.reading P).toConed.capOf p := ha.2
  have h8 : 8 * (h.reading P).toConed.capOf p ≤ 1 / 8 := ((h.reading P).toConed.capOf_le p).1
  have e₀ : φ 0 = (h.reading P).inputView () (p, a) := by
    rw [(h.reading P).inputView_eq (show ((h.reading P).centre () p).2 < a from ha1)]
    refine Diffeomorph.ext fun x => ?_
    show similarity 0 _ _ x = mirrorSphere (mirrorSphere (similarity 0 (a - -1)⁻¹ _ x))
    simp [slabHeight, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
      shellScale_of_le (show a ≤ -7 / 8 by linarith)]
  have e₁ : φ 1 = Diffeomorph.refl (𝓡 3) S3 ∞ := by
    simp [φ, slabHeight, restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num),
      shellScale_of_ge le_rfl, similarity_zero_one]
  refine (Bs.chart L n).symm.injective ((Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) L.round (mirrorRound K)
    (h.isImage_refl_inner hK) n).injective ?_)
  refine (Bs.transport_pathMap ((h.system P).isTransversal_slabPath hle hlev h₀) hφ hlevel
    (L := (h.system P).sectLink ha) (M := L) (by rw [slabPath_zero]; exact hlink)
    (by rw [slabPath_one]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩) e₀ e₁
    ((h.reading P).ends.input_preserves' () _ ha)
    (Manifold.Orientation.preserves_diffeomorph_refl _)
    ((h.reading P).ends.input_image' () _ ha _ ((h.system P).isLevelLink_sectLink ha))
    (h.isImage_refl_inner hK) n _).trans ?_
  simp [CappedSystem.SphereEnds.sectClass, Reading.ends]

omit [FiniteDimensional ℝ P] in
/-- The slab from the second rest to the top keeps the class in the sphere. -/
theorem topClass_pathMap (hT : IsSkyImage T M) (Bs : SphereTheory A) (p : P)
    (h₁ : (h.system P).IsLevel ∅ (p, 1 / 2)) (hle : (1 / 2 : ℝ) ≤ 1) (n : ℤ) (x : A.space M n) :
    (h.reading P).ends.topClass Bs p n
        (A.pathMap ((h.system P).isTransversal_slabPath hle h₁ ((h.reading P).isLevel_empty p one_pos))
          (by rw [slabPath_zero]; exact h.isLevelLink_outer hT p (by norm_num))
          (by rw [slabPath_one]; exact (h.system P).isLevelLink_link _) n x) =
      Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl _) M.round (mirrorRound T)
        (h.isImage_refl_outer hT) n ((Bs.chart M n).symm x) := by
  refine Bs.transport_pathMap ((h.system P).isTransversal_slabPath hle h₁
    ((h.reading P).isLevel_empty p one_pos)) (φ := fun _ => Diffeomorph.refl (𝓡 3) S3 ∞)
    contMDiff_snd (fun u => ?_) (by rw [slabPath_zero]; exact h.isLevelLink_outer hT p (by norm_num))
    (by rw [slabPath_one]; exact (h.system P).isLevelLink_link _) rfl mirrorConj_refl.symm
    (Manifold.Orientation.preserves_diffeomorph_refl _) _ (h.isImage_refl_outer hT) _ n x
  rw [congrFun (slabPath_eq p (1 / 2) 1) u]
  exact ⟨M, h.isLevelLink_outer hT p (by linarith [(slabHeight_mem hle u).1]),
    h.isImage_refl_outer hT⟩

/-- **The value of a shell in the sphere is the map of its cobordism**, up to a sign, and exactly
for a product. -/
theorem exists_sphereValue_eq (hK : IsSkyImage K L) (hT : IsSkyImage T M) (Bs : SphereTheory A)
    (Bp : BallProduct A) (hA : A.SignBlind) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ (IsProductOver S → s = 1) ∧
      ∀ (p : P) {d : Unit → ℤ} {m : ℤ} (e : ∑ i, d i = m)
        (v : ∀ i, Bs.space (mirrorRound K) (d i)),
        (h.reading P).sphereValue Bs Bp p e v =
          s • Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
            (Manifold.Orientation.preserves_diffeomorph_refl _) M.round (mirrorRound T)
            (h.isImage_refl_outer hT) m ((Bs.chart M m).symm (A.map S m
              (A.castDeg (by rw [← e, Fintype.sum_unique]) (Bs.chart L (d ())
                ((Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
                  (Manifold.Orientation.preserves_diffeomorph_refl _) L.round (mirrorRound K)
                  (h.isImage_refl_inner hK) (d ())).symm (v ())))))) := by
  have h₀ := h.isLevel_rest (0 : P) (t := -3 / 4) (by norm_num) (Or.inl (by norm_num))
  have h₁ := h.isLevel_rest (0 : P) (t := 1 / 2) (by norm_num) (Or.inr (by norm_num))
  obtain ⟨s, hs, hprod, hmap⟩ := h.exists_sign_pathMap hA hK hT (0 : P) (τ := 1 / 2)
    ⟨by norm_num, le_rfl⟩ (by norm_num) h₀ h₁
  refine ⟨s, hs, hprod, fun p {d m} e v => ?_⟩
  rw [(h.reading P).sphereValue_eq Bs Bp p 0]
  have ha : ∀ i, ((0 : P), (h.system P).height i 0 + (h.system P).cap i 0 / 2) ∈
      ((h.system P).sect i).dom := fun i => CappedSystem.SphereEnds.mid_mem (X := h.system P) i 0
  have hempty := fun (s : ℝ) (hs : s ≤ (h.system P).height () 0 + (h.system P).cap () 0 / 2) x =>
    h.notMem_family_univ (ha ()) hs x
  have hlev := (h.system P).isLevel_single ha (hempty _ le_rfl)
  have hlink := (h.system P).isLevelLink_single ha (hempty _ le_rfl)
  have hh : (h.system P).height () 0 + (h.system P).cap () 0 / 2 ≤ -3 / 4 := by
    have h8 : 8 * (h.reading P).toConed.capOf (0 : P) ≤ 1 / 8 :=
      ((h.reading P).toConed.capOf_le (0 : P)).1
    show -1 + (h.reading P).toConed.capOf (0 : P) / 2 ≤ -3 / 4
    linarith
  refine (congrArg ((h.reading P).ends.topClass Bs 0 m) ((h.system P).value_single Bp ha hempty
    ((h.reading P).isLevel_empty 0 one_pos) (hh.trans (by norm_num))
    (injective_of_subsingleton orderRank) e fun i =>
      (h.reading P).ends.sectClass Bs (ha i) (d i) (v i))).trans ?_
  have hM := h.isLevelLink_outer hT (0 : P) (t := 1 / 2) (by norm_num)
  have hL := h.isLevelLink_inner hK (0 : P) (t := -3 / 4) ⟨le_rfl, by norm_num⟩
  have hdm : d () = m := by rw [← e, Fintype.sum_unique]
  subst hdm
  simp only [SpaceTheory.castDeg_rfl]
  rw [← LinearMap.congr_fun ((h.system P).pathMap_slab_join A hh (by norm_num) hlev h₀
    ((h.reading P).isLevel_empty 0 one_pos) hlink hL ((h.system P).isLevelLink_link _) (d ())) _,
    LinearMap.comp_apply]
  erw [h.pathMap_sectClass hK Bs (ha ()) hh hlev hlink h₀]
  rw [← LinearMap.congr_fun ((h.system P).pathMap_slab_join A (show (-3 / 4 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) h₀ h₁ ((h.reading P).isLevel_empty 0 one_pos) hL hM
    ((h.system P).isLevelLink_link _) (d ())) _, LinearMap.comp_apply, hmap, LinearMap.smul_apply,
    map_smul, map_smul]
  exact congrArg (s • ·) (h.topClass_pathMap hT Bs 0 h₁ (by norm_num) (d ()) _)

end IsShellOver

end Lasagna.GlTwo

end
