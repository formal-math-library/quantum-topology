/-
Lemmas only: next to the faces of the sign of a rim the rank is the highest or zero.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.SampledClimb
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceCharts

/-!
# The rank next to the faces of the sign of a rim

In fine samplings of a sheet with an opposite rim the subsquares close to a face of sign `a` of
their sector have rank `2`, unless their own face has that sign; then they have rank `0`
(`FloerLinks.Lattice.HasOppositeRim.exists_rank_near`).  So ways along them to the common edge
or round a common vertex go through no lower ranks.
-/

noncomputable section

open Set Filter Topology Metric Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Sampling (point tilt)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ a d : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- Points close to each of two compact sets are close to their common part. -/
theorem exists_forall_mem_of_near {s t : Square} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hsub : s.carrier ∩ t.carrier ⊆ U) :
    ∃ η > 0, ∀ x, infDist x s.carrier ≤ η → infDist x t.carrier ≤ η → x ∈ U := by
  have hne : ∀ q : Square, q.carrier.Nonempty := fun q => ⟨ofCoord fun p => normalCoord p q.base,
    mem_carrier_of_pointCoord fun p => by rw [pointCoord_ofCoord]; split_ifs <;> simp⟩
  have hK : IsCompact ((cthickening 1 s.carrier) \ U) := (isCompact_carrier s).cthickening.diff hU
  obtain hempty | hKne := ((cthickening 1 s.carrier) \ U).eq_empty_or_nonempty
  · refine ⟨1, one_pos, fun x hx _ => by_contra fun hxU => ?_⟩
    obtain ⟨z, hz, hdist⟩ := (isCompact_carrier s).exists_infDist_eq_dist (hne s) x
    exact (hempty ▸ (⟨mem_cthickening_of_dist_le x z 1 _ hz (hdist ▸ hx), hxU⟩ :
      x ∈ cthickening 1 s.carrier \ U) : x ∈ (∅ : Set _))
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne
    ((continuous_infDist_pt s.carrier).max (continuous_infDist_pt t.carrier)).continuousOn
  set m := max (infDist x₀ s.carrier) (infDist x₀ t.carrier)
  have hm : 0 < m := by
    refine (le_max_of_le_left infDist_nonneg).lt_of_ne fun h0 => hx₀.2 (hsub ⟨?_, ?_⟩)
    all_goals
      refine ((isCompact_carrier _).isClosed.mem_iff_infDist_zero (hne _)).2
        (le_antisymm ?_ infDist_nonneg)
    · exact (le_max_left _ _).trans_eq h0.symm
    · exact (le_max_right _ _).trans_eq h0.symm
  refine ⟨min (m / 2) 1, by positivity, fun x hxs hxt => by_contra fun hxU => ?_⟩
  obtain ⟨z, hz, hdist⟩ := (isCompact_carrier s).exists_infDist_eq_dist (hne s) x
  have : m ≤ max (infDist x s.carrier) (infDist x t.carrier) :=
    hmin (⟨mem_cthickening_of_dist_le x z 1 _ hz
      (hdist ▸ hxs.trans (min_le_right _ _)), hxU⟩ : x ∈ cthickening 1 s.carrier \ U)
  linarith [max_le (hxs.trans (min_le_left _ _)) (hxt.trans (min_le_left _ _))]

/-- **The rank next to the faces of sign `a`** in a sector. -/
theorem HasOppositeRim.exists_rank_near (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hg : IsPlacedSheet N κ L c₀ P φ e g) (hrim : HasOppositeRim N a d L c₀ g)
    (ha : a = 1 ∨ a = -1) :
    ∃ η > 0, HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) → ∀ s up t ut f, L.IsFaceOf c₀ s up →
        ¬SameRegion L.sheets c₀ (s.cubeOn !up) → L.IsFaceOf c₀ t ut →
        InSector L.sheets (s.cubeOn up) (t.cubeOn ut) → L.sideFactor t ut = a →
        IsSubsquare M s f → (∃ z ∈ t.carrier, ‖point (M : ℝ)⁻¹ (f.cubeOn up) - z‖ < η) →
          (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f =
            if L.sideFactor s up = a then 0 else 2 := by
  classical
  have hex : ∀ C, ∃ G, SameRegion L.sheets c₀ C → IsCubeExtension N g C G := fun C => by
    by_cases hC : SameRegion L.sheets c₀ C
    · obtain ⟨G, hG, -⟩ := hg.exists_cubeExtension hN hac hC
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose G hG using hex
  -- for each pair of faces a distance
  have hpair : ∀ i : (L.squares × Bool) × (L.squares × Bool), ∃ η > 0,
      L.IsFaceOf c₀ i.1.1 i.1.2 → L.IsFaceOf c₀ i.2.1 i.2.2 →
      InSector L.sheets ((i.1.1 : Square).cubeOn i.1.2) ((i.2.1 : Square).cubeOn i.2.2) →
      L.sideFactor i.2.1 i.2.2 = a →
        ∀ x, infDist x (i.1.1 : Square).carrier ≤ η → infDist x (i.2.1 : Square).carrier ≤ η →
          1 / 4 < a * (G ((i.1.1 : Square).cubeOn i.1.2) x).im := by
    rintro ⟨⟨s, up⟩, t, ut⟩
    by_cases hfaces : L.IsFaceOf c₀ s up ∧ L.IsFaceOf c₀ t ut ∧
        InSector L.sheets ((s : Square).cubeOn up) ((t : Square).cubeOn ut) ∧
          L.sideFactor t ut = a
    swap
    · exact ⟨1, one_pos, fun h₁ h₂ h₃ h₄ => absurd ⟨h₁, h₂, h₃, h₄⟩ hfaces⟩
    obtain ⟨hs, ht, hsec, hta⟩ := hfaces
    obtain ⟨η, hη, h⟩ := exists_forall_mem_of_near (s := s) (t := t)
      (U := {x | 1 / 4 < a * (G ((s : Square).cubeOn up) x).im})
      (isOpen_lt continuous_const
        (continuous_const.mul (Complex.continuous_im.comp (hG _ hs.2).contDiff.continuous)))
      fun x ⟨hxs, hxt⟩ => by
        have hxC := mem_closedCube_of_mem_carrier hxt ut
        rw [mem_ofPred_eq, cubeExtension_eq_of_inSector hN hac hg hG hs.2 ht.2 hsec
          (mem_closedCube_of_mem_carrier hxs up) hxC]
        set v := cubeAt x
        have hclose : ∀ q, |pointCoord q x - normalCoord q v| < 1 := fun q => by
          have e : normalCoord q v = ⌊pointCoord q x⌋ := by cases q <;> rfl
          rw [e, abs_lt]
          constructor <;>
            linarith [Int.floor_le (pointCoord q x), Int.lt_floor_add_one (pointCoord q x)]
        obtain ⟨b, hb, hbu⟩ := exists_octantFace_of_close hxt hclose ut
        have hbc : octantCube v b = (t : Square).cubeOn ut := (cubeOn_eq_octantCube hb hbu).symm
        have hexp : IsExposed L.sheets v b (t : Square).plane :=
          show octantFace v b (t : Square).plane ∈ L.sheets from hb.symm ▸ ht.1
        have hreg : SameRegion L.sheets c₀ (octantCube v b) := by rw [hbc]; exact ht.2
        obtain ⟨Gs, hGs, he, -⟩ := hg.sector v b hreg
        rw [((hG _ ht.2).eq_sector hN hac hbc ht.2 hGs he hxC).1]
        have hplane : (normalCoord (t : Square).plane v : ℝ) = pointCoord (t : Square).plane x := by
          rw [pointCoord_eq_of_mem_carrier hxt]
          conv_rhs => rw [show (t : Square).base = (octantFace v b (t : Square).plane).base by
            rw [hb]]
          rw [normalCoord_base_octantFace, if_pos rfl]
        have := hrim.same v b hreg Gs ⟨hGs, he⟩ (b, (t : Square).plane)
          (mem_sectorFaces.2 ⟨.refl, hexp⟩) (by rw [L.faceUnit_eq_sideFactor hexp, hb, hbu, hta])
          (latticeSpace N x) ⟨(latticeSpace_mem_octantBox_iff hN).2 (hbc.symm ▸ hxC), by
            rw [latticeSpace_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne'), hplane]⟩
        linarith
    exact ⟨η, hη, fun _ _ _ _ => h⟩
  choose η hη hnear using hpair
  obtain ⟨η₀, hη₀, hmin⟩ : ∃ η₀ > 0, ∀ i, η₀ ≤ η i := by
    obtain hempty | hne := isEmpty_or_nonempty ((L.squares × Bool) × (L.squares × Bool))
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min η
      exact ⟨η i, hη i, hi⟩
  obtain ⟨r₀, hr₀⟩ := ((isCompact_iUnion fun q : L.squares =>
    isCompact_carrier (q : Square)).cthickening (r := 1)).isBounded.exists_norm_le
  refine ⟨η₀, hη₀, (holdsForFineSamplings_bounds N L c₀ g r₀ (show (0 : ℝ) < 1 / 8 by norm_num)
    one_pos (lt_min hη₀ one_pos) 0).mono
    fun M R δ l ⟨hR, hδ₀, hδ, _, hmesh, _, hgood⟩ c₁ hc₁ s up t ut f hs hother ht hsec hta hf
      ⟨z, hz, hpz⟩ => ?_⟩
  have hM := hgood.pos
  set p := point (M : ℝ)⁻¹ (f.cubeOn up)
  obtain ⟨y, hy, hpy⟩ := exists_point_near_subsquare hM hf up
  have hin : p ∈ cthickening 1 (⋃ q : L.squares, (q : Square).carrier) :=
    mem_cthickening_of_dist_le p y 1 _ (mem_iUnion.2 ⟨⟨s, hs.1⟩, hy⟩)
      (by rw [dist_eq_norm]; linarith [min_le_right η₀ 1])
  have hpR : ‖p‖ ≤ R := (hr₀ _ hin).trans hR
  have hbig := hnear ((⟨s, hs.1⟩, up), (⟨t, ht.1⟩, ut)) hs ht hsec hta p
    ((infDist_le_dist_of_mem hy).trans (by
      rw [dist_eq_norm]; linarith [min_le_left η₀ 1, hmin ((⟨s, hs.1⟩, up), (⟨t, ht.1⟩, ut))]))
    ((infDist_le_dist_of_mem hz).trans (by
      rw [dist_eq_norm]; linarith [hmin ((⟨s, hs.1⟩, up), (⟨t, ht.1⟩, ut))]))
  have hval : δ ≤ a * sheetValue N M g l (f.cubeOn up) := by
    rw [sheetValue, (hG _ hs.2).apply_centre hM hf, mul_add]
    have := hgood.tilt_le _ hpR
    have h₁ : |a * tilt l p| = |tilt l p| := by rcases ha with rfl | rfl <;> simp
    have := neg_abs_le (a * tilt l p)
    linarith
  have hns : f.cubeOn up ∉ slabCubes N M L c₀ g R δ l := fun h => by
    have := ((mem_slabCubes hM).1 h).2.2.1
    have := le_abs_self (a * sheetValue N M g l (f.cubeOn up))
    rw [abs_mul, show |a| = 1 by rcases ha with rfl | rfl <;> simp, one_mul] at this
    linarith
  rw [Layout.splitRank_eq (up := up) ((Layout.sameRegion_refined_iff hM).2
    (hc₁.symm.trans (hf.coarseCube_cubeOn hM up ▸ hs.2))) fun h => hother (by
      have := hc₁.trans ((Layout.sameRegion_refined_iff hM).1 h)
      rwa [hf.coarseCube_cubeOn hM] at this), (Layout.refined_keep hM hf).1, colourRank, if_neg hns]
  by_cases hsa : L.sideFactor s up = a
  · rw [if_pos hsa, if_neg fun h => ?_]
    have := nonneg_of_sheetAbove_eq h
    rw [hsa] at this
    linarith
  · rw [if_neg hsa, if_pos (sheetAbove_eq_of_pos ?_)]
    have hk := L.abs_sideFactor s up
    have : L.sideFactor s up = -a := by
      rcases (abs_eq zero_le_one).1 hk with e | e <;> rcases ha with rfl | rfl
      exacts [absurd e hsa, by rw [e, neg_neg], e, absurd e hsa]
    rw [this, neg_neg]
    linarith

end FloerLinks.Lattice

end
