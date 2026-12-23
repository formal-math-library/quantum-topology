/-
Lemmas only: a copy of the development in Detection/Proofs/Collar/SampledBase
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.CornerJoined
import Canon.Lemmas.FloerLinks.Detection.Lattice.ZoneSteps
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RankNearFaces

/-!
# The base of a climb at a rim

In fine samplings of a sheet with its rim opposite to a sign the subsquares of the other faces next
to the faces of that sign have rank `2` and those of these faces rank `0`.
Such a subsquare near a face of the sign in its sector is joined through such subsquares to the
corner subsquare at a common vertex of the two faces.  The sector sees both signs, so this corner is
joined to an entry round the vertex.

## Main results

* `FurtherTheory.GrigsbyNi.HasOppositeRim.exists_base_joined`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Relation Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Sampling (point)
open FloerLinks.Detection (refinedCurve refinedNext scaled SeesOneSign)
open scoped Manifold ContDiff

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Lattice

/-- Between points near two points of a square there are only points near points of it. -/
theorem exists_mem_carrier_near_of_between {s : Square} {z₁ z₂ x x₁ x₂ : ℝ × ℝ × ℝ} {η : ℝ}
    (hz₁ : z₁ ∈ s.carrier) (hz₂ : z₂ ∈ s.carrier) (h₁ : InBox z₁ (fun _ => η) x₁)
    (h₂ : InBox z₂ (fun _ => η) x₂)
    (hx : ∀ q, pointCoord q x ∈ uIcc (pointCoord q x₁) (pointCoord q x₂)) :
    ∃ z ∈ s.carrier, InBox z (fun _ => η) x := by
  refine ⟨ofCoord fun q => max (min (pointCoord q z₁) (pointCoord q z₂))
    (min (max (pointCoord q z₁) (pointCoord q z₂)) (pointCoord q x)),
    mem_carrier_of_pointCoord fun q => ?_, fun q => ?_⟩ <;> rw [pointCoord_ofCoord]
  · have a := pointCoord_mem_of_mem_carrier hz₁ q
    have b := pointCoord_mem_of_mem_carrier hz₂ q
    by_cases hq : q = s.plane
    · rw [if_pos hq] at a b ⊢
      rw [a, b, min_self, max_self, max_eq_left (min_le_left _ _)]
    · rw [if_neg hq] at a b ⊢
      exact ⟨le_max_of_le_left (le_min a.1 b.1),
        max_le (min_le_of_left_le a.2) (min_le_of_left_le (max_le a.2 b.2))⟩
  · obtain ⟨a, a'⟩ := abs_le.1 (h₁ q)
    obtain ⟨b, b'⟩ := abs_le.1 (h₂ q)
    rw [abs_le]
    rcases mem_uIcc.1 (hx q) with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      rcases le_total (pointCoord q z₁) (pointCoord q z₂) with d | d <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, d] <;>
      rcases le_total (pointCoord q z₁) (pointCoord q x) with e | e <;>
      rcases le_total (pointCoord q z₂) (pointCoord q x) with e' | e' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, e, e', d] <;>
      constructor <;> linarith

variable {N : ℕ} {L : Layout} {c₀ : Vertex} {g : Space → ℂ} {κ a d : ℝ}
  {P : Piece SphereThree} {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

open Classical in
/-- **Near the faces of the sign the subsquares of positive rank are joined to entries.** -/
theorem HasOppositeRim.exists_base_joined (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hrim : HasOppositeRim N a d L c₀ g) :
    ∃ η > 0, HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) →
      ∀ K S next (h : L.IsSampledAt K S next), c₀ ∉ K → ∀ f : (L.refined M).squares,
        0 < (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f →
        (∃ s up t ut, IsSubsquare M s f ∧ L.IsFaceOf c₀ s up ∧ L.IsFaceOf c₀ t ut ∧
          InSector L.sheets (s.cubeOn up) (t.cubeOn ut) ∧ L.sideFactor t ut = a ∧
          ∃ z ∈ t.carrier, ‖point (M : ℝ)⁻¹ ((f : Square).cubeOn up) - z‖ < η) →
        ∃ f' : (L.refined M).squares,
          (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f ≤
            (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f' ∧
          ((∃ u v, curveChain (refinedCurve M S next) (refinedNext M h.curve) u v ≠ 0 ∧
              (L.refined M).edgeValue f' u v ≠ 0) ∨
            ∃ x : (L.refined M).squares, ∃ s ∈ L.squares, ∃ t ∈ L.squares, t ≠ s ∧
              IsSubsquare M s f' ∧ IsSubsquare M t x ∧
              (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) x f' ∧
              ¬(L.refined M).Faces c₁ x) ∧
          ReflTransGen (fun x y : (L.refined M).squares =>
            (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f ≤
              (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ y ∧
              ((∃ s ∈ L.squares, IsNextSubsquare M s x y) ∨
                ∃ s t, s ≠ t ∧ IsSubsquare M s x ∧ IsSubsquare M t y ∧
                  (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) x y))
            f' f := by
  obtain ⟨η₁, hη₁, hnear⟩ := hrim.exists_rank_near hN hac hg ha
  obtain ⟨η, hη, hlt⟩ : ∃ η > 0, η < η₁ ∧ η ≤ 1 / 4 :=
    ⟨min (η₁ / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (half_lt_self hη₁),
      min_le_right _ _⟩
  refine ⟨η, hη, (hnear.and (holdsForFineSamplings_bounds N L c₀ g 0
    (show (0 : ℝ) < 1 by norm_num) one_pos hη 0)).mono ?_⟩
  rintro M R δ l ⟨hnear, -, -, -, -, hmesh, -, hl⟩ c₁ hc₁ K S next h hK f hpos
    ⟨s, up, t, ut, hf, hs, ht, hin, htsign, z, hz, hXz⟩
  have hM := hl.pos
  set slab := slabCubes N M L c₀ g R δ l
  set above := sheetAbove N M g l
  set T := (L.refined M).splitRank slab above c₁
  -- a vertex of both squares near the two points
  obtain ⟨y, hy, hXy⟩ := exists_point_near_subsquare hM hf up
  set v := nearestVertex ((1 / 2 : ℝ) • (y + z))
  have hclose : ∀ q, |pointCoord q y - normalCoord q v| < 1 ∧
      |pointCoord q z - normalCoord q v| < 1 := fun q => by
    have h₁ := abs_le.1 (norm_sub_le_iff_inBox.1 hXy q)
    have h₂ := abs_le.1 (norm_sub_le_iff_inBox.1 hXz.le q)
    have h₃ := abs_le.1 (abs_sub_nearestVertex ((1 / 2 : ℝ) • (y + z)) q)
    rw [show pointCoord q ((1 / 2 : ℝ) • (y + z)) = (pointCoord q y + pointCoord q z) / 2 by
      cases q <;> simp [pointCoord] <;> ring] at h₃
    change -(1 / 2) ≤ _ - (normalCoord q v : ℝ) ∧ _ - (normalCoord q v : ℝ) ≤ 1 / 2 at h₃
    simp only [abs_lt]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hlt.2]
  obtain ⟨os, hsf, hss⟩ := exists_octantFace_of_close hy (fun q => (hclose q).1) up
  obtain ⟨ot, htf, hts⟩ := exists_octantFace_of_close hz (fun q => (hclose q).2) ut
  have hsc := (cubeOn_eq_octantCube hsf hss).symm
  have htc := (cubeOn_eq_octantCube htf hts).symm
  have hsec : SameSector L.sheets v os ot := (inSector_iff hac).1 (hsc.symm ▸ htc.symm ▸ hin)
  -- the rank of the subsquares beside cubes of the sector near the face
  have hrank : ∀ (x : L.squares) o p b, SameSector L.sheets v os o →
      (x : Square) = octantFace v o p → IsSubsquare M x b → ∀ z' ∈ t.carrier,
      ‖point (M : ℝ)⁻¹ (b.cubeOn (o.side p)) - z'‖ ≤ η →
        T b = if L.sideFactor x (o.side p) = a then 0 else 2 := by
    intro x o p b ho hx hb z' hz' hbz
    have hcube : (x : Square).cubeOn (o.side p) = octantCube v o := by
      rw [hx, cubeOn_octantFace]
    have hreg : SameRegion L.sheets c₀ ((x : Square).cubeOn (o.side p)) := by
      rw [hcube]
      exact (hsc ▸ hs.2).trans ho.sameRegion
    exact hnear c₁ hc₁ x (o.side p) t ut b ⟨x.2, hreg⟩ (h.not_sameRegion_not hK x.2 hreg) ht
      ⟨v, o, ot, hcube.symm, htc, ho.symm.trans hsec⟩ htsign hb ⟨z', hz', hbz.trans_lt hlt.1⟩
  have hTf : ∀ b, IsSubsquare M s b → ∀ z' ∈ t.carrier,
      ‖point (M : ℝ)⁻¹ (b.cubeOn up) - z'‖ ≤ η →
        T b = if L.sideFactor s up = a then 0 else 2 := fun b hb z' hz' hbz => by
    have := hrank ⟨s, hs.1⟩ os s.plane b .refl hsf.symm hb z' hz' (by rwa [hss])
    rwa [hss] at this
  have hsa : L.sideFactor s up ≠ a := fun e => by
    have := hTf f hf z hz hXz.le
    rw [if_pos e] at this
    omega
  -- the sector sees both signs
  have hfactor : ∀ q u q' u', (L.neg q == u) = (L.neg q' == u') →
      L.sideFactor q u = L.sideFactor q' u' := fun q u q' u' e => by
    simp only [beq_eq_beq] at e
    simp only [Layout.sideFactor, e]
  have hmixed : ¬SeesOneSign (fun x : L.squares => (x : Square)) (fun x => L.orientation x) v os :=
    fun ⟨b, hb⟩ => by
    have e : Set.range (fun x : L.squares => (x : Square)) = L.sheets := Subtype.range_coe
    have h₁ := hb os s.plane ⟨s, hs.1⟩ (e.symm ▸ .refl) hsf.symm
    have h₂ := hb ot t.plane ⟨t, ht.1⟩ (e.symm ▸ hsec) htf.symm
    simp only [Layout.negSide_orientation, hss, hts] at h₁ h₂
    rw [BEq.comm] at h₁ h₂
    exact hsa ((hfactor _ _ _ _ (h₁.trans h₂.symm)).trans htsign)
  -- the vertex and the corner subsquares near it
  have hat : ∀ q, pointCoord q (ofCoord fun q => (normalCoord q v : ℝ)) = normalCoord q v :=
    pointCoord_ofCoord _
  have hvz : ofCoord (fun q => (normalCoord q v : ℝ)) ∈ t.carrier := htf ▸
    mem_carrier_octantFace_of_mem_closedCube (o := ot) (p := t.plane)
      (fun q => by rw [pointCoord_ofCoord, normalCoord_octantCube]; split <;> simp)
      (pointCoord_ofCoord _ _)
  have hcentre : ∀ o p, ‖point (M : ℝ)⁻¹ ((octantFace (scaled M v) o p).cubeOn (o.side p)) -
      ofCoord (fun q => (normalCoord q v : ℝ))‖ ≤ η := fun o p => by
    refine norm_sub_le_iff_inBox.2 fun q => ?_
    have hsc' : normalCoord q (scaled M v) = M * normalCoord q v := by cases q <;> rfl
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [hat, cubeOn_octantFace, pointCoord_point, normalCoord_octantCube, hsc']
    refine le_trans ?_ hmesh
    rw [abs_le]
    split <;> push_cast <;> constructor <;> field_simp <;> linarith
  have hTf2 : T f = 2 := by rw [hTf f hf z hz hXz.le, if_neg hsa]
  obtain ⟨f', t', ht', hf', hentry, hpath⟩ := Layout.exists_joined_corner (L := L) hM h
    (slab := slab) (above := above) (c₁ := c₁) (n := T f) (v := v) (o := os) (o₁ := os)
    (q := s.plane) (fun hk => hK (h.regions _ _ (hsc ▸ hs.2).symm hk))
    ((hsc ▸ hs.2).symm.trans hc₁) hmixed (t := ⟨s, hs.1⟩) .refl hsf.symm
    fun o' p ho' x hx hxsign => by
      have := hrank x o' p _ ho' hx
        (by rw [hx]; exact (isSubsquare_corner_iff hM v o' p _).2 rfl) _ hvz (hcentre o' p)
      rw [if_neg (fun e => hsa ((hfactor _ _ _ _ (by rw [hxsign, hss])).trans e))] at this
      rw [hTf2]
      exact this.ge
  refine ⟨f', hf', hentry, ?_⟩
  -- the path in the square to the subsquare
  have ht'sub : IsSubsquare M s (t' : Square) := by
    rw [ht']
    exact (isSubsquare_corner_iff hM v os _ _).2 hsf.symm
  refine (walk_subsquares (s := s) hM (Q := fun b => ∃ hb : b ∈ (L.refined M).squares,
      ReflTransGen _ f' ⟨b, hb⟩) ht'sub hf ?_ ⟨t'.2, hpath⟩).elim fun _ hp => hp
  intro x b hxb _ hbet _ ⟨_, hp⟩
  refine ⟨(Layout.mem_refined hM _).2 ⟨s, hs.1, hxb.isSubsquare.2⟩,
    hp.tail ⟨?_, .inl ⟨s, hs.1, hxb⟩⟩⟩
  obtain ⟨z', hz', hbz⟩ := exists_mem_carrier_near_of_between hvz hz
    (norm_sub_le_iff_inBox.1 (ht' ▸ hss ▸ hcentre os s.plane))
    (norm_sub_le_iff_inBox.1 hXz.le)
    (fun q => centre_mem_uIcc hxb.isSubsquare.2 ht'sub hf up fun hq => hbet q hq)
  change T f ≤ T b
  rw [hTf2, hTf b hxb.isSubsquare.2 z' hz' (norm_sub_le_iff_inBox.2 hbz), if_neg hsa]

end FurtherTheory.GrigsbyNi

end
