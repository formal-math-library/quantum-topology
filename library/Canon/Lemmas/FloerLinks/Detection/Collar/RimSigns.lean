/-
Lemmas only: the sign of an extended map on the faces of the boundary.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Band
import Canon.Lemmas.FloerLinks.Detection.Collar.Sectors
import Canon.Lemmas.FloerLinks.Detection.Collar.Weighted
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Components
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignShare

/-!
# Signs on the closed faces

Let the imaginary part of a map on the level `15 / 16` have the sign `a` where a face of the sign
`a` has some weight, and the other sign where none has any.  If a map between the sheets takes at
each point the value at the end of a line of the field, on a level close enough to that one, then
its continuous extensions to the closed sectors have the sign `a` on the closed faces of that sign
and the other sign on the other faces farther than half the overlap from them.

## Main results

* `FloerLinks.Lattice.exists_level_of_disjoint`: a closed set off a level is off a band.
* `FloerLinks.Lattice.exists_rimSigns`: the signs on the faces.
-/

open Grid.Cubical Finset Set Filter
open scoped Topology

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {neg : Square → Bool} {κ a m : ℝ} {v : Vertex}
  {o : Octant} {p : Plane} {y : ℝ × ℝ × ℝ}

/-- A closed set that misses the level `15 / 16` misses a band below it. -/
theorem exists_level_of_disjoint (hac : ∀ u, IsAcuteAt sheets u) (hfin : sheets.Finite)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {C : Set (ℝ × ℝ × ℝ)} (hC : IsClosed C)
    (hdis : ∀ q ∈ openCells sheets R, cellValue sheets κ q = 15 / 16 → q ∉ C) :
    ∃ b₀ < (15 / 16 : ℝ), ∀ q ∈ openCells sheets R,
      cellValue sheets κ q ∈ Icc b₀ (15 / 16) → q ∉ C := by
  set K := {q ∈ openCells sheets R | cellValue sheets κ q ∈ Icc (29 / 32 : ℝ) (15 / 16)} ∩ C
  have hK : IsCompact K :=
    (isCompact_band hac hfin hR hκ hκ₁ (by norm_num) (by norm_num)).inter_right hC
  rcases K.eq_empty_or_nonempty with h0 | hne
  · exact ⟨29 / 32, by norm_num, fun q hq hv hqC => (h0 ▸ ⟨⟨hq, hv⟩, hqC⟩ : q ∈ (∅ : Set _))⟩
  · obtain ⟨z, ⟨⟨hz, hzv⟩, hzC⟩, hmax⟩ := hK.exists_isMaxOn hne
      ((contDiffOn_cellValue hac hκ hκ₁).continuousOn.mono fun q hq => hq.1.1)
    have hzlt : cellValue sheets κ z < 15 / 16 :=
      hzv.2.lt_of_ne fun h => hdis z hz h hzC
    refine ⟨(cellValue sheets κ z + 15 / 16) / 2, by linarith, fun q hq hv hqC => ?_⟩
    have := hmax (show q ∈ K from ⟨⟨hq, by linarith [hv.1, hzv.1], hv.2⟩, hqC⟩)
    rw [mem_ofPred_eq] at this
    linarith [hv.1]

/-- The union of closed sets in the boxes of the vertices is closed. -/
theorem isClosed_iUnion_box {P : Vertex → Set (ℝ × ℝ × ℝ)} (hP : ∀ u, IsClosed (P u))
    (hbox : ∀ u, ∀ q ∈ P u, ∀ r, |pointCoord r q - normalCoord r u| ≤ 1) :
    IsClosed (⋃ u, P u) := by
  refine LocallyFinite.isClosed_iUnion (fun z => ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos,
    ?_⟩) hP
  obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖ + 2)
  have hfin : {u : Vertex | ∀ r, normalCoord r u ∈ Finset.Icc (-(n : ℤ)) n}.Finite :=
    ((((Finset.Icc (-(n : ℤ)) n) ×ˢ Finset.Icc (-(n : ℤ)) n) ×ˢ
      Finset.Icc (-(n : ℤ)) n).finite_toSet.image fun t => (⟨t.1.1, t.1.2, t.2⟩ : Vertex)).subset
        fun u hu => ⟨((u.x, u.y), u.z), Finset.mem_product.2
          ⟨Finset.mem_product.2 ⟨hu .yz, hu .xz⟩, hu .xy⟩, rfl⟩
  refine hfin.subset fun u ⟨q, hqP, hq⟩ r => ?_
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have h₁ := abs_le.1 (hbox u q hqP r)
  have h₂ := abs_le.1 ((abs_pointCoord_le r q).trans (norm_le_norm_add_norm_sub' q z))
  rw [Finset.mem_Icc]
  constructor
  · have : (-(n : ℤ) : ℝ) ≤ normalCoord r u := by push_cast; linarith
    exact_mod_cast this
  · have : (normalCoord r u : ℝ) ≤ (n : ℤ) := by push_cast; linarith
    exact_mod_cast this

/-- The points of a cube on the path to its centre are in its interior. -/
theorem toCentre_mem_openCube {c : Vertex} (hy : c ∈ cubesAt y) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ((1 - t) • y + t • ((c.x + 1 / 2 : ℝ), (c.y + 1 / 2 : ℝ), (c.z + 1 / 2 : ℝ))) ∈ openCube c :=
  fun r => by
    obtain ⟨h₁, h₂⟩ := hy r
    obtain ⟨ht₀, ht₁⟩ := ht
    cases r <;> simp [pointCoord, normalCoord] at h₁ h₂ ⊢ <;> constructor <;> nlinarith

/-- A point of an exposed face is not between the sheets. -/
theorem notMem_openCells_of_face (hac : ∀ u, IsAcuteAt sheets u) (he : IsExposed sheets v o p)
    (hy : octantCube v o ∈ cubesAt y) (hp : pointCoord p y = normalCoord p v) :
    y ∉ openCells sheets R := fun h => by
  have hflip : octantCube v (o.flip p) ∈ cubesAt y := fun r => by
    have hr := hy r
    rw [normalCoord_octantCube] at hr ⊢
    rcases eq_or_ne r p with rfl | hne
    · rw [hp, Octant.side_flip_self]
      cases o.side r <;> simp
    · rwa [Octant.side_flip_of_ne _ hne]
  exact (hac v).sameSector_flip_iff.1 (sameSector_of_pairwise hac h.2 hy hflip) he

/-- The nearer ends of a square see it as an exposed face of the same sign. -/
theorem exists_near_corner (he : IsExposed sheets v o p) (hy : octantCube v o ∈ cubesAt y)
    (hp : pointCoord p y = normalCoord p v) :
    ∃ (u : Vertex) (b : Octant), octantCube u b = octantCube v o ∧ IsExposed sheets u b p ∧
      faceUnit sheets neg u b p = faceUnit sheets neg v o p ∧
      normalCoord p u = normalCoord p v ∧ b.side p = o.side p ∧
      ∀ r, |pointCoord r y - normalCoord r u| ≤ 1 / 2 := by
  let u : Vertex :=
    let c := fun r : Plane => if r = p then normalCoord p v else normalCoord r (nearestVertex y)
    ⟨c .yz, c .xz, c .xy⟩
  have hu : ∀ r, normalCoord r u =
      if r = p then normalCoord p v else normalCoord r (nearestVertex y) := fun r => by
    cases r <;> rfl
  have hnear : ∀ r, |pointCoord r y - normalCoord r u| ≤ 1 / 2 := fun r => by
    rw [hu]
    rcases eq_or_ne r p with rfl | hr
    · rw [if_pos rfl, hp, sub_self, abs_zero]; norm_num
    · rw [if_neg hr]; exact abs_sub_nearestVertex y r
  obtain ⟨b, hb⟩ := exists_octant_of_isNear (v := u)
    (fun r => (hnear r).trans_lt (by norm_num)) hy
  have hside : b.side p = o.side p := by
    have e := congrArg (normalCoord p) hb
    rw [normalCoord_octantCube, normalCoord_octantCube, hu, if_pos rfl] at e
    cases h₁ : b.side p <;> cases h₂ : o.side p <;> (simp [h₁, h₂] at e ⊢) <;> omega
  have hflip : octantCube u (b.flip p) = octantCube v (o.flip p) := ext_normalCoord fun r => by
    have e := congrArg (normalCoord r) hb
    rw [normalCoord_octantCube, normalCoord_octantCube] at e ⊢
    rcases eq_or_ne r p with rfl | hr
    · rw [Octant.side_flip_self, Octant.side_flip_self, hu, if_pos rfl, hside]
    · rwa [Octant.side_flip_of_ne _ hr, Octant.side_flip_of_ne _ hr]
  have hface := octantFace_eq_of_cubes hb hflip
  refine ⟨u, b, hb, by rwa [IsExposed, hface], ?_, by rw [hu, if_pos rfl], hside, hnear⟩
  rw [faceUnit, faceUnit, IsNegFace, IsNegFace, IsExposed, IsExposed, hface, hside]

/-- A weight of a face is its two shares on its axis times the weights on the others. -/
theorem faceWeight_eq_mul (z : ℝ × ℝ × ℝ) : faceWeight v o p z =
    step (pointCoord p z - normalCoord p v) * (1 - step (pointCoord p z - normalCoord p v)) *
      crossWeight v p o z := by
  rw [faceWeight, octantWeight, ← mul_prod_erase planes _ (mem_planes p), crossWeight]
  cases o.side p <;> simp only [sideWeight, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] <;> ring

/-- **The signs on the closed faces.**  One margin `m` serves all layouts and overlaps. -/
theorem exists_rimSigns : ∃ m : ℝ, 0 < m ∧
    ∀ {sheets : Set Square} {R : Set Vertex} {neg : Square → Bool} {κ a : ℝ}
      {g : ℝ × ℝ × ℝ → ℂ}, (∀ u, IsAcuteAt sheets u) → sheets.Finite →
      (∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R)) →
      0 < κ → κ ≤ 1 / 16 → Continuous g →
      (∀ q ∈ openCells sheets R, cellValue sheets κ q = 15 / 16 →
        ∀ v o, IsNear v q → octantCube v o ∈ cubesAt q →
          (∀ f ∈ sectorFaces sheets v o, faceUnit sheets neg v f.1 f.2 = a →
            m ≤ faceWeight v f.1 f.2 (magnify κ v q) → 3 / 4 * ‖g q‖ < a * (g q).im) ∧
          ((∀ f ∈ sectorFaces sheets v o, faceUnit sheets neg v f.1 f.2 = a →
              faceWeight v f.1 f.2 (magnify κ v q) = 0) →
            a * (g q).im < -(3 / 4 * ‖g q‖))) →
      ∃ b₀ < (15 / 16 : ℝ), ∀ b, b₀ ≤ b → ∀ g' : ℝ × ℝ × ℝ → ℂ,
        (∀ x ∈ openCells sheets R, cellValue sheets κ x ≤ 15 / 16 →
          ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = x ∧
            (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
              ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) ∧
            b ≤ cellValue sheets κ (γ τ) ∧ cellValue sheets κ (γ τ) ≤ 15 / 16 ∧
            g' x = unitValue (g (γ τ))) →
        ∀ v o₀ (G : ℝ × ℝ × ℝ → ℂ), octantCube v o₀ ∈ R → Continuous G →
          Set.EqOn G g' (closedSector sheets v o₀ ∩ openCells sheets R) →
          ∀ o p y, SameSector sheets v o₀ o → IsExposed sheets v o p →
            octantCube v o ∈ cubesAt y → pointCoord p y = normalCoord p v →
            (faceUnit sheets neg v o p = a → 3 / 4 ≤ a * (G y).im) ∧
            ((∀ r, |pointCoord r y - normalCoord r v| ≤ 5 / 8) →
              (∀ f ∈ sectorFaces sheets v o₀, faceUnit sheets neg v f.1 f.2 = a →
                ∀ z, octantCube v f.1 ∈ cubesAt z → pointCoord f.2 z = normalCoord f.2 v →
                  ∃ r, κ / 2 < |pointCoord r y - pointCoord r z|) →
              a * (G y).im ≤ -(3 / 4)) := by
  classical
  obtain ⟨η, m, hη, hm, hmargin⟩ := exists_faceMargin
  refine ⟨m, hm, fun {sheets R neg κ a g} hac hfin hR hκ hκ₁ hg hlev => ?_⟩
  have hκ1 : κ ≤ 1 := hκ₁.trans (by norm_num)
  -- the places of the wrong sign form closed sets
  let box : Vertex → Set (ℝ × ℝ × ℝ) := fun u =>
    {q | ∀ r, |pointCoord r q - normalCoord r u| ≤ 11 / 16}
  let W : Vertex → Octant → Plane → Set (ℝ × ℝ × ℝ) := fun u b r =>
    {q | m ≤ faceWeight u b r (magnify κ u q)}
  let Z : Vertex → Octant → Plane → Set (ℝ × ℝ × ℝ) := fun u b r =>
    {q | faceWeight u b r (magnify κ u q) = 0}
  let C₁ : Set (ℝ × ℝ × ℝ) := {q | a * (g q).im ≤ 3 / 4 * ‖g q‖} ∩
    ⋃ u, box u ∩ ⋃ c : Octant, closedCube (octantCube u c) ∩
      ⋃ f ∈ {f ∈ sectorFaces sheets u c | faceUnit sheets neg u f.1 f.2 = a}, W u f.1 f.2
  let C₂ : Set (ℝ × ℝ × ℝ) := {q | -(3 / 4 * ‖g q‖) ≤ a * (g q).im} ∩
    ⋃ u, box u ∩ ⋃ c : Octant, closedCube (octantCube u c) ∩
      ⋂ f ∈ {f ∈ sectorFaces sheets u c | faceUnit sheets neg u f.1 f.2 = a}, Z u f.1 f.2
  have him : Continuous fun q => a * (g q).im :=
    continuous_const.mul (Complex.continuous_im.comp hg)
  have hbox : ∀ u, IsClosed (box u) := fun u => by
    simp only [box, Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le
      ((contDiff_pointCoord r).continuous.sub continuous_const).abs continuous_const
  have hbox' : ∀ u, ∀ q ∈ box u, ∀ r, |pointCoord r q - normalCoord r u| ≤ 1 :=
    fun u q hq r => (hq r).trans (by norm_num)
  have hwt : ∀ u b r, Continuous fun q => faceWeight u b r (magnify κ u q) := fun u b r =>
    (((contDiff_octantWeight u b).mul ((contDiff_sideWeight _).comp
      ((contDiff_pointCoord r).sub contDiff_const))).comp (contDiff_magnify κ u)).continuous
  have hC₁ : IsClosed C₁ :=
    (isClosed_le him (continuous_const.mul hg.norm)).inter (isClosed_iUnion_box
      (fun u => (hbox u).inter (isClosed_iUnion_of_finite fun c => (isClosed_closedCube _).inter
        (isClosed_biUnion_finset fun f _ => isClosed_le continuous_const (hwt u _ _))))
      fun u q hq => hbox' u q hq.1)
  have hC₂ : IsClosed C₂ :=
    (isClosed_le (continuous_const.mul hg.norm).neg him).inter (isClosed_iUnion_box
      (fun u => (hbox u).inter (isClosed_iUnion_of_finite fun c => (isClosed_closedCube _).inter
        (isClosed_biInter fun f _ => isClosed_eq (hwt u _ _) continuous_const)))
      fun u q hq => hbox' u q hq.1)
  obtain ⟨b₀, hb₀, hlow⟩ := exists_level_of_disjoint hac hfin hR hκ hκ1 (hC₁.union hC₂)
    fun q hqU hqv => by
      rintro (⟨h₁, hq⟩ | ⟨h₁, hq⟩) <;> obtain ⟨u, hu, hq⟩ := Set.mem_iUnion.1 hq <;>
        obtain ⟨c, hc, hq⟩ := Set.mem_iUnion.1 hq <;>
        have h := hlev q hqU hqv u c (fun r => (hu r).trans_lt (by norm_num)) hc
      · obtain ⟨f, hf, hfw⟩ := Set.mem_iUnion₂.1 hq
        exact (h.1 f (mem_filter.1 hf).1 (mem_filter.1 hf).2 hfw).not_ge h₁
      · exact (h.2 fun f hf hfa =>
          Set.mem_iInter₂.1 hq f (mem_filter.2 ⟨hf, hfa⟩)).not_ge h₁
  refine ⟨b₀, hb₀, fun b hb g' hg' v o₀ G ho₀ hG hEq o p y ho he hy hp => ?_⟩
  set cen : ℝ × ℝ × ℝ := (((octantCube v o).x + 1 / 2 : ℝ), ((octantCube v o).y + 1 / 2 : ℝ),
    ((octantCube v o).z + 1 / 2 : ℝ))
  have hcen : ∀ r, pointCoord r cen = normalCoord r (octantCube v o) + 1 / 2 := fun r => by
    cases r <;> rfl
  set x : ℝ → ℝ × ℝ × ℝ := fun t => (1 - t) • y + t • cen with hx
  have hxr : ∀ t r, pointCoord r (x t) = (1 - t) * pointCoord r y + t * pointCoord r cen :=
    fun t r => by cases r <;> rfl
  have hxc : Continuous x := by fun_prop
  have hx0 : x 0 = y := by simp [hx]
  have hev : ∀ {P : ℝ × ℝ × ℝ → Prop}, (∀ᶠ z in 𝓝 y, P z) → ∀ᶠ t in 𝓝[>] (0 : ℝ), P (x t) :=
    fun h => nhdsWithin_le_nhds (hxc.continuousAt.preimage_mem_nhds (by rwa [hx0]))
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ openCube (octantCube v o) ∧ 0 < t ∧ t ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    exact ⟨toCentre_mem_openCube hy ht, ht.1, ht.2⟩
  have hcube : octantCube v o ∈ R := mem_of_sameSector hR ho ho₀
  have hopen : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ openCells sheets R ∧
      G (x t) = g' (x t) ∧ octantCube v o ∈ cubesAt (x t) := hmem.mono fun t ht => by
    have hc : octantCube v o ∈ cubesAt (x t) := fun r => ⟨(ht.1 r).1.le, (ht.1 r).2.le⟩
    have hU := openCube_subset_openCells (sheets := sheets) hcube ht.1
    exact ⟨hU, hEq ⟨⟨_, ⟨o, ho, rfl⟩, hc⟩, hU⟩, hc⟩
  have hlim : Tendsto (fun t => a * (G (x t)).im) (𝓝[>] (0 : ℝ)) (𝓝 (a * (G y).im)) := by
    have := (((continuous_const (y := a)).mul (Complex.continuous_im.comp (hG.comp hxc))).tendsto'
      (0 : ℝ) (a * (G y).im) (by simp [hx0]))
    exact this.mono_left nhdsWithin_le_nhds
  have hyU := notMem_openCells_of_face (R := R) hac he hy hp
  have hval : ∀ᶠ t in 𝓝[>] (0 : ℝ), cellValue sheets κ (x t) ≤ 15 / 16 := by
    obtain ⟨u, c, hc, -, -, -, -, hnear⟩ := exists_near_corner (neg := neg) he hy hp
    have hu : IsNear u y := fun r => (hnear r).trans_lt (by norm_num)
    have hlt : sectorFun sheets u c (magnify κ u y) < 15 / 16 :=
      (sectorFun_magnify_le hac hR hκ hu (hc ▸ hcube) hyU).trans_lt (by norm_num)
    filter_upwards [hopen, hev (((contDiff_sectorFun.comp (contDiff_magnify κ u)).continuous
      |>.continuousAt.eventually (gt_mem_nhds hlt)).and (eventually_isNear hu))] with t ht ht'
    rw [cellValue_eq hac hκ hκ1 ht.1 ht'.2 (hc ▸ ht.2.2)]
    exact ht'.1.le
  -- the lines from points next to a face, seen from a vertex of it
  have key : ∀ u c, octantCube u c = octantCube v o → IsExposed sheets u c p →
      normalCoord p u = normalCoord p v →
      (∀ r, |pointCoord r y - normalCoord r u| ≤ 5 / 8) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ q, (∀ r, |pointCoord r q - pointCoord r (x t)| ≤ κ / 4) ∧
        q ∈ openCells sheets R ∧ cellValue sheets κ q ∈ Icc b₀ (15 / 16) ∧ q ∈ box u ∧
        (∃ c', SameSector sheets u c c' ∧ octantCube u c' ∈ cubesAt q) ∧
        m ≤ faceWeight u c p (magnify κ u q) ∧
        (G (x t)).im = ‖g q‖⁻¹ * (g q).im := by
    intro u c hc hce hpu hu
    have hκ' : 0 < η * κ := mul_pos hη hκ
    have hpos : 0 < octantWeight u c (magnify (η * κ) u y) ∧
        0 < octantWeight u (c.flip p) (magnify (η * κ) u y) := by
      constructor <;> refine octantWeight_pos_iff.2 fun r => sideWeight_pos_iff.2 ?_ <;>
        rw [pointCoord_magnify]
      all_goals
        have h₁ := (hc.symm ▸ hy : octantCube u c ∈ cubesAt y) r
        rw [normalCoord_octantCube] at h₁
      · rcases Bool.eq_false_or_eq_true (c.side r) with hs | hs <;>
          simp [hs, sideSgn] at h₁ ⊢
        · exact lt_of_lt_of_le (by norm_num) (div_nonneg (by linarith) hκ'.le)
        · rw [← neg_div]
          exact lt_of_lt_of_le (by norm_num) (div_nonneg (by linarith) hκ'.le)
      · rcases eq_or_ne r p with rfl | hr
        · rw [hpu, hp, sub_self, zero_div]
          norm_num
        rw [Octant.side_flip_of_ne _ hr]
        rcases Bool.eq_false_or_eq_true (c.side r) with hs | hs <;>
          simp [hs, sideSgn] at h₁ ⊢
        · exact lt_of_lt_of_le (by norm_num) (div_nonneg (by linarith) hκ'.le)
        · rw [← neg_div]
          exact lt_of_lt_of_le (by norm_num) (div_nonneg (by linarith) hκ'.le)
    have hwc : ∀ b, Continuous fun z => octantWeight u b (magnify (η * κ) u z) := fun b =>
      ((contDiff_octantWeight u b).comp (contDiff_magnify _ u)).continuous
    filter_upwards [hopen, hval, hmem, hev (((hwc c).continuousAt.eventually
      (lt_mem_nhds hpos.1)).and ((hwc (c.flip p)).continuousAt.eventually
        (lt_mem_nhds hpos.2)))] with t ⟨hU, hGx, hxc'⟩ hv ⟨_, ht₀, ht₁⟩ ⟨hw, hw'⟩
    obtain ⟨τ, γ, hτ, hγ0, hγ, hlo, hhi, hval'⟩ := hg' (x t) hU hv
    have hx5 : ∀ r, |pointCoord r (γ 0) - normalCoord r u| ≤ 5 / 8 := fun r => by
      rw [hγ0, hxr, hcen, ← hc, normalCoord_octantCube]
      obtain ⟨h₁, h₂⟩ := abs_le.1 (hu r)
      rw [abs_le]
      cases c.side r <;> simp <;> constructor <;> nlinarith
    obtain ⟨hmove, hweight⟩ := hmargin hac hκ hκ₁ hκ' le_rfl hτ hγ hhi hx5
      (o₀ := c) (hγ0 ▸ hc.symm ▸ hxc') .refl hce (hγ0 ▸ hw) (hγ0 ▸ hw')
    have hnear : ∀ s ∈ Icc (0 : ℝ) τ, ∀ r,
        |pointCoord r (γ s) - normalCoord r u| ≤ 11 / 16 := fun s hs r => by
      have := abs_sub_le (pointCoord r (γ s)) (pointCoord r (γ 0)) (normalCoord r u : ℝ)
      linarith [hmove s hs r, hx5 r]
    have hnear' : ∀ s ∈ Icc (0 : ℝ) τ, IsNear u (γ s) := fun s hs r =>
      (hnear s hs r).trans_lt (by norm_num)
    obtain ⟨c', hc'⟩ := exists_octantCube_mem (hnear' τ (right_mem_Icc.2 hτ))
    have hγc : ContinuousOn γ (Icc 0 τ) := fun s hs => by
      obtain ⟨-, k, -, hd⟩ := hγ s hs
      exact hd.continuousAt.continuousWithinAt
    have hsec : SameSector sheets u c c' := sameSector_of_isPreconnected (R := R) hac
      (isPreconnected_Icc.image γ hγc) (image_subset_iff.2 fun s hs => (hγ s hs).1)
      (fun z ⟨s, hs, e⟩ => e ▸ hnear' s hs) (mem_image_of_mem γ (left_mem_Icc.2 hτ))
      (hγ0 ▸ hc.symm ▸ hxc') (mem_image_of_mem γ (right_mem_Icc.2 hτ)) hc'
    refine ⟨γ τ, fun r => hγ0 ▸ hmove τ (right_mem_Icc.2 hτ) r, (hγ τ (right_mem_Icc.2 hτ)).1,
      ⟨hb.trans hlo, hhi⟩, hnear τ (right_mem_Icc.2 hτ), ⟨c', hsec, hc'⟩,
      (faceWeight_eq_mul _).symm ▸ hweight, ?_⟩
    rw [hGx, hval', unitValue]
    simp
  have hdiv : ∀ {N I : ℝ}, 0 ≤ N → 3 / 4 * N < I → 3 / 4 ≤ N⁻¹ * I ∨ N = 0 := fun hN h => by
    rcases hN.lt_or_eq with h' | h'
    · exact .inl (by rw [← div_eq_inv_mul, le_div_iff₀ h']; exact h.le)
    · exact .inr h'.symm
  have hnorm : ∀ {q : ℝ × ℝ × ℝ}, ‖g q‖ = 0 → a * (g q).im = 0 := fun h => by
    simp [norm_eq_zero.1 h]
  refine ⟨fun hfa => ?_, fun hv58 hfar => ?_⟩
  · obtain ⟨u, c, hc, hce, hunit, hpu, -, hu⟩ := exists_near_corner (neg := neg) he hy hp
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [key u c hc hce hpu fun r => (hu r).trans (by norm_num)] with t
      ⟨q, _, hqU, hqv, hqb, ⟨c', hsec, hc'⟩, hw, hval'⟩
    have h : 3 / 4 * ‖g q‖ < a * (g q).im := lt_of_not_ge fun hle => hlow q hqU hqv (.inl
      ⟨hle, Set.mem_iUnion.2 ⟨u, hqb, Set.mem_iUnion.2 ⟨c', hc', Set.mem_iUnion₂.2
        ⟨(c, p), mem_filter.2 ⟨mem_sectorFaces.2 ⟨hsec.symm, hce⟩, hunit.trans hfa⟩, hw⟩⟩⟩⟩)
    rw [hval', mul_left_comm]
    exact (hdiv (norm_nonneg _) h).resolve_right fun h0 => by simp [h0, hnorm h0] at h
  · refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
    -- the distances to the faces of the sign `a`
    have hgap : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ f ∈ sectorFaces sheets v o₀,
        faceUnit sheets neg v f.1 f.2 = a → ∀ q, (∀ r, |pointCoord r q - pointCoord r (x t)| ≤
          κ / 4) → faceWeight v f.1 f.2 (magnify κ v q) = 0 := by
      refine (Finset.eventually_all _).2 fun f hf => ?_
      by_cases hfa : faceUnit sheets neg v f.1 f.2 = a
      swap
      · exact Filter.Eventually.of_forall fun t h => absurd h hfa
      let z := ofCoord fun r => if r = f.2 then (normalCoord r v : ℝ) else normalCoord r v +
        sideSgn (f.1.side r) * max 0 (sideSgn (f.1.side r) * (pointCoord r y - normalCoord r v))
      have hz : ∀ r, pointCoord r z = if r = f.2 then (normalCoord r v : ℝ) else normalCoord r v +
          sideSgn (f.1.side r) * max 0 (sideSgn (f.1.side r) *
            (pointCoord r y - normalCoord r v)) := fun r => pointCoord_ofCoord _ r
      obtain ⟨r, hr⟩ := hfar f hf hfa z (fun r => by
        rw [normalCoord_octantCube, hz]
        obtain ⟨h₁, h₂⟩ := abs_le.1 (hv58 r)
        cases hs : f.1.side r <;> simp [sideSgn] <;> split_ifs <;>
          constructor <;> rcases max_cases (0 : ℝ) (pointCoord r y - normalCoord r v) with e | e <;>
            rcases max_cases (0 : ℝ) ((normalCoord r v : ℝ) - pointCoord r y) with e' | e' <;>
              linarith [e.1, e'.1, e.2, e'.2]) (by rw [hz, if_pos rfl])
      have hclose : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          |pointCoord r (x t) - pointCoord r y| < |pointCoord r y - pointCoord r z| - κ / 2 :=
        hev (((contDiff_pointCoord r).continuous.sub continuous_const).abs.continuousAt.eventually
          (gt_mem_nhds (by simpa using hr)))
      filter_upwards [hclose] with t ht _ q hq
      by_contra hne
      obtain ⟨hw, hw'⟩ := faceWeight_ne_zero_iff.1 hne
      have hq₁ := abs_le.1 (hq r)
      have ht' := abs_lt.1 ht
      have hlow := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 hw) r)
      have hhigh := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 hw') r)
      rw [pointCoord_magnify, mul_div, lt_div_iff₀ hκ] at hlow hhigh
      rw [hz] at hr ht'
      rcases eq_or_ne r f.2 with rfl | hrp
      · rw [Octant.side_flip_self] at hhigh
        simp only [if_true] at hr ht'
        cases hs : f.1.side f.2 <;> simp [hs, sideSgn] at hlow hhigh <;>
          rcases abs_cases (pointCoord f.2 y - (normalCoord f.2 v : ℝ)) with e | e <;>
            linarith [e.1]
      · simp only [if_neg hrp] at hr ht'
        cases hs : f.1.side r <;> simp [hs, sideSgn] at hlow hr ht'
        · rcases le_total (0 : ℝ) ((normalCoord r v : ℝ) - pointCoord r y) with e | e
          · simp [max_eq_right e] at hr; linarith
          · simp [max_eq_left e] at hr ht'
            rcases abs_cases (pointCoord r y - (normalCoord r v : ℝ)) with e' | e' <;>
              linarith [e'.1]
        · rcases le_total (0 : ℝ) (pointCoord r y - (normalCoord r v : ℝ)) with e | e
          · simp [max_eq_right e] at hr; linarith
          · simp [max_eq_left e] at hr ht'
            rcases abs_cases (pointCoord r y - (normalCoord r v : ℝ)) with e' | e' <;>
              linarith [e'.1]
    filter_upwards [hgap, key v o rfl he rfl hv58] with t hgap
      ⟨q, hqx, hqU, hqv, hqb, ⟨c', hsec, hc'⟩, _, hval'⟩
    have h : a * (g q).im < -(3 / 4 * ‖g q‖) := lt_of_not_ge fun hle => hlow q hqU hqv (.inr
      ⟨hle, Set.mem_iUnion.2 ⟨v, hqb, Set.mem_iUnion.2 ⟨c', hc', Set.mem_iInter₂.2
        fun f hf => hgap f (mem_sectorFaces.2
          ⟨(ho.trans hsec).trans (mem_sectorFaces.1 (mem_filter.1 hf).1).1,
            (mem_sectorFaces.1 (mem_filter.1 hf).1).2⟩) (mem_filter.1 hf).2 q hqx⟩⟩⟩)
    have h' := (hdiv (norm_nonneg _) (show 3 / 4 * ‖g q‖ < -(a * (g q).im) by linarith)
      ).resolve_right fun h0 => by simp [h0, hnorm h0] at h
    rw [hval', mul_left_comm]
    linarith

end FloerLinks.Lattice
