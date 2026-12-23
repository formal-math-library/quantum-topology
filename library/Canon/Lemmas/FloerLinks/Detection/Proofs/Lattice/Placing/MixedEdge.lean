/-
Lemmas only: a map in normal form is straight where faces of both signs meet.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.MixedMargin
import Canon.Lemmas.FloerLinks.Detection.Collar.Sectors
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CollarMotion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.MiddleSlab
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Transversal

/-!
# Straight at the mixed edges

Near a point where a negative and a positive face of a sector meet, the inner points of the cubes
of the sector are mixed at a tiny overlap, so their lines of the field end where the balance is at
most one constant less than one.  There the map turns linearly along the axis of a middle slab,
which can only be the axis of the common edge.  So where the map is one it is constant across that
edge and straight along it.

## Main results

* `FloerLinks.Lattice.exists_balance_isStraightAtMixed`
-/

noncomputable section

open Set Filter Topology Metric Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ v v' : Vertex} {o a b : Octant} {p q : Plane}
  {x : ℝ × ℝ × ℝ}

/-- A square between two cubes at a point is seen with the same sides from any vertex near it. -/
theorem exists_octant_face_at_vertex (hv' : IsNear v' x) (h : octantCube v a ∈ cubesAt x)
    (h' : octantCube v (a.flip p) ∈ cubesAt x) :
    ∃ a', octantCube v' a' = octantCube v a ∧ octantCube v' (a'.flip p) = octantCube v (a.flip p) ∧
      octantFace v' a' p = octantFace v a p ∧ a'.side p = a.side p := by
  obtain ⟨u, hu⟩ := exists_octant_of_isNear hv' h
  obtain ⟨w, hw⟩ := exists_octant_of_isNear hv' h'
  have hne : a.side p ≠ (a.flip p).side p := by simp
  obtain ⟨hflip, hface⟩ := sameSector_of_octantCube_eq.flip_eq hne hu.symm hw.symm
  refine ⟨u, hu, hflip.symm, hface.symm, ?_⟩
  have e₁ := congrArg (normalCoord p) hu
  have e₂ := congrArg (normalCoord p) hflip
  simp only [normalCoord_octantCube, Octant.side_flip_self] at e₁ e₂
  cases ha : a.side p <;> cases hb : u.side p <;> simp [ha, hb] at e₁ e₂ ⊢ <;> omega

/-- A point on the plane of a face of a cube at it has the cube across the plane at it too. -/
theorem octantCube_flip_mem_cubesAt (h : octantCube v a ∈ cubesAt x)
    (hp : pointCoord p x = normalCoord p v) : octantCube v (a.flip p) ∈ cubesAt x := by
  intro r
  obtain ⟨h₁, h₂⟩ := h r
  rw [normalCoord_octantCube] at h₁ h₂ ⊢
  rcases eq_or_ne r p with rfl | hr
  · rw [Octant.side_flip_self]
    cases a.side r <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true,
      if_false, Int.cast_sub, Int.cast_one, sub_zero] <;> constructor <;> linarith
  · rw [Octant.side_flip_of_ne _ hr]
    exact ⟨h₁, h₂⟩

/-- Where two faces of a sector of different signs meet, two coordinates are those of the
vertex. -/
theorem exists_meeting_axis (hac : IsAcuteAt L.sheets v) (hab : SameSector L.sheets v a b)
    (hap : IsExposed L.sheets v a p) (hbq : IsExposed L.sheets v b q)
    (hne : (a, p) ≠ (b, q)) (ha : octantCube v a ∈ cubesAt x) (hb : octantCube v b ∈ cubesAt x)
    (hxp : pointCoord p x = normalCoord p v) (hxq : pointCoord q x = normalCoord q v) :
    ∃ r, ∀ s, s ≠ r → pointCoord s x = normalCoord s v := by
  have hthird : ∀ s t : Plane, s ≠ t → ∃ r, ∀ u, u ≠ r → u = s ∨ u = t := fun s t h => by
    cases s <;> cases t <;> first
      | exact absurd rfl h
      | (refine ⟨.xy, fun u hu => ?_⟩; cases u <;> simp at hu ⊢; done)
      | (refine ⟨.xz, fun u hu => ?_⟩; cases u <;> simp at hu ⊢; done)
      | (refine ⟨.yz, fun u hu => ?_⟩; cases u <;> simp at hu ⊢)
  obtain ⟨s, hsp, hs⟩ : ∃ s, s ≠ p ∧ pointCoord s x = normalCoord s v := by
    rcases eq_or_ne q p with rfl | hqp
    swap
    · exact ⟨q, hqp, hxq⟩
    have hside := hac a b q hab hap hbq
    obtain ⟨s, hs⟩ : ∃ s, a.side s ≠ b.side s := by
      by_contra! h
      exact hne (Prod.ext (Octant.ext_side h) rfl)
    refine ⟨s, fun e => hs (e ▸ hside), ?_⟩
    obtain ⟨h₁, h₂⟩ := ha s
    obtain ⟨h₃, h₄⟩ := hb s
    rw [normalCoord_octantCube] at h₁ h₂ h₃ h₄
    cases ea : a.side s <;> cases eb : b.side s <;> simp [ea, eb] at hs h₁ h₂ h₃ h₄ <;> linarith
  obtain ⟨r, hr⟩ := hthird s p hsp
  exact ⟨r, fun u hu => (hr u hu).elim (fun e => e ▸ hs) fun e => e ▸ hxp⟩

/-- A face is weighted on both sides near each point of it, at every overlap. -/
theorem faceWeight_magnify_ne_zero {w : ℝ × ℝ × ℝ} {κ' ε : ℝ} (hκ' : 0 < κ') (hε : ε ≤ κ' / 4)
    (h : octantCube v a ∈ cubesAt x) (hp : pointCoord p x = normalCoord p v)
    (hw : ∀ r, |pointCoord r w - pointCoord r x| < ε) :
    faceWeight v a p (magnify κ' v w) ≠ 0 := by
  have key : ∀ a', octantCube v a' ∈ cubesAt x → 0 < octantWeight v a' (magnify κ' v w) :=
    fun a' ha' => octantWeight_pos_iff.2 fun r => sideWeight_pos_iff.2 <| by
      obtain ⟨h₁, h₂⟩ := ha' r
      obtain ⟨h₃, h₄⟩ := abs_lt.1 (hw r)
      rw [normalCoord_octantCube] at h₁ h₂
      rw [pointCoord_magnify, mul_div_assoc', lt_div_iff₀ hκ']
      cases hs : a'.side r <;> simp [sideSgn, hs] at h₁ h₂ ⊢ <;> linarith
  exact faceWeight_ne_zero_iff.2 ⟨key a h, key _ (octantCube_flip_mem_cubesAt h hp)⟩

/-- Below seven eighths where a sector reaches an exposed face. -/
theorem sectorFun_magnify_le_of_isExposed (hac : IsAcuteAt L.sheets v) (hκ : 0 < κ)
    (hap : IsExposed L.sheets v a p) (h : octantCube v (a.flip p) ∈ cubesAt x) :
    sectorFun L.sheets v a (magnify κ v x) ≤ 7 / 8 := by
  have hout : ¬SameSector L.sheets v a (a.flip p) := fun hs =>
    hac.sameSector_flip_iff.1 hs hap
  linarith [sectorFun_add_octantWeight_le (p := magnify κ v x) hout,
    eighth_le_octantWeight_magnify hκ h]

/-- **Straight at the mixed edges.**  There is one `c < 1` such that an extended map is straight
where faces of both signs meet, if the lines of the field end in a band where the ends of balance
at most `c` lie in a set from which, near the value one, it is linear along middle slabs. -/
theorem exists_balance_isStraightAtMixed : ∃ c : ℝ, c < 1 ∧
    ∀ {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {g₂ : Space → ℂ} {r : Space → ℝ × ℝ × ℝ}
      {K : Set Space} {b δ : ℝ},
      0 < N → (∀ u, IsAcuteAt L.sheets u) → 0 < κ → κ ≤ 1 / 16 → 0 < δ →
      (∀ y ∈ openRegion N L.sheets c₀,
        sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
          ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧ γ τ = r y ∧
            (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} ∧
              ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
            cellValue L.sheets κ (γ τ) ∈ Icc b (15 / 16)) →
      (∀ z ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets z ∈ Icc b (15 / 16) →
        IsBalancedWithin N κ L c z → z ∈ K) →
      (∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ 15 / 16 →
        (∃ z ∈ K, latticeCoords N z = r y) → ‖g₂ y - 1‖ < δ →
          ∃ q, y ∈ middleSlab N q ∧ ∃ a t : ℝ, a ≠ 0 ∧
            ∀ᶠ z in 𝓝 y, spaceValue N κ L.sheets z ≤ 15 / 16 →
              g₂ z = Complex.exp ((a * (z (axisIndex q) - t) : ℝ) * Complex.I)) →
      IsStraightAtMixed N L c₀ g₂ := by
  obtain ⟨η, c, hη, hc, hfine⟩ := exists_balanceMargin_fine
  refine ⟨c, hc, fun {N κ L c₀ g₂ r K b δ} hN hac hκ hκ₁ hδ hend hK hslab v o G hreg hG hGg a p
    a' p' ha hap hneg ha' hap' hpos y hy hy1 => ?_⟩
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  set x := latticeCoords N y
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hax : octantCube v a ∈ cubesAt x := mem_octantBox_iff.1 hy.1.1
  have ha'x : octantCube v a' ∈ cubesAt x := mem_octantBox_iff.1 hy.2.1
  have hxp : pointCoord p x = normalCoord p v := by rw [pointCoord_latticeCoords]; exact hy.1.2
  have hxp' : pointCoord p' x = normalCoord p' v := by rw [pointCoord_latticeCoords]; exact hy.2.2
  have hne : (a, p) ≠ (a', p') := fun e => hpos (by cases e; exact hneg)
  obtain ⟨ρ, hρ⟩ := exists_meeting_axis (hac v) (ha.symm.trans ha') hap hap' hne hax ha'x hxp hxp'
  -- the vertex nearest to the point
  set v' := nearestVertex x
  have hv' : IsNear v' x := isNear_nearestVertex x
  obtain ⟨u, hu, huf, hface, hside⟩ :=
    exists_octant_face_at_vertex hv' hax (octantCube_flip_mem_cubesAt hax hxp)
  obtain ⟨u', hu', -, hface', hside'⟩ :=
    exists_octant_face_at_vertex hv' ha'x (octantCube_flip_mem_cubesAt ha'x hxp')
  have hue : IsExposed L.sheets v' u p := by rw [IsExposed, hface]; exact hap
  have hue' : IsExposed L.sheets v' u' p' := by rw [IsExposed, hface']; exact hap'
  have hun : IsNegFace L.sheets L.neg v' u p := ⟨hue, by rw [hface, hside]; exact hneg.2⟩
  have hup : ¬IsNegFace L.sheets L.neg v' u' p' := fun h => hpos
    ⟨hap', by rw [← hface', ← hside']; exact h.2⟩
  have huu' : SameSector L.sheets v' u u' :=
    sameSector_of_octantCube_eq (hac v) (ha.symm.trans ha') hu.symm hu'.symm
  -- how near
  set κ' := min (η * κ) κ
  have hκ' : 0 < κ' := lt_min (mul_pos hη hκ) hκ
  have hnb : ∀ᶠ w in 𝓝 y, (∀ s, |pointCoord s (latticeCoords N w) - pointCoord s x| < κ' / 4) ∧
      sectorFun L.sheets v' u (magnify κ v' (latticeCoords N w)) < 15 / 16 ∧ ‖G w - 1‖ < δ := by
    have hlc : Continuous (latticeCoords N) := hT ▸ T.continuous
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · have hs : ∀ s ∈ planes, ∀ᶠ w in 𝓝 y,
          |pointCoord s (latticeCoords N w) - pointCoord s x| < κ' / 4 := fun s _ =>
        ((((contDiff_pointCoord s).continuous.comp hlc).sub continuous_const).abs).continuousAt
          |>.eventually_lt continuousAt_const (by simpa [x] using hκ')
      exact ((planes.eventually_all).2 hs).mono fun w hw s => hw s (mem_planes s)
    · refine ((contDiff_sectorFun.continuous.comp
        ((contDiff_magnify κ v').continuous.comp hlc)).continuousAt).eventually_lt
          continuousAt_const ?_
      refine (sectorFun_magnify_le_of_isExposed (hac v') hκ hue ?_).trans_lt (by norm_num)
      rw [huf]
      exact octantCube_flip_mem_cubesAt hax hxp
    · exact (hG.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
        (by simp [hy1, hδ])
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnb
  -- the inner points near the point of a cube of the sector there
  set V : Octant → Set Space := fun o' =>
    {w | latticeCoords N w ∈ openCube (octantCube v o')} ∩ ball y ε
  have hin : ∀ o', SameSector L.sheets v o o' → octantCube v o' ∈ cubesAt x → ∀ w ∈ V o',
      w ∈ openRegion N L.sheets c₀ ∧ g₂ w = G w ∧ w ∈ sectorBox N L.sheets v o ∧
        spaceValue N κ L.sheets w < 15 / 16 ∧ ∃ q, q = ρ ∧ w ∈ middleSlab N q ∧
          ∃ a t : ℝ, a ≠ 0 ∧ ∀ᶠ z in 𝓝 w, spaceValue N κ L.sheets z ≤ 15 / 16 →
            g₂ z = Complex.exp ((a * (z (axisIndex q) - t) : ℝ) * Complex.I) := by
    intro o' ho' ho'x w ⟨hwc, hwb⟩
    obtain ⟨hwx, hwv, hwG⟩ := hball w hwb
    have hcell : latticeCoords N w ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} :=
      openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c})
        (hreg.trans ho'.sameRegion) hwc
    have hwU : w ∈ openRegion N L.sheets c₀ := by rw [openRegion_eq hac]; exact hcell
    have hwc' : octantCube v o' ∈ cubesAt (latticeCoords N w) := fun s =>
      ⟨(hwc s).1.le, (hwc s).2.le⟩
    have hwS : w ∈ sectorBox N L.sheets v o :=
      mem_iUnion₂.2 ⟨o', ho', mem_octantBox_iff.2 hwc'⟩
    have hgG : g₂ w = G w := (hGg ⟨hwS, hwU⟩).symm
    have hκ'4 : κ' / 4 ≤ 1 / 64 := by
      linarith [min_le_right (η * κ) κ]
    have hnear : ∀ s, |pointCoord s (latticeCoords N w) - normalCoord s v'| ≤ 5 / 8 := fun s => by
      linarith [abs_sub_le (pointCoord s (latticeCoords N w)) (pointCoord s x) (normalCoord s v'),
        hwx s, abs_sub_nearestVertex x s]
    obtain ⟨o₁, ho₁⟩ := exists_octant_of_isNear hv' ho'x
    have ho₁w : octantCube v' o₁ ∈ cubesAt (latticeCoords N w) := ho₁.symm ▸ hwc'
    have hsec : SameSector L.sheets v' o₁ u :=
      sameSector_of_octantCube_eq (hac v) (ho'.symm.trans ha) ho₁.symm hu.symm
    have hwn : IsNear v' (latticeCoords N w) := fun s => (hnear s).trans_lt (by norm_num)
    have hval : spaceValue N κ L.sheets w < 15 / 16 := by
      rw [spaceValue, cellValue_eq hac hκ (hκ₁.trans (by norm_num)) hcell hwn ho₁w,
        sectorFun, ← sector_eq_of_sameSector hsec]
      exact hwv
    refine ⟨hwU, hgG, hwS, hval, ?_⟩
    obtain ⟨τ, γ, hτ, hγ0, hγe, hγ, hγb⟩ := hend w hwU hval.le
    -- the end of the line is balanced
    obtain ⟨z, hz⟩ : ∃ z, latticeCoords N z = γ τ :=
      ⟨T.symm (γ τ), by rw [← hT, T.apply_symm_apply]⟩
    have hzU : z ∈ openRegion N L.sheets c₀ := by
      rw [openRegion_eq hac, mem_preimage, hz]
      exact (hγ τ (right_mem_Icc.2 hτ)).1
    have hzv : spaceValue N κ L.sheets z ∈ Icc b (15 / 16) := by rw [spaceValue, hz]; exact hγb
    have hsigns : ∀ s ∈ ({1, -1} : Set ℝ), ∃ o p, (o, p) ∈ sectorFaces L.sheets v' o₁ ∧
        faceUnit L.sheets L.neg v' o p = s ∧
          faceWeight v' o p (magnify κ' v' (γ 0)) ≠ 0 := by
      intro s hs
      rcases hs with rfl | rfl
      · refine ⟨u', p', mem_sectorFaces.2 ⟨hsec.trans huu', hue'⟩, if_neg hup, ?_⟩
        rw [hγ0]
        refine faceWeight_magnify_ne_zero (x := x) hκ' le_rfl (hu'.symm ▸ ha'x) ?_ hwx
        rw [hxp']
        have := congrArg (normalCoord p') hu'
        simp only [normalCoord_octantCube, hside'] at this
        exact_mod_cast (by omega : normalCoord p' v = normalCoord p' v')
      · refine ⟨u, p, mem_sectorFaces.2 ⟨hsec, hue⟩, if_pos hun, ?_⟩
        rw [hγ0]
        refine faceWeight_magnify_ne_zero (x := x) hκ' le_rfl (hu.symm ▸ hax) ?_ hwx
        rw [hxp]
        have := congrArg (normalCoord p) hu
        simp only [normalCoord_octantCube, hside] at this
        exact_mod_cast (by omega : normalCoord p v = normalCoord p v')
    have hbal : IsBalancedWithin N κ L c z := by
      have := hfine (neg := L.neg) hac hκ hκ₁ hκ' (min_le_left _ _) hτ hγ hγb.2
        (fun s => by rw [hγ0]; exact hnear s) (by rw [hγ0]; exact ho₁w) hsigns
        (nearestVertex (γ τ)) (nearOctant (γ τ)) (isNear_nearestVertex _) (nearOctant_mem _)
      rw [← hz] at this
      exact this
    obtain ⟨q, hq, hev⟩ := hslab w hwU hval.le ⟨z, hK z hzU hzv hbal, hz.trans hγe⟩ (hgG ▸ hwG)
    refine ⟨q, by_contra fun hqρ => ?_, hq, hev⟩
    obtain ⟨m, -, hm⟩ := hq
    have hq' := hwx q
    rw [hρ q hqρ, pointCoord_latticeCoords] at hq'
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
    obtain ⟨h₃, h₄⟩ := abs_lt.1 hq'
    have e₁ : (m : ℝ) < normalCoord q v := by linarith
    have e₂ : (normalCoord q v : ℝ) < m + 1 := by linarith
    norm_cast at e₁ e₂
    omega
  -- the inner points are dense and there are some
  have hmem : ∀ o', octantCube v o' ∈ cubesAt x → (V o').Nonempty := fun o' ho' => by
    have h := mem_closure_openCube ho'
    have h' : y ∈ closure {w | latticeCoords N w ∈ openCube (octantCube v o')} := by
      show y ∈ closure (latticeCoords N ⁻¹' openCube (octantCube v o'))
      rw [← hT, ← T.coe_toHomeomorph, ← T.toHomeomorph.preimage_closure]
      show T y ∈ closure (openCube (octantCube v o'))
      rw [hT]
      exact h
    obtain ⟨w, hwb, hw⟩ := mem_closure_iff_nhds.1 h' _ (ball_mem_nhds y hε)
    exact ⟨w, hw, hwb⟩
  -- the coordinate along the edge is off the lattice
  have hint : ∀ n : ℤ, y (axisIndex ρ) * N ≠ n := by
    obtain ⟨w, hw⟩ := hmem a hax
    obtain ⟨-, -, -, -, q, rfl, ⟨m, -, hm⟩, -⟩ := hin a ha hax w hw
    intro n hn
    have hqx := (hball w hw.2).1 q
    simp only [x, pointCoord_latticeCoords] at hqx
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
    obtain ⟨h₃, h₄⟩ := abs_lt.1 hqx
    have hκ'κ : κ' ≤ 1 / 16 := (min_le_right _ _).trans hκ₁
    have e₁ : (m : ℝ) < n := by linarith
    have e₂ : (n : ℝ) < m + 1 := by linarith
    norm_cast at e₁ e₂
    omega
  refine ⟨ρ, hint, ?_⟩
  set e : Space := EuclideanSpace.single (axisIndex ρ) (1 : ℝ)
  have hevc : ∀ᶠ z in 𝓝 y, cubesAt (latticeCoords N z) ⊆ cubesAt x := by
    have := (T.continuous.tendsto y).eventually (eventually_cubesAt_subset (T y))
    rwa [hT] at this
  filter_upwards [hevc, ball_mem_nhds y hε] with z hzc hzb hzS
  obtain ⟨o', ho', hzo'⟩ := mem_iUnion₂.1 hzS
  have hzc' : octantCube v o' ∈ cubesAt (latticeCoords N z) := mem_octantBox_iff.1 hzo'
  have ho'x := hzc hzc'
  set t := z (axisIndex ρ) - y (axisIndex ρ) with ht
  -- inner points with one coordinate along the edge have one value
  have hconv : Convex ℝ (V o') := by
    refine Convex.inter (fun w₁ h₁ w₂ h₂ s₁ s₂ hs₁ hs₂ hs s => ?_) (convex_ball y ε)
    have e : pointCoord s (latticeCoords N (s₁ • w₁ + s₂ • w₂)) =
        s₁ * pointCoord s (latticeCoords N w₁) + s₂ * pointCoord s (latticeCoords N w₂) := by
      simp only [pointCoord_latticeCoords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    obtain ⟨l₁, r₁⟩ := h₁ s
    obtain ⟨l₂, r₂⟩ := h₂ s
    obtain rfl : s₂ = 1 - s₁ := by linarith
    rw [e]
    rcases hs₁.eq_or_lt with rfl | h
    · constructor <;> linarith
    · constructor <;> nlinarith
  have hconst : ∀ w₁ ∈ V o', ∀ w₂ ∈ V o', w₁ (axisIndex ρ) = w₂ (axisIndex ρ) →
      g₂ w₁ = g₂ w₂ := by
    intro w₁ h₁ w₂ h₂ heq
    set seg : ℝ → Space := fun s => (1 - s) • w₁ + s • w₂
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ V o' := fun s hs =>
      hconv h₁ h₂ (by linarith [hs.2]) hs.1 (by ring)
    have hloc : IsLocallyConstant fun s : Icc (0 : ℝ) 1 => g₂ (seg s) := by
      refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun s => ?_
      obtain ⟨hU, -, -, hval, q, rfl, -, a₁, t₁, -, hev⟩ := hin o' ho' ho'x _ (hseg s s.2)
      have hc : Continuous fun s : Icc (0 : ℝ) 1 => seg s := by fun_prop
      filter_upwards [(hc.tendsto s).eventually hev] with s' hs'
      rw [hs' (hin o' ho' ho'x _ (hseg s' s'.2)).2.2.2.1.le, hev.self_of_nhds hval.le]
      have hcoord : ∀ s : ℝ, seg s (axisIndex q) = w₁ (axisIndex q) := fun s => by
        simp [seg, ← heq]
        ring
      rw [hcoord, hcoord]
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    simpa [seg] using hloc.apply_eq_of_preconnectedSpace
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  -- so both ends have one value
  obtain ⟨m, hm⟩ := hmem o' ho'x
  have hz' : octantCube v o' ∈ cubesAt (latticeCoords N (y + t • e)) := fun s => by
    rcases eq_or_ne s ρ with rfl | hs
    · have : pointCoord s (latticeCoords N (y + t • e)) = pointCoord s (latticeCoords N z) := by
        simp [pointCoord_latticeCoords, e, t]
      rw [this]
      exact hzc' s
    · have : pointCoord s (latticeCoords N (y + t • e)) = pointCoord s x := by
        have hne' : axisIndex s ≠ axisIndex ρ := fun h' => hs (by
          cases s <;> cases ρ <;> simp [axisIndex] at h' ⊢)
        simp [x, pointCoord_latticeCoords, e, hne']
      rw [this]
      exact ho'x s
  have hz'b : y + t • e ∈ ball y ε := by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs]
    have : |t| ≤ ‖z - y‖ := by
      simpa [t, Real.norm_eq_abs] using PiLp.norm_apply_le (z - y) (axisIndex ρ)
    rw [mem_ball, dist_eq_norm] at hzb
    simpa [e] using this.trans_lt hzb
  have happ : ∀ z₁, octantCube v o' ∈ cubesAt (latticeCoords N z₁) → z₁ ∈ ball y ε →
      ∀ s ∈ Ioo (0 : ℝ) 1, (1 - s) • z₁ + s • m ∈ V o' := by
    intro z₁ hc hb s hs
    refine ⟨fun i => ?_, convex_ball y ε hb hm.2 (by linarith [hs.2]) hs.1.le (by ring)⟩
    have e : pointCoord i (latticeCoords N ((1 - s) • z₁ + s • m)) =
        (1 - s) * pointCoord i (latticeCoords N z₁) + s * pointCoord i (latticeCoords N m) := by
      simp only [pointCoord_latticeCoords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    obtain ⟨l₁, r₁⟩ := hc i
    obtain ⟨l₂, r₂⟩ := hm.1 i
    rw [e]
    constructor <;> nlinarith [hs.1, hs.2]
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      G ((1 - s) • z + s • m) = G ((1 - s) • (y + t • e) + s • m) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have h₁ := happ z hzc' hzb s hs
    have h₂ := happ _ hz' hz'b s hs
    rw [← (hin o' ho' ho'x _ h₁).2.1, ← (hin o' ho' ho'x _ h₂).2.1]
    refine hconst _ h₁ _ h₂ ?_
    simp [e, t]
    ring
  have hlim : ∀ z₁ : Space,
      Tendsto (fun s : ℝ => G ((1 - s) • z₁ + s • m)) (𝓝[>] 0) (𝓝 (G z₁)) := fun z₁ => by
    have hc : Continuous fun s : ℝ => G ((1 - s) • z₁ + s • m) := hG.comp (by fun_prop)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq (hlim z) (hlim _) hev

end FloerLinks.Lattice

end
