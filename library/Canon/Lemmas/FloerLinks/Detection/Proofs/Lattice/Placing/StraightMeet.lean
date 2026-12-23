/-
Lemmas only: every suture of a model crosses a straight interval.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.LevelSection
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.PlanarExtremum
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.SheetMotion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Separation.Regular

/-!
# Every suture of a model crosses a straight interval

A component of the sutures that avoids the middles of the mesh intervals stays in the box of one
vertex, in one level of the share of a sector, which is a plane.  There it would enclose an
extremum of the sign.  That point is not next to both signs, where the sign grows, and not next to
one sign only, from which a half-line of such points leaves the box.

## Main definitions

* `FloerLinks.Lattice.straightIntervals`: the points with a coordinate within a given
  distance of the middle of a mesh interval.

## Main results

* `FloerLinks.Lattice.IsModel.connectedComponentIn_inter_straightIntervals`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured Bornology
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ v : Vertex} {o : Octant} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {y z : Space}

/-- The points with a mesh coordinate within `δ` of the middle of an interval. -/
def straightIntervals (N : ℕ) (δ : ℝ) : Set Space :=
  {y | ∃ q, |Int.fract (pointCoord q (latticeCoords N y)) - 1 / 2| < δ}

/-- A point within less than a half of a vertex has it as nearest vertex. -/
theorem vertexNear_eq_of_abs_lt
    (h : ∀ q, |pointCoord q (latticeCoords N y) - normalCoord q v| < 1 / 2) :
    vertexNear N y = v := by
  refine ext_normalCoord fun q => ?_
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (h q)
  have key : ⌊pointCoord q (latticeCoords N y) + 1 / 2⌋ = normalCoord q v :=
    Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  cases q <;> exact key

/-- A compact set has an open neighbourhood of one of its components, inside a given one, without
points of the set on its frontier. -/
theorem exists_isOpen_around_component {X : Type*} [TopologicalSpace X] [T2Space X] {K B : Set X}
    (hK : IsCompact K) (hB : IsOpen B) {x : X} (hx : x ∈ K)
    (hsub : connectedComponentIn K x ⊆ B) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ B ∧ ∀ z ∈ closure O, z ∈ K → z ∈ O := by
  have := isCompact_iff_compactSpace.1 hK
  let ι := {s : Set K // IsClopen s ∧ (⟨x, hx⟩ : K) ∈ s}
  have : Nonempty ι := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  have hdir : Directed (· ⊇ ·) fun s : ι => (s : Set K) := fun s t =>
    ⟨⟨(s : Set K) ∩ t, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩
  obtain ⟨⟨C, hC, hxC⟩, hCB⟩ :=
    ((hB.preimage continuous_subtype_val).isClosed_compl.isCompact).elim_directed_family_closed
      (fun s : ι => (s : Set K)) (fun s => s.2.1.isClosed)
      (by
        rw [← connectedComponent_eq_iInter_isClopen]
        refine eq_empty_of_forall_notMem fun z hz => hz.1 (hsub ?_)
        rw [connectedComponentIn_eq_image hx]
        exact ⟨z, hz.2, rfl⟩) hdir
  have hsep : Disjoint (Subtype.val '' C) (Subtype.val '' Cᶜ) :=
    Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨U, V, hU, hV, hCU, hCV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hC.isClosed.isCompact.image continuous_subtype_val)
    (hC.compl.isClosed.isCompact.image continuous_subtype_val) hsep
  refine ⟨U ∩ B, hU.inter hB, ⟨hCU ⟨_, hxC, rfl⟩, hsub (mem_connectedComponentIn hx)⟩,
    inter_subset_right, fun z hz hzK => ?_⟩
  have hzC : (⟨z, hzK⟩ : K) ∈ C := by
    by_contra h
    exact (hUV.closure_left hV).notMem_of_mem_left (closure_mono inter_subset_left hz)
      (hCV ⟨_, h, rfl⟩)
  refine ⟨hCU ⟨_, hzC, rfl⟩, by_contra fun h => ?_⟩
  exact eq_empty_iff_forall_notMem.1 hCB ⟨z, hzK⟩ ⟨h, hzC⟩

/-- A point of the edge read in space. -/
theorem IsModel.readHeight_eq_zero_iff (h : IsModel N κ L c₀ P e)
    (hac : ∀ w, IsAcuteAt L.sheets w) :
    readHeight P e y = 0 ↔ y ∈ frontier (roundedPart N κ L.sheets c₀) := by
  rw [← toSphereThree_mem_frontier_roundedSide_iff hac h.pos h.le_one, ← h.edge]
  refine ⟨fun hy => ⟨_, hy, e.apply_symm_apply _⟩, ?_⟩
  rintro ⟨x, hx, hxy⟩
  rw [readHeight, ← hxy, e.symm_apply_apply]
  exact hx

/-- Next to one sign only the sign is not zero. -/
theorem IsModel.readSign_ne_zero (h : IsModel N κ L c₀ P e) (hy : readHeight P e y = 0)
    {b : Bool} (hb : IsPureAt N κ L y b) : readSign P e y ≠ 0 := by
  cases b
  · exact (h.sign_pos _ hy y (e.apply_symm_apply _).symm hb).ne'
  · exact (h.sign_neg _ hy y (e.apply_symm_apply _).symm hb).ne

/-- Being next to one sign only is read at the vertex and the steps of the coordinates. -/
theorem isPureAt_congr {b : Bool} (hy : vertexNear N y = v) (hz : vertexNear N z = v)
    (hs : SameSector L.sheets v (octantOf N y) (octantOf N z))
    (hw : ∀ a, 0 < octantWeight v a (magnified N κ v z) →
      0 < octantWeight v a (magnified N κ v y))
    (h : IsPureAt N κ L y b) : IsPureAt N κ L z b := by
  simp only [IsPureAt, hy, hz] at h ⊢
  exact fun a p ha he h₁ h₂ => h a p (hs.trans ha) he (hw _ h₁) (hw _ h₂)

/-- In the box of a vertex the level fifteen sixteenths of a sector of the region is in the edge,
and the points there lie in that sector. -/
theorem IsModel.readHeight_eq_zero_of_level (h : IsModel N κ L c₀ P e) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hr : SameRegion L.sheets c₀ (octantCube v o))
    (hv : ∀ q, |pointCoord q (latticeCoords N y) - normalCoord q v| < 1 / 2)
    (hG : sectorValue N κ L.sheets v o y = 15 / 16) :
    readHeight P e y = 0 ∧ SameSector L.sheets v o (octantOf N y) := by
  have hnear : IsNear v (latticeCoords N y) := fun q => (hv q).trans (by norm_num)
  have hvn := vertexNear_eq_of_abs_lt hv
  obtain ⟨a, ha, hs⟩ := exists_sameSector_of_mem_closedCube h.pos h.le_one hnear
    (show 7 / 8 < sectorValue N κ L.sheets v o y by rw [hG]; norm_num) (mem_closedCube_cubeOf N y)
  rw [cubeOf, hvn] at ha
  obtain rfl := octantCube_injective v ha
  refine ⟨(h.readHeight_eq_zero_iff hac).2 ((mem_frontier_roundedPart_iff hN hac h.pos h.le_one).2
    ⟨(mem_roundedPart_iff hac h.pos h.le_one hnear).2 ⟨o, hr, hG.ge⟩, ?_⟩), hs⟩
  rw [hvn, sectorValue_eq_of_sameSector hs, hG]

/-- In the level of a sector, the sign takes both smaller and larger values near every point next
to both signs. -/
theorem IsModel.frequently_readSign (h : IsModel N κ L c₀ P e) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hr : SameRegion L.sheets c₀ (octantCube v o))
    (hv : ∀ q, |pointCoord q (latticeCoords N y) - normalCoord q v| < 1 / 2)
    (hG : sectorValue N κ L.sheets v o y = 15 / 16) (hp : ∀ b, ¬IsPureAt N κ L y b) :
    (∃ᶠ z in 𝓝 y, sectorValue N κ L.sheets v o z = 15 / 16 ∧ readSign P e y < readSign P e z) ∧
      ∃ᶠ z in 𝓝 y, sectorValue N κ L.sheets v o z = 15 / 16 ∧
        readSign P e z < readSign P e y := by
  obtain ⟨hh, hs⟩ := h.readHeight_eq_zero_of_level hN hac hr hv hG
  obtain ⟨w, -, hwG, hws, -⟩ := h.transverse _ hh y (e.apply_symm_apply _).symm (hp _) (hp _)
  rw [vertexNear_eq_of_abs_lt hv,
    show sectorValue N κ L.sheets v (octantOf N y) = sectorValue N κ L.sheets v o from
      funext (sectorValue_eq_of_sameSector hs)] at hwG
  change 0 < fderiv ℝ (readSign P e) y w at hws
  obtain ⟨u, hu⟩ := exists_fderiv_sectorValue_neg (o := o) (y := y) hN h.pos (hac v)
    (by rw [hG]; norm_num) (by rw [hG]; norm_num)
  set G := sectorValue N κ L.sheets v o
  set s := readSign P e
  have hd := (contDiff_sectorValue (N := N) (κ := κ) (sheets := L.sheets) (v := v) (o := o)
    |>.contDiffAt.hasStrictFDerivAt (x := y) (by simp)).prodMk
    ((contDiff_readSign (P := P) (e := e)).contDiffAt.hasStrictFDerivAt (x := y) (by simp))
  have hsurj : ((fderiv ℝ G y).prod (fderiv ℝ s y)).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨a, b⟩ => ⟨(a / fderiv ℝ G y u) • u +
      ((b - a / fderiv ℝ G y u * fderiv ℝ s y u) / fderiv ℝ s y w) • w, ?_⟩
    refine Prod.ext ?_ ?_ <;> simp [hwG, hu.ne, hws.ne']
  have hcurve : Tendsto (fun ε : ℝ => ((15 / 16 : ℝ), s y + ε)) (𝓝 0) (𝓝 (G y, s y)) := by
    rw [hG]
    exact (Continuous.tendsto (by fun_prop) 0).trans (by simp)
  constructor <;> refine frequently_iff.2 fun {U} hU => ?_ <;>
    have himg := hcurve.eventually (hd.map_nhds_eq_of_surj hsurj ▸ image_mem_map hU :)
  · obtain ⟨ε, ⟨z, hz, hze⟩, hε⟩ := ((himg.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    simp only [Prod.mk.injEq] at hze
    exact ⟨z, hz, hze.1, by linarith [(hze.2 : s z = s y + ε), show 0 < ε from hε]⟩
  · obtain ⟨ε, ⟨z, hz, hze⟩, hε⟩ := ((himg.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
    simp only [Prod.mk.injEq] at hze
    exact ⟨z, hz, hze.1, by linarith [(hze.2 : s z = s y + ε), show ε < 0 from hε]⟩

/-- A point out of the overlap on an axis starts a half-line with the same steps, going away from
the vertex on that axis. -/
theorem exists_ray (hκ : 0 < κ) {q : Plane}
    (hq : κ / 4 ≤ |pointCoord q (latticeCoords N y) - normalCoord q v|) :
    ∃ u : Space, u ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t →
      (∀ r, step (pointCoord r (magnified N κ v (y + t • u)) - normalCoord r v) =
        step (pointCoord r (magnified N κ v y) - normalCoord r v)) ∧
      (|pointCoord q (latticeCoords N y) - normalCoord q v| ≤
        |pointCoord q (latticeCoords N (y + t • u)) - normalCoord q v|) ∧
      ∀ r, (normalCoord r v : ℝ) ≤ pointCoord r (latticeCoords N (y + t • u)) ↔
        (normalCoord r v : ℝ) ≤ pointCoord r (latticeCoords N y) := by
  set x := pointCoord q (latticeCoords N y) - normalCoord q v with hx
  set σ : ℝ := if 0 ≤ x then 1 else -1 with hσ
  have hσ0 : σ ≠ 0 := by rw [hσ]; split_ifs <;> norm_num
  refine ⟨EuclideanSpace.single (axisIndex q) σ, by simp [hσ0], fun t ht => ?_⟩
  have hco : ∀ r, pointCoord r (latticeCoords N (y + t • EuclideanSpace.single (axisIndex q) σ)) =
      pointCoord r (latticeCoords N y) + if r = q then t * σ * N else 0 := by
    intro r
    rw [pointCoord_latticeCoords, pointCoord_latticeCoords]
    cases r <;> cases q <;> simp [axisIndex] <;> ring
  have htN : 0 ≤ t * N := mul_nonneg ht (Nat.cast_nonneg N)
  refine ⟨fun r => ?_, ?_, fun r => ?_⟩
  · rw [pointCoord_magnified_eq, pointCoord_magnified_eq, add_sub_cancel_left, add_sub_cancel_left,
      ← pointCoord_latticeCoords, ← pointCoord_latticeCoords, hco]
    by_cases hr : r = q
    swap
    · rw [if_neg hr, add_zero]
    subst hr
    rw [if_pos rfl, add_sub_right_comm, ← hx]
    by_cases h0 : 0 ≤ x
    · rw [abs_of_nonneg h0] at hq
      rw [hσ, if_pos h0, step_of_ge ((le_div_iff₀ hκ).2 (by linarith)),
        step_of_ge ((le_div_iff₀ hκ).2 (by linarith))]
    · rw [abs_of_neg (not_le.1 h0)] at hq
      rw [hσ, if_neg h0, step_of_le ((div_le_iff₀ hκ).2 (by linarith)),
        step_of_le ((div_le_iff₀ hκ).2 (by linarith))]
  · rw [hco, if_pos rfl, add_sub_right_comm, ← hx, hσ]
    split_ifs with h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_neg (not_le.1 h0), abs_of_neg (by linarith)]
      linarith
  · rw [hco]
    split_ifs with hr
    · subst hr
      rw [hσ]
      split_ifs with h0
      · exact iff_of_true (by linarith) (by linarith)
      · exact iff_of_false (by linarith) (by linarith)
    · rw [add_zero]

/-- A component of the sutures without straight intervals stays at one vertex. -/
theorem abs_sub_vertexNear_le_of_disjoint {Γ : Set Space} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hΓ : IsPreconnected Γ) (hd : Disjoint Γ (straightIntervals N δ)) (hy : y ∈ Γ) (hz : z ∈ Γ)
    (q : Plane) :
    |pointCoord q (latticeCoords N z) - normalCoord q (vertexNear N y)| ≤ 1 / 2 - δ := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  set f : Space → ℝ := fun z => pointCoord q (latticeCoords N z)
  set n := normalCoord q (vertexNear N y) with hn
  have hf : Continuous f := (contDiff_pointCoord q).continuous.comp (hT ▸ T.continuous)
  have hout : ∀ x ∈ Γ, ¬|Int.fract (f x) - 1 / 2| < δ := fun x hx h =>
    hd.notMem_of_mem_left hx ⟨q, h⟩
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_sub_nearestVertex (latticeCoords N y) q)
  have hmid : ∀ x ∈ Γ, f x ≠ n + 1 / 2 ∧ f x ≠ n - 1 / 2 := by
    refine fun x hx => ⟨fun h => hout x hx ?_, fun h => hout x hx ?_⟩ <;> rw [h, Int.fract]
    · rw [show ⌊(n : ℝ) + 1 / 2⌋ = n from Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
      simpa using hδ
    · rw [show ⌊(n : ℝ) - 1 / 2⌋ = n - 1 from
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
      push_cast
      norm_num
      exact hδ
  have hlt : |f z - n| < 1 / 2 := by
    refine abs_lt.2 ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
    · obtain ⟨x, hx, he⟩ := hΓ.intermediate_value hz hy hf.continuousOn
        (show (n : ℝ) - 1 / 2 ∈ Icc _ _ from ⟨by linarith, by
          simp only [f, hn, vertexNear] at *; linarith⟩)
      exact (hmid x hx).2 he
    · obtain ⟨x, hx, he⟩ := hΓ.intermediate_value hy hz hf.continuousOn
        (show (n : ℝ) + 1 / 2 ∈ Icc _ _ from ⟨by
          simp only [f, hn, vertexNear] at *; linarith, by linarith⟩)
      exact (hmid x hx).1 he
  obtain ⟨h₃, h₄⟩ := abs_lt.1 hlt
  show |f z - n| ≤ _
  refine abs_le.2 ⟨le_of_not_gt fun h => hout z hz ?_, le_of_not_gt fun h => hout z hz ?_⟩
  · rw [Int.fract, show ⌊f z⌋ = n - 1 from
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith
  · rw [Int.fract, show ⌊f z⌋ = n from Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
    refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith

/-- **Every component of the sutures of a model meets the straight intervals.** -/
theorem IsModel.connectedComponentIn_inter_straightIntervals (h : IsModel N κ L c₀ P e)
    (hN : 0 < N) (hreg : L.IsRegular) {δ : ℝ} (hδ : 0 < δ) (y₀ : Space)
    (hh : readHeight P e y₀ = 0) (hs : readSign P e y₀ = 0) :
    (connectedComponentIn {z | readHeight P e z = 0 ∧ readSign P e z = 0} y₀ ∩
      straightIntervals N δ).Nonempty := by
  wlog hδ' : δ ≤ 1 / 8 generalizing δ
  · obtain ⟨z, hz, q, hq⟩ := this (δ := 1 / 8) (by norm_num) le_rfl
    exact ⟨z, hz, q, hq.trans (lt_of_not_ge hδ')⟩
  by_contra hne
  have hac := hreg.acute
  set Z := {z | readHeight P e z = 0 ∧ readSign P e z = 0}
  set Γ := connectedComponentIn Z y₀ with hΓ
  have hd : Disjoint Γ (straightIntervals N δ) :=
    disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  have hy₀Γ : y₀ ∈ Γ := mem_connectedComponentIn ⟨hh, hs⟩
  set v := vertexNear N y₀ with hv
  set o := octantOf N y₀ with ho
  set G := sectorValue N κ L.sheets v o with hG
  have hbox : ∀ z ∈ Γ, ∀ q, |pointCoord q (latticeCoords N z) - normalCoord q v| ≤ 1 / 2 - δ :=
    fun z hz => abs_sub_vertexNear_le_of_disjoint hδ (hδ'.trans (by norm_num))
      isPreconnected_connectedComponentIn hd hy₀Γ hz
  obtain ⟨hy₀R, hGy₀⟩ :=
    (mem_frontier_roundedPart_iff hN hac h.pos h.le_one).1 ((h.readHeight_eq_zero_iff hac).1 hh)
  have hr : SameRegion L.sheets c₀ (octantCube v o) := hy₀R.1
  have hGΓ : ∀ z ∈ Γ, G z = 15 / 16 := by
    have hval : ∀ z ∈ Γ, G z = 15 / 16 ∨ G z ≤ 1 / 16 := by
      intro z hz
      obtain ⟨-, hGz⟩ := (mem_frontier_roundedPart_iff hN hac h.pos h.le_one).1
        ((h.readHeight_eq_zero_iff hac).1 (connectedComponentIn_subset _ _ hz).1)
      rw [vertexNear_eq_of_abs_lt fun q => (hbox z hz q).trans_lt (by linarith)] at hGz
      by_cases hso : SameSector L.sheets v o (octantOf N z)
      · exact .inl ((sectorValue_eq_of_sameSector hso z).symm.trans hGz)
      · have := sectorFun_add_sectorFun_le (p := magnified N κ v z) hso
        simp only [sectorValue] at hGz
        refine .inr ?_
        simp only [G, sectorValue]
        linarith
    intro z hz
    by_contra hz'
    obtain ⟨x, hx, hx'⟩ := isPreconnected_connectedComponentIn.intermediate_value hz hy₀Γ
      contDiff_sectorValue.continuous.continuousOn (show (1 / 2 : ℝ) ∈ Icc (G z) (G y₀) from
        ⟨((hval z hz).resolve_left hz').trans (by norm_num),
          le_trans (by norm_num) (hGy₀.ge : (15 / 16 : ℝ) ≤ G y₀)⟩)
    rcases hval x hx with e | e <;> rw [show G x = 1 / 2 from hx'] at e <;> norm_num at e
  -- the sutures near the component
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  have hco : ∀ q, Continuous fun z => |pointCoord q (latticeCoords N z) - normalCoord q v| :=
    fun q => (((contDiff_pointCoord q).continuous.comp (hT ▸ T.continuous)).sub
      continuous_const).abs
  set B := {z : Space | ∀ q, |pointCoord q (latticeCoords N z) - normalCoord q v| < 1 / 2 - δ / 2}
  set B' := {z : Space | ∀ q, |pointCoord q (latticeCoords N z) - normalCoord q v| ≤ 1 / 2 - δ / 2}
  have hB : IsOpen B := isOpen_iff_eventually.2 fun z hz =>
    (planes.eventually_all.2 fun q _ =>
      (hco q).continuousAt.eventually_lt continuousAt_const (hz q)).mono
        fun x hx q => hx q (mem_planes q)
  have hB'c : IsClosed B' := by
    simp only [B', Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_le (hco q) continuous_const
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hB' : IsCompact B' := by
    refine Metric.isCompact_of_isClosed_isBounded hB'c ((Metric.isBounded_closedBall
      (x := (0 : Space)) (r := ∑ q ∈ planes, (|(normalCoord q v : ℝ)| + 1) / N)).subset fun z hz =>
        mem_closedBall_zero_iff.2 ?_)
    have hq : ∀ q, |z (axisIndex q)| ≤ (|(normalCoord q v : ℝ)| + 1) / N := fun q => by
      have := hz q
      rw [pointCoord_latticeCoords] at this
      rw [le_div_iff₀ hN', ← abs_of_pos hN', ← abs_mul]
      linarith [abs_sub_abs_le_abs_sub (z (axisIndex q) * N) (normalCoord q v : ℝ)]
    calc ‖z‖ = ‖∑ i, z i • EuclideanSpace.single i (1 : ℝ)‖ := by
          rw [show ∑ i, z i • EuclideanSpace.single i (1 : ℝ) = z by
            ext j; fin_cases j <;> simp [Fin.sum_univ_three]]
      _ ≤ ∑ i, |z i| := (norm_sum_le _ _).trans_eq (by simp [norm_smul])
      _ = ∑ q ∈ planes, |z (axisIndex q)| := by
          simp [planes, axisIndex, Fin.sum_univ_three]; ring
      _ ≤ _ := Finset.sum_le_sum fun q _ => hq q
  set K := B' ∩ {z | G z = 15 / 16 ∧ readSign P e z = 0}
  have hK : IsCompact K := hB'.inter_right ((isClosed_eq contDiff_sectorValue.continuous
    continuous_const).inter (isClosed_eq contDiff_readSign.continuous continuous_const))
  have hhalf : ∀ {z : Space}, z ∈ B' →
      ∀ q, |pointCoord q (latticeCoords N z) - normalCoord q v| < 1 / 2 := fun hz q =>
    (hz q).trans_lt (by linarith)
  have hKZ : K ⊆ Z := fun z hz =>
    ⟨(h.readHeight_eq_zero_of_level hN hac hr (hhalf hz.1) hz.2.1).1, hz.2.2⟩
  have hΓK : Γ ⊆ K := fun z hz => ⟨fun q => (hbox z hz q).trans (by linarith), hGΓ z hz,
    (connectedComponentIn_subset _ _ hz).2⟩
  obtain ⟨O, hO, hy₀O, hOB, hOK⟩ := exists_isOpen_around_component hK hB (hΓK hy₀Γ) fun z hz q =>
    (hbox z (connectedComponentIn_mono _ hKZ hz) q).trans_lt (by linarith)
  have hOB' : closure O ⊆ B' :=
    closure_minimal (hOB.trans fun z hz q => (hz q).le) hB'c
  -- read in the plane
  obtain ⟨proj, sect, hsect, hsG, hsy⟩ :=
    exists_level_section hN h.pos (hac v) (hGy₀ : G y₀ = 15 / 16) (by norm_num)
  have hF : Continuous fun p => readSign P e (sect p) := contDiff_readSign.continuous.comp hsect
  have hbd : IsBounded (sect ⁻¹' O) :=
    (hB'.image proj.continuous).isBounded.subset fun p hp =>
      ⟨sect p, fun q => (hOB hp q).le, (hsG p).2⟩
  have hfr : ∀ p ∈ frontier (sect ⁻¹' O), readSign P e (sect p) ≠ 0 := fun p hp h0 => by
    have hcl : sect p ∈ closure O := hsect.closure_preimage_subset O (frontier_subset_closure hp)
    rw [(hO.preimage hsect).frontier_eq] at hp
    exact hp.2 (hOK _ hcl ⟨hOB' hcl, (hsG p).1, h0⟩)
  have hlift : ∀ {z : Space} {R : ℝ → Prop},
      (∃ᶠ x in 𝓝 z, G x = 15 / 16 ∧ R (readSign P e x)) →
      ∃ᶠ p in 𝓝 (proj z), R (readSign P e (sect p)) := fun {z R} hz =>
    (proj.continuous.tendsto z).frequently (hz.mono fun x hx => by
      show R (readSign P e (sect (proj x)))
      rw [hsy x hx.1]
      exact hx.2)
  have hnot : ∀ b, ¬IsPureAt N κ L y₀ b := fun b hb => h.readSign_ne_zero hh hb hs
  have hfy₀ := h.frequently_readSign hN hac hr (hhalf (hΓK hy₀Γ).1) hGy₀ hnot
  rw [hs] at hfy₀
  obtain ⟨c, hext, hesc⟩ := exists_isLocalExtr_enclosed hF (hO.preimage hsect) hbd hfr
    (show proj y₀ ∈ sect ⁻¹' O by show sect _ ∈ O; rw [hsy y₀ hGy₀]; exact hy₀O)
    (show readSign P e (sect (proj y₀)) = 0 by rw [hsy y₀ hGy₀, hs])
    (hlift (R := fun s => 0 < s) hfy₀.1) (hlift (R := fun s => s < 0) hfy₀.2)
  obtain ⟨hcG, hcp⟩ := hsG c
  -- no half-line from the extremum with the same steps leaves the component
  have hray : ∀ q, κ / 4 ≤ |pointCoord q (latticeCoords N (sect c)) - normalCoord q v| →
      ∃ z ∈ B, G z = 15 / 16 ∧ readSign P e z = 0 ∧
        |pointCoord q (latticeCoords N (sect c)) - normalCoord q v| ≤
          |pointCoord q (latticeCoords N z) - normalCoord q v| ∧
        (∀ r, step (pointCoord r (magnified N κ v z) - normalCoord r v) =
          step (pointCoord r (magnified N κ v (sect c)) - normalCoord r v)) ∧
        ∀ r, (normalCoord r v : ℝ) ≤ pointCoord r (latticeCoords N z) ↔
          (normalCoord r v : ℝ) ≤ pointCoord r (latticeCoords N (sect c)) := by
    intro q hq
    obtain ⟨u, hu, hprop⟩ := exists_ray h.pos hq
    have hlev : ∀ t : ℝ, 0 ≤ t → G (sect c + t • u) = 15 / 16 := fun t ht =>
      (sectorFun_congr_step (hprop t ht).1).trans hcG
    have hpu : proj u ≠ 0 := fun h0 => hu <| by
      have := hsy _ (hlev 1 zero_le_one)
      rw [map_add, one_smul, h0, add_zero, hcp] at this
      simpa using this
    have hunb : ¬IsBounded ((fun t : ℝ => proj (sect c + t • u)) '' Ici 0) := fun hb => by
      obtain ⟨R, hR₀, hR⟩ := hb.exists_pos_norm_le
      set t := (R + ‖proj (sect c)‖ + 1) / ‖proj u‖
      have hpu' : 0 < ‖proj u‖ := norm_pos_iff.2 hpu
      have ht : 0 ≤ t := by positivity
      have h₁ := hR _ ⟨t, ht, rfl⟩
      simp only [map_add, map_smul] at h₁
      have h₂ : ‖t • proj u‖ = R + ‖proj (sect c)‖ + 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, div_mul_cancel₀ _ hpu'.ne']
      have h₃ := norm_sub_le (proj (sect c) + t • proj u) (proj (sect c))
      rw [add_sub_cancel_left] at h₃
      linarith
    obtain ⟨_, ⟨t, ht, rfl⟩, hzO, hzs⟩ := hesc _
      (isPreconnected_Ici.image _ (by fun_prop : Continuous _).continuousOn)
      ⟨0, self_mem_Ici, by simp [hcp]⟩ hunb
    simp only [mem_preimage, hsy _ (hlev t ht)] at hzO hzs
    obtain ⟨h₁, h₂, h₃⟩ := hprop t ht
    exact ⟨_, hOB hzO, hlev t ht, hzs, h₂, h₁, h₃⟩
  by_cases hcB : sect c ∈ B
  swap
  · simp only [B, mem_ofPred_eq, not_forall, not_lt] at hcB
    obtain ⟨q, hq⟩ := hcB
    obtain ⟨z, hzB, -, -, hle, -⟩ := hray q (by linarith [h.le_one])
    exact absurd (hzB q) (not_lt.2 (hq.trans hle))
  have hcv : ∀ q, |pointCoord q (latticeCoords N (sect c)) - normalCoord q v| < 1 / 2 := fun q =>
    (hcB q).trans (by linarith)
  obtain ⟨hch, hcS⟩ := h.readHeight_eq_zero_of_level hN hac hr hcv hcG
  by_cases hp : ∀ b, ¬IsPureAt N κ L (sect c) b
  · -- next to both signs there is no extremum
    have hfr' := h.frequently_readSign hN hac hr hcv hcG hp
    rcases hext with hmin | hmax
    · have := hlift (R := fun s => s < readSign P e (sect c)) hfr'.2
      rw [hcp] at this
      obtain ⟨p, hp₁, hp₂⟩ := (this.and_eventually hmin).exists
      exact absurd hp₁ (not_lt.2 hp₂)
    · have := hlift (R := fun s => readSign P e (sect c) < s) hfr'.1
      rw [hcp] at this
      obtain ⟨p, hp₁, hp₂⟩ := (this.and_eventually hmax).exists
      exact absurd hp₁ (not_lt.2 hp₂)
  obtain ⟨b, hb⟩ := not_forall_not.1 hp
  have hcvn := vertexNear_eq_of_abs_lt hcv
  by_cases hax : ∃ q, κ / 4 ≤ |pointCoord q (latticeCoords N (sect c)) - normalCoord q v|
  · obtain ⟨q, hq⟩ := hax
    obtain ⟨z, hzB, hzG, hzs, -, hstep, hside⟩ := hray q hq
    have hzv : ∀ q, |pointCoord q (latticeCoords N z) - normalCoord q v| < 1 / 2 := fun q =>
      (hzB q).trans (by linarith)
    obtain ⟨hzh, hzS⟩ := h.readHeight_eq_zero_of_level hN hac hr hzv hzG
    refine h.readSign_ne_zero hzh (isPureAt_congr hcvn (vertexNear_eq_of_abs_lt hzv)
      (hcS.symm.trans hzS) (fun a => ?_) hb) hzs
    rw [octantWeight_congr_step hstep a]
    exact id
  · -- where all three axes are in the overlap one sign is everywhere in the sector
    push Not at hax
    refine hnot b (isPureAt_congr hcvn rfl hcS.symm (fun a _ => ?_) hb)
    refine Finset.prod_pos fun q _ => ?_
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (hax q)
    rw [pointCoord_magnified_eq, add_sub_cancel_left, ← pointCoord_latticeCoords]
    set x := (pointCoord q (latticeCoords N (sect c)) - normalCoord q v) / κ
    have hx₁ : -1 / 4 < x := (lt_div_iff₀ h.pos).2 (by linarith)
    have hx₂ : x < 1 / 4 := (div_lt_iff₀ h.pos).2 (by linarith)
    have hlo : 0 < step x := Real.smoothTransition.pos_of_pos (by linarith)
    have hhi : step x < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith)
    cases a.side q <;> simp [sideWeight] <;> linarith

end FloerLinks.Lattice
