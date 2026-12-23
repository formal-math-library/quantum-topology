/-
Product regions between lattice sheets are exact.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Stars
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.BallRegion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.KnotEnd
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates
import Canon.Lemmas.Port.Topology.RemovePoint

/-!
# Product regions are exact

Let a region between regular sheets be a product relative to its signs.  A function closed at the
odd vertices of a box extends to all squares and has potentials on the stars of the points where
the share of the region exceeds seven eighths.  The loops of the rounding come from the part of
one sign, all of whose points see a sheet of that sign; their homotopies are moved off infinity.
So each cube of the region gets one value, and the middle of every sheet of that sign is next to a
point of the part.

## Main results

* `FloerLinks.Lattice.IsProductRegion.isExactRegion`
* `FloerLinks.Lattice.finishedRegionsExact`
-/

noncomputable section

open Set Metric Topology Grid.Cubical
open Canon (SphereThree)
open FloerLinks.Detection (SeenIn)

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c : Vertex}


open Classical in
/-- **A product region is exact.** -/
theorem IsProductRegion.isExactRegion (hN : 0 < N) (hreg : L.IsRegular)
    (h : IsProductRegion N L c) : L.IsExactRegion c := by
  intro lo hi _ hmargin b A₀ hA
  obtain ⟨κ, hκ, hκ₁, hprod⟩ := h
  by_cases hlh : ∀ t, normalCoord t lo < normalCoord t hi
  swap
  · refine ⟨0, fun s hin _ => absurd (fun t => ?_) hlh⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hin true
    cases t <;> simp only [normalCoord] <;> omega
  set R : Set Vertex := {d | SameRegion L.sheets c d}
  set negb : Square → Bool := fun s => L.neg s == b
  have hac := hreg.acute
  have hR : IsRegion L.sheets R := isRegion_sameRegion L.sheets c
  have hpart : ∀ {y}, y ∈ roundedPart N κ L.sheets c ↔ latticeCoords N y ∈ rounding κ L.sheets R :=
    fun {y} => Set.ext_iff.1 (roundedPart_eq_preimage hκ hκ₁ hac) y
  have hmag : ∀ v y, magnified N κ v y = magnifyAt κ v (latticeCoords N y) := fun _ _ => rfl
  have hneg : ∀ w, IsNegConnectedAt L.sheets negb w := fun w => by
    cases b
    · have e : negb = fun s => !L.neg s := funext fun s => by simp [negb]
      rw [e]
      exact hreg.posFaces w
    · have e : negb = L.neg := funext fun s => by simp [negb]
      rw [e]
      exact hreg.negFaces w
  have hinside : ∀ s ∈ L.sheets, ∀ t, normalCoord t lo < normalCoord t s.base ∧
      normalCoord t s.top < normalCoord t hi := fun s hs t => by
    have h₁ := hmargin s hs s.base (by simp [Detection.squareVertices]) (false, false, false)
    have h₂ := hmargin s hs s.top (by simp [Detection.squareVertices]) (true, true, true)
    simp only [IsBoxCube, octantCube, Bool.false_eq_true, if_false, if_true, sub_zero] at h₁ h₂
    cases t <;> simp only [normalCoord] <;> omega
  -- potentials on the stars
  set A := boxExtension lo hi A₀
  have hpot : ∀ v o, ∃ u, IsSectorPotential L.sheets negb A v o u :=
    exists_potential_boxExtension hlh hac hneg hinside hA
  let Y := {p : ℝ × ℝ × ℝ // 7 / 8 < overlapFun κ L.sheets R p}
  choose u hu using fun y : Y => exists_isStarPotential (κ := κ) hκ₁ hac hpot y.1
  let W : Y → Set Vertex := fun y => starCubes κ L.sheets y.1
  let le : Y → Y → Prop := fun a y => nearCubes κ a.1 ⊆ nearCubes κ y.1 ∧ W a ⊆ W y
  have hnhds : ∀ y : Y, ∃ δ > 0, ∀ a : Y, dist a y < δ → le a y := fun y => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1
      (eventually_starCubes_subset hκ hκ₁ hac hR y.2)
    exact ⟨δ, hδ, fun a ha => hsub ha⟩
  choose δ hδ hsub using hnhds
  let U : Y → Set Y := fun y => ball y (δ y / 2)
  let ground : Set Y := {y | ∃ s ∈ L.sheets,
    (∀ up, s.cubeOn up ∈ nearCubes κ y.1) ∧ s.cubeOn (negb s) ∈ W y}
  -- the rounding and the part of the sign
  let X := rounding κ L.sheets R
  have hXY : ∀ p ∈ X, 7 / 8 < overlapFun κ L.sheets R p := fun p hp =>
    lt_of_lt_of_le (by norm_num) hp
  have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_rounding hκ hκ₁ hac hR (c := c) .refl fun _ h => h)
  let g : C(X, Y) := ⟨fun p => ⟨p.1, hXY p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨Z, hZf, hZc, hZb, hZmem, hZloop⟩ := hprod b
  have : PathConnectedSpace Z := isPathConnected_iff_pathConnectedSpace.1 hZc
  have hZpole : ∀ a ∈ Z, a ≠ SphereThree.northPole := fun a ha e =>
    northPole_notMem_frontier_roundedSide hN hac hκ hκ₁ (Finset.finite_toSet L.squares)
      (c₀ := c) (e ▸ hZf ha)
  let back : SphereThree → ℝ × ℝ × ℝ := fun a => latticeCoords N (Canon.ofSphereThree a)
  have hback : ContinuousOn back {SphereThree.northPole}ᶜ := by
    obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
    exact (hT ▸ T.continuous).comp_continuousOn Canon.continuousOn_ofSphereThree
  have hback' : ∀ a, a ≠ SphereThree.northPole →
      Canon.toSphereThree (latticeSpace N (back a)) = a := fun a ha => by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [show latticeSpace N (back a) = Canon.ofSphereThree a by
        ext i; fin_cases i <;> simp [back, latticeSpace, latticeCoords, hN'],
      Canon.toSphereThree_ofSphereThree ha]
  have hZX : ∀ a ∈ Z, back a ∈ X := fun a ha => by
    refine hpart.1 ?_
    rw [← toSphereThree_mem_roundedSide_iff hac hκ hκ₁,
      Canon.toSphereThree_ofSphereThree (hZpole a ha)]
    exact isClosed_closure.frontier_subset (hZf ha)
  let f : C(Z, X) := ⟨fun a => ⟨back a.1, hZX a.1 a.2⟩,
    (hback.comp_continuous continuous_subtype_val fun a => hZpole a.1 a.2).subtype_mk _⟩
  -- each point of the part sees a sheet of the sign
  have hground : ∀ a : Z, g (f a) ∈ ground := fun a => by
    have hne := hZpole a.1 a.2
    set y := Canon.ofSphereThree a.1 with hy
    have hpure := hZb y (by rw [hy, Canon.toSphereThree_ofSphereThree hne]; exact a.2)
    simp only [IsPureAt, not_forall, hmag] at hpure
    obtain ⟨o, p, hs, hexp, hw, hw', hiff⟩ := hpure
    have hv : ∀ q, |pointCoord q (latticeCoords N y) - normalCoord q (vertexNear N y)| ≤ 1 / 2 :=
      abs_sub_nearestVertex _
    have hcube := cubeOn_octantFace (vertexNear N y) o p
    have hcube' := cubeOn_octantFace_not (vertexNear N y) o p
    have hside : negb (octantFace (vertexNear N y) o p) = o.side p := by
      simp only [negb]
      by_cases hN' : L.neg (octantFace (vertexNear N y) o p) = o.side p
      · have : IsNegFace L.sheets L.neg (vertexNear N y) o p := ⟨hexp, hN'⟩
        (cases b <;> simp [this] at hiff ⊢)
        exact hN'
      · have : ¬IsNegFace L.sheets L.neg (vertexNear N y) o p := fun hh => hN' hh.2
        (cases b <;> simp [this] at hiff ⊢)
        revert hN'
        cases L.neg (octantFace (vertexNear N y) o p) <;> cases o.side p <;> simp
    refine ⟨octantFace (vertexNear N y) o p, hexp, fun up => ?_, ?_, ?_⟩
    · rcases Bool.eq_or_eq_not up (o.side p) with rfl | rfl
      · rw [hcube]; exact mem_nearCubes_of_octantWeight_pos hκ hv hw
      · rw [hcube']; exact mem_nearCubes_of_octantWeight_pos hκ hv hw'
    · rw [hside, hcube]; exact mem_nearCubes_of_octantWeight_pos hκ hv hw
    · rw [hside, hcube]
      refine InSector.trans_of_octantCube hac (o := octantOf N y)
        (inSector_of_lt_overlapFun hκ hac hR (g (f a)).2 (mem_closedCube_cubeAt _)
          (mem_closedCube_cubeOf N y)) ((inSector_iff hac).2 hs) (exists_octant_cubeAt _)
  -- homotopies leave infinity alone
  let O : Set Space := {y | 7 / 8 < overlapFun κ L.sheets R (latticeCoords N y)}
  let V : Set SphereThree :=
    Canon.toSphereThree '' O ∪ ({SphereThree.northPole} ∩ roundedSide N κ L.sheets c)
  have hsideV : roundedSide N κ L.sheets c ⊆ V := fun z hz => by
    by_cases hne : z = SphereThree.northPole
    · exact .inr ⟨hne, hz⟩
    refine .inl ⟨Canon.ofSphereThree z, ?_, Canon.toSphereThree_ofSphereThree hne⟩
    refine hXY _ (hpart.1 ?_)
    rw [← toSphereThree_mem_roundedSide_iff hac hκ hκ₁, Canon.toSphereThree_ofSphereThree hne]
    exact hz
  have hVopen : IsOpen V := by
    have hO : IsOpen (Canon.toSphereThree '' O) := by
      obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
      exact Canon.isOpenEmbedding_toSphereThree.isOpenMap _ (isOpen_lt continuous_const
        ((contDiff_overlapFun hκ hκ₁ hac hR).continuous.comp (hT ▸ T.continuous)))
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    rcases hz with hz | ⟨rfl, hz⟩
    · exact Filter.mem_of_superset (hO.mem_nhds hz) subset_union_left
    obtain ⟨r, hr⟩ := exists_radius_mem_roundedPart (c₀ := c) (κ := κ) hN hac hκ hκ₁
      (Finset.finite_toSet L.squares)
    have hW : (Canon.toSphereThree '' closedBall (0 : Space) r)ᶜ ∈ 𝓝 SphereThree.northPole :=
      ((isCompact_closedBall (0 : Space) r).image Canon.continuous_toSphereThree).isClosed
        |>.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => Canon.toSphereThree_ne_northPole x hx
    rcases hr with hr | hr
    · refine Filter.mem_of_superset hW fun x hx => ?_
      by_cases hne : x = SphereThree.northPole
      · exact .inr ⟨hne, hne ▸ hz⟩
      refine .inl ⟨Canon.ofSphereThree x, ?_, Canon.toSphereThree_ofSphereThree hne⟩
      exact hXY _ (hpart.1 (hr _ (lt_of_not_ge fun hle =>
        hx ⟨_, by simpa using hle, Canon.toSphereThree_ofSphereThree hne⟩)))
    · exfalso
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_closure_iff_nhds.1 hz _ hW
      exact hr y (lt_of_not_ge fun hle => hx ⟨y, by simpa using hle, rfl⟩) hy
  have hloop : ∃ o : Z, ∀ p : Path (f o) (f o), ∃ q : Path o o,
      (p.map g.continuous).Homotopic (q.map (g.comp f).continuous) := by
    obtain ⟨a₀, ha₀, -⟩ := hZc
    refine ⟨⟨a₀, ha₀⟩, fun p => ?_⟩
    have hlc : Continuous fun x : ℝ × ℝ × ℝ => Canon.toSphereThree (latticeSpace N x) :=
      Canon.continuous_toSphereThree.comp (contDiff_latticeSpace (N := N)).continuous
    let γ : Path a₀ a₀ :=
      { toFun := fun t => Canon.toSphereThree (latticeSpace N (p t).1)
        continuous_toFun := hlc.comp (continuous_subtype_val.comp p.continuous)
        source' := by rw [p.source]; exact hback' a₀ (hZpole a₀ ha₀)
        target' := by rw [p.target]; exact hback' a₀ (hZpole a₀ ha₀) }
    obtain ⟨q, hq, F, hF⟩ := hZloop a₀ ha₀ γ (by
      rintro _ ⟨t, rfl⟩
      refine (toSphereThree_mem_roundedSide_iff hac hκ hκ₁).2
        (hpart.2 ?_)
      rw [latticeCoords_latticeSpace hN]
      exact (p t).2)
    let bd : Set (unitInterval × unitInterval) :=
      {x | x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1}
    let F' : C(unitInterval × unitInterval, V) :=
      ⟨fun x => ⟨F x, hsideV (hF ⟨x, rfl⟩)⟩, F.continuous.subtype_mk _⟩
    have hbd : ∀ x ∈ bd, F x ≠ SphereThree.northPole := by
      rintro ⟨s, t⟩ hx
      rcases hx with h | h | h | h <;> simp only at h <;> subst h
      · rw [F.apply_zero]; exact Canon.toSphereThree_ne_northPole _
      · rw [F.apply_one]; exact hZpole _ (hq ⟨t, rfl⟩)
      · rw [F.source]; exact hZpole a₀ ha₀
      · rw [F.target]; exact hZpole a₀ ha₀
    obtain ⟨G, hG, hGF⟩ := Port.exists_homotopicRel_forall_ne
      (E := EuclideanSpace ℝ (Fin 4)) (X := unitInterval × unitInterval) (V := ℝ × ℝ) (by simp)
      ⟨fun x => ((x.1 : ℝ), (x.2 : ℝ)), by fun_prop⟩
      ⟨fun x => (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2),
        (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩
      (fun x => Prod.ext (projIcc_val zero_le_one x.1) (projIcc_val zero_le_one x.2)) hVopen F'
      SphereThree.northPole (A := bd)
      (((isClosed_singleton.preimage continuous_fst).union
        ((isClosed_singleton.preimage continuous_fst).union
          ((isClosed_singleton.preimage continuous_snd).union
            (isClosed_singleton.preimage continuous_snd))))) hbd
    have hGO : ∀ x, 7 / 8 < overlapFun κ L.sheets R (back (G x).1) := fun x => by
      rcases (G x).2 with ⟨y, hy, e⟩ | ⟨e, -⟩
      · show 7 / 8 < overlapFun κ L.sheets R (latticeCoords N (Canon.ofSphereThree (G x).1))
        rw [← e, Canon.ofSphereThree_toSphereThree]
        exact hy
      · exact absurd e (hG x)
    let H : C(unitInterval × unitInterval, Y) := ⟨fun x => ⟨back (G x).1, hGO x⟩,
      (hback.comp_continuous (continuous_subtype_val.comp G.continuous) hG).subtype_mk _⟩
    let q' : Path (⟨a₀, ha₀⟩ : Z) ⟨a₀, ha₀⟩ :=
      { toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }
    have hHF : ∀ x (hx : x ∈ bd), H x = ⟨back (F x), hXY _ (by
        refine hpart.1 ?_
        rw [← toSphereThree_mem_roundedSide_iff hac hκ hκ₁,
          Canon.toSphereThree_ofSphereThree (hbd x hx)]
        exact hF ⟨x, rfl⟩)⟩ := fun x hx => by
      have := hGF.fst_eq_snd hx
      exact Subtype.ext (congrArg (fun z : V => back z.1) this.symm)
    refine ⟨q', ⟨{
      toContinuousMap := H
      map_zero_left := fun t => ?_
      map_one_left := fun t => ?_
      prop' := fun s t ht => ?_ }⟩⟩
    · rw [show H.toFun (0, t) = H (0, t) from rfl, hHF _ (.inl rfl)]
      refine Subtype.ext ?_
      show back (F (0, t)) = (p t).1
      rw [F.apply_zero]
      show latticeCoords N (Canon.ofSphereThree (Canon.toSphereThree _)) = _
      rw [Canon.ofSphereThree_toSphereThree, latticeCoords_latticeSpace hN]
    · rw [show H.toFun (1, t) = H (1, t) from rfl, hHF _ (.inr (.inl rfl))]
      refine Subtype.ext ?_
      show back (F (1, t)) = back (q t)
      rw [F.apply_one]
      rfl
    · show H (s, t) = (p.map g.continuous) t
      rcases ht with rfl | rfl
      · rw [hHF _ (.inr (.inr (.inl rfl))), Path.source]
        refine Subtype.ext ?_
        show back (F (s, 0)) = back a₀
        rw [F.source]
      · rw [hHF _ (.inr (.inr (.inr rfl))), Path.target]
        refine Subtype.ext ?_
        show back (F (s, 1)) = back a₀
        rw [F.target]
  -- the values
  have hrep : ∀ y : Y, cubeAt y.1 ∈ W y := fun y => by
    refine ⟨mem_nearCubes_of_mem_closedCube hκ.le (mem_closedCube_cubeAt _), ?_⟩
    obtain ⟨o, ho⟩ := exists_octant_cubeAt y.1
    rw [ho]
    exact (inSector_iff hac).2 .refl
  obtain ⟨val, hchange, hvalZ, hconst⟩ := Detection.exists_values_of_loops (U := U)
    (fun _ => isOpen_ball) (fun y => mem_ball_self (half_pos (hδ y))) W le (fun _ _ h => h.2)
    (fun y => cubeAt y.1) hrep
    (fun z y hy => hsub z y (hy.trans (half_lt_self (hδ z))))
    (fun z z' ⟨a, ha, ha'⟩ => by
      rw [mem_ball] at ha ha'
      have hd : dist z z' < δ z / 2 + δ z' / 2 := by
        have := dist_triangle z a z'
        rw [dist_comm z a] at this
        linarith
      rcases le_total (δ z) (δ z') with hle | hle
      · exact .inl (hsub z' z (by linarith))
      · exact .inr (hsub z z' (by rw [dist_comm]; linarith)))
    u (fun z z' hle c' hc d hd => (hu z).sub_eq_sub hκ₁ hac (hu z') hle.2 hc hd)
    (ground := ground) (fun z z' hle hg' c' hc => by
      obtain ⟨s, hs, hnear, hW⟩ := hg'
      exact (hu z).eq_of_mem hκ₁ hac (hu z') hle.1 hle.2 hs hnear hW hc)
    g f hground hloop
  let G : Vertex → ℚ := fun d =>
    if hd : d ∈ R then val ⟨centre d, centre_mem_rounding hκ hκ₁ hac hR hd⟩ d else 0
  -- a cube keeps its value on the way to its centre
  have hval : ∀ (x : X) (d : Vertex), d ∈ W (g x) → ∀ hd : d ∈ R, G d = val x d := by
    intro x d hx hd
    obtain ⟨γ, hγ⟩ := joinedIn_centre_of_mem_starCubes hκ hκ₁ hac hR x.2 hx
    let γ' : Path x ⟨centre d, centre_mem_rounding hκ hκ₁ hac hR hd⟩ :=
      { toFun := fun t => ⟨γ t, (hγ t).1⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    simp only [G, dif_pos hd]
    exact (hconst d _ _ γ' fun t => (hγ t).2).symm
  refine ⟨G, fun s hin hseen => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · have hRs := hseen.2 hs
    set m := (1 / 2 : ℝ) • centre (s.cubeOn true) + (1 / 2 : ℝ) • centre (s.cubeOn false)
    have hmX : m ∈ X := segment_centre_subset_rounding hκ hκ₁ hac hR hs (hRs true)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm : ∀ up, m ∈ closedCube (s.cubeOn up) := fun up q => by
      obtain ⟨⟨x, y, z⟩, P⟩ := s
      cases P <;> cases q <;> cases up <;>
        simp [m, centre, Square.cubeOn, Plane.normal, pointCoord, normalCoord] <;>
        constructor <;> linarith
    have hW : ∀ up, s.cubeOn up ∈ W (g ⟨m, hmX⟩) := fun up =>
      ⟨mem_nearCubes_of_mem_closedCube hκ.le (hm up),
        inSector_of_lt_overlapFun hκ hac hR (hXY m hmX) (mem_closedCube_cubeAt m) (hm up)⟩
    rw [hval _ _ (hW true) (hRs true), hval _ _ (hW false) (hRs false),
      hchange _ _ (hW false) _ (hW true), ← (hu (g ⟨m, hmX⟩)).1 s hs hW]
    exact (boxExtension_of_isInner hin).symm
  · have hRs : s.cubeOn (negb s) ∈ R := hseen.1 hs
    obtain ⟨x, hx, a, hvalue, hface, hside, honly, hnear, hstar⟩ :=
      exists_overlapFun_eq hκ hκ₁ hac hR hs hRs
    -- the point is in the part of the sign
    set y := latticeSpace N x with hy
    have hxy : latticeCoords N y = x := latticeCoords_latticeSpace hN x
    have hmem : y ∈ roundedPart N κ L.sheets c :=
      hpart.2 (hxy.symm ▸ hx)
    have hfr : Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) := by
      rw [toSphereThree_mem_frontier_roundedSide_iff hac hκ hκ₁,
        mem_frontier_roundedPart_iff hN hac hκ hκ₁]
      refine ⟨hmem, ?_⟩
      have hvalue' := hvalue
      rw [← hxy, overlapFun_eq_of_lt hκ hκ₁ hac hR (isNear_nearestVertex _) hmem.1
        (by
          have := hmem.2
          rw [sectorValue, hmag] at this
          exact lt_of_lt_of_le (by norm_num) this),
        cutoff_of_ge (by
          have := hmem.2
          rw [sectorValue, hmag] at this
          exact le_trans (by norm_num) this), mul_one] at hvalue'
      rwa [sectorValue, hmag]
    have hv : vertexNear N y = nearestVertex x := by rw [vertexNear, hxy]
    have hcube : s.cubeOn (negb s) = octantCube (nearestVertex x) a :=
      hside ▸ (congrArg (·.cubeOn (a.side s.plane)) hface).trans (cubeOn_octantFace _ a s.plane)
    have hsec : SameSector L.sheets (nearestVertex x) (octantOf N y) a := by
      refine (inSector_iff hac).1
        (InSector.trans_of_octantCube hac (o := (exists_octant_cubeAt x).choose)
        ?_ ?_ ⟨_, rfl⟩)
      · rw [← (exists_octant_cubeAt x).choose_spec]
        have h₁ := mem_closedCube_cubeOf N y
        rw [hxy, cubeOf, hv] at h₁
        exact inSector_of_lt_overlapFun hκ hac hR (hXY x hx) h₁ (mem_closedCube_cubeAt x)
      · rw [← (exists_octant_cubeAt x).choose_spec, ← hcube]
        exact hstar.2
    have hexp : IsExposed L.sheets (nearestVertex x) a s.plane :=
      show _ ∈ L.sheets from hface ▸ hs
    have hpure : IsPureAt N κ L y b := by
      intro o p hs' _ hw hw'
      rw [hmag, hxy, hv] at hw hw'
      rw [hv] at hs' ⊢
      obtain ⟨rfl, rfl⟩ : o = a ∧ p = s.plane := by
        rcases honly o hw with rfl | rfl
        · refine ⟨rfl, ?_⟩
          rcases honly _ hw' with e | e
          · exact absurd (congrArg (·.side p) e) (by simp)
          · by_contra hp
            have := congrArg (fun o : Octant => o.side p) e
            simp [Octant.side_flip_of_ne _ hp] at this
        · exact absurd (hsec.symm.trans hs') fun hh => (hac _).sameSector_flip_iff.1 hh hexp
      have hn : negb s = o.side s.plane := hside.symm
      simp only [IsNegFace, show IsExposed L.sheets (nearestVertex x) o s.plane from hexp,
        true_and, ← hface]
      simp only [negb] at hn
      revert hn
      cases b <;> cases L.neg s <;> cases o.side s.plane <;> simp
    let a' : Z := ⟨Canon.toSphereThree y, hZmem y hfr hpure⟩
    have hfa : (f a').1 = x := by
      show latticeCoords N (Canon.ofSphereThree (Canon.toSphereThree y)) = x
      rw [Canon.ofSphereThree_toSphereThree, hxy]
    have hW : s.cubeOn (negb s) ∈ W (g (f a')) := by
      show _ ∈ starCubes κ L.sheets (f a').1
      rw [hfa]; exact hstar
    rw [hval _ _ hW hRs, hvalZ a' _ hW,
      ← (hu (g (f a'))).2 s hs (fun up => show _ ∈ nearCubes κ (f a').1 by rw [hfa]; exact hnear up)
        hW]
    exact (boxExtension_of_isInner hin).symm

/-- **Finished regions are exact.** -/
theorem finishedRegionsExact : FinishedRegionsExact :=
  fun _ _ _ hN hreg h => h.isProductRegion.isExactRegion hN hreg

end FloerLinks.Lattice

end
