/-
The components of the resolution that meet the edge.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Slices
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.DisjointUnion

/-!
# The components of the resolution that meet the edge

The sheet of the resolution is covered by `2 k` consecutive slices, and the component through the
rim on the wall of each takes all `n + 1` rims of the slice.  So its Euler characteristic is at most
`1 - n`, and if the resolution has Euler bound at most `2 k (n - 1)` it is `1 - n` for each.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior.mainPart`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap.tubeRim_subset_mainPart`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap.hasEulerChar_mainPart`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k : ℕ} {w : ℝ} {G : ℂ × ℝ → ℝ}

/-- The part of a slice over the components of the resolution through its rim on the wall. -/
def mainPart (φ ψ : N → ℂ) (w : ℝ) (G : ℂ × ℝ → ℝ) (m : ℤ) : Set (ℂ × ℝ) :=
  {p | p ∈ X.levelSlice G m ∧ ∃ q ∈ X.wallRim G m,
    X.proj p ∈ connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q)}

/-- The lifted exterior follows whole raises. -/
theorem mem_liftedSide_add_int {p : ℂ × ℝ} (hp : p ∈ X.liftedSide) (j : ℤ) :
    (p.1, p.2 + j) ∈ X.liftedSide :=
  ⟨hp.1, fun i q hq he => by
    obtain ⟨s, v⟩ := q
    refine hp.2 ((X.next ^ j) i) (s - j, v) hq ?_
    have h1 := X.tube_add_int j i (s - j) v
    rw [sub_add_cancel, he, Prod.mk.injEq] at h1
    exact Prod.ext h1.1.symm (add_right_cancel h1.2).symm⟩

namespace IsLevelMap

variable {X} (hG : X.IsLevelMap φ ψ k w G)
include hG

/-- The covering map takes a slice into the sheet of the resolution. -/
theorem proj_mem_sheet {m : ℤ} {p : ℂ × ℝ} (hp : p ∈ X.levelSlice G m) :
    X.proj p ∈ sheet X.side (resolved w φ ψ) := by
  refine ⟨(X.side_iff p hp.1.1 (X.liftedSide_subset_domain hp.1).2).2 hp.1.2, ?_⟩
  rw [← hG.exp_eq p hp.1, hp.2]
  exact Circle.coe_eq_one.2 (by rw [mul_comm]; exact Circle.exp_int_mul_two_pi m)

omit hG in
/-- The covering map is continuous on the lifted exterior. -/
theorem continuousOn_proj (m : ℤ) : ContinuousOn X.proj (X.levelSlice G m) :=
  X.contMDiffOn_proj.continuousOn.mono fun _ hp => X.liftedSide_subset_domain hp.1

/-- Two points of slices with one image lie in slices that differ by whole turns, and are equal if
the slices are. -/
theorem eq_of_proj_eq {m m' : ℤ} {p q : ℂ × ℝ} (hp : p ∈ X.levelSlice G m)
    (hq : q ∈ X.levelSlice G m') (he : X.proj p = X.proj q) :
    ∃ j : ℤ, m' = m + 2 * k * j ∧ q = (p.1, p.2 + j) := by
  obtain ⟨j, rfl⟩ := X.exists_raise p q hp.1.1 (X.liftedSide_subset_domain hp.1).2 hq.1.1
    (X.liftedSide_subset_domain hq.1).2 he
  refine ⟨j, ?_, rfl⟩
  have h1 : ((m' : ℤ) : ℝ) = ((m + 2 * k * j : ℤ) : ℝ) := by
    rw [← hq.2, hG.add_int, hp.2]
    push_cast; ring
  exact_mod_cast h1

/-- The covering map is injective on a slice. -/
theorem injOn_proj (hk : 0 < k) (m : ℤ) : InjOn X.proj (X.levelSlice G m) := fun p hp q hq he => by
  obtain ⟨j, hj, rfl⟩ := hG.eq_of_proj_eq hp hq he
  have : j = 0 := by
    have h2 : (2 * (k : ℤ)) * j = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (by omega)
  simp [this]

/-- Every point of the sheet lies under one of `2 k` consecutive slices. -/
theorem exists_slice (hk : 0 < k) (m : ℤ) {x : N} (hx : x ∈ sheet X.side (resolved w φ ψ)) :
    ∃ r < 2 * k, ∃ p ∈ X.levelSlice G (m + r), X.proj p = x := by
  obtain ⟨p, hp, hd, rfl⟩ := X.exists_lift x hx.1
  have hps : p ∈ X.liftedSide := ⟨hp, (X.side_iff p hp hd).1 hx.1⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ, G p = M := by
    have h1 := hG.exp_eq p hps
    rw [hx.2, Circle.coe_eq_one, ← Circle.exp_zero, ← mul_zero (2 * π)] at h1
    obtain ⟨j, hj⟩ := exp_two_pi_eq_iff.1 h1
    exact ⟨j, by rw [hj, zero_add]⟩
  have h2k : (0 : ℤ) < 2 * k := by omega
  have h0 := Int.emod_nonneg (M - m) h2k.ne'
  refine ⟨((M - m) % (2 * k)).toNat, ?_, (p.1, p.2 + (-((M - m) / (2 * k)) : ℤ)),
    ⟨X.mem_liftedSide_add_int hps _, ?_⟩, X.proj_add_int p _⟩
  · have := Int.emod_lt_of_pos (M - m) h2k
    omega
  · rw [hG.add_int, hM, Int.toNat_of_nonneg h0, Int.emod_def]
    push_cast; ring

/-- Slices that are less than one turn apart have disjoint images. -/
theorem disjoint_image_slice {m : ℤ} {r r' : ℕ} (hr : r < 2 * k) (hr' : r' < 2 * k) (hne : r ≠ r') :
    Disjoint (X.proj '' X.levelSlice G (m + r)) (X.proj '' X.levelSlice G (m + r')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  obtain ⟨j, hj, -⟩ := hG.eq_of_proj_eq hp hq he.symm
  rcases lt_trichotomy j 0 with h | h | h
  · have : 2 * (k : ℤ) * j ≤ -(2 * k) := by nlinarith
    omega
  · subst h; simp at hj; exact hne (by omega)
  · have : 2 * (k : ℤ) ≤ 2 * k * j := by nlinarith
    omega

/-- The image of a slice is compact. -/
theorem isCompact_image_slice (hk : 0 < k) (m : ℤ) :
    IsCompact (X.proj '' X.levelSlice G m) :=
  (hG.isCompact_levelSlice hk m).image_of_continuousOn (continuousOn_proj m)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  (hZ : IsSideSheet X.side (resolved w φ ψ)) (hk : 0 < k)
include hZ hk

omit hG hk in
/-- A component of the sheet is closed and relatively open. -/
theorem exists_isOpen_component {x : N} (hx : x ∈ sheet X.side (resolved w φ ψ)) :
    IsClosed (connectedComponentIn (sheet X.side (resolved w φ ψ)) x) ∧ ∃ W, IsOpen W ∧
      connectedComponentIn (sheet X.side (resolved w φ ψ)) x =
        sheet X.side (resolved w φ ψ) ∩ W := by
  have hP := hZ.isLevelPart
  obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_levelPart hP.isCompactSide hP.contMDiff
    hP.isOpen hP.eq hP.isCompact hP.regular hP.transverse
  set Z := sheet X.side (resolved w φ ψ)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact_sheet
  have := hM.locallyPathConnectedSpace
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : Z)))
  rw [connectedComponentIn_eq_image hx]
  exact ⟨(isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed, W, hW,
    by rw [← hWe, Subtype.image_preimage_coe]⟩

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] hZ in
/-- A component through a point under a slice stays under that slice. -/
theorem component_subset_image {m : ℤ} {p : ℂ × ℝ} (hp : p ∈ X.levelSlice G m) :
    connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj p) ⊆
      X.proj '' X.levelSlice G m := by
  set D : Set N := ⋃ r ∈ Finset.range (2 * k) \ {0}, X.proj '' X.levelSlice G (m + r)
  have hD : IsClosed D := (Finset.range (2 * k) \ {0}).finite_toSet.isClosed_biUnion fun r _ =>
    (hG.isCompact_image_slice hk _).isClosed
  have hd : Disjoint (X.proj '' X.levelSlice G m) D := disjoint_iUnion₂_right.2 fun r hr => by
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hr
    simpa using hG.disjoint_image_slice (m := m) (r := 0) (r' := r) (by omega) hr.1 (Ne.symm hr.2)
  intro y hy
  by_contra hyn
  have hsub := connectedComponentIn_subset (sheet X.side (resolved w φ ψ)) (X.proj p)
  have hcov : ∀ z ∈ sheet X.side (resolved w φ ψ), z ∈ X.proj '' X.levelSlice G m ∪ D := by
    intro z hz
    obtain ⟨r, hr, q, hq, rfl⟩ := hG.exists_slice hk m hz
    rcases eq_or_ne r 0 with rfl | h0
    · exact Or.inl ⟨q, by simpa using hq, rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨r, by simp [hr, h0], q, hq, rfl⟩)
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := sheet X.side (resolved w φ ψ)) (x := X.proj p))
    _ _ (hG.isCompact_image_slice hk m).isClosed hD (fun z hz => hcov z (hsub hz))
    ⟨X.proj p, mem_connectedComponentIn (hG.proj_mem_sheet hp), p, hp, rfl⟩
    ⟨y, hy, (hcov y (hsub hy)).resolve_left hyn⟩
  exact disjoint_left.1 hd hz hz'

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] hZ in
/-- The rim on the wall lies over one component. -/
theorem component_eq {m : ℤ} {p q : ℂ × ℝ} (hp : p ∈ X.wallRim G m) (hq : q ∈ X.wallRim G m) :
    connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj p) =
      connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q) := by
  refine connectedComponentIn_eq ?_
  exact (((hG.isConnected_wallRim hk m).isPreconnected.image _
    ((continuousOn_proj m).mono (X.wallRim_subset G m))).subset_connectedComponentIn
      (mem_image_of_mem _ hp) (by rintro _ ⟨r, hr, rfl⟩
                                  exact hG.proj_mem_sheet (X.wallRim_subset G m hr)))
    (mem_image_of_mem _ hq)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] hZ in
/-- The main part is the part of the slice over the component through one point of the rim on the
wall. -/
theorem mainPart_eq {m : ℤ} {q : ℂ × ℝ} (hq : q ∈ X.wallRim G m) :
    X.mainPart φ ψ w G m = X.levelSlice G m ∩
      X.proj ⁻¹' connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q) := by
  ext p
  refine ⟨fun ⟨hp, q', hq', h⟩ => ⟨hp, ?_⟩, fun ⟨hp, h⟩ => ⟨hp, q, hq, h⟩⟩
  rwa [mem_preimage, hG.component_eq hk hq hq']

/-- The main part is compact, and closed and relatively open in the slice. -/
theorem isCompact_mainPart (m : ℤ) :
    IsCompact (X.mainPart φ ψ w G m) ∧ IsClosed (X.levelSlice G m \ X.mainPart φ ψ w G m) := by
  obtain ⟨q, hq⟩ := (hG.isConnected_wallRim hk m).nonempty
  obtain ⟨hKc, W, hW, hKW⟩ :=
    exists_isOpen_component hZ (hG.proj_mem_sheet (X.wallRim_subset G m hq))
  rw [hG.mainPart_eq hk hq]
  have hc := hG.isCompact_levelSlice hk m
  refine ⟨hc.of_isClosed_subset
    ((continuousOn_proj m).preimage_isClosed_of_isClosed hc.isClosed hKc) inter_subset_left, ?_⟩
  have heq : X.levelSlice G m \ (X.levelSlice G m ∩
      X.proj ⁻¹' connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q)) =
      X.levelSlice G m ∩ X.proj ⁻¹' Wᶜ := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 ⟨h1, hKW.superset ⟨hG.proj_mem_sheet h1, h⟩⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (hKW.subset h.2).2⟩
  rw [heq]
  exact (continuousOn_proj m).preimage_isClosed_of_isClosed hc.isClosed hW.isClosed_compl

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] hZ hk in
/-- The rim on the wall lies in the main part. -/
theorem wallRim_subset_mainPart (m : ℤ) : X.wallRim G m ⊆ X.mainPart φ ψ w G m := fun p hp =>
  ⟨X.wallRim_subset G m hp, p, hp,
    mem_connectedComponentIn (hG.proj_mem_sheet (X.wallRim_subset G m hp))⟩

/-- The rims on the tubes lie in the main part. -/
theorem tubeRim_subset_mainPart (m : ℤ) (i : Fin n) :
    X.tubeRim G m i ⊆ X.mainPart φ ψ w G m := by
  obtain ⟨hc, hdc⟩ := hG.isCompact_mainPart hZ hk m
  have h := hG.disjoint_tubeRim hk (C := X.levelSlice G m \ X.mainPart φ ψ w G m) sdiff_subset hdc
    (by rw [sdiff_sdiff_cancel_left (fun p hp => hp.1)]; exact hc.isClosed)
    (Set.disjoint_left.2 fun p hp hp' => hp.2 (hG.wallRim_subset_mainPart m hp')) i
  intro p hp
  by_contra hpn
  exact disjoint_left.1 h ⟨X.tubeRim_subset G m i hp, hpn⟩ hp

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] hZ in
/-- The image of the main part is the component through the rim on the wall. -/
theorem image_mainPart {m : ℤ} {q : ℂ × ℝ} (hq : q ∈ X.wallRim G m) :
    X.proj '' X.mainPart φ ψ w G m =
      connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q) := by
  rw [hG.mainPart_eq hk hq, image_inter_preimage]
  exact inter_eq_right.2 (hG.component_subset_image hk (X.wallRim_subset G m hq))

/-- The covering map is a homeomorphism of the main part onto its component. -/
theorem nonempty_homeomorph_mainPart {m : ℤ} {q : ℂ × ℝ} (hq : q ∈ X.wallRim G m) :
    Nonempty (X.mainPart φ ψ w G m ≃ₜ
      connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q)) := by
  have := isCompact_iff_compactSpace.1 (hG.isCompact_mainPart hZ hk m).1
  have hbij : BijOn X.proj (X.mainPart φ ψ w G m)
      (connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q)) := by
    rw [← hG.image_mainPart hk hq]
    exact ((hG.injOn_proj hk m).mono fun p hp => hp.1).bijOn_image
  have hf : Continuous (hbij.equiv X.proj) :=
    (((continuousOn_proj m).mono fun p hp => hp.1).domRestrict).subtype_mk _
  exact ⟨hf.homeoOfEquivCompactToT2⟩

/-- The main part is connected. -/
theorem isPreconnected_mainPart (m : ℤ) : IsPreconnected (X.mainPart φ ψ w G m) := by
  obtain ⟨q, hq⟩ := (hG.isConnected_wallRim hk m).nonempty
  obtain ⟨e⟩ := hG.nonempty_homeomorph_mainPart hZ hk hq
  have : PreconnectedSpace (connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  exact isPreconnected_iff_preconnectedSpace.2
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)

/-- The component through the rim on the wall has `n + 1` circles in the edge, so its Euler
characteristic is at most `1 - n`. -/
theorem exists_hasEulerChar_component (hN : IsOrientableManifold 3 N) {m : ℤ} {q : ℂ × ℝ}
    (hq : q ∈ X.wallRim G m) : ∃ χ : ℤ,
      HasEulerChar (connectedComponentIn (sheet X.side (resolved w φ ψ)) (X.proj q)) χ ∧
        χ ≤ 1 - n := by
  classical
  set Z := sheet X.side (resolved w φ ψ)
  have hqZ := hG.proj_mem_sheet (X.wallRim_subset G m hq)
  obtain ⟨hKc, W, hW, hKW⟩ := exists_isOpen_component hZ hqZ
  set K := connectedComponentIn Z (X.proj q)
  have hP := hZ.isLevelPart
  have hKcpt : IsCompact K :=
    hZ.isCompact_sheet.of_isClosed_subset hKc (connectedComponentIn_subset _ _)
  have hKeq : K = {x | x ∈ {x | 3 / 4 < (resolved w φ ψ x).re} ∩ W ∧ 0 ≤ X.side x ∧
      nearTurn (resolved w φ ψ x) = 0} := by
    rw [hKW, hP.eq]
    ext x
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  have hKZ : ∀ x ∈ K, x ∈ Z := fun x hx => connectedComponentIn_subset _ _ hx
  have hreg : ∀ x ∈ K, _ := fun x hx => hP.regular x (hKZ x hx)
  have htr : ∀ x ∈ K, X.side x = 0 → _ := fun x hx h0 => hP.transverse x (hKZ x hx) h0
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_levelPart hP.isCompactSide hP.contMDiff
    (hP.isOpen.inter hW) hKeq hKcpt hreg htr
  have hor := isOrientableManifold_levelPart hN hP.isCompactSide hP.contMDiff
    (hP.isOpen.inter hW) hKeq hKcpt hreg htr ⟨_, mem_connectedComponentIn hqZ⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKcpt
  have : ConnectedSpace K := Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 hqZ)
  obtain ⟨g, b, hgb, -, -⟩ := hor.exists_isSurfaceOfType ⟨_, mem_connectedComponentIn hqZ⟩
  obtain ⟨σ⟩ := hgb.boundaryComponents
  -- the rims, sent by the covering map to closed parts of the boundary
  set R : Option (Fin n) → Set (ℂ × ℝ) := fun o => o.elim (X.wallRim G m) (X.tubeRim G m)
  have hRs : ∀ o, R o ⊆ X.mainPart φ ψ w G m := by
    rintro (_ | i)
    exacts [hG.wallRim_subset_mainPart m, hG.tubeRim_subset_mainPart hZ hk m i]
  have hRc : ∀ o, IsCompact (R o) := fun o => by
    refine (hG.isCompact_mainPart hZ hk m).1.of_isClosed_subset ?_ (hRs o)
    rcases o with _ | i
    · exact (isClosed_eq continuous_fst.norm continuous_const).inter
        (isClosed_eq hG.contDiff.continuous continuous_const)
    · obtain ⟨a, hac, ha⟩ := hG.exists_crossing_tube hk i m
      have h1 : X.tubeRim G m i = (fun v : ℂ => X.tube i (a v, v)) '' sphere (0 : ℂ) 1 := by
        ext p
        constructor
        · rintro ⟨⟨⟨s, v⟩, hv, rfl⟩, h⟩
          exact ⟨v, mem_sphere_zero_iff_norm.2 hv,
            by rw [(ha v (mem_closedBall_zero_iff.2 (le_of_eq hv)) s).1 h]⟩
        · rintro ⟨v, hv, rfl⟩
          rw [mem_sphere_zero_iff_norm] at hv
          exact ⟨⟨(a v, v), hv, rfl⟩, (ha v (mem_closedBall_zero_iff.2 hv.le) _).2 rfl⟩
      show IsClosed (X.tubeRim G m i)
      rw [h1]
      exact ((isCompact_sphere _ _).image_of_continuousOn
        ((X.contDiff_tube i).continuous.comp_continuousOn
          ((hac.mono sphere_subset_closedBall).prodMk continuousOn_id))).isClosed
  have hRd : ∀ o o', o ≠ o' → Disjoint (R o) (R o') := by
    have hwt : ∀ i, Disjoint (X.wallRim G m) (X.tubeRim G m i) := fun i => by
      rw [Set.disjoint_left]
      rintro p ⟨hp, -⟩ ⟨⟨v, hv, rfl⟩, -⟩
      exact (X.norm_tube_lt i v (by rw [hv]; norm_num)).ne hp
    rintro (_ | i) (_ | j) hne
    · exact absurd rfl hne
    · exact hwt j
    · exact (hwt i).symm
    · rw [Set.disjoint_left]
      rintro p ⟨⟨v, hv, rfl⟩, -⟩ ⟨⟨u, hu, he⟩, -⟩
      exact hne (congrArg some (X.tube_injective j i u v (by rw [hu]; norm_num)
        (by rw [hv]; norm_num) he).1.symm)
  set B : Option (Fin n) → Set (manifoldBoundary 2 K) := fun o =>
    (fun y => ((y.1 : K) : N)) ⁻¹' (X.proj '' R o)
  have hcont : Continuous fun y : manifoldBoundary 2 K => ((y.1 : K) : N) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hBc : ∀ o, IsClosed (B o) := fun o => (((hRc o).image_of_continuousOn
    ((continuousOn_proj m).mono fun p hp => (hRs o hp).1)).isClosed).preimage hcont
  have hBu : ∀ y, ∃ o, y ∈ B o := fun y => by
    have hy : X.side ((y.1 : K) : N) = 0 := hB.subset y.2
    obtain ⟨p, hp, hpe⟩ := (hG.image_mainPart hk hq).superset y.1.2
    rw [← hpe] at hy
    rcases (X.levelSlice_edge hp.1).1 hy with h | ⟨i, h⟩
    · exact ⟨none, p, h, hpe⟩
    · exact ⟨some i, p, h, hpe⟩
  choose col hcol using hBu
  have huniq : ∀ y o, y ∈ B o → col y = o := fun y o ho => by
    by_contra hne
    obtain ⟨p, hp, hpe⟩ := hcol y
    obtain ⟨p', hp', hpe'⟩ := ho
    exact disjoint_left.1 (hRd _ _ hne) hp
      (hG.injOn_proj hk m (hRs _ hp).1 (hRs _ hp').1 (hpe.trans hpe'.symm) ▸ hp')
  have hlc : IsLocallyConstant col := IsLocallyConstant.iff_isOpen_fiber.2 fun o => by
    have h1 : col ⁻¹' {o} = (⋃ o' ∈ ({o}ᶜ : Set (Option (Fin n))), B o')ᶜ := by
      ext y
      refine ⟨fun h h' => ?_, fun h => ?_⟩
      · obtain ⟨o', ho', hy⟩ := mem_iUnion₂.1 h'
        exact ho' ((huniq y o' hy).symm.trans h)
      · by_contra hne
        exact h (mem_iUnion₂.2 ⟨col y, hne, hcol y⟩)
    rw [h1]
    exact ((Set.toFinite _).isClosed_biUnion fun o' _ => hBc o').isOpen_compl
  have hsurj : ∀ o, ∃ y, col y = o := fun o => by
    have hne : (R o).Nonempty := by
      rcases o with _ | i
      exacts [⟨q, hq⟩, (hG.isConnected_tubeRim hk m i).nonempty]
    obtain ⟨p, hp⟩ := hne
    have hpK : X.proj p ∈ K := (hG.image_mainPart hk hq).subset ⟨p, hRs o hp, rfl⟩
    have hp0 : X.side (X.proj p) = 0 := (X.levelSlice_edge (hRs o hp).1).2 (by
      rcases o with _ | i
      exacts [Or.inl hp, Or.inr ⟨i, hp⟩])
    exact ⟨⟨⟨_, hpK⟩, hB.superset hp0⟩, huniq _ o ⟨p, hp, rfl⟩⟩
  choose y hy using hsurj
  have hinj : Injective fun o => σ (ConnectedComponents.mk (y o)) := fun o o' he => by
    have h1 : y o' ∈ connectedComponent (y o) :=
      ConnectedComponents.coe_eq_coe'.1 (σ.injective he).symm
    rw [← hy o, ← hy o']
    exact hlc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent h1
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  exact ⟨_, hgb.hasEulerChar (by omega), by simp only [surfaceEulerChar]; omega⟩

/-- **The count**: if the resolution has Euler bound at most `2 k (n - 1)`, every main part has
Euler characteristic `1 - n`. -/
theorem hasEulerChar_mainPart (hN : IsOrientableManifold 3 N) {c : ℕ}
    (hc : EulerBound (sheet X.side (resolved w φ ψ)) c) (hcn : (c : ℤ) ≤ 2 * k * ((n : ℤ) - 1))
    (m : ℤ) : HasEulerChar (X.mainPart φ ψ w G m) (1 - n) := by
  classical
  set Z := sheet X.side (resolved w φ ψ)
  choose q hq using fun r : ℕ => (hG.isConnected_wallRim hk (m + r)).nonempty
  set K : ℕ → Set N := fun r => connectedComponentIn Z (X.proj (q r))
  choose χ hχ hle using fun r : ℕ => hG.exists_hasEulerChar_component hZ hk hN (hq r)
  have hK : ∀ r, IsClosed (K r) ∧ ∃ W, IsOpen W ∧ K r = Z ∩ W := fun r =>
    exists_isOpen_component hZ (hG.proj_mem_sheet (X.wallRim_subset G _ (hq r)))
  have hKi : ∀ r, K r ⊆ X.proj '' X.levelSlice G (m + r) := fun r =>
    hG.component_subset_image hk (X.wallRim_subset G _ (hq r))
  have hKc : ∀ r, IsCompact (K r) := fun r =>
    hZ.isCompact_sheet.of_isClosed_subset (hK r).1 (connectedComponentIn_subset _ _)
  -- the union of the components through the rims on the wall
  have hsum : ∀ s : Finset ℕ, s ⊆ Finset.range (2 * k) →
      IsCompact (⋃ r ∈ s, K r) ∧ HasEulerChar ↥(⋃ r ∈ s, K r) (∑ r ∈ s, χ r) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have : IsEmpty ↥(⋃ r ∈ (∅ : Finset ℕ), K r) := (isEmpty_subtype _).2 (by simp)
      exact ⟨by simp, by simpa using hasEulerChar_of_isEmpty⟩
    | insert r s hr ih =>
      intro hsub
      obtain ⟨h1, h2⟩ := ih fun x hx => hsub (Finset.mem_insert_of_mem hx)
      rw [Finset.set_biUnion_insert, Finset.sum_insert hr]
      refine ⟨(hKc r).union h1, hasEulerChar_union_of_disjoint (hKc r) h1 ?_ (hχ r) h2⟩
      refine disjoint_iUnion₂_right.2 fun r' hr' => ?_
      exact (hG.disjoint_image_slice (Finset.mem_range.1 (hsub (Finset.mem_insert_self r s)))
        (Finset.mem_range.1 (hsub (Finset.mem_insert_of_mem hr'))) fun e => hr (e ▸ hr')).mono
        (hKi r) (hKi r')
  obtain ⟨hUc, hUχ⟩ := hsum _ Finset.Subset.rfl
  choose hKcl W hW hKW using hK
  obtain ⟨e, he, hec⟩ := hc _ hUc.isClosed ⟨⋃ r ∈ Finset.range (2 * k), W r,
    isOpen_biUnion fun r _ => hW r, by
      rw [inter_iUnion₂]; exact iUnion₂_congr fun r _ => hKW r⟩
  obtain rfl := hUχ.unique he
  have h0 : χ 0 = 1 - n := by
    refine le_antisymm (hle 0) ?_
    have h1 : ∑ r ∈ (Finset.range (2 * k)).erase 0, χ r ≤
        ((Finset.range (2 * k)).erase 0).card * (1 - (n : ℤ)) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun r _ => hle r
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range,
      Nat.cast_sub (by omega)] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show 0 < 2 * k by omega))] at hec
    push_cast at h1
    nlinarith
  obtain ⟨E⟩ := hG.nonempty_homeomorph_mainPart hZ hk (hq 0)
  have h := (hχ 0).of_homeomorph E.symm
  rw [h0, Nat.cast_zero, add_zero] at h
  exact h

end IsLevelMap

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
