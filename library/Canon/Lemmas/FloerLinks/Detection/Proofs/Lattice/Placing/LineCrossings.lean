/-
Lemmas only: the crossings of a transversal sheet with the lines on the boundary.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Transversal
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates

/-!
# Crossings with the lines on the boundary

The extensions of a map over the closed sectors agree with their differentials on common cubes.
So if they miss one at the vertices on the boundary and are transversal to its lines, their
crossings with these lines are finitely many inner points of edges, and at each every extension
that is one there has a derivative along the edge.

## Main definitions

* `FloerLinks.Lattice.IsSectorMaps`: the extensions over the sectors, transversal to lines.
* `FloerLinks.Lattice.IsLineCrossing`: a crossing with a line on the boundary.

## Main results

* `FloerLinks.Lattice.IsSectorMaps.eq_of_cube`: agreement on common cubes.
* `FloerLinks.Lattice.IsSectorMaps.finite_lineCrossings`
* `FloerLinks.Lattice.IsSectorMaps.fderiv_lineCrossing_ne_zero`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable (N : ℕ)

/-- Extensions of a map over the closures of the sectors of a region, missing one at the vertices
on the boundary and transversal to its faces and lines. -/
structure IsSectorMaps (L : Layout) (c₀ : Vertex) (g : Space → ℂ)
    (G : Vertex → Octant → Space → ℂ) : Prop where
  /-- They are smooth. -/
  contDiff : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) → ContDiff ℝ ∞ (G v o)
  /-- They extend the map. -/
  eqOn : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) →
    EqOn (G v o) g (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀)
  /-- They take values on the circle. -/
  norm_eq_one : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) →
    ∀ y ∈ sectorBox N L.sheets v o, ‖G v o y‖ = 1
  /-- They miss one at vertices on the boundary. -/
  vertex : ∀ v o o' p, SameRegion L.sheets c₀ (octantCube v o) → SameSector L.sheets v o o' →
    IsExposed L.sheets v o' p → G v o (vertexPoint N v) ≠ 1
  /-- They are transversal to faces. -/
  face : ∀ v o o' p, SameRegion L.sheets c₀ (octantCube v o) → SameSector L.sheets v o o' →
    IsExposed L.sheets v o' p → ∀ y ∈ faceBox N v o' p, G v o y = 1 →
      ∃ w : Space, w (axisIndex p) = 0 ∧ fderiv ℝ (fun z => (G v o z).im) y w ≠ 0
  /-- They are transversal to lines. -/
  line : ∀ v o o' p r, SameRegion L.sheets c₀ (octantCube v o) → SameSector L.sheets v o o' →
    IsExposed L.sheets v o' p → r ≠ p →
    ∀ y ∈ faceBox N v o' p, (∀ q, q ≠ r → y (axisIndex q) * N = normalCoord q v) → G v o y = 1 →
      fderiv ℝ (fun z => (G v o z).im) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0

/-- A crossing of the extensions with a line on the boundary along the axis `r`. -/
def IsLineCrossing (L : Layout) (c₀ : Vertex) (G : Vertex → Octant → Space → ℂ) (r : Plane)
    (y : Space) : Prop :=
  ∃ v o o' p, SameRegion L.sheets c₀ (octantCube v o) ∧ SameSector L.sheets v o o' ∧
    IsExposed L.sheets v o' p ∧ r ≠ p ∧ y ∈ faceBox N v o' p ∧
    (∀ q, q ≠ r → y (axisIndex q) * N = normalCoord q v) ∧ G v o y = 1

variable {N} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ} {G : Vertex → Octant → Space → ℂ}
  {v v' : Vertex} {o o' a a' : Octant} {r : Plane} {y : Space}

/-- A transversal sheet has such extensions. -/
theorem IsTransversalSheet.exists_isSectorMaps (h : IsTransversalSheet N κ L c₀ P φ e g) :
    ∃ G, IsSectorMaps N L c₀ g G := by
  choose! G h₁ h₂ h₃ h₄ h₅ h₆ using h.sector
  exact ⟨G, ⟨h₁, h₂, h₃, fun v o o' p hc hs he => h₄ v o hc ⟨o', p, hs, he⟩,
    fun v o o' p hc => h₅ v o hc o' p, fun v o o' p r hc => h₆ v o hc o' p r⟩⟩

/-- An exposed face round a line puts one of every sector round it on the line. -/
theorem exists_exposed_round_line {sheets : Set Square} {b : Octant} {p : Plane}
    (hb : IsExposed sheets v b p) (hp : p ≠ r) (hside : a.side r = b.side r) :
    ∃ o q, SameSector sheets v a o ∧ IsExposed sheets v o q ∧ q ≠ r ∧ o.side r = a.side r := by
  by_contra! hall
  have hflip : ∀ o q, q ≠ r → SameSector sheets v a o → o.side r = a.side r →
      SameSector sheets v a (o.flip q) ∧ (o.flip q).side r = a.side r := fun o q hq hs ho =>
    ⟨hs.trans (SameSector.flip fun he => hall o q hs he hq ho),
      (Octant.side_flip_of_ne o hq.symm).trans ho⟩
  have hb' : SameSector sheets v a b := by
    obtain ⟨a₁, a₂, a₃⟩ := a
    obtain ⟨b₁, b₂, b₃⟩ := b
    have go := fun o q hq hs ho => hflip o q hq hs ho
    cases r <;> simp only [Octant.side] at hside <;> subst hside <;>
      cases a₁ <;> cases a₂ <;> cases a₃ <;>
      first
        | cases b₁ <;> cases b₂ <;>
          first
            | exact .refl
            | exact (go _ .xz (by decide) .refl rfl).1
            | exact (go _ .yz (by decide) .refl rfl).1
            | exact (go _ .yz (by decide) (go _ .xz (by decide) .refl rfl).1 rfl).1
        | cases b₁ <;> cases b₃ <;>
          first
            | exact .refl
            | exact (go _ .xy (by decide) .refl rfl).1
            | exact (go _ .yz (by decide) .refl rfl).1
            | exact (go _ .yz (by decide) (go _ .xy (by decide) .refl rfl).1 rfl).1
        | cases b₂ <;> cases b₃ <;>
          first
            | exact .refl
            | exact (go _ .xy (by decide) .refl rfl).1
            | exact (go _ .xz (by decide) .refl rfl).1
            | exact (go _ .xz (by decide) (go _ .xy (by decide) .refl rfl).1 rfl).1
  exact hall b p hb' hb hp hside.symm

/-- A face determines its vertex. -/
theorem eq_of_octantFace_eq {p : Plane} (h : octantFace v o p = octantFace v' o p) : v = v' := by
  have hc : octantCube v o = octantCube v' o := by
    rw [← cubeOn_octantFace v o p, h, cubeOn_octantFace]
  refine ext_normalCoord fun q => ?_
  have := congrArg (normalCoord q) hc
  rw [normalCoord_octantCube, normalCoord_octantCube] at this
  omega

/-- **The extensions agree on common cubes**, with their differentials. -/
theorem IsSectorMaps.eq_of_cube (h : IsSectorMaps N L c₀ g G) (hN : 0 < N)
    (hac : ∀ u, IsAcuteAt L.sheets u) (hc : SameRegion L.sheets c₀ (octantCube v o))
    (hs : SameSector L.sheets v o a) (hs' : SameSector L.sheets v' o' a')
    (he : octantCube v a = octantCube v' a') (hy : y ∈ octantBox N v a) :
    G v o y = G v' o' y ∧ fderiv ℝ (G v o) y = fderiv ℝ (G v' o') y := by
  have hca : SameRegion L.sheets c₀ (octantCube v a) := hc.trans hs.sameRegion
  have hc' : SameRegion L.sheets c₀ (octantCube v' o') :=
    (he ▸ hca).trans hs'.sameRegion.symm
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  have hsm : ∀ {F : Space → ℂ}, ContDiff ℝ ∞ F → ContDiffOn ℝ ∞ (fun x => F (T.symm x)) univ :=
    fun hF => (hF.comp T.symm.contDiff).contDiffOn
  have heq : EqOn (fun x => G v o (T.symm x)) (fun x => G v' o' (T.symm x))
      (univ ∩ openCube (octantCube v a)) := fun x hx => by
    have hxC : T.symm x ∈ openRegion N L.sheets c₀ := by
      rw [openRegion_eq hac, mem_preimage, ← hT, T.apply_symm_apply]
      exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hca hx.2
    have hbox : T.symm x ∈ octantBox N v a ∧ T.symm x ∈ octantBox N v' a' := by
      rw [mem_octantBox_iff, mem_octantBox_iff, ← hT, T.apply_symm_apply,
        cubesAt_of_mem_openCube hx.2, he]
      exact ⟨rfl, rfl⟩
    simp only [h.eqOn v o hc ⟨mem_biUnion (show a ∈ {b | SameSector L.sheets v o b} from hs)
        hbox.1, hxC⟩,
      h.eqOn v' o' hc' ⟨mem_biUnion (show a' ∈ {b | SameSector L.sheets v' o' b} from hs')
        hbox.2, hxC⟩]
  obtain ⟨h₁, h₂⟩ := eq_and_fderiv_eq_of_eqOn_cube isOpen_univ (hsm (h.contDiff v o hc))
    (hsm (h.contDiff v' o' hc')) heq (mem_univ (T y))
    (by rw [hT]; exact mem_octantBox_iff.1 hy)
  rw [T.symm_apply_apply] at h₁
  refine ⟨h₁, ?_⟩
  have e₁ := T.symm.comp_right_fderiv (f := G v o) (x := T y)
  have e₂ := T.symm.comp_right_fderiv (f := G v' o') (x := T y)
  rw [T.symm_apply_apply] at e₁ e₂
  change fderiv ℝ (fun x => G v o (T.symm x)) (T y) = _ at e₁
  change fderiv ℝ (fun x => G v' o' (T.symm x)) (T y) = _ at e₂
  rw [e₁, e₂] at h₂
  ext1 w
  simpa using DFunLike.congr_fun h₂ (T w)

/-- The imaginary part of a map has the imaginary part of the differential. -/
theorem fderiv_im_eq_im_fderiv {F : Space → ℂ} (hF : DifferentiableAt ℝ F y) (w : Space) :
    fderiv ℝ (fun z => (F z).im) y w = (fderiv ℝ F y w).im :=
  congrArg (fun A : Space →L[ℝ] ℝ => A w) (Complex.imCLM.hasFDerivAt.comp y hF.hasFDerivAt).fderiv

/-- Crossings are inner points of edges. -/
theorem IsSectorMaps.lineCrossing_ne_int (h : IsSectorMaps N L c₀ g G) (hN : 0 < N)
    (hac : ∀ u, IsAcuteAt L.sheets u) (hy : IsLineCrossing N L c₀ G r y) :
    ∀ n : ℤ, y (axisIndex r) * N ≠ n := by
  obtain ⟨v, o, o', p, hc, hs, he, hrp, ⟨hbox, hp⟩, hline, h1⟩ := hy
  intro n hn
  obtain ⟨h₁, h₂⟩ := (mem_octantBox_iff.1 hbox : latticeCoords N y ∈ closedCube (octantCube v o')) r
  rw [pointCoord_latticeCoords, hn, normalCoord_octantCube] at h₁ h₂
  obtain ⟨u, hu⟩ : ∃ u : Vertex, ∀ q, normalCoord q u = if q = r then n else normalCoord q v :=
    ⟨⟨if Plane.yz = r then n else normalCoord .yz v, if Plane.xz = r then n else normalCoord .xz v,
      if Plane.xy = r then n else normalCoord .xy v⟩, fun q => by cases q <;> rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, octantCube v o' = octantCube u b := by
    refine exists_eq_octantCube fun q => ?_
    rw [normalCoord_octantCube, hu]
    by_cases hq : q = r
    · subst hq
      rw [if_pos rfl]
      have a₁ : normalCoord q v - (if o'.side q then 0 else 1) ≤ n := by exact_mod_cast h₁
      have a₂ : n ≤ normalCoord q v - (if o'.side q then 0 else 1) + 1 := by exact_mod_cast h₂
      omega
    · rw [if_neg hq]
      split_ifs <;> omega
  have hb' : octantCube v (o'.flip p) = octantCube u (b.flip p) := ext_normalCoord fun q => by
    have := congrArg (normalCoord q) hb
    rw [normalCoord_octantCube, normalCoord_octantCube] at this ⊢
    by_cases hq : q = p
    · subst hq
      rw [hu, if_neg hrp.symm] at this ⊢
      simp only [Octant.side_flip_self]
      revert this
      cases o'.side q <;> cases b.side q <;> simp
      omega
    · simpa [Octant.side_flip_of_ne _ hq] using this
  have hexp : IsExposed L.sheets u b p :=
    show octantFace u b p ∈ L.sheets from octantFace_eq_of_cubes hb hb' ▸ he
  have hpt : vertexPoint N u = y := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have key : ∀ q, vertexPoint N u (axisIndex q) = y (axisIndex q) := fun q => by
      have e₁ : vertexPoint N u (axisIndex q) = (normalCoord q u : ℝ) / N := by
        cases q <;> simp [vertexPoint, Grid.Cubical.latticePoint, axisIndex, normalCoord,
          div_eq_inv_mul]
      rw [e₁, hu, div_eq_iff hN']
      split_ifs with hq
      · rw [hq, hn]
      · rw [hline q hq]
    ext i
    fin_cases i
    exacts [key .xz, key .yz, key .xy]
  have hcb : SameRegion L.sheets c₀ (octantCube u b) := hb ▸ hc.trans hs.sameRegion
  have := (h.eq_of_cube hN hac hc hs (.refl : SameSector L.sheets u b b) hb hbox).1
  exact h.vertex u b b p hcb .refl hexp (by rw [hpt, ← this, h1])

/-- **At a crossing every extension that is one there crosses the line transversally.** -/
theorem IsSectorMaps.fderiv_lineCrossing_ne_zero (h : IsSectorMaps N L c₀ g G) (hN : 0 < N)
    (hac : ∀ u, IsAcuteAt L.sheets u) (hy : IsLineCrossing N L c₀ G r y)
    (hc : SameRegion L.sheets c₀ (octantCube v o)) (hs : SameSector L.sheets v o a)
    (hbox : y ∈ octantBox N v a) (h1 : G v o y = 1) :
    fderiv ℝ (fun z => (G v o z).im) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 := by
  have hint := h.lineCrossing_ne_int hN hac hy
  obtain ⟨w, b, b', p, -, -, he, hrp, ⟨hbox₀, hp⟩, hline, -⟩ := hy
  have hC : ∀ q, (normalCoord q (octantCube v a) : ℝ) ≤ pointCoord q (latticeCoords N y) ∧
      pointCoord q (latticeCoords N y) ≤ normalCoord q (octantCube v a) + 1 :=
    mem_octantBox_iff.1 hbox
  have hB : ∀ q, (normalCoord q (octantCube w b') : ℝ) ≤ pointCoord q (latticeCoords N y) ∧
      pointCoord q (latticeCoords N y) ≤ normalCoord q (octantCube w b') + 1 :=
    mem_octantBox_iff.1 hbox₀
  simp only [pointCoord_latticeCoords] at hC hB
  have hr : normalCoord r (octantCube v a) = normalCoord r (octantCube w b') := by
    have c₁ := (hC r).1.lt_of_ne (hint _).symm
    have c₂ := (hC r).2.lt_of_ne (by exact_mod_cast hint (normalCoord r (octantCube v a) + 1))
    have b₁ := (hB r).1
    have b₂ := (hB r).2
    have i₁ : normalCoord r (octantCube v a) < normalCoord r (octantCube w b') + 1 := by
      exact_mod_cast c₁.trans_le b₂
    have i₂ : normalCoord r (octantCube w b') < normalCoord r (octantCube v a) + 1 := by
      exact_mod_cast b₁.trans_lt c₂
    omega
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, octantCube v a = octantCube w a₀ := by
    refine exists_eq_octantCube fun q => ?_
    by_cases hq : q = r
    · subst hq
      rw [hr, normalCoord_octantCube]
      split_ifs <;> omega
    · obtain ⟨c₁, c₂⟩ := hC q
      rw [hline q hq] at c₁ c₂
      have i₁ : normalCoord q (octantCube v a) ≤ normalCoord q w := by exact_mod_cast c₁
      have i₂ : normalCoord q w ≤ normalCoord q (octantCube v a) + 1 := by exact_mod_cast c₂
      omega
  have hside : a₀.side r = b'.side r := by
    rw [ha₀, normalCoord_octantCube, normalCoord_octantCube] at hr
    revert hr
    cases a₀.side r <;> cases b'.side r <;> simp
    omega
  obtain ⟨c, q, hsc, hec, hq, hcside⟩ := exists_exposed_round_line he hrp.symm hside
  have hboxc : y ∈ faceBox N w c q := by
    refine ⟨fun s => ?_, hline q hq⟩
    by_cases hs' : s = r
    · subst hs'
      have := hbox₀ s
      rw [hcside.trans hside]
      exact this
    · simp only [hline s hs', sub_self]
      split_ifs <;> simp
  obtain ⟨e₁, e₂⟩ := h.eq_of_cube hN hac hc hs (.refl : SameSector L.sheets w a₀ a₀) ha₀ hbox
  have hcw : SameRegion L.sheets c₀ (octantCube w a₀) := ha₀ ▸ hc.trans hs.sameRegion
  have := h.line w a₀ c q r hcw hsc hec hq.symm y hboxc hline (e₁ ▸ h1)
  rwa [fderiv_im_eq_im_fderiv ((h.contDiff v o hc).differentiable (by simp) y), e₂,
    ← fderiv_im_eq_im_fderiv ((h.contDiff w a₀ hcw).differentiable (by simp) y)]

/-- The closed cube of an octant is closed in space. -/
theorem isClosed_octantBox : IsClosed (octantBox N v o) := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  have hcube : IsClosed (closedCube (octantCube v o)) := by
    simp only [closedCube, Set.ofPred_forall]
    exact isClosed_iInter fun q => (isClosed_le continuous_const
      (contDiff_pointCoord q).continuous).inter
        (isClosed_le (contDiff_pointCoord q).continuous continuous_const)
  have e : octantBox N v o = latticeCoords N ⁻¹' closedCube (octantCube v o) :=
    Set.ext fun z => mem_octantBox_iff
  rw [e, ← hT]
  exact hcube.preimage T.continuous

/-- **The crossings with lines on the boundary are finitely many.** -/
theorem IsSectorMaps.finite_lineCrossings (h : IsSectorMaps N L c₀ g G) (hN : 0 < N) :
    {y | ∃ r, IsLineCrossing N L c₀ G r y}.Finite := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : Fintype Plane := ⟨planes, mem_planes⟩
  set V : Set Vertex := ⋃ i : Octant × Plane, (fun v => octantFace v i.1 i.2) ⁻¹' L.sheets
  have hV : V.Finite := finite_iUnion fun i => L.squares.finite_toSet.preimage
    fun u _ u' _ hu => eq_of_octantFace_eq hu
  set S : Vertex × Octant × Octant × Plane × Plane → Set Space := fun x =>
    {y | SameRegion L.sheets c₀ (octantCube x.1 x.2.1) ∧ SameSector L.sheets x.1 x.2.1 x.2.2.1 ∧
      IsExposed L.sheets x.1 x.2.2.1 x.2.2.2.1 ∧ x.2.2.2.2 ≠ x.2.2.2.1 ∧
      y ∈ faceBox N x.1 x.2.2.1 x.2.2.2.1 ∧
      (∀ q, q ≠ x.2.2.2.2 → y (axisIndex q) * N = normalCoord q x.1) ∧ G x.1 x.2.1 y = 1}
  refine Finite.subset ((hV.prod
    (finite_univ (α := Octant × Octant × Plane × Plane))).biUnion (t := S) fun x _ => ?_) ?_
  swap
  · rintro y ⟨r, v, o, o', p, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact mem_biUnion (x := (v, o, o', p, r)) ⟨mem_iUnion.2 ⟨(o', p), h₃⟩, mem_univ _⟩
      ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨v, o, o', p, r⟩ := x
  rcases (S (v, o, o', p, r)).eq_empty_or_nonempty with h0 | ⟨z, hc, hs, he, hrp, hz, hzl, -⟩
  · rw [h0]; exact finite_empty
  -- a parametrised piece of the line
  set γ : ℝ → Space := fun t => z + t • EuclideanSpace.single (axisIndex r) 1
  set D := Icc (-1 / (N : ℝ)) (1 / N) ∩ γ ⁻¹' (faceBox N v o' p ∩ {y | G v o y = 1})
  have hγ : Continuous γ := by fun_prop
  have hG := h.contDiff v o hc
  have hface : IsClosed (faceBox N v o' p) :=
    isClosed_octantBox.inter (isClosed_eq (by fun_prop) continuous_const)
  have hD : IsCompact D := isCompact_Icc.inter_right
    ((hface.inter (isClosed_eq hG.continuous continuous_const)).preimage hγ)
  refine ((hD.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)).image γ).subset
    fun y ⟨_, _, _, _, hy, hyl, hy1⟩ => ?_
  · rw [inf_principal_eq_bot]
    have hne := h.line v o o' p r hc hs he hrp (γ t) ht.2.1
      (fun q hq => by simp [γ, axisIndex_injective.ne hq, hzl q hq]) ht.2.2
    have hd : HasDerivAt (fun s => (G v o (γ s)).im)
        (fderiv ℝ (fun z => (G v o z).im) (γ t) (EuclideanSpace.single (axisIndex r) 1)) t :=
      ((Complex.imCLM.contDiff.comp hG).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt
        t (by simpa [γ] using ((hasDerivAt_id t).smul_const
          (EuclideanSpace.single (axisIndex r) (1 : ℝ))).const_add z)
    filter_upwards [hd.eventually_ne (c := (0 : ℝ)) hne] with s hs' hm
    exact hs' (by simp [show G v o (γ s) = 1 from hm.2.2])
  · have hyz : γ (y (axisIndex r) - z (axisIndex r)) = y := by
      ext i
      obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
        fin_cases i
        exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
      by_cases hq : q = r
      · simp [γ, hq]
      · have e₁ := hyl q hq
        rw [← hzl q hq] at e₁
        simp [γ, axisIndex_injective.ne hq, mul_right_cancel₀ hN'.ne' e₁]
    refine ⟨_, ⟨?_, by rw [mem_preimage, hyz]; exact ⟨hy, hy1⟩⟩, hyz⟩
    obtain ⟨a₁, a₂⟩ := (mem_octantBox_iff.1 hy.1 : latticeCoords N y ∈ closedCube _) r
    obtain ⟨b₁, b₂⟩ := (mem_octantBox_iff.1 hz.1 : latticeCoords N z ∈ closedCube _) r
    rw [pointCoord_latticeCoords] at a₁ a₂ b₁ b₂
    constructor
    · rw [div_le_iff₀ hN']; linarith
    · rw [le_div_iff₀ hN']; linarith

end FloerLinks.Lattice

end
