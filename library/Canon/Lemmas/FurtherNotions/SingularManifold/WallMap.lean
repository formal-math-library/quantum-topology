import Canon.Lemmas.CobordismSingularities.Structured.ConeSpaceTuple

/-!
# The wall of a stratum of a bordism with structured singularities, on points

The identification of a wall with the pullback of the links, restricted to points: a point of the
stratum of codimension `i + 1` and a point of the link at its label go to a point of the wall.  At
a corner the walls of the link go to the walls of the bordism, and the point beneath to the point
beneath.

## Main definitions

* `StructuredSingularityDatum.HasLabel p β j x a`: the label of a point of a stratum.
* `StructuredSingularityDatum.HasLinkLabel i j a e b`: the label of a point of a link.
* `StructuredSingularityDatum.linkTuple i α`: a link as a cell of the shorter datum.
* `StructuredSingularityDatum.pullback p β i j`: the points of the pullback of the links.
* `StructuredSingularityDatum.wallMap p β i j`: the identification on points.

## Main results

* `StructuredSingularityDatum.image_wallMap`: the image is the wall of the stratum `j`.
* `StructuredSingularityDatum.wallMap_of_mem_linkWall`: the identifications agree at the corners.
* `StructuredSingularityDatum.radial_wallMap_iff`: the walls of the link go to the walls.
* `StructuredSingularityDatum.stratumPoint_wallMap`: the point beneath goes to the point beneath.
-/

open Bundle HigherBord Set

namespace CobordismSingularities.StructuredSingularityDatum

variable {n k m l : ℕ} {K : Fin n → ℕ} (X : StructuredSingularityDatum n k)
  (p : X.toStructuredShape.Tuple m K l) (β : Fin m)

/-- The point `x` of the stratum `j` has the label `a`. -/
def HasLabel (j : Fin (k + 1)) (x : TotalInf n l) (a : (X.bundle j).Base) : Prop :=
  ∃ z ∈ p.strata j β, z.1 = (x, 0) ∧ z.2.proj = a

/-- The point `e` of the stratum `j` of the link at `a` has the label `b`. -/
def HasLinkLabel (i : Fin k) (j : Fin ((i : ℕ) + 1)) (a : (X.bundle i.succ).Base) (e : ℕ → ℝ)
    (b : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base) : Prop :=
  ∃ z ∈ X.link i j, z.1.2.2.proj = a ∧ z.1.1.1 = e ∧ z.2.proj = b

variable {X p β}

/-- Every vector at a point has the label of the point. -/
theorem HasLabel.of_mem {j : Fin (k + 1)} {z : X.toStructuredShape.Graph j l}
    (hz : z ∈ p.strata j β) : X.HasLabel p β j z.1.1 z.2.proj :=
  X.zero_mem_strata p β j hz

/-- A point with a label is one of the stratum. -/
theorem HasLabel.mem {j : Fin (k + 1)} {x : TotalInf n l} {a : (X.bundle j).Base}
    (h : X.HasLabel p β j x a) : x ∈ p.pointSets β j := by
  obtain ⟨z, hz, h1, -⟩ := h
  exact ⟨z, hz, congrArg Prod.fst h1⟩

/-- A point has one label. -/
theorem HasLabel.unique {j : Fin (k + 1)} {x : TotalInf n l} {a b : (X.bundle j).Base}
    (ha : X.HasLabel p β j x a) (hb : X.HasLabel p β j x b) : a = b := by
  obtain ⟨z, hz, h1, rfl⟩ := ha
  obtain ⟨z', hz', h2, rfl⟩ := hb
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
  change z ∈ p.1.2.1 j β at hz
  change z' ∈ p.1.2.1 j β at hz'
  rw [hG] at hz hz'
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hz'
  have e := h1.trans h2.symm
  have hqq : q = q' := Subtype.ext (Prod.ext (Total.toInf_injective (congrArg Prod.fst e))
    (Prod.ext (extendZero_injective r (congrArg (fun y => y.2.1) e))
      (congrArg (fun y => y.2.2) e)))
  rw [hqq]

variable (X)

/-- The datum of the codimensions at most `i`. -/
def shorter (i : ℕ) (hi : i ≤ k) : StructuredSingularityDatum n i where
  bundle j := X.bundle (j.castLE (Nat.succ_le_succ hi))
  link d j := X.link (d.castLE hi) j
  linkWall d d' j := X.linkWall (d.castLE hi) d' j
  length_le := hi.trans X.length_le
  isLink d α := X.isLink (d.castLE hi) α
  isLinkBundle d := X.isLinkBundle (d.castLE hi)

/-- The link at the base point of a frame, read through the frame, as a cell of the shorter
datum. -/
noncomputable def linkTuple (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber) :
    (X.shorter i i.isLt.le).toStructuredShape.Tuple 1 (fun d => (morphismIndex n i d).len) 0 :=
  ⟨(linkIntervals n i, fun j _ => X.toStructuredShape.frameCylinder i α j,
    fun i' j _ => X.toStructuredShape.frameWalls i α i' j),
    (X.isLink i α).isTuple (X.isDatumShape.truncate i.isLt.le)⟩

variable {X}

/-- The labels of a link are those of its cell, at every time of the box. -/
theorem hasLabel_linkTuple_iff {i : Fin k}
    {α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber} {j : Fin ((i : ℕ) + 1)}
    {e : ℕ → ℝ} {t : Fin n → ℝ} {s : ExtSimplex 0} (ht : (t, s) ∈ boxFamily (linkIntervals n i))
    (hh : ∀ d : Fin n, (d : ℕ) < i → t d = 1 / 2)
    {b : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base} :
    (X.shorter i i.isLt.le).HasLabel (X.linkTuple i α) 0 j (e, (t, s)) b ↔
      X.HasLinkLabel i j α.proj e b := by
  constructor
  · rintro ⟨z, ⟨-, -, b', v, -, hl⟩, h1, rfl⟩
    exact ⟨_, hl, rfl, congrArg (fun y => y.1.1) h1, rfl⟩
  · rintro ⟨⟨⟨q, b', ⟨x, w⟩⟩, y⟩, hz, h1, rfl, rfl⟩
    obtain ⟨x₀, B⟩ := α
    obtain rfl : x = x₀ := h1
    exact HasLabel.of_mem (X := X.shorter i i.isLt.le) (p := X.linkTuple i ⟨x, B⟩) (β := 0)
      ((X.mem_frameCylinder_iff i j ⟨x, B⟩ ht hh q b' (B.repr w) y).2
        ((congrArg (fun v => ((q, (b', (⟨x, v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j)
          (LinearIsometryEquiv.symm_apply_apply B.repr w)).mpr hz))

/-- A point of a link has one label. -/
theorem HasLinkLabel.unique {i : Fin k} {j : Fin ((i : ℕ) + 1)} {a : (X.bundle i.succ).Base}
    {e : ℕ → ℝ} {b b' : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base}
    (h : X.HasLinkLabel i j a e b) (h' : X.HasLinkLabel i j a e b') : b = b' := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  exact HasLabel.unique (X := X.shorter i i.isLt.le)
    ((hasLabel_linkTuple_iff (ht (ExtSimplex.vertex 0)) hh).2 h)
    ((hasLabel_linkTuple_iff (ht (ExtSimplex.vertex 0)) hh).2 h')

/-- A point with a label is one of the link. -/
theorem HasLinkLabel.mem_linkVectors {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {a : (X.bundle i.succ).Base} {e : ℕ → ℝ}
    {b : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base} (h : X.HasLinkLabel i j a e b) :
    (a, (e, 0)) ∈ X.toStructuredShape.linkVectors i j := by
  obtain ⟨z, hz, rfl, rfl, -⟩ := h
  exact X.zero_vector_mem_linkVectors i j (e := z.1.1) ⟨z, hz, rfl⟩

/-- Every point of a link has a label. -/
theorem exists_hasLinkLabel {i : Fin k} {j : Fin ((i : ℕ) + 1)} {a : (X.bundle i.succ).Base}
    {e : PointVector} (h : (a, e) ∈ X.toStructuredShape.linkVectors i j) :
    ∃ b, X.HasLinkLabel i j a e.1 b := by
  obtain ⟨z, hz, he⟩ := h
  exact ⟨_, z, hz, congrArg Prod.fst he, congrArg (fun y => y.2.1) he, rfl⟩

variable (X p β)

/-- The points of the pullback of the stratum `j` of the links to the stratum of codimension
`i + 1`: a point of that stratum and a point of the link at its label. -/
def pullback (i : Fin k) (j : Fin ((i : ℕ) + 1)) : Set (TotalInf n l × (ℕ → ℝ)) :=
  {q | ∃ a, X.HasLabel p β i.succ q.1 a ∧ (a, (q.2, 0)) ∈ X.toStructuredShape.linkVectors i j}

/-- The identification of the wall of codimension `i + 1` of the stratum `j` with the pullback of
the links, on points. -/
noncomputable def wallMap (i : Fin k) (j : Fin ((i : ℕ) + 1)) (q : TotalInf n l × (ℕ → ℝ)) :
    TotalInf n l :=
  (((p.2.2.2.1 i j β).choose ((q.1, 0), (q.2, 0))).1, q.1.2)

variable {X p β} {i : Fin k} {j : Fin ((i : ℕ) + 1)} {q : TotalInf n l × (ℕ → ℝ)}

/-- The zero vectors at a point of the pullback are in the domain of the identification. -/
theorem mem_wallDomain (hq : q ∈ X.pullback p β i j) :
    (((q.1, 0), (q.2, 0)) : FamilyVector n l × PointVector) ∈
      X.toStructuredShape.wallDomain i j (p.strata i.succ β) := by
  obtain ⟨_, ⟨zS, hS, h1, rfl⟩, zE, hE, he⟩ := hq
  exact ⟨zS, hS, zE, hE, congrArg Prod.fst he, Prod.ext h1.symm (congrArg Prod.snd he).symm⟩

/-- The identification of the wall takes the zero vectors at `q` to the zero vector at the image
of `q`. -/
theorem mem_walls_wallMap (hq : q ∈ X.pullback p β i j) :
    (((q.1, 0), (q.2, 0)), ((X.wallMap p β i j q).1, 0)) ∈ p.walls i j β := by
  obtain ⟨hW, -, -, -, -, hlin, -⟩ := (p.2.2.2.1 i j β).choose_spec
  change _ ∈ p.1.2.2 i j β
  rw [hW]
  refine ⟨_, mem_wallDomain hq, Prod.ext rfl (Prod.ext rfl ?_)⟩
  obtain ⟨L, hL⟩ := hlin q.1 q.2
  exact (hL _ (mem_wallDomain hq) rfl rfl).trans L.map_zero

/-- Every element of the identification of the wall is over a point of the pullback and its
image. -/
theorem of_mem_walls {w : WallGraph n l} (hw : w ∈ p.walls i j β) :
    (w.1.1.1, w.1.2.1) ∈ X.pullback p β i j ∧
      (w.2.1, w.1.1.1.2) = X.wallMap p β i j (w.1.1.1, w.1.2.1) := by
  obtain ⟨hW, -, -, -, hpt, -, -⟩ := (p.2.2.2.1 i j β).choose_spec
  change w ∈ p.1.2.2 i j β at hw
  rw [hW] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  obtain ⟨zS, hS, zE, hE, hp, rfl⟩ := id hs
  have hq : (zS.1.1, zE.1.1.1) ∈ X.pullback p β i j :=
    ⟨_, .of_mem hS, X.zero_vector_mem_linkVectors i j (e := zE.1.1) ⟨zE, hE, Prod.ext hp rfl⟩⟩
  exact ⟨hq, Prod.ext (hpt _ hs _ (mem_wallDomain hq) rfl rfl) rfl⟩

/-- The image of a point is on the wall and over the point of the stratum. -/
theorem radial_wallMap (hq : q ∈ X.pullback p β i j) :
    ConeSpace.radial i (X.wallMap p β i j q) = 0 ∧
      ConeSpace.stratumPoint i (X.wallMap p β i j q) = q.1 := by
  obtain ⟨-, -, -, hproj, -⟩ := (p.2.2.2.1 i j β).choose_spec
  obtain ⟨h1, -, h2, -⟩ := hproj _ (mem_wallDomain hq)
  exact ⟨h2, Prod.ext h1 rfl⟩

/-- The identification is injective on points. -/
theorem injOn_wallMap : InjOn (X.wallMap p β i j) (X.pullback p β i j) := by
  intro q hq q' hq' e
  obtain ⟨-, -, hinj, -, -, hlin, -⟩ := (p.2.2.2.1 i j β).choose_spec
  have hvec : ∀ q ∈ X.pullback p β i j,
      ((p.2.2.2.1 i j β).choose ((q.1, 0), (q.2, 0))).2 = 0 := fun q hq => by
    obtain ⟨L, hL⟩ := hlin q.1 q.2
    exact (hL _ (mem_wallDomain hq) rfl rfl).trans L.map_zero
  have h := hinj (mem_wallDomain hq) (mem_wallDomain hq')
    (Prod.ext (Prod.ext (congrArg (fun y : TotalInf n l => y.1) e :)
      ((hvec q hq).trans (hvec q' hq').symm))
      (Prod.ext (congrArg (fun y : TotalInf n l => y.2) e :) rfl))
  exact Prod.ext (congrArg (fun y => y.1.1) h) (congrArg (fun y => y.2.1) h)

/-- The identification is continuous on points. -/
theorem continuousOn_wallMap : ContinuousOn (X.wallMap p β i j) (X.pullback p β i j) := by
  obtain ⟨-, hc, -⟩ := (p.2.2.2.1 i j β).choose_spec
  have hpad : Continuous fun q : TotalInf n l × (ℕ → ℝ) =>
      (((q.1, 0), (q.2, 0)) : FamilyVector n l × PointVector) := by fun_prop
  exact ((hc.comp hpad.continuousOn fun q hq => mem_wallDomain hq).fst).prodMk
    (continuous_snd.comp continuous_fst).continuousOn

/-- The label of the image is that of the point of the link. -/
theorem HasLabel.wallMap {a : (X.bundle i.succ).Base} (ha : X.HasLabel p β i.succ q.1 a)
    {b : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base}
    (hb : X.HasLinkLabel i j a q.2 b) :
    X.HasLabel p β (j.castLE (Nat.succ_le_succ i.isLt.le)) (X.wallMap p β i j q) b := by
  obtain ⟨zS, hS, h1, rfl⟩ := ha
  obtain ⟨⟨⟨e, b', ⟨x, w⟩⟩, y⟩, hE, hx, he, rfl⟩ := id hb
  obtain ⟨⟨x₁, v₁⟩, ⟨x₂, w₂⟩⟩ := zS
  obtain rfl : x = x₂ := hx
  obtain ⟨y', hy'⟩ := X.exists_link_value i j hE 0 w₂
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.1 i j β
  obtain ⟨pt, hw⟩ : ∃ pt, (((x₁, v₁), e), pt) ∈ p.walls i j β := by
    obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i j β
    refine ⟨ι ((x₁, v₁), e), ?_⟩
    change _ ∈ p.1.2.2 i j β
    rw [hW]
    exact ⟨_, ⟨_, hS, _, hy', rfl, rfl⟩, rfl⟩
  obtain ⟨hq, heq⟩ := of_mem_walls hw
  obtain rfl : q = (x₁, e.1) := Prod.ext (congrArg Prod.fst h1).symm he.symm
  have hrad := (radial_wallMap hq).1
  rw [← heq] at hrad
  rw [hb.unique ⟨_, hy', rfl, rfl, rfl⟩, ← heq]
  refine HasLabel.of_mem (z := (((pt.1, x₁.2), (pt.2, v₁.2)), y')) ((hε _ ?_).2
      ⟨_, hS, _, hy', _, hw, 0, 0, le_rfl, rfl, ?_, ?_, rfl⟩)
  · exact hrad.trans_lt (hpos x₁.2 (p.subset_box i.succ β hS))
  · exact Prod.ext (by simp) rfl
  · exact Prod.ext (by simp) rfl

/-- The image of the identification are the points of the stratum on the wall. -/
theorem image_wallMap : X.wallMap p β i j '' X.pullback p β i j =
    {x | x ∈ p.pointSets β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧ ConeSpace.radial i x = 0} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a, ha, zE, hE, he⟩ := id hq
    exact ⟨(ha.wallMap ⟨zE, hE, congrArg Prod.fst he, congrArg (fun y => y.2.1) he, rfl⟩).mem,
      (radial_wallMap hq).1⟩
  · rintro ⟨⟨z, hz, rfl⟩, h0⟩
    obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.1 i j β
    obtain ⟨zS, hS, zE, hE, pt, hpt, a, b, -, -, h1, -, -⟩ :=
      (hε z (h0.trans_lt (hpos _ (p.subset_box _ β hz)))).1 hz
    obtain ⟨hq, heq⟩ := of_mem_walls hpt
    refine ⟨_, hq, heq.symm.trans ?_⟩
    have hr : pt.1 (radialCoord k i) = 0 := by
      have := (radial_wallMap hq).1
      rwa [← heq] at this
    have ha : a = 0 := by
      have := congrArg (fun y : TotalInf n l => y.1 (radialCoord k i)) h1
      simpa [hr, show z.1.1.1 (radialCoord k i) = 0 from h0] using this.symm
    show (pt.1, zS.1.1.2) = z.1.1
    rw [h1, ha]
    exact Prod.ext (by simp) rfl

/-! ### The walls inside the links -/

/-- The places of the walls inside a link: a point of the link on its wall of codimension `i' + 1`
is given by the point beneath it and a point of the link there. -/
theorem exists_linkWall {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)} {a : (X.bundle i.succ).Base}
    {e : ℕ → ℝ} (he : (a, (e, 0)) ∈
      X.toStructuredShape.linkVectors i (j.castLE (Nat.succ_le_succ i'.isLt.le)))
    (h0 : e (radialCoord i i') = 0) :
    ∃ e' : ℕ → ℝ, (a, ((stratumCoords i ((i' : ℕ) + 1)).indicator e, 0)) ∈
        X.toStructuredShape.linkVectors i i'.succ ∧
      (((a, ((stratumCoords i ((i' : ℕ) + 1)).indicator e, 0)), (e', 0)), (e, 0)) ∈
        X.linkWall i i' j := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  obtain ⟨b, hb⟩ := exists_hasLinkLabel he
  have hx := ((hasLabel_linkTuple_iff (ht (ExtSimplex.vertex 0)) hh).2 hb).mem
  obtain ⟨q, hq, hqe⟩ := (image_wallMap (X := X.shorter i i.isLt.le) (p := X.linkTuple i α)
    (β := 0) (i := i') (j := j)).superset ⟨hx, h0⟩
  have h1 := (radial_wallMap hq).2
  have h2 := mem_walls_wallMap hq
  rw [hqe] at h1 h2
  obtain ⟨b', hb', -⟩ := hq
  rw [← h1] at hb' h2
  exact ⟨q.2, ((hasLabel_linkTuple_iff (ht (ExtSimplex.vertex 0)) hh).1 hb').mem_linkVectors,
    h2.2.2⟩

/-- An element of a wall inside a link is over a point of the link with a label, and a point of
the link there. -/
theorem of_mem_linkWall {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)} {a : (X.bundle i.succ).Base}
    {e e' r : ℕ → ℝ} (hw : (((a, (e, 0)), (e', 0)), (r, 0)) ∈ X.linkWall i i' j) :
    r (radialCoord i i') = 0 ∧ (stratumCoords i ((i' : ℕ) + 1)).indicator r = e ∧
      ∃ b, X.HasLinkLabel i i'.succ a e b ∧
        (b, (e', 0)) ∈ X.toStructuredShape.linkVectors (i'.castLE i.isLt.le) j := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  have hm : (((((e, (t, ExtSimplex.vertex 0)), (0, 0)), (e', 0)), (r, 0)) : WallGraph n 0) ∈
      (X.linkTuple i α).walls i' j 0 :=
    ⟨ht _, fun d hd => ⟨hh d hd, rfl⟩, hw⟩
  obtain ⟨hq, hqe⟩ := of_mem_walls hm
  obtain ⟨h1, h2⟩ := radial_wallMap hq
  rw [← hqe] at h1 h2
  obtain ⟨b, hb, hbe⟩ := hq
  exact ⟨h1, congrArg Prod.fst h2, b,
    (hasLabel_linkTuple_iff (ht (ExtSimplex.vertex 0)) hh).1 hb, hbe⟩

/-- At a corner the identification of the wall of codimension `i + 1` takes a point of the link on
its wall to the image, under the identification of codimension `i' + 1`, of the image of the point
beneath it. -/
theorem wallMap_of_mem_linkWall {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}
    {a : (X.bundle i.succ).Base} {x : TotalInf n l} {e e' r : ℕ → ℝ}
    (ha : X.HasLabel p β i.succ x a)
    (hw : (((a, (e, 0)), (e', 0)), (r, 0)) ∈ X.linkWall i i' j) :
    (X.wallMap p β i i'.succ (x, e), e') ∈ X.pullback p β (i'.castLE i.isLt.le) j ∧
      (x, r) ∈ X.pullback p β i (j.castLE (Nat.succ_le_succ i'.isLt.le)) ∧
      X.wallMap p β i (j.castLE (Nat.succ_le_succ i'.isLt.le)) (x, r) =
        X.wallMap p β (i'.castLE i.isLt.le) j (X.wallMap p β i i'.succ (x, e), e') := by
  obtain ⟨-, -, b, hb, hbe⟩ := of_mem_linkWall hw
  have hq : (x, e) ∈ X.pullback p β i i'.succ := ⟨a, ha, hb.mem_linkVectors⟩
  have hy : (X.wallMap p β i i'.succ (x, e), e') ∈ X.pullback p β (i'.castLE i.isLt.le) j :=
    ⟨b, HasLabel.wallMap (j := i'.succ) (q := (x, e)) ha hb, hbe⟩
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.2.1 i i' j β
  obtain ⟨zS, hS, h1, rfl⟩ := ha
  obtain ⟨zE, hE, he⟩ := hb.mem_linkVectors
  obtain ⟨⟨x₁, v₁⟩, ⟨a, w₂⟩⟩ := zS
  obtain rfl : x₁ = x := congrArg Prod.fst h1
  obtain rfl : v₁ = 0 := congrArg Prod.snd h1
  obtain ⟨⟨e₁, b', ⟨a', w⟩⟩, y⟩ := zE
  obtain rfl : a' = a := congrArg Prod.fst he
  obtain rfl : e₁ = (e, 0) := congrArg Prod.snd he
  obtain ⟨y', hy'⟩ := X.exists_link_value i i'.succ hE 0 w₂
  have h0 := hpos _ (p.subset_box i.succ β hS)
  have key := hε _ hS _ hy' _ _ _ _ 0 0 0 0 le_rfl h0 le_rfl h0 rfl (mem_walls_wallMap hq)
    (by
      rw [Pi.single_zero, zero_add, zero_add]
      exact mem_walls_wallMap hy) hw
  simp only [Pi.single_zero, zero_add, sub_zero] at key
  obtain ⟨h2, h3⟩ := of_mem_walls key
  exact ⟨hy, h2, h3.symm⟩

/-- Over a point of a link with a label and a point of the link there is an element of the wall
inside the link. -/
theorem HasLinkLabel.exists_mem_linkWall {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}
    {a : (X.bundle i.succ).Base} {e e' : ℕ → ℝ}
    {b : (X.bundle (i'.castLE i.isLt.le).succ).Base} (hb : X.HasLinkLabel i i'.succ a e b)
    (he' : (b, (e', 0)) ∈ X.toStructuredShape.linkVectors (i'.castLE i.isLt.le) j) :
    ∃ r : ℕ → ℝ, (((a, (e, 0)), (e', 0)), (r, 0)) ∈ X.linkWall i i' j := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  have hq : ((e, (t, ExtSimplex.vertex 0)), e') ∈
      (X.shorter i i.isLt.le).pullback (X.linkTuple i α) 0 i' j :=
    ⟨b, (hasLabel_linkTuple_iff (ht (ExtSimplex.vertex 0)) hh).2 hb, he'⟩
  exact ⟨_, (mem_walls_wallMap hq).2.2⟩

/-- The point beneath the image of a point of a link on its wall of codimension `i' + 1`. -/
theorem stratumPoint_wallMap (hq : q ∈ X.pullback p β i j) {i' : Fin (i : ℕ)} (hj : (j : ℕ) ≤ i')
    (h0 : q.2 (radialCoord i i') = 0) :
    (q.1, (stratumCoords i ((i' : ℕ) + 1)).indicator q.2) ∈ X.pullback p β i i'.succ ∧
      ConeSpace.radial (i'.castLE i.isLt.le) (X.wallMap p β i j q) = 0 ∧
      ConeSpace.stratumPoint (i'.castLE i.isLt.le) (X.wallMap p β i j q) =
        X.wallMap p β i i'.succ (q.1, (stratumCoords i ((i' : ℕ) + 1)).indicator q.2) := by
  obtain ⟨a, ha, he⟩ := hq
  obtain ⟨e', he', hw⟩ := exists_linkWall (i' := i') (j := ⟨j, Nat.lt_succ_of_le hj⟩) he h0
  obtain ⟨hy, -, h1⟩ := wallMap_of_mem_linkWall ha hw
  obtain ⟨h2, h3⟩ := radial_wallMap hy
  rw [← h1] at h2 h3
  exact ⟨⟨a, ha, he'⟩, h2, h3⟩

/-- The image of a point of a link is on a wall exactly when the point is on that wall of the
link. -/
theorem radial_wallMap_iff (hq : q ∈ X.pullback p β i j) {i' : Fin (i : ℕ)} (hj : (j : ℕ) ≤ i') :
    ConeSpace.radial (i'.castLE i.isLt.le) (X.wallMap p β i j q) = 0 ↔
      q.2 (radialCoord i i') = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => (stratumPoint_wallMap hq hj h0).2.1⟩
  have hlt : i'.castLE i.isLt.le < i := Fin.lt_def.2 i'.isLt
  obtain ⟨hm, hr⟩ := image_wallMap.subset (mem_image_of_mem _ hq)
  obtain ⟨q₁, hq₁, h1⟩ := (image_wallMap (i := i'.castLE i.isLt.le)
    (j := ⟨j, Nat.lt_succ_of_le hj⟩)).superset ⟨hm, h0⟩
  have h2 := (radial_wallMap hq₁).2
  rw [h1] at h2
  obtain ⟨b, hb, hbe⟩ := id hq₁
  obtain ⟨q₂, hq₂, h3⟩ := (image_wallMap (i := i) (j := i'.succ)).superset ⟨hb.mem, by
    rw [← h2, ConeSpace.radial_stratumPoint hlt]
    exact hr⟩
  have h4 := (radial_wallMap hq₂).2
  rw [h3, ← h2, ConeSpace.stratumPoint_stratumPoint hlt.le, (radial_wallMap hq).2] at h4
  obtain ⟨a, ha, he⟩ := id hq₂
  obtain ⟨b', hb'⟩ := exists_hasLinkLabel he
  have hbb : b' = b := (HasLabel.wallMap ha hb').unique (h3 ▸ hb)
  subst hbb
  obtain ⟨r, hw⟩ := hb'.exists_mem_linkWall hbe
  obtain ⟨-, h5, h6⟩ := wallMap_of_mem_linkWall ha hw
  have h7 : X.wallMap p β i j (q₂.1, r) = X.wallMap p β i j q := by
    refine h6.trans ?_
    rw [← h1]
    exact congrArg _ (Prod.ext h3 rfl)
  rw [← injOn_wallMap h5 hq h7]
  exact (of_mem_linkWall hw).1

end CobordismSingularities.StructuredSingularityDatum
