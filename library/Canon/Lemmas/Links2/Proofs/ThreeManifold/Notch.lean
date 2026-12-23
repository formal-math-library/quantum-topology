/-
The surface cut at a notch.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Links2.Proofs.ThreeManifold.EllipticCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NotchSurface
import Canon.Published2.BoundaryCompression

/-!
# The surface cut at a notch

A notch `n` of `Canon.Carving` has a band about an essential proper arc `α` of the surface `F`, and
`Canon.Carving.Notch.cut` is `F` less an open strip about `α`. Officially a surface `S` of a
three-manifold is cut open by `Published2.BoundaryCompression.cut` along a thickened half disc with
circular side on `S`.

The three-manifold `F × [0, ∞)` contains the copy `F × {1}` of the surface, for which `α × [0, 1]`
is such a half disc, and there the two cuts agree.

## Main result

* `Published2.Links.ThreeManifold.exists_cut_eq`: for every notch the half disc is a boundary
  compression disc, and the official cut along it is the surface cut at the notch.
-/

open Set Topology
open scoped NNReal unitInterval

noncomputable section

namespace Published2.Links.ThreeManifold

open Canon Carving

variable {W : Type} [TopologicalSpace W] {K : Carving W} (n : K.Notch)

/-- The middle part of the band about the arc. -/
private def bandMap (p : Icc (-1 : ℝ) 1 × ℝ) : K.surface := n.arc (((p.1 : ℝ) + 1) / 2, 2 * p.2)

private theorem mem_arcDomain {p : Icc (-1 : ℝ) 1 × ℝ} (h : |p.2| ≤ 3 / 2) :
    (((p.1 : ℝ) + 1) / 2, 2 * p.2) ∈ arcDomain := by
  have := abs_le.1 h
  exact ⟨⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩, by linarith, by linarith⟩

private theorem continuousOn_bandMap : ContinuousOn (bandMap n) {p | |p.2| ≤ 3 / 2} :=
  n.continuousOn_arc.comp (by fun_prop) fun _ => mem_arcDomain

private theorem injOn_bandMap : InjOn (bandMap n) {p | |p.2| ≤ 3 / 2} := fun p hp q hq h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (n.injOn_arc (mem_arcDomain hp) (mem_arcDomain hq) h)
  exact Prod.ext (Subtype.ext (by linarith)) (by linarith)

private theorem image_bandMap {J : Set ℝ} :
    bandMap n '' {p | p.2 ∈ J} = n.arc '' (Icc 0 1 ×ˢ {s | s / 2 ∈ J}) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine mem_image_of_mem _ ⟨⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩, ?_⟩
    simpa using hp
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨(⟨2 * t - 1, by linarith [ht.1], by linarith [ht.2]⟩, s / 2), hs, ?_⟩
    exact congrArg n.arc (Prod.ext (by ring) (by ring))

private theorem lt_subset_le :
    {p : Icc (-1 : ℝ) 1 × ℝ | |p.2| < 3 / 2} ⊆ {p | |p.2| ≤ 3 / 2} :=
  fun _ hp => le_of_lt (α := ℝ) hp

private theorem isOpenMap_bandMap :
    IsOpenMap fun p : {p : Icc (-1 : ℝ) 1 × ℝ | |p.2| < 3 / 2} => bandMap n p := fun V hV => by
  have := K.isSurface.t2Space
  have hs : IsOpen {p : Icc (-1 : ℝ) 1 × ℝ | |p.2| < 3 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hC : IsCompact {p : Icc (-1 : ℝ) 1 × ℝ | |p.2| ≤ 3 / 2} := by
    convert (isCompact_univ (X := Icc (-1 : ℝ) 1)).prod
      (isCompact_Icc (a := -(3 / 2 : ℝ)) (b := 3 / 2))
    ext p
    simp [abs_le]
  rw [← image_image (bandMap n) Subtype.val]
  have hO := hs.isOpenMap_subtype_val V hV
  have h := Subtype.coe_image_subset _ V
  set O : Set (Icc (-1 : ℝ) 1 × ℝ) := Subtype.val '' V
  have h1 : bandMap n '' O =
      bandMap n '' {p | p.2 ∈ {s | |s| < 3 / 2}} \ bandMap n '' ({p | |p.2| ≤ 3 / 2} \ O) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem _ (h hp), fun ⟨q, hq, he⟩ =>
        hq.2 (injOn_bandMap n hq.1 (lt_subset_le (h hp)) he ▸ hp)⟩
    · rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
      exact mem_image_of_mem _ (by_contra fun hO => hn (mem_image_of_mem _ ⟨lt_subset_le hp, hO⟩))
  rw [h1, image_bandMap]
  refine (n.isOpen_arc_image (J := {s | s / 2 ∈ {s : ℝ | |s| < 3 / 2}})
    (isOpen_lt (f := fun s : ℝ => |s / 2|) (by fun_prop) continuous_const) fun s hs => ?_).sdiff
    ((hC.diff hO).image_of_continuousOn ((continuousOn_bandMap n).mono sdiff_subset)).isClosed
  have := abs_lt.1 (show |s / 2| < 3 / 2 from hs)
  exact ⟨by linarith, by linarith⟩

/-- The chart of the surface on the band about the arc. -/
private def bandChart : OpenPartialHomeomorph K.surface (Icc (-1 : ℝ) 1 × ℝ) :=
  have : Nonempty (Icc (-1 : ℝ) 1 × ℝ) := ⟨(⟨0, by norm_num⟩, 0)⟩
  (OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injOn_bandMap n).mono lt_subset_le).toPartialEquiv
    ((continuousOn_bandMap n).mono lt_subset_le) (isOpenMap_bandMap n)
    (isOpen_lt (by fun_prop) continuous_const)).symm

/-- The chart of the product of the surface with the half-line about the arc times `[0, 1]`. -/
private def notchChart : OpenPartialHomeomorph (K.surface × ℝ≥0) (EuclideanHalfSpace 3) :=
  ((bandChart n).prod (.refl ℝ≥0)).transHomeomorph elliptic

private theorem mem_target_notchChart {y : EuclideanHalfSpace 3} :
    y ∈ (notchChart n).target ↔ |y.1 2| < 3 / 2 :=
  and_iff_left trivial

private theorem image_notchChart_symm {J : Set ℝ} :
    (notchChart n).symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ y.1 2 ∈ J} =
      (n.arc '' (Icc 0 1 ×ˢ {s | s / 2 ∈ J})) ×ˢ {1} := by
  have hs : ∀ p, (notchChart n).symm (elliptic p) = (bandMap n p.1, p.2) := fun p => by
    show (bandMap n (elliptic.symm (elliptic p)).1, (elliptic.symm (elliptic p)).2) = _
    rw [elliptic.symm_apply_apply]
  rw [← image_bandMap]
  ext ⟨x, v⟩
  constructor
  · rintro ⟨y, ⟨hy, hJ⟩, he⟩
    obtain ⟨p, rfl⟩ := elliptic.surjective y
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hs p).symm.trans he)
    exact ⟨⟨p.1, hJ, h1⟩, h2.symm.trans ((elliptic_sq_eq p).1 hy)⟩
  · rintro ⟨⟨p, hp, rfl⟩, rfl : v = 1⟩
    exact ⟨elliptic (p, 1), ⟨(elliptic_sq_eq _).2 rfl, hp⟩, hs _⟩

private theorem mem_boundary_prod_iff (K : Carving W) (x : K.surface) :
    (x, (1 : ℝ≥0)) ∈ TopManifold.boundary 3 (K.surface × ℝ≥0) ↔
      x ∈ manifoldBoundary 2 K.surface := by
  rw [← TopManifold.boundary_eq_other_of_other K.isSurface]
  let e : OpenPartialHomeomorph ℝ≥0 ℝ :=
    { toFun := (↑)
      invFun := Real.toNNReal
      source := Ioi 0
      target := Ioi 0
      map_source' := fun _ h => h
      map_target' := fun _ h => Real.toNNReal_pos.2 h
      left_inv' := fun _ _ => Real.toNNReal_coe
      right_inv' := fun _ h => Real.coe_toNNReal _ (le_of_lt h)
      open_source := isOpen_Ioi
      open_target := isOpen_Ioi
      continuousOn_toFun := NNReal.continuous_coe.continuousOn
      continuousOn_invFun := continuous_real_toNNReal.continuousOn }
  exact TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (K.isSurface.exists_chart x)
    ⟨e.transHomeomorph ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm), by simp [e]⟩

/-- Let `F` be the surface of a carving. For every notch of the carving there is a thickened half
disc in the three-manifold `F × [0, ∞)` which is a boundary compression disc for the surface
`F × {1}`, and this surface cut open along the half disc, officially, is the surface cut at the
notch. -/
theorem exists_cut_eq (n : K.Notch) :
    ∃ Φ : OpenPartialHomeomorph (K.surface × ℝ≥0) (EuclideanHalfSpace 3),
      BoundaryCompression.IsCompressionDisc (univ ×ˢ {1}) Φ ∧
        BoundaryCompression.cut (univ ×ˢ {1}) Φ = n.cut ×ˢ {1} := by
  refine ⟨notchChart n, ⟨⟨fun y hy => (mem_target_notchChart n).2 (hy.2.trans_lt (by norm_num)),
    fun x _ => ?_⟩, ?_⟩, ?_⟩
  · exact (iff_of_eq (true_and _)).trans (elliptic_sq_eq (bandChart n x.1, x.2)).symm
  · have h0 : ∀ t : I, ((t : ℝ), (0 : ℝ)) ∈ arcDomain := fun t => ⟨t.2, by norm_num⟩
    have hb : ∀ t : I, (t : ℝ) = 0 ∨ (t : ℝ) = 1 →
        (n.arc (t, 0), (1 : ℝ≥0)) ∈ TopManifold.boundary 3 (K.surface × ℝ≥0) := fun t ht =>
      (mem_boundary_prod_iff K _).2 ((n.arc_mem_boundary_iff _ (h0 t)).2 ht)
    let α : Path (X := (univ ×ˢ {1} : Set (K.surface × ℝ≥0))) ⟨(n.arc (0, 0), 1), trivial, rfl⟩
        ⟨(n.arc (1, 0), 1), trivial, rfl⟩ :=
      { toFun t := ⟨(n.arc (t, 0), 1), trivial, rfl⟩
        continuous_toFun := ((n.continuousOn_arc.comp_continuous (by fun_prop) h0).prodMk
          continuous_const).subtype_mk _
        source' := rfl
        target' := rfl }
    refine ⟨_, _, α, fun s t h => ?_, ?_, hb 0 (.inl rfl), hb 1 (.inr rfl), ?_⟩
    · have h1 := n.injOn_arc (h0 s) (h0 t) (congrArg (fun z => z.1.1) h)
      exact Subtype.ext (congrArg Prod.fst h1)
    · refine Eq.trans ?_ (image_notchChart_symm n (J := {0})).symm
      ext ⟨x, v⟩
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        exact ⟨⟨(t, 0), ⟨t.2, zero_div _⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl : v = 1⟩
        obtain rfl : s = 0 := by simpa using hs
        exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩
    · rintro ⟨β, hβ, hh⟩
      have hc : Continuous fun z : (univ ×ˢ {1} : Set (K.surface × ℝ≥0)) => z.1.1 := by fun_prop
      refine n.essential (β.map hc) (α.map hc) (fun _ => rfl) (fun t => ?_) (hh.symm.map ⟨_, hc⟩)
      have h1 : (β t).1 = ((β t).1.1, 1) := Prod.ext rfl (β t).2.2
      exact (mem_boundary_prod_iff K _).1 (h1 ▸ hβ t)
  · have h : {s : ℝ | s / 2 ∈ {s : ℝ | |s| < 1}} = Ioo (-2) 2 := by
      ext s
      show |s / 2| < 1 ↔ _
      rw [abs_lt, mem_Ioo]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    refine (congrArg (univ ×ˢ {1} \ ·) (image_notchChart_symm n (J := {s | |s| < 1}))).trans ?_
    rw [h]
    ext ⟨x, v⟩
    exact ⟨fun h => ⟨fun hx => h.2 ⟨hx, h.1.2⟩, h.1.2⟩,
      fun h => ⟨⟨trivial, h.2⟩, fun hx => h.1 hx.1⟩⟩

end Published2.Links.ThreeManifold
