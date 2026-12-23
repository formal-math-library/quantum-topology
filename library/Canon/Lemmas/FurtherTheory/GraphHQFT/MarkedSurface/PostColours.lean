/-
The colours of the segments over the marked points of a surface.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Posts

/-!
# The colours of the segments over the marked points

The tracks of the segments over the marked points of a coloured surface are projected to the
surface, and they have the colours of their projections.

## Main definitions

* `ColouredSurface.postColouring`: the colouring of the segments.
-/

open Set CategoryTheory TensorCat HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface

variable {M : MarkedSurface X x} {p p' p'' : M.Point} {a : M.marks}

/-- Base points that are joined by a path are equal. -/
theorem point_eq_of_path (β : Path.Homotopic.Quotient p.1 p'.1) : p = p' := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  have h : (p'.1 : M.M) ∈ connectedComponent (p.1 : M.M) :=
    (isPreconnected_range (continuous_subtype_val.comp β.continuous)).subset_connectedComponent
      ⟨0, congrArg Subtype.val β.source⟩ ⟨1, congrArg Subtype.val β.target⟩
  exact Subtype.ext (Subtype.ext ((M.existsUnique_basepoint p.1).unique
    ⟨p.2, mem_connectedComponent⟩ ⟨p'.2, h⟩))

section Elem

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element of `G` of a class of paths between base points. -/
def pathElem (β : Path.Homotopic.Quotient p.1 p'.1) : G :=
  Quotient.lift (fun f => φ (.op (FundamentalGroup.fromPath
    ((β.map f.1).cast (f.2 p.1 p.2).symm (f.2 p'.1 p'.2).symm))))
    (fun _ _ h => congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)))
      (map_eq_of_homotopicRel (A := Subtype.val ⁻¹' _) h p.2 p'.2 β)) M.mapClass

end Elem

variable {r : M.marks → ℝ} (hr : M.AreSizes r) {n : ℕ} (e : M.marks ≃ Fin n)

/-- The projection of a base point of the cylinder. -/
def postPoint (q : (postGraph hr e).Point) : M.Point :=
  ⟨postProj hr e q.1, postProj_mem hr e q.1 q.2⟩

theorem half_mem (hr : M.AreSizes r) (a : M.marks) : r a / 2 ∈ Ioo 0 (r a) :=
  ⟨half_pos (hr.1 a).1, half_lt_self (hr.1 a).1⟩

theorem postProj_copy (i : Fin n) : postProj hr e ((posts hr e).copy (.inl i)) =
    pushed (hr.1 (e.symm i)) (half_mem hr (e.symm i)) :=
  Subtype.ext ((tile_half 1).trans (congrArg (shift (e.symm i)) (mul_one _)))

theorem map_postProj_trans {q q' q'' : (postGraph hr e).Point} (β : (postGraph hr e).Detour q q')
    (β' : (postGraph hr e).Detour q' q'') : (β.trans β').map (postProj hr e) =
      (β.map (postProj hr e)).trans (β'.map (postProj hr e)) := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction β' using Path.Homotopic.Quotient.ind with | mk β' =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans β β' (postProj hr e).continuous)

/-- The projection of a track of a segment, as a class of paths to the pushed marked point. -/
def postPath {q : (postGraph hr e).Point} {i : Fin n} (τ : (postGraph hr e).Track q (.inl i)) :
    Path.Homotopic.Quotient (postPoint hr e q).1 (pushed (hr.1 (e.symm i)) (half_mem hr _)) :=
  (τ.map (postProj hr e)).cast rfl (postProj_copy hr e i).symm

theorem postPath_trans {q q' : (postGraph hr e).Point} {i : Fin n}
    (β : (postGraph hr e).Detour q q') (τ : (postGraph hr e).Track q' (.inl i)) :
    postPath hr e (q := q) (β.trans τ) = (β.map (postProj hr e)).trans (postPath hr e τ) := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction τ using Path.Homotopic.Quotient.ind with | mk τ =>
  have h := congrArg DFunLike.coe (Path.map_trans β τ (postProj hr e).continuous)
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext h)

/-- The circle around a marked point that is projected to the surface. -/
theorem place_circle (a : M.marks) (r θ : ℝ) :
    place a r (-(Real.sin θ / 2), Real.cos θ) =
      rot (spinSign a * θ) ((r / 2) • axis (M.direction a)) := by
  have hs : Real.sin (spinSign a * θ) = spinSign a * Real.sin θ := by
    rcases Int.units_eq_one_or (M.orientation.sign a) with h | h <;>
      by_cases h' : M.sign a <;> simp [spinSign, h, h']
  ext i
  fin_cases i <;> simp [place_apply, rot, cos_spinSign_mul, hs] <;> ring

theorem tile_circle {a : M.marks} {r : ℝ} (hr : IsSmall a r) (θ : ℝ) :
    tile a r (1 / 2 - Real.sin θ / 2, Real.cos θ) =
      turn (a : M.M) (shift a (r / 2)) (spinSign a * θ) := by
  have hq : ((1 / 2 : ℝ), (1 : ℝ)) ∈ patch a r := subset_patch hr.1 ⟨by norm_num, by norm_num⟩
  have h := extChartAt_tile hr hq
  rw [tile_half, mul_one] at h
  have h₁ : ((1 / 2 : ℝ), (1 : ℝ)) - (1 / 2, 0) = (0, 1) := by simp
  have h₂ : ((1 / 2 - Real.sin θ / 2, Real.cos θ) : ℝ × ℝ) - (1 / 2, 0) =
      (-(Real.sin θ / 2), Real.cos θ) := by simp
  rw [turn_eq, h, add_sub_cancel_left, tile, h₁, h₂, place_circle]
  simp [place_apply]

theorem postProj_meridian (i : Fin n) (s : unitInterval) :
    postProj hr e ((posts hr e).meridian i s) =
      spin (hr.1 (e.symm i)) (b := pushed (hr.1 (e.symm i)) (half_mem hr _))
        (sector_subset_punctured (shift_mem (hr.1 _) (κ := 1 / 2) (by norm_num) le_rfl
          (half_mem hr _))) s :=
  Subtype.ext (tile_circle (hr.1 _) _)

section Meridian

variable {s ε : ℝ} (hs : IsSmall a s) (hε : ε ∈ Ioo 0 s)

theorem pushed_mem : (pushed hs hε : M.M) ∈ punctured a s :=
  sector_subset_punctured (shift_mem hs (κ := 1 / 2) (by norm_num) le_rfl hε)

theorem around_congr {b b' : ↥M.marksᶜ} (h : b' = b) {c : Path p.1 b'} {δ : Path p.1 b}
    (hc : ∀ t, c t = δ t) (hb : (b : M.M) ∈ punctured a s) (hb' : (b' : M.M) ∈ punctured a s) :
    (Path.Homotopic.Quotient.mk ((c.trans (spin hs hb')).trans c.symm) : M.Loop p) =
      .mk ((δ.trans (spin hs hb)).trans δ.symm) := by
  subst h
  obtain rfl : c = δ := Path.ext (funext hc)
  rfl

/-- The element `μ_γ` of a path to the pushed point that is continued to the marked point. -/
theorem isMeridian_ofPath (δ : Path p.1 (pushed hs hε)) : (Arrival.ofPath hs hε δ).IsMeridian
    (.mk ((δ.trans (spin hs (pushed_mem hs hε))).trans δ.symm)) := by
  let γ := Arrival.ofPath hs hε δ
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hγ : ∀ s : unitInterval, γ.1 (t * s) = δ s := fun s => by
    refine (Path.trans_apply _ _ _).trans ((dif_pos ?_).trans (congrArg (fun s => (δ s : M.M))
      (Subtype.ext ?_)))
    · change 1 / 2 * (s : ℝ) ≤ 1 / 2
      linarith [s.2.2]
    · change 2 * (1 / 2 * (s : ℝ)) = s
      ring
  have ht : γ.IsLate s t := by
    refine ⟨Subtype.mk_lt_mk.2 (by norm_num), fun u hu hu' => ?_⟩
    rcases hu.eq_or_lt with rfl | h
    · have h₁ := hγ 1
      rw [mul_one, δ.target] at h₁
      exact h₁ ▸ pushed_mem hs hε
    · have h₁ : 1 / 2 < (u : ℝ) := h
      have h₂ : (u : ℝ) < 1 := hu'
      refine (congrArg (· ∈ punctured a s) ((Path.trans_apply _ _ _).trans
        (dif_neg (not_le.2 h₁)))).mpr (sector_subset_punctured (κ := 1 / 2) (tail_mem hs hε
          (by norm_num) (Subtype.coe_lt_coe.1 (by change 2 * (u : ℝ) - 1 < 1; linarith))))
  refine (congrArg γ.IsMeridian ?_).mp (γ.isMeridian_around hs ht)
  exact around_congr hs (Subtype.ext (by simpa using hγ 1)) (fun u => Subtype.ext (hγ u)) _ _

end Meridian

section Degree

theorem map_trans_trans_symm {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : Continuous f) {y y' : Y} {z : Z} (hz : f y' = z) (τ : Path y y') (m : Path y' y')
    (m' : Path z z) (hm : ∀ s, f (m s) = m' s) : ((τ.trans m).trans τ.symm).map hf =
      (((τ.map hf).cast rfl hz.symm).trans m').trans ((τ.map hf).cast rfl hz.symm).symm := by
  subst hz
  obtain rfl : m.map hf = m' := Path.ext (funext hm)
  rw [Path.map_trans, Path.map_trans]
  rfl

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element of a detour is that of its projection. -/
theorem elem_postGraph {q q' : (postGraph hr e).Point} (β : (postGraph hr e).Detour q q') :
    GGraph.elem φ β = pathElem φ (p := postPoint hr e q) (p' := postPoint hr e q')
      (β.map (postProj hr e)) := by
  obtain ⟨g, hg⟩ : ∃ g, BasedMap.HomotopyClass.mk g = M.mapClass := Quotient.exists_rep _
  have h : (postGraph hr e).mapClass = .mk (g.comap (postProj hr e) fun w hw =>
      postProj_mem hr e w hw) :=
    (congrArg (BasedMap.HomotopyClass.comap (postProj hr e) fun w hw => postProj_mem hr e w hw)
      hg).symm
  unfold GGraph.elem pathElem
  rw [← hg, h]
  obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  rfl

/-- The element `μ_τ` of a track of a segment is that of its projection. -/
theorem degree_postGraph {q : (postGraph hr e).Point} {i : Fin n}
    (τ : Path q.1 ((postGraph hr e).graph.copy (.inl i))) :
    GGraph.degree φ (.mk τ : (postGraph hr e).Track q (.inl i)) =
      elem φ (p := postPoint hr e q) (.mk ((((τ.map (postProj hr e).continuous).cast rfl
        (postProj_copy hr e i).symm).trans (spin (hr.1 _) (pushed_mem _ (half_mem hr _)))).trans
          ((τ.map (postProj hr e).continuous).cast rfl (postProj_copy hr e i).symm).symm)) := by
  exact (elem_postGraph hr e φ _).trans (congrArg (pathElem φ) (congrArg Path.Homotopic.Quotient.mk
    (map_trans_trans_symm (postProj hr e).continuous (postProj_copy hr e i) τ _ _
      (postProj_meridian hr e i))))

end Degree

end MarkedSurface

open MarkedSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface

variable (M : ColouredSurface S φ)

section Along

variable {M} {a : M.marks} {s ε : ℝ} (hs : IsSmall a s) (hε : ε ∈ Ioo 0 s) {p p' p'' : M.Point}

/-- The isomorphism of the colours of two tracks that are given by paths to the pushed marked
point. -/
def isoAlong (β : Path.Homotopic.Quotient p.1 p'.1)
    (δ : Path.Homotopic.Quotient p'.1 (pushed hs hε))
    (δ' : Path.Homotopic.Quotient p.1 (pushed hs hε)) (h : β.trans δ = δ') (b : G)
    (hb : pathElem φ β = b) : M.colour (Track.ofPath hs hε δ') ≅
      (S.action.F b).obj (M.colour (Track.ofPath hs hε δ)) := by
  obtain rfl := point_eq_of_path β
  exact M.iso β _ _ (by rw [← h, Track.ofPath_trans]) b hb

theorem isoAlong_trans {β : Path.Homotopic.Quotient p.1 p'.1}
    {β' : Path.Homotopic.Quotient p'.1 p''.1} {β'' : Path.Homotopic.Quotient p.1 p''.1}
    (hβ : β'' = β.trans β') {δ : Path.Homotopic.Quotient p''.1 (pushed hs hε)}
    {δ' : Path.Homotopic.Quotient p'.1 (pushed hs hε)}
    {δ'' : Path.Homotopic.Quotient p.1 (pushed hs hε)} {a b : G} (h h' h'' ha hb hab) :
    isoAlong hs hε β'' δ δ'' h'' (a * b) hab = isoAlong hs hε β δ' δ'' h a ha ≪≫
      (S.action.F a).mapIso (isoAlong hs hε β' δ δ' h' b hb) ≪≫
        (S.action.γ a b).app (M.colour (Track.ofPath hs hε δ)) := by
  subst hβ
  obtain rfl := point_eq_of_path β
  obtain rfl := point_eq_of_path β'
  exact M.iso_trans β β' _ _ _ a b _ _ _ ha hb hab

end Along

variable [RightRigidCategory C] {r : M.marks → ℝ} (hr : M.AreSizes r) {n : ℕ} (e : M.marks ≃ Fin n)

/-- The colouring of the segments over the marked points: a track has the colour of its
projection. -/
def postColouring : Colouring S φ (postGraph hr e) where
  colour τ := M.colour (Track.ofPath (hr.1 _) (half_mem hr _) (postPath hr e τ))
  colour_mem {q i} τ := by
    induction τ using Path.Homotopic.Quotient.ind with | mk τ =>
    exact (congrArg (fun b => S.grading.component b _) (degree_postGraph hr e φ τ)).mpr
      (M.colour_mem _ _ (isMeridian_ofPath (hr.1 _) (half_mem hr _) _))
  iso {q q' i} β τ τ' hτ b hb := isoAlong (hr.1 _) (half_mem hr _) (p := postPoint hr e q)
    (p' := postPoint hr e q') (β.map (postProj hr e)) _ _
    ((postPath_trans hr e β τ).symm.trans (congrArg (postPath hr e) hτ)) b ((elem_postGraph hr e φ β).symm.trans hb)
  iso_refl τ hτ hb := M.iso_refl _ _ _
  iso_trans β β' _ _ _ _ _ _ _ _ _ _ _ := isoAlong_trans (hr.1 _) (half_mem hr _)
    (map_postProj_trans hr e β β') _ _ _ _ _ _
  hom {_ c} := c.elim0
  hom_natural {_ _ c} := c.elim0

end ColouredSurface

end FurtherTheory.GraphHQFT
