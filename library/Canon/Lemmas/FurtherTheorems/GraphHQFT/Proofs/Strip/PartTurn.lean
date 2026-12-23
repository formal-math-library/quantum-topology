/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutChoice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeTurn

/-!
# The colours of a part of a coloured graph

A coloured cobordism is a part of another one.  The tracks of its strata and those of their images
differ by elements of the group, and these elements turn the colours.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.turnOfPart`: the colours of a part are turned.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.Part.compIso_passIso`: the isomorphisms of the colours
  along two tracks.
* `FurtherTheory.GraphHQFT.ColouredXGraph.Part.differsBy_one`: tracks of arcs at marked points that
  stay on the boundary agree.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredXGraph.Part

variable {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  (F : P.Part Q h j)

section Pass

variable {p q : P.Point} {p' q' : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
  (hr : r' = F.arc r) {δ : P.Track p (.inl r)} {ρ : P.Track q (.inl r)} {δ' : Q.Track p' (.inl r')}
  {ρ' : Q.Track q' (.inl r')} {a b : G} (ha : GGraph.DiffersBy φ h F.map δ' δ a)
  (hb : GGraph.DiffersBy φ h F.map ρ' ρ b)

include hb in
theorem differsBy_mul : GGraph.DiffersBy φ h F.map ρ' δ (b * passDegree δ ρ) :=
  MappedGraph.DiffersBy.mul_elem (P := (P.withMap F.map).toMappedGraph)
    (Q := (Q.withMap h).toMappedGraph) hb _ (trans_symm_trans_track δ ρ)

theorem _root_.FurtherTheory.GraphHQFT.MappedGraph.DiffersBy.elem_mul {P Q : MappedGraph X x}
    {q q' : Q.Point} {w' : ↥Q.graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 w'}
    {γ'' : Path.Homotopic.Quotient q'.1 w'} {p : P.Point} {w : ↥P.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 w} {a : G} (h : MappedGraph.DiffersBy φ γ' γ a)
    (β : Q.Detour q' q) (hβ : β.trans γ' = γ'') :
    MappedGraph.DiffersBy φ γ'' γ (GGraph.elem φ β * a) := by
  have h₁ := h.mul_quot h.1.symm (MappedGraph.image γ)
  rw [quot_self, mul_one] at h₁
  rw [h₁, MappedGraph.elem_mul_quot, hβ]
  exact MappedGraph.differsBy_quot γ'' γ h.1.symm

include ha in
theorem differsBy_mul' : GGraph.DiffersBy φ h F.map ρ' δ (passDegree δ' ρ' * a) :=
  MappedGraph.DiffersBy.elem_mul (P := (P.withMap F.map).toMappedGraph)
    (Q := (Q.withMap h).toMappedGraph) ha _ (trans_symm_trans_track δ' ρ')

include ha hb in
/-- The degrees of faces for tracks that differ by elements of the group. -/
theorem passDegree_mul : passDegree δ' ρ' * a = b * passDegree δ ρ := by
  obtain ⟨h₁, e₁⟩ := F.differsBy_mul' (ρ' := ρ') ha
  obtain ⟨h₂, e₂⟩ := F.differsBy_mul (δ := δ) hb
  exact e₁.symm.trans e₂

/-- **The isomorphisms of the colours along two tracks** of an arc and of its image. -/
theorem compIso_passIso {m : G} (e : passDegree δ' ρ' * a = m) (e' : b * passDegree δ ρ = m) :
    S.action.compIso e (passIso δ' ρ') (F.colourIso δ' δ hr a ha) =
      S.action.compIso e' (F.colourIso ρ' ρ hr b hb) (passIso δ ρ) := by
  have h₁ : ∀ m (e : passDegree δ' ρ' * a = m) (hm : GGraph.DiffersBy φ h F.map ρ' δ m),
      S.action.compIso e (passIso δ' ρ') (F.colourIso δ' δ hr a ha) =
        F.colourIso ρ' δ hr m hm := by
    rintro _ rfl hm
    rw [GroupAction.compIso_rfl]
    exact (F.colourIso_detour _ _ _ (trans_symm_trans_track δ' ρ') δ hr a _ rfl ha hm).symm
  have h₂ : ∀ m (e : b * passDegree δ ρ = m) (hm : GGraph.DiffersBy φ h F.map ρ' δ m),
      S.action.compIso e (F.colourIso ρ' ρ hr b hb) (passIso δ ρ) = F.colourIso ρ' δ hr m hm := by
    rintro _ rfl hm
    rw [GroupAction.compIso_rfl]
    exact (F.colourIso_detour' _ _ δ ρ (trans_symm_trans_track δ ρ) hr b _ rfl hb hm).symm
  exact (h₁ m e (e ▸ F.differsBy_mul' ha)).trans (h₂ m e' _).symm

end Pass

section End

variable {M : ColouredSurface S φ} {o : Bool} {r : M.EndIso P o} {s : M.EndIso Q o}
  (H : ∀ m, s.toFun m = j (r.toFun m))

include H in
theorem tip_notMem_interior (m : M.marks) :
    j (P.graph.tip (r.tip m)) ∉ (𝓡∂ (2 + 1)).interior Q.space.W := fun h =>
  (𝓡∂ (2 + 1)).disjoint_interior_boundary.ne_of_mem h (s.mem_boundary m)
    ((congrArg j (r.toFun_mark m).symm).trans (H m).symm)

include H in
/-- An end of an arc on a part of the boundary that stays in the boundary is kept. -/
theorem tip_eq (m : M.marks) : s.tip m = Prod.map F.arc id (r.tip m) := by
  refine Q.graph.end_injective ((s.toFun_mark m).symm.trans ((H m).trans
    ((congrArg j (r.toFun_mark m)).trans ?_)))
  obtain h | ⟨-, h⟩ := F.isPart.tip_eq (r.tip m).1 (r.tip m).2
  exacts [h.symm, (tip_notMem_interior H m h).elim]

include H in
/-- The half of an arc next to such an end is kept, too. -/
theorem arc_eq (m : M.marks) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (he : |p.2.1 - level (r.tip m).2| ≤ 1 / 2) :
    Q.graph.arc (F.arc (r.tip m).1) p = j (P.graph.arc (r.tip m).1 p) := by
  obtain ⟨t, -, hQ, rfl | ⟨e, -, hi, he', -⟩⟩ := F.isPart.2.2.1 _ p hp
  · exact hQ
  obtain rfl | rfl : e = (r.tip m).2 ∨ e = !(r.tip m).2 := by
    cases e <;> cases (r.tip m).2 <;> simp
  · exact (tip_notMem_interior H m hi).elim
  · have h₁ := abs_le.1 he
    have h₂ := abs_lt.1 he'
    generalize (r.tip m).2 = e at h₁ h₂
    cases e <;> simp only [level, Bool.not_true, Bool.not_false] at h₁ h₂ <;>
      norm_num at h₁ h₂ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

variable {a : Frame M} (ha : r.Fits a) (ha' : s.Fits a)

include H ha ha' in
/-- The tracks of the arcs at the marked points agree. -/
theorem differsBy_one {m : M.marks} {p : P.Point} {q : Q.Point} {τ : P.Track p (.inl (r.tip m).1)}
    {τ' : Q.Track q (.inl (s.tip m).1)} (hτ : MarkedSurface.MapsTrack r.toFun (a.track m) τ)
    (hτ' : MarkedSurface.MapsTrack s.toFun (a.track m) τ') :
    GGraph.DiffersBy φ h F.map τ' τ 1 := by
  obtain rfl := r.eq_point hτ
  obtain rfl := s.eq_point hτ'
  obtain rfl := r.mapsTrack_iff.1 hτ
  obtain rfl := s.mapsTrack_iff.1 hτ'
  rw [ha.track_eq, ha'.track_eq]
  refine GGraph.DiffersBy.trans_mk (h := h) (g := F.map) (φ := φ) ?_ _ _ fun u => ?_
  · have h₁ : ∀ v : ↥M.marksᶜ, h.1.1 (s.offMarks v) = F.map.1.1 (r.offMarks v) := fun v =>
      F.isPart.2.2.2 _ _ (H v)
    have h₂ := MappedGraph.differsBy_quot (P := (P.withMap F.map).toMappedGraph)
      (Q := (Q.withMap h).toMappedGraph) (φ := φ) (q := s.point (a.point m))
      (p := r.point (a.point m)) ((a.way m).map s.offMarks) ((a.way m).map r.offMarks) (h₁ _)
    refine (congrArg (GGraph.DiffersBy φ h F.map _ _) ?_).mp h₂
    refine Eq.trans ?_ (quot_self φ (GGraph.image h (p := s.point (a.point m))
      ((a.way m).map s.offMarks)))
    refine congrArg (quot φ _) ?_
    induction a.way m using Path.Homotopic.Quotient.ind with
    | mk q => exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => (h₁ _).symm))
  · refine F.isPart.2.2.2 _ _ ?_
    have h₁ := F.tip_eq H m
    refine (congrArg (fun a : Fin Q.graph.arcs × Bool => (Q.graph.copyPath (.inl a.1)
      (RibbonGraph.endPlace a.2) RibbonGraph.centre u : Q.space.W)) h₁).trans ?_
    have h₂ : ∀ e : Bool, (AffineMap.lineMap (RibbonGraph.endPlace e).1 RibbonGraph.centre.1
        (u : ℝ) : ℝ × ℝ) ∈ unitSquare ∧ |(AffineMap.lineMap (RibbonGraph.endPlace e).1
          RibbonGraph.centre.1 (u : ℝ) : ℝ × ℝ).2 - level e| ≤ 1 / 2 := fun e => by
      refine ⟨((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).lineMap_mem
        (RibbonGraph.endPlace e).2 RibbonGraph.centre.2 u.2, ?_⟩
      have h₀ := u.2.1
      have h₁ := u.2.2
      cases e <;> simp only [RibbonGraph.endPlace, RibbonGraph.centre, level,
        AffineMap.lineMap_apply] <;> norm_num [abs_le] <;> constructor <;> linarith
    exact F.arc_eq H m ⟨(h₂ _).1.1, (h₂ _).1.2, by norm_num⟩ (h₂ _).2

variable {m : M.marks} {p p' : P.Point} {q q' : Q.Point} {τ : P.Track p (.inl (r.tip m).1)}
  {δ : P.Track p' (.inl (r.tip m).1)} {x : M.Point} {γ' : M.Track x m}
  (hτ : MarkedSurface.MapsTrack r.toFun γ' τ) {U : γ.GCentre} (o : M.colour γ' ≅ U)

/-- The isomorphisms of the colours of an arc and of its image at an end that stays free. -/
theorem compIso_outer (hH : r.Carries s (.refl M rfl) j F.Keeps) {τ' : Q.Track q (.inl (s.tip m).1)}
    (hτ' : MarkedSurface.MapsTrack s.toFun γ' τ') {δ' : Q.Track q' (.inl (s.tip m).1)}
    (h₁ : GGraph.DiffersBy φ h F.map τ' τ 1) {a : G} (ha : GGraph.DiffersBy φ h F.map δ' δ a) (hr)
    {m' : G} (e : passDegree δ' τ' * a = m') (e' : 1 * passDegree δ τ = m') :
    S.action.compIso e (((s.colourIso γ' τ' hτ').symm ≪≫ o).symm ≪≫ passIso δ' τ')
        (F.colourIso δ' δ hr a ha) =
      S.action.compIso e' (S.action.unitIso.app U).symm
        (((r.colourIso γ' τ hτ).symm ≪≫ o).symm ≪≫ passIso δ τ) := by
  obtain rfl : passDegree δ τ = m' := (one_mul _).symm.trans e'
  have h₂ : s.colourIso γ' τ' hτ' = r.colourIso γ' τ hτ ≪≫
      (F.colourIso τ' τ hr 1 h₁ ≪≫ S.action.unitIso.app _).symm := by
    induction γ' using Quot.ind with | mk γ' =>
    exact Eq.trans (Iso.refl_trans _).symm
      (hH.2 (Quot.mk _ γ') τ hτ τ' hτ' _ ⟨hr, h₁, (Iso.symm_symm_eq _).symm⟩)
  rw [S.action.iso_trans_compIso, F.compIso_passIso hr ha h₁ e e', S.action.one_compIso,
    S.action.one_compIso, h₂]
  ext1
  simp

/-- The isomorphisms of the colours of an arc and of its image at an end where a coupon is
inserted. -/
theorem compIso_inner {r' : Fin Q.graph.arcs} {τ' : Q.Track q (.inl r')} {δ' : Q.Track q' (.inl r')}
    {b : G} (h₁ : GGraph.DiffersBy φ h F.map τ' τ b) {a : G}
    (ha : GGraph.DiffersBy φ h F.map δ' δ a) (hr) {m' : G} (e : passDegree δ' τ' * a = m')
    (e' : b * passDegree δ τ = m') :
    S.action.compIso e (passIso δ' τ') (F.colourIso δ' δ hr a ha) =
      S.action.compIso e' (F.colourIso τ' τ hr b h₁ ≪≫
          (S.action.F b).mapIso ((r.colourIso γ' τ hτ).symm ≪≫ o))
        (((r.colourIso γ' τ hτ).symm ≪≫ o).symm ≪≫ passIso δ τ) := by
  rw [F.compIso_passIso hr ha h₁ e e', ← transIso_leftUnitor, S.action.transIso_compIso,
    Iso.self_symm_id_assoc]

end End

end ColouredXGraph.Part

namespace ColouredCobordism

open RibbonGraph

variable [RightRigidCategory C] [PivotalCategoryB C] {L M L' M' : ColouredSurface S φ}
  {P : ColouredCobordism L M} {Q : ColouredCobordism L' M'} {h : Q.mapClass.Rep}
  {j : P.space.W → Q.space.W} (F : P.toColouredXGraph.Part Q.toColouredXGraph h j) {a : Frame L}
  {b : Frame M} {a' : Frame L'} {b' : Frame M'} (d : P.Choice a b) (d' : Q.Choice a' b')
  {u : Q.graph.Stratum → G}
  (hr : ∀ r, GGraph.DiffersBy φ h F.map (d'.track (.inl (F.arc r))) (d.track (.inl r))
    (u (.inl (F.arc r))))
  (hc : ∀ c, GGraph.DiffersBy φ h F.map (d'.track (.inr (F.coupon c))) (d.track (.inr c))
    (u (.inr (F.coupon c))))

omit [RightRigidCategory C] [PivotalCategoryB C] in
include hr in
theorem differsBy_track {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr' : r' = F.arc r) :
    GGraph.DiffersBy φ h F.map (d'.track (.inl r')) (d.track (.inl r)) (u (.inl (F.arc r))) := by
  subst hr'
  exact hr r

/-- The isomorphism of the colours of an arc and of its image. -/
def midTurn (r : Fin P.graph.arcs) (r' : Fin Q.graph.arcs) (hr' : r' = F.arc r) :
    d'.gdress.mid r' ≅ (S.action.F (u (.inl (F.arc r)))).obj (d.gdress.mid r) :=
  F.colourIso _ _ hr' _ (differsBy_track F d d' hr hr')

variable {free : L.marks ⊕ M.marks → Q.graph.Leg ⊕ (L'.marks ⊕ M'.marks)}
  {e : L.marks ⊕ M.marks → G} (h₀ : ∀ m, endOf Q.tip (free m) = Prod.map F.arc id (P.tip m))
  (near : ∀ m, d'.gdress.near (free m) ≅ (S.action.F (e m)).obj (d.gdress.near (.inr m)))
  (h₁ : ∀ m, d'.gdress.degree (free m) * u (.inl (F.arc (P.tip m).1)) =
    e m * d.gdress.degree (.inr m))
  (h₂ : ∀ m, S.action.compIso (h₁ m) (d'.gdress.iso (free m))
      (midTurn F d d' hr _ _ (congrArg Prod.fst (h₀ m))) =
    S.action.compIso rfl (near m) (d.gdress.iso (.inr m)))

/-- **The colours of a part** of a coloured cobordism are turned by elements of the group. -/
def turnOfPart : d.gdress.Turn d'.gdress F.isPart.legs_eq free (fun s => u (s.map F.arc F.coupon))
    e where
  endOf_eq
    | .inl l => tip_mapLeg F.isPart.legs_eq l
    | .inr m => h₀ m
  mid := midTurn F d d' hr
  near
    | .inl l => F.colourIso _ _ (congrArg Prod.fst (tip_mapLeg F.isPart.legs_eq l)) _
      (F.isPart.differsBy_leg (hc l.1) l.2.1
        (l.2.2.cast (length_of_eq_map (F.isPart.legs_eq l.1 l.2.1)).symm))
    | .inr m => near m
  degree_eq
    | .inl l => F.passDegree_mul (differsBy_track F d d' hr
        (congrArg Prod.fst (tip_mapLeg F.isPart.legs_eq l))) (F.isPart.differsBy_leg (hc l.1) l.2.1
        (l.2.2.cast (length_of_eq_map (F.isPart.legs_eq l.1 l.2.1)).symm))
    | .inr m => h₁ m
  iso_comp
    | .inl _ => F.compIso_passIso _ _ _ _ _
    | .inr m => h₂ m
  hom_comp c := F.hom_eq _ _ _ (hc c)

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
