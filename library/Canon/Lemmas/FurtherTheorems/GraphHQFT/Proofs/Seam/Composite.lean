/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Choice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Degree
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Marks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Value

/-!
# The matrix of a composite

The matrix of a coloured graph that is glued from two along a coloured surface is the product of
their matrices.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.Gluing.exists_matOf_eq_mul`
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open DefectTQFT.TetraSystem (edgeCurve)
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A choice over the image of an injective map extends to all indices. -/
theorem exists_pi_extend {α β : Type*} {P : β → Type*} (hP : ∀ b, Nonempty (P b)) {i : α → β}
    (hi : Injective i) (s : ∀ a, P (i a)) : ∃ D : ∀ b, P b, ∀ a, D (i a) = s a := by
  have h : ∀ b, ∃ p : P b, ∀ a (h : i a = b), h ▸ s a = p := fun b => by
    by_cases h : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := h
      refine ⟨s a, fun a' h => ?_⟩
      obtain rfl := hi h
      rfl
    · exact ⟨(hP b).some, fun a h' => (h ⟨a, h'⟩).elim⟩
  choose D hD using h
  exact ⟨D, fun a => (hD _ a rfl).symm⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

/-- The corners of the sheets of a glued graph are those of both parts. -/
theorem CutGraph.Embedding.IsGlued.exists_corner_eq {V V' W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V}
    {Γ' : CutGraph V'} {Δ : CutGraph W} {F : Embedding Γ Δ} {F' : Embedding Γ' Δ} (h : F.IsGlued F')
    (v : Δ.Corner) : (∃ u, F.corner u = v) ∨ ∃ u, F'.corner u = v := by
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  · obtain ⟨c | c, rfl⟩ := h.bijective_coupon.2 c
    exacts [.inl ⟨.inl (c, b), rfl⟩, .inr ⟨.inl (c, b), rfl⟩]
  · rw [← Δ.strand_val r]
    obtain ⟨a, h⟩ | ⟨a, h⟩ := h.exists_arc_eq r.1.1 r.1.2 <;> rw [← h]
    · exact .inl ⟨.inr (Γ.strand a r.1.2, b),
        congrArg (fun r => Sum.inr (r, b)) (F.strand_strand _ _)⟩
    · exact .inr ⟨.inr (Γ'.strand a r.1.2, b),
        congrArg (fun r => Sum.inr (r, b)) (F'.strand_strand _ _)⟩

/-- Isomorphisms around a square, turned around. -/
theorem eq_trans_of_symm_trans_eq {D J : Type*} [Category* D] {V : J → D} {i j : J} {A A' N : D}
    {a : A ≅ N} {b : A ≅ V i} {c : A' ≅ N} {d : A' ≅ V j} (h : i = j)
    (e : a.symm ≪≫ b ≪≫ eqToIso (congrArg V h) = c.symm ≪≫ d) :
    c = d ≪≫ eqToIso (congrArg V h.symm) ≪≫ b.symm ≪≫ a := by
  subst h
  have e' : b.inv ≫ a.hom = d.inv ≫ c.hom := by simpa using congrArg Iso.inv e
  ext
  simp [e']

theorem homotopic_of_forall {a b : X} {p q : Path a b} (h : ∀ s, p s = q s) : p.Homotopic q :=
  Path.ext (funext h) ▸ .refl _

/-- Paths that are both homotopic to a third one, up to equations of their starts. -/
theorem homotopic_cast {a b c : X} {p : Path a x} {q : Path b x} {r : Path c x} (h : a = c)
    (h' : b = c) (hp : p.Homotopic (r.cast h rfl)) (hq : q.Homotopic (r.cast h' rfl)) (e : b = a) :
    q.Homotopic (p.cast e rfl) := by
  subst h
  subst e
  exact hq.trans hp.symm

/-- Loops made of paths that are the same up to homotopy and equations of their starts. -/
theorem homotopic_loop {a b a' b' : X} (ha : a = a') (hb : b = b') {p : Path a x} {p' : Path a' x}
    {q : Path b x} {q' : Path b' x} {c : Path a b} {c' : Path a' b'}
    (hp : p.Homotopic (p'.cast ha rfl)) (hq : q.Homotopic (q'.cast hb rfl)) (hc : ∀ s, c s = c' s) :
    ((p.symm.trans c).trans q).Homotopic ((p'.symm.trans c').trans q') := by
  subst ha
  subst hb
  rw [Path.ext (funext hc)]
  exact .hcomp (.hcomp ⟨hp.some.symm₂⟩ (.refl _)) hq

section Degree

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

/-- The degree of a strand that ends in a marked point of the outgoing surface. -/
theorem CutBordism.degree_eq (P : CutBordism M N) {r : P.graph.Strand} {h : r.1.1 ∈ P.graph.cut} {n}
    (hr : P.mark (⟨r.1.1, h⟩, r.1.2) = .inr n) :
    P.colouring.degree r = TiledSurface.degree φ (N.track n).2 := by
  obtain ⟨p, hp, hT⟩ := P.track_eq r h
  have ht := P.tile_eq (⟨r.1.1, h⟩, r.1.2)
  generalize P.mark (⟨r.1.1, h⟩, r.1.2) = i at p hp hT ht hr
  subst hr
  exact P.colouring.degree_eq_of_tile h (i := P.place ∘ .inr) ht P.map_inr _ hp hT

end Degree

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

theorem exists_equiv_of_eq {a : G} {A : γ.GCentre} {D D' : ColourSplit R a A} (h : D = D') :
    ∃ ε : D.ι ≃ D'.ι, ∀ κ, splitMap D κ = splitMap D' (ε κ) := by
  subst h
  exact ⟨.refl _, fun _ => rfl⟩

section Triangles

variable {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface S φ} (P : CutBordism M N) (e : Frame N R)

/-- The triangles of the outgoing surface are its part in the exterior of the graph. -/
theorem CutBordism.exists_outTri {n : N.M} (hn : P.place (.inr n) ∈ P.graph.exterior) :
    ∃ i q, P.outTri e i q = P.place (.inr n) := by
  have h : n ∈ ⋃ t, range (e.tri t) := by
    rw [e.isTilePattern.iUnion_range]
    intro h
    obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.1 h
    refine hn ((P.graph.mem_interior_body_iff (P.mem_boundary _)).2
      ⟨P.mark.symm (.inr a), q, hq, ?_⟩)
    have ht := P.tile_eq (P.mark.symm (.inr a)) q ⟨Ioo_subset_Icc_self hq.1,
      Ioo_subset_Icc_self hq.2⟩
    rw [Equiv.apply_symm_apply] at ht
    exact ht.symm
  obtain ⟨i, q, h⟩ := mem_iUnion.1 h
  exact ⟨i, q, congrArg (fun n => P.place (.inr n)) h⟩

end Triangles

theorem SlitMap.ofIso_ofIso {A A' A'' : γ.GCentre} (θ : A ≅ A') (θ' : A' ≅ A'')
    (m : SlitMap R A'') : (m.ofIso θ').ofIso θ = m.ofIso (θ ≪≫ θ') :=
  congrArg₂ (SlitMap.mk m.hi m.lo) (Category.assoc _ _ _).symm (Category.assoc _ _ _)

variable {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L : LabelledSurface (Crossing.structure' hγ.anchor cr) φ}

/-- The slit at a cut strand is that of its marked point. -/
theorem CutBordism.slits_eq (P : CutBordism M N) {f : Frame M R} {e : Frame N R}
    (κ : ∀ a, (f.split a).ι) (κ' : ∀ b, (e.split b).ι) {r : P.graph.Strand}
    {h : r.1.1 ∈ P.graph.cut} {i} (hi : P.mark (⟨r.1.1, h⟩, r.1.2) = i) :
    P.slits κ κ' r h = (markSlit κ κ' i).ofIso (P.isoAt r hi) := by
  subst hi
  simp [slits, isoAt]

/-- The degrees of the sides of the triangles of the outgoing surface. -/
theorem CutBordism.Choice.isSideDegree {P : CutBordism M N} {f : Frame M R} {e : Frame N R}
    (D : P.Choice f e) (i : e.Tri) (m : Fin 3) :
    (P.region (Sum.elim (P.inTri f) (P.outTri e)) D.path).IsSideDegree φ (.inr (.inr i)) m
      (e.degree i m) := by
  have hP := (P.isRegular_region f e D.path).isProper
  let c : Path _ _ := edgeCurve (m.succAbove 1) (m.succAbove 0)
  have hoff : ∀ q, P.outTri e i q ∈ P.graph.supportᶜ := fun q h =>
    hP.face_mem (.inr (.inr i)) q (P.graph.mem_interior_body_of_mem_support h (P.mem_boundary _))
  let F : C(stdSimplex ℝ (Fin 3), ↥P.graph.supportᶜ) :=
    ⟨fun q => ⟨_, hoff q⟩, (P.outTri e i).continuous.subtype_mk _⟩
  have key := hP.isSideDegree_deg (φ := φ) (i := .inr (.inr i)) (m := m) (c.map F.continuous)
    fun _ => rfl
  convert key using 1
  refine congrArg φ (concatMk_congr (homotopic_loop _ _ (D.path_inr (e.off i _) _)
    (D.path_inr (e.off i _) _) fun s => ?_).symm)
  exact P.map_inr (e.off i (c s)) _

namespace CutBordism.Gluing

variable {B₀ : CutBordism M N} {B₁ : CutBordism N L} {B : CutBordism M L} (g : Gluing B₀ B₁ B)
  {f : Frame M R} {e : Frame N R} {h : Frame L R}

/-- The colour of an arc through the surface between is that of its marked point. -/
def seamIso (n : Fin N.marks) : B.colouring.colour (g.seam n).1 ≅ N.colour n :=
  (g.isoLeft.iso (endStrand B₀ n)).symm ≪≫ B₀.isoAt _ (mark_endStrand n)

/-- There are splittings of the colours of the uncut arcs that are those of the frame at the marked
points of the surface between. -/
theorem exists_splits [IsAlgClosed k] (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (e : Frame N R) : ∃ (D : B.Splits R) (ε : ∀ n, (D (g.seam n)).ι ≃ (e.split n).ι),
      ∀ n κ, splitMap (D (g.seam n)) κ = (splitMap (e.split n) (ε n κ)).ofIso (g.seamIso n) := by
  obtain ⟨D, hD⟩ := exists_pi_extend (fun r : {r : B.graph.Strand // r.1.1 ∉ B.graph.cut} =>
    nonempty_colourSplit _ hγ hdim _ _ (B.colouring.colour_mem r.1))
      (g.bijective_seam.1.comp Sum.inr_injective) fun n => (e.split n).ofIso
        ((g.isoLeft.degree_eq _).symm.trans (B₀.degree_eq (mark_endStrand n))) (g.seamIso n)
  choose ε hε using fun n => exists_equiv_of_eq (hD n)
  exact ⟨D, ε, hε⟩

variable {D : B.Splits R} {ε : ∀ n, (D (g.seam n)).ι ≃ (e.split n).ι}
  (hε : ∀ n κ, splitMap (D (g.seam n)) κ = (splitMap (e.split n) (ε n κ)).ofIso (g.seamIso n))
  (κ : ∀ a, (f.split a).ι) (κ' : ∀ b, (h.split b).ι) (μ : ∀ r, (D r).ι)

include hε in
theorem slits_left (r : B₀.graph.Strand) (hr : r.1.1 ∈ B₀.graph.cut) :
    B₀.slits κ (fun n => ε n (μ (g.seam n))) r hr =
      g.isoLeft.slits (B.toColouredCutGraph.slits D (B.slits κ κ') μ) r := by
  rw [CutGraph.Part.ColouringIso.slits]
  rcases hm : B₀.mark (⟨r.1.1, hr⟩, r.1.2) with a | n
  · obtain ⟨h', hm'⟩ := g.exists_strand_inl hm
    rw [B₀.slits_eq _ _ hm, ColouredCutGraph.slits, dif_pos h', B.slits_eq _ _ hm',
      SlitMap.ofIso_ofIso, g.colour_inl r hm hm']
    rfl
  · obtain rfl := eq_endStrand hm
    refine (B₀.slits_eq _ _ hm).trans (Eq.trans ?_ (congrArg _ ((dif_neg (g.seam n).2).trans
      (hε n (μ (g.seam n)))).symm))
    exact (congrArg (SlitMap.ofIso · _) (Iso.self_symm_id_assoc (g.isoLeft.iso _) _).symm).trans
      (SlitMap.ofIso_ofIso _ (g.seamIso n) _).symm

include hε in
theorem slits_right (r : B₁.graph.Strand) (hr : r.1.1 ∈ B₁.graph.cut) :
    B₁.slits (fun n => ε n (μ (g.seam n))) κ' r hr =
      g.isoRight.slits (B.toColouredCutGraph.slits D (B.slits κ κ') μ) r := by
  rw [CutGraph.Part.ColouringIso.slits]
  rcases hm : B₁.mark (⟨r.1.1, hr⟩, r.1.2) with n | l
  · have hs : ∀ {s : B.graph.Strand} (h : s = (g.seam n).1),
        B.toColouredCutGraph.slits D (B.slits κ κ') μ s =
          (splitMap (e.split n) (ε n (μ (g.seam n)))).ofIso
            (eqToIso (congrArg B.colouring.colour h) ≪≫ g.seamIso n) := by
      rintro _ rfl
      refine (dif_neg (g.seam n).2).trans ((hε n (μ (g.seam n))).trans ?_)
      simp
    rw [hs (g.right_strand hm), B₁.slits_eq _ _ hm, SlitMap.ofIso_ofIso]
    exact congrArg (SlitMap.ofIso · _) (eq_trans_of_symm_trans_eq (g.right_strand hm).symm
      (g.colour_seam (endStrand B₀ n) r (mark_endStrand n) hm (g.right_strand hm).symm))
  · obtain ⟨h', hm'⟩ := g.exists_strand_inr hm
    rw [B₁.slits_eq _ _ hm, ColouredCutGraph.slits, dif_pos h', B.slits_eq _ _ hm',
      SlitMap.ofIso_ofIso, g.colour_inr r hm hm']
    rfl

theorem pathsAgree (D₀ : B₀.Choice f e) (D₁ : B₁.Choice e h) : g.PathsAgree D₀.path D₁.path := by
  rintro ⟨v, hv⟩ ⟨v', hv'⟩ he
  obtain ⟨n, rfl, rfl⟩ := g.exists_eq_place he
  have hn : ∀ a, N.tile a (1 / 2, 0) ≠ n := fun a ha => hv (ha ▸ B₀.place_markTile_mem (.inr a))
  exact homotopic_cast _ _ (D₀.path_inr ⟨n, hn⟩ hv) (D₁.path_inl ⟨n, hn⟩ hv') _

theorem homotopic_inl (D₀ : B₀.Choice f e) (D₁ : B₁.Choice e h) (D : B.Choice f h)
    {w : ↥B.graph.supportᶜ} {m : M.M} (hw : B.place (.inl m) = w) :
    (D.path w).Homotopic (g.path D₀.path D₁.path w) := by
  obtain ⟨w, hw'⟩ := w
  subst hw
  have hm : ∀ a, M.tile a (1 / 2, 0) ≠ m := fun a ha => hw' (ha ▸ B.place_markTile_mem (.inl a))
  have hv : B₀.place (.inl m) ∈ B₀.graph.supportᶜ := fun h =>
    hw' (g.left_inl m ▸ g.isGlued.map_mem_support_iff.2 h)
  have key := homotopic_cast _ _ (D₀.path_inl ⟨m, hm⟩ hv) (D.path_inl ⟨m, hm⟩ hw')
    (g.map_left ⟨_, hv⟩ ⟨_, hw'⟩ (g.left_inl m).symm)
  rwa [show (D₀.path ⟨_, hv⟩).cast _ rfl = g.path D₀.path D₁.path ⟨_, hw'⟩ from
    Path.ext (funext fun s => (g.path_left (v := ⟨_, hv⟩) (g.left_inl m).symm s).symm)] at key

theorem homotopic_inr (D₀ : B₀.Choice f e) (D₁ : B₁.Choice e h) (D : B.Choice f h)
    {w : ↥B.graph.supportᶜ} {l : L.M} (hw : B.place (.inr l) = w) :
    (D.path w).Homotopic (g.path D₀.path D₁.path w) := by
  obtain ⟨w, hw'⟩ := w
  subst hw
  have hl : ∀ a, L.tile a (1 / 2, 0) ≠ l := fun a ha => hw' (ha ▸ B.place_markTile_mem (.inr a))
  have hv : B₁.place (.inr l) ∈ B₁.graph.supportᶜ := fun h =>
    hw' (g.right_inr l ▸ g.isGlued.symm.map_mem_support_iff.2 h)
  have key := homotopic_cast _ _ (D₁.path_inr ⟨l, hl⟩ hv) (D.path_inr ⟨l, hl⟩ hw')
    (g.map_right ⟨_, hv⟩ ⟨_, hw'⟩ (g.right_inr l).symm)
  exact key.trans (homotopic_cast (h := (g.map_right ⟨_, hv⟩ ⟨_, hw'⟩ (g.right_inr l).symm).symm)
    rfl (g.path_right (g.pathsAgree D₀ D₁) (v := ⟨_, hv⟩) (w := ⟨_, hw'⟩) (g.right_inr l).symm)
      (.refl _) _).symm

/-- The paths at the corners of the glued graph follow those of the parts. -/
theorem homotopic_corner (D₀ : B₀.Choice f e) (D₁ : B₁.Choice e h) (D : B.Choice f h)
    (v : B.graph.Corner) : (D.path ⟨_, B.graph.corner_mem v⟩).Homotopic
      (((g.isGlued.halves.way v).map B.map.continuous).trans
        (g.path D₀.path D₁.path ⟨_, g.isGlued.halves.corner_mem v⟩)) := by
  obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := g.isGlued.exists_corner_eq v
  · have e := g.isGlued.isOver.corner_corner v
    refine (D.path_corner _).trans ((g.tracksLeft.cornerPath_homotopic g.isGlued.isOver v).trans
      (.hcomp (.refl _) ?_))
    exact ((D₀.path_corner v).symm.pathCast _ _).trans (homotopic_of_forall fun s =>
      (g.path_left (v := ⟨_, B₀.graph.corner_mem v⟩) e s).symm)
  · have e := g.isGlued.isOver'.corner_corner v
    refine (D.path_corner _).trans ((g.tracksRight.cornerPath_homotopic g.isGlued.isOver' v).trans
      (.hcomp (.refl _) ?_))
    exact ((D₁.path_corner v).symm.pathCast _ _).trans (((g.path_right (g.pathsAgree D₀ D₁)
      (v := ⟨_, B₁.graph.corner_mem v⟩) e).pathCast _ _).trans (homotopic_of_forall fun s => rfl))

include g in
/-- **The matrix of a composite** is the product of those of the parts, for suitable choices. -/
theorem exists_matOf_eq_mul [Nonempty R.Label] [IsAlgClosed k] [PathConnectedSpace X]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (f : Frame M R) (e : Frame N R)
    (h : Frame L R) : ∃ (D₀ : B₀.Choice f e) (D₁ : B₁.Choice e h) (D : B.Choice f h),
      B.matOf D = B₁.matOf D₁ * B₀.matOf D₀ := by
  classical
  obtain ⟨E₀⟩ := B₀.nonempty_choice f e hdim
  obtain ⟨E₁⟩ := B₁.nonempty_choice e h hdim
  obtain ⟨E⟩ := B.nonempty_choice f h hdim
  obtain ⟨S, ε, hε⟩ := g.exists_splits hdim e
  let D : B.Choice f h := { E with split := S }
  let D₀ : B₀.Choice f e := { E₀ with split := g.isoLeft.splits S }
  let D₁ : B₁.Choice e h := { E₁ with split := g.isoRight.splits S }
  refine ⟨D₀, D₁, D, ?_⟩
  ext j i
  let _ := Fintype.ofFinite f.Tri
  let _ := Fintype.ofFinite e.Tri
  have hin : B.inTri f = fun t => g.left.map.comp (B₀.inTri f t) :=
    funext fun t => ContinuousMap.ext fun q => (g.left_inl (f.tri t q)).symm
  have hout : B.outTri h = fun t => g.right.map.comp (B₁.outTri h t) :=
    funext fun t => ContinuousMap.ext fun q => (g.right_inr (h.tri t q)).symm
  have hP := B.isRegular_region f h D.path
  rw [hin, hout] at hP
  have key := g.entry_eq_sum (B₀.isRegular_region f e D₀.path) (B₁.isRegular_region e h D₁.path)
    (η := D.path) hP (g.pathsAgree D₀ D₁) ?_ (g.homotopic_corner D₀ D₁ D) ?_ ?_ ?_ g.bijective_seam
    (D := S) (m := B.slits i.2 j.2) (m₀ := fun ν => B₀.slits i.2 fun n => ε n (ν n))
    (m₁ := fun ν => B₁.slits (fun n => ε n (ν n)) j.2) (g.slits_left hε i.2 j.2)
    (g.slits_right hε i.2 j.2) (tri := e.tri) (d := e.degree) ?_ D₀.isSideDegree hdim j.1 i.1
  · rw [Matrix.mul_apply]
    refine Eq.trans ?_ (key.trans ?_)
    · change B.entry S (B.slits i.2 j.2) (B.inTri f) (B.outTri h) D.path j.1 i.1 = _
      rw [hin, hout]
    · exact (@Fintype.sum_prod_type' _ _ _ (_) (_) (_) _).symm.trans (@Fintype.sum_equiv _ _ _ (_)
        (_) (_) ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr (Equiv.piCongrRight ε))) _ _
          fun _ => rfl)
  · rintro (t | t) q
    exacts [g.left_inl (f.tri t q) ▸ B.mem_boundary _, g.right_inr (h.tri t q) ▸ B.mem_boundary _]
  · rintro (t | t) l
    exacts [g.homotopic_inl D₀ D₁ D (g.left_inl _).symm, g.homotopic_inr D₀ D₁ D
      (g.right_inr _).symm]
  · exact fun i q => g.left_inr _
  · intro v hv v' _ he
    obtain ⟨n, rfl, rfl⟩ := g.exists_eq_place he
    exact B₀.exists_outTri e hv
  · exact fun i i' q q' => ⟨fun h => congrArg (fun n => B₀.place (.inr n)) h, fun h =>
      Sum.inr.inj (B₀.injective_place h)⟩

end CutBordism.Gluing

end FurtherTheorems.GraphHQFT

end
