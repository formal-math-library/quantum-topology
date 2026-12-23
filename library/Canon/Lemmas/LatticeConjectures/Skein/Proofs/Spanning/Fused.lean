/-
The ribbons along every edge fused into one ribbon coloured by a label.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Cuts
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Cutting
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.SingleLane
import Canon.Lemmas.LatticeConjectures.Skein.Spanning.Fusion

/-!
# Fusion along the edges

For every invariant of ribbon graphs in the core of a thickened graph, the value of a graph is a
fixed combination of the values of graphs with one lane along every edge, coloured by a label and
directed in a prescribed way: the straight ribbons over the middle of an edge are replaced by the
resolution of their identity.

## Main definitions

* `LatticeConjectures.Skein.invariantValue`: the values of all invariants at a graph.

## Main results

* `LatticeConjectures.Skein.invariantValue_mem_span_singleLanes`: fusion along the edges.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB RibbonSkein
open scoped ContDiff Manifold Topology

universe v w u t

noncomputable section

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {M : Type t} {C : Type w} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The values of all invariants in the set `U` at a graph of space. -/
def invariantValue (θ : 𝟭 C ≅ 𝟭 C) (U : Set (ℝ × ℝ × ℝ))
    (T : InManifold C spaceManifoldOrientation)
    (f : {f : InManifold C spaceManifoldOrientation → ℂ // IsRegionInvariant ℂ θ U f}) : ℂ :=
  f.1 T

variable (G : ThickGraph Γ) {θ : 𝟭 C ≅ 𝟭 C} {Sm : M → C}

/-- Different places of a row lie at different positions across the edge. -/
theorem injective_lanePosition (n : ℕ) :
    Function.Injective fun i : Fin n => ((-laneAcross (laneY n i), 0) : ℝ × ℝ) := fun i j h => by
  have h' : laneAcross (laneY n i) = laneAcross (laneY n j) := neg_inj.1 (congrArg Prod.fst h)
  simp only [laneAcross, div_left_inj' (four_ne_zero' ℝ), Real.arctan_inj, sub_left_inj] at h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  exacts [(laneY_lt hlt j.2).ne h', (laneY_lt hlt i.2).ne h'.symm]

/-- The positions of the lanes lie in the cross section. -/
theorem neg_laneAcross_mem (r : ℝ) : -laneAcross r ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (r - 1 / 2)
  have h2 := Real.arctan_lt_pi_div_two (r - 1 / 2)
  have h4 := Real.pi_lt_four
  constructor <;> simp only [laneAcross] <;> linarith

/-- The profile of the boxes in which lanes fuse: they reach over the middle part of the edge and
cover the levels between `5 / 128` and `123 / 128`. -/
theorem exists_fusingProfile :
    ∃ P : BandProfile, P.across = laneAcross ∧
      MapsTo P.along (Icc (-(1 / 12) : ℝ) (1 + 1 / 12)) (Icc (1 / 32) (31 / 32)) ∧
      P.along 0 = 5 / 128 ∧ P.along 1 = 123 / 128 ∧ P.along (1 / 3) < 3 / 64 ∧
      61 / 64 < P.along (5 / 6) := by
  obtain ⟨a, ha, ha', ham, hal⟩ := exists_bounded_interpolation zero_lt_one
    [(-1 / 12, 9 / 256), (0, 10 / 256), (1 / 3, 23 / 512), (5 / 6, 489 / 512), (1, 246 / 256),
      (13 / 12, 247 / 256)] (by norm_num) (by simp; norm_num)
  have hmono : StrictMono a := strictMono_of_deriv_pos ha'
  have e1 : a (-1 / 12) = 9 / 256 := hal (-1 / 12, 9 / 256) (by simp)
  have e2 : a (13 / 12) = 247 / 256 := hal (13 / 12, 247 / 256) (by simp)
  have e3 : a 0 = 10 / 256 := hal (0, 10 / 256) (by simp)
  have e4 : a 1 = 246 / 256 := hal (1, 246 / 256) (by simp)
  have e5 : a (1 / 3) = 23 / 512 := hal (1 / 3, 23 / 512) (by simp)
  have e6 : a (5 / 6) = 489 / 512 := hal (5 / 6, 489 / 512) (by simp)
  refine ⟨laneProfile a ha ha' ham, rfl, fun h hh => ?_, ?_⟩
  · have h1 := hmono.monotone (show (-1 / 12 : ℝ) ≤ h by linarith [hh.1])
    have h2 := hmono.monotone (show h ≤ (13 / 12 : ℝ) by linarith [hh.2])
    exact ⟨by simp only [laneProfile]; linarith, by simp only [laneProfile]; linarith⟩
  · simp only [laneProfile, e3, e4, e5, e6]
    norm_num

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] in
/-- Off the boxes of straight data, no point of the data lies over the levels that the boxes
cover. -/
theorem bandMap_ne_of_mem_cut
    {S P₀ : Shape C} {P : BandProfile} (hP : P.across = laneAcross)
    (h0 : P.along 0 = 5 / 128) (h1 : P.along 1 = 123 / 128) {ι : Type} {f : ι → E}
    (hf : Function.Surjective f) {n : E → ℕ}
    (hn : ∀ e, IsStraightOn G e (Icc (1 / 32) (31 / 32))
      (range fun i : Fin (n e) => ((-laneAcross (laneY (n e) i), 0) : ℝ × ℝ)) S)
    (hfig : shapeFigure P₀ = ({z ∈ (shapeFigure S).1 | ∀ j,
      z.1 ∉ P.bandBox G (f j) '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))},
      (shapeFigure S).2))
    {x : ℝ × ℝ × ℝ} (hx : x ∈ shapePoints P₀) (e : E) {q : ℝ × ℝ × ℝ}
    (ht : q.1 ∈ Ioo (5 / 128 : ℝ) (123 / 128)) (hq : q.2 ∈ crossSection) :
    G.bandMap e q ≠ x := by
  intro he
  have hq' : q ∈ Icc (1 / 32 : ℝ) (31 / 32) ×ˢ crossSection :=
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hq⟩
  rw [shapePoints_eq_figure, hfig] at hx
  simp only [mem_union, mem_image, mem_iUnion] at hx
  rcases hx with ⟨z, ⟨hz, hzout⟩, rfl⟩ | ⟨w, ⟨c, rfl⟩, ⟨s, hs⟩⟩
  · obtain ⟨⟨t, _⟩, ⟨ht', i, rfl⟩, hl⟩ := (hn e).inter_eq.subset
      ⟨fst_mem_shapePoints hz, he ▸ mem_image_of_mem _ hq'⟩
    obtain rfl : (t, -laneAcross (laneY (n e) i), (0 : ℝ)) = q :=
      (G.bandMap_inj (bandCoreDom_subset
        ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, neg_laneAcross_mem _, by norm_num⟩)
        (bandCoreDom_subset ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hq⟩)
        (hl.trans he.symm)).2
    obtain ⟨h, hh, hht⟩ := intermediate_value_Ioo zero_le_one
      P.contDiff_along.continuous.continuousOn
      (show t ∈ Ioo (P.along 0) (P.along 1) by rw [h0, h1]; exact ht)
    obtain ⟨j, rfl⟩ := hf e
    refine hzout j ⟨(1 / 2, laneY (n (f j)) i, h),
      ⟨by norm_num, Ioo_subset_Icc_self (laneY_mem _ _), hh⟩, ?_⟩
    rw [← hl]
    simp only [BandProfile.bandBox, Function.comp_apply, BandProfile.coords, hP, hht,
      bandDepth_half]
  · exact (hn e).plaque_notMem c s.1 s.2 ⟨q, hq', he.trans hs.symm⟩

/-- Points below `9 / 8` at the vertices or over the middle parts of the edges, off the levels
that the boxes cover, lie in the low pieces. -/
theorem subset_lowPieces_of_middle_avoided {A : Set (ℝ × ℝ × ℝ)}
    (hA : A ⊆ (⋃ v, G.vertexMap v '' (vertexCoreDom ∩ {p | p.2.1 < 9 / 8})) ∪
      ⋃ e, G.bandMap e '' (Icc (1 / 32) (31 / 32) ×ˢ crossSection))
    (hslab : ∀ x ∈ A, ∀ e, ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Ioo (5 / 128 : ℝ) (123 / 128) →
      q.2 ∈ crossSection → G.bandMap e q ≠ x) :
    A ⊆ lowPieces G := by
  intro x hx
  rcases hA hx with h | h <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨v, p, ⟨hp, hp'⟩, rfl⟩ := h
    exact mem_iUnion.2 ⟨v, p, ⟨hp, show p.2.1 < 19 / 16 by
      have : p.2.1 < 9 / 8 := hp'
      linarith⟩, rfl⟩
  · obtain ⟨e, q, ⟨hqt, hq⟩, rfl⟩ := h
    refine bandMap_mem_lowPieces G ⟨⟨by linarith [hqt.1], by linarith [hqt.2]⟩, hq⟩ ?_
    by_contra hne
    push Not at hne
    exact hslab _ hx e q ⟨by linarith [hne.1], by linarith [hne.2]⟩ hq rfl

/-- **Fusion along the edges**: the values at a graph in the core are a combination of those at
graphs with one lane along every edge, coloured by labels and directed by `up`. -/
theorem invariantValue_mem_span_singleLanes (hC : TensorCat.IsPremodular ℂ θ)
    (hsurj : ∀ X : C, Simple X → ∃ m, Nonempty (X ≅ Sm m)) (up : E → Bool)
    {T : InManifold C spaceManifoldOrientation} (hT : T.support ⊆ G.core) :
    invariantValue θ G.core T ∈ Submodule.span ℂ {x | ∃ T' S, ∃ m : E → M,
      IsSpaceShape G.core T' S ∧ IsSingleLanes G (fun e => (Sm (m e), up e)) S ∧
        shapePoints S ⊆ lowPieces G ∪ middleLines G ∧
        x = invariantValue θ G.core T'} := by
  classical
  have : Finite E := Finite.of_surjective _ Γ.edge_surjective
  have := Fintype.ofFinite E
  -- straight position
  obtain ⟨T₁, S₁, hTT₁, hS₁, hstr, hsub⟩ := exists_straightCuts G hT
    (fun _ n i => (-laneAcross (laneY n i), 0)) (fun _ n => injective_lanePosition n)
    fun _ n i => ⟨neg_laneAcross_mem _, by norm_num⟩
  choose n hn using hstr
  choose L hL hthrough using fun e => (hn e).exists_straightThrough hS₁.isLoose isPreconnected_Icc
    (Icc_subset_Ioo (by norm_num) (by norm_num)) fun i => neg_laneAcross_mem _
  -- the boxes
  obtain ⟨P, hP, hout, h0, h1, hlo, hhi⟩ := exists_fusingProfile
  let f : Fin (Fintype.card E) → E := (Fintype.equivFin E).symm
  have hf : Function.Bijective f := (Fintype.equivFin E).symm.bijective
  let σ := fun j => P.bandBox G (f j)
  let X : Fin (Fintype.card E) → FreeMonoidalCategory (C × Bool) := fun j => listRow (L (f j))
  have hσ : IsBoxes σ := BandProfile.isBoxes_bandBox G hf.1 fun _ => P
  have hinj : ∀ j, InjOn (σ j) (collaredCube (1 / 12)) := fun j =>
    (P.isPositiveMap_bandBox G _).injOn.mono (subset_univ _)
  have hstr' : ∀ j, IsStraightThrough (σ j) (boundary (X j)) (1 / 12) (shapeFigure S₁) := fun j =>
    hthrough (f j) P _ (fun i => by rw [hP, neg_neg]) hout
  obtain ⟨P₀, hP₀, hP₀fig⟩ := exists_cut (A := fun j => boundary (X j)) hσ (by norm_num) hinj
    (fun j j' h => (P.disjoint_range_bandBox G (hf.1.ne h) P).mono (image_subset_range _ _)
      (image_subset_range _ _)) hS₁.isLoose hstr'
  have hsum := shapeFigure_eq_sup_cylinders (by norm_num) hinj hstr' hP₀fig
  -- the points outside the boxes
  have hslab : ∀ x ∈ shapePoints P₀, ∀ e, ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Ioo (5 / 128 : ℝ) (123 / 128) →
      q.2 ∈ crossSection → G.bandMap e q ≠ x := fun x hx e q =>
    bandMap_ne_of_mem_cut G hP h0 h1 hf.2 hn hP₀fig hx e
  have hpts : shapePoints P₀ ⊆ shapePoints S₁ := by
    rw [shapePoints_eq_figure, shapePoints_eq_figure, hP₀fig]
    exact union_subset_union (image_mono fun z hz => hz.1) Subset.rfl
  have hvert : shapePoints P₀ ⊆ lowPieces G :=
    subset_lowPieces_of_middle_avoided G (hpts.trans hsub) hslab
  -- the resolution of the identities
  choose k m p q hpq using fun e => exists_sum_comp_signed_eq_id hC hsurj
    (RibbonDiagramB.obj (listRow (L e))) (up e)
  let De := fun (r : ∀ j, Fin (k (f j))) j =>
    laneExpr (Sm (m (f j) (r j)), up (f j)) (p (f j) (r j)) (q (f j) (r j))
  have hN : shapePoints P₀ ⊆ (univ : Set (ℝ × ℝ × ℝ)) := subset_univ _
  have hσN : ∀ j, range (σ j) ⊆ (univ : Set (ℝ × ℝ × ℝ)) := fun j => subset_univ _
  let B := fun Dj : ∀ j, RibbonDiagramB C (X j) (X j) =>
    boxGraph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) isSpaceChart_id hσ hσN hP₀ hN Dj
  have hSU : id '' shapePoints P₀ ⊆ G.core := by
    rw [image_id]
    exact hpts.trans hS₁.subset
  have hσU : ∀ j, (id ∘ σ j) '' Icc 0 1 ⊆ G.core := fun j =>
    (image_subset_range _ _).trans (P.range_bandBox_subset_core G (f j))
  have hB : (B fun j => RibbonDiagramB.id (X j)) = T₁ := by
    refine InManifold.ext_figure ?_
    rw [figure_boxGraph, hS₁.figure_eq, hsum]
    rfl
  have key : invariantValue θ G.core T = ∑ r, invariantValue θ G.core (B (De r)) := by
    funext φ
    obtain ⟨φ, hφ⟩ := φ
    simp only [invariantValue, Finset.sum_apply]
    obtain ⟨Φ, hΦ⟩ := hφ.exists_multilinearMap (hψ := isSpaceChart_id) (hσ := hσ) (hσN := hσN)
      (hS := hP₀) (hN := hN) hC.2 hSU hσU
    rw [hφ.map_isotopic hTT₁, ← hB, hΦ]
    simp only [hΦ, B, De, eval_laneExpr]
    have hid : ∀ j, RibbonDiagramB.eval θ (RibbonDiagramB.id (X j) : RibbonDiagramB C _ _) =
        ∑ i, p (f j) i ≫ q (f j) i := fun j => (eval_id θ _).trans (hpq (f j)).symm
    simp only [hid]
    exact Φ.map_sum _
  rw [key]
  refine Submodule.sum_mem _ fun r _ => Submodule.subset_span ?_
  obtain ⟨r', rfl⟩ := (Equiv.piCongrLeft' (fun e => Fin (k e)) (Fintype.equivFin E)).surjective r
  obtain ⟨hloose, hfig, -⟩ := (exists_boxShape hσ hσN hP₀ hN (De
    (Equiv.piCongrLeft' (fun e => Fin (k e)) (Fintype.equivFin E) r'))).choose_spec
  refine ⟨_, _, fun e => m e (r' e), ⟨hloose, ?_, figure_looseGraph _ _ _⟩,
    and_assoc.1 ⟨?_, rfl⟩⟩
  · rw [← image_id (shapePoints _)]
    have := (support_boxGraph_subset (hψ := isSpaceChart_id) (hσ := hσ) (hσN := hσN) (hS := hP₀)
      (hN := hN) (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (De (Equiv.piCongrLeft' (fun e => Fin (k e)) (Fintype.equivFin E) r'))).trans
        (union_subset hSU (iUnion_subset hσU))
    rwa [boxGraph, support_of_figure_eq (figure_looseGraph _ _ _)] at this
  · refine isSingleLanes_of_figure_eq G hloose hf (c := fun e => (Sm (m e (r' e)), up e))
      (P := P) (P₀ := P₀) (X := X) (fun j => p (f j) (r' (f j))) (fun j => q (f j) (r' (f j)))
      (by rw [hP, laneAcross_half]) hlo hhi ?_ hvert ?_
    · exact hfig
    · rintro e x hx ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact hslab _ hx e z ⟨by linarith [hz1.1], by linarith [hz1.2]⟩ hz2 rfl

end LatticeConjectures.Skein
