/-
Coherent morphisms to the complexes of families with one more circle on a torus each.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendSurfaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.DiscReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.LowerBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.UpperBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.VertexBends

/-!
# Bend morphisms are coherent

The identification of the complexes of any two vertices that are standard on a disc carries the bend
morphism of one to that of the other: both correspond to the bend morphisms of reference circles off
the disc, by a change of the upper circles and one of the lower circles.  So any two vertices have
one bend, and it is an isomorphism.

## Main results

* `FurtherProofs.FloerNaturality.CircleVertex.IsGood.hasCommonBend`: bend morphisms are coherent.
* `FurtherProofs.FloerNaturality.existsUnique_isBend`: the bend of two vertices.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {L M N : NeckPlace E} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
  {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀') (hS' : DependsOnCircles S')
  (H' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
include H hS' H'

section Coherence

variable {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}

/-- **Reference circles**: the bend morphism of a good vertex corresponds to that of reference
circles off a closed disc. -/
theorem CircleVertex.IsGood.exists_hasCommonBend
    (hM : IsShrunkCoordinate M.coord L.coord (1 / 2))
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 32)) {u : CircleVertex m f S Q a₀ b₀}
    (hu : u.IsGood L) {p p' : CircleFamily E} (hp : IsDiagramFamily E p)
    (hp' : IsDiagramFamily E p') (hx : CurveFamily.Crosses p p')
    (hr : AreEquivalentFamilies (E.w m) a₀ p) (hr' : AreEquivalentFamilies (E.w m) b₀ p')
    (hs : Q f ![p, p'] {0} {1}) (hl : ∀ i t, p i t ∉ L.closedDisc)
    (hl' : ∀ i t, p' i t ∉ L.closedDisc) (h : Q .minus ![u.lower, u.upper, p'] {0} {1, 2})
    (h' : Q .minus ![p, u.lower, p'] {0, 1} {2}) :
    ∃ t : CirclePath S hp hp' hx u.surface,
      let w : CircleVertex m f S Q a₀ b₀ := ⟨p, p', hp, hp', hx, hr, hr', hs, u.surface, t⟩
      w.IsGood M ∧ HasCommonBend hQ hR hB hQ' hR' v u w := by
  obtain ⟨M₁, hM₁, hN₁⟩ := NeckPlace.exists_between (r := 1 / 4) (l := 1 / 8)
    (by norm_num at hN ⊢; exact hN) (by norm_num) (by norm_num)
  obtain ⟨M₂, hM₂, hN₂⟩ := NeckPlace.exists_between (r := 1 / 16) (l := 1 / 2)
    (by norm_num at hN ⊢; exact hN) (by norm_num) (by norm_num)
  have hquiet : ∀ {V : Set (SymmetricProductSpace E.Surface E.d)},
      (∀ x, (∃ a ∈ SymmetricProductSpace.points x, a ∈ L.closedDisc) → x ∈ V) →
        M₂.IsQuietSet V := fun hV x ⟨a, ha, h⟩ =>
    hV x ⟨a, ha, NeckPlace.source_subset_closedDisc hM ((hM₂.mem_source a).1 h).1⟩
  have hbend : ∀ {w : CircleVertex m f S Q a₀ b₀} (hw : w.IsGood M),
      ∃ g, IsBendHom hB hQ' hR' (hw.shrunk hN) v g := fun hw =>
    (hw.shrunk hM₁).exists_isBendHom hQ hR H hB hQ' hR' hN₁ _ v
  have hsurf : ∀ {w : CircleVertex m f S Q a₀ b₀}
      {q : CirclePath S w.isLower w.isUpper w.crosses w.surface}, w.IsGood M →
        CircleVertex.IsGood M { w with path := q } →
          HasCommonBend hQ hR hB hQ' hR' v w { w with path := q } :=
    fun hw hw' _ _ _ _ hg hg' =>
      vertexIso_comp_of_isBendHom_surface hQ hR H hS' H' hN hw _ hw' _ hg hg'
  have hmiss : ∀ {a : CircleFamily E}, L.Misses a → ∀ i t, a i t ∉ L.closedDisc :=
    fun ha i t h => ha i t (L.closedDisc_subset h)
  have hstrong := hQ.pair h' (i := 1) (j := 2) (by decide) (by simp) (by simp)
  -- the upper circles
  have H₁ := (hQ.isSided h).choose
  obtain ⟨Δ, hΔ⟩ := exists_data_closedDisc L H₁ fun i => by
    fin_cases i
    exacts [hmiss hu.lower, hmiss hu.upper, hl']
  obtain ⟨r, hr₁⟩ := exists_lowPath_isRegularPath Δ (i := 0) (j := 1) (by decide)
    {x | x.1 ∈ S u.lower u.upper} u.surface
  obtain ⟨q, hq⟩ := exists_lowPath_isRegularPath Δ (i := 0) (j := 2) (by decide)
    {x | x.1 ∈ S u.lower p'} u.surface
  let u₁ : CircleVertex m f S Q a₀ b₀ := { u with path := ⟨Δ.pairData 0 1 (by decide), r⟩ }
  let u₂ : CircleVertex m f S Q a₀ b₀ := ⟨u.lower, p', u.isLower, hp',
    (hQ.isSided h').choose.crosses 1 2 (by decide), u.related_lower, hr', hQ.of_minus hstrong,
    u.surface, ⟨Δ.pairData 0 2 (by decide), q⟩⟩
  have hu₁ : u₁.IsGood M := CircleVertex.isGood_of_closedDisc hM (hmiss hu.lower)
    (hmiss hu.upper) hu.strong hu.isKeptBy hΔ
  have hu₂ : u₂.IsGood M := CircleVertex.isGood_of_closedDisc hM (hmiss hu.lower) hl' hstrong
    hu.isKeptBy hΔ
  have e₂ : HasCommonBend hQ hR hB hQ' hR' v u₁ u₂ := fun _ _ _ g' hg hg' =>
    (congrArg (· ≫ g') ((isEdgeRelation_vertexIso hQ hR).upper u₁ _ (hQ.isSided (hQ.of_minus h))
      (hQ.of_minus h))).trans (upperHom_comp_of_isBendHom hN₂ hB hQ' hR' hQ hS' H' h H₁ (hquiet hΔ)
        _ _ hr₁ hq (hu₁.shrunk hM₂) _ (hu₂.shrunk hM₂) _ hg hg')
  -- the lower circles
  have H₂ := (hQ.isSided h').choose
  obtain ⟨Δ₂, hΔ₂⟩ := exists_data_closedDisc L H₂ fun i => by
    fin_cases i
    exacts [hl, hmiss hu.lower, hl']
  obtain ⟨r', hr₂⟩ := exists_lowPath_isRegularPath Δ₂ (i := 1) (j := 2) (by decide)
    {x | x.1 ∈ S u.lower p'} u.surface
  obtain ⟨t, ht⟩ := exists_lowPath_isRegularPath Δ₂ (i := 0) (j := 2) (by decide)
    {x | x.1 ∈ S p p'} u.surface
  let u₃ : CircleVertex m f S Q a₀ b₀ := { u₂ with path := ⟨Δ₂.pairData 1 2 (by decide), r'⟩ }
  let u₄ : CircleVertex m f S Q a₀ b₀ :=
    ⟨p, p', hp, hp', hx, hr, hr', hs, u.surface, ⟨Δ₂.pairData 0 2 (by decide), t⟩⟩
  have hu₃ : u₃.IsGood M := CircleVertex.isGood_of_closedDisc hM (hmiss hu.lower) hl' hstrong
    hu.isKeptBy hΔ₂
  have hu₄ : u₄.IsGood M := CircleVertex.isGood_of_closedDisc hM hl hl'
    (hQ.pair h' (i := 0) (j := 2) (by decide) (by simp) (by simp)) hu.isKeptBy hΔ₂
  have e₄ : HasCommonBend hQ hR hB hQ' hR' v u₃ u₄ := fun _ _ _ g' hg hg' =>
    (congrArg (· ≫ g') ((isEdgeRelation_vertexIso hQ hR).lower u₃ _ (hQ.isSided (hQ.of_minus h'))
      (hQ.of_minus h'))).trans (lowerHom_comp_of_isBendHom hN₂ hB hQ' hR' hQ hS' H' h' H₂
        (hquiet hΔ₂) _ _ hr₂ ht (hu₃.shrunk hM₂) _ (hu₄.shrunk hM₂) _ hg hg')
  exact ⟨_, hu₄, (((hsurf (hu.shrunk hM) hu₁).trans e₂ (hbend hu₁)).trans (hsurf hu₂ hu₃)
    (hbend hu₂)).trans e₄ (hbend hu₃)⟩

/-- **Bend morphisms are coherent**: the identification of the complexes of two good vertices
carries the bend morphism of one to that of the other. -/
theorem CircleVertex.IsGood.hasCommonBend (hL : IsShrunkCoordinate N.coord L.coord (1 / 64))
    {u w : CircleVertex m f S Q a₀ b₀} (hu : u.IsGood L) (hw : w.IsGood L) :
    HasCommonBend hQ hR hB hQ' hR' v u w := by
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (r := 1 / 2) (l := 1 / 32)
    (by norm_num at hL ⊢; exact hL) (by norm_num) (by norm_num)
  obtain ⟨M₁, hM₁, hN₁⟩ := NeckPlace.exists_between (r := 1 / 4) (l := 1 / 8)
    (by norm_num at hN ⊢; exact hN) (by norm_num) (by norm_num)
  obtain ⟨p, hp, hp', hl, hl', h, h'⟩ := hR.exists_notMem hQ H u.related_lower u.related_upper
    w.related_lower w.related_upper hu.strong hw.strong hu.lower hu.upper hw.lower hw.upper
  have Hp := (hQ.isSided h.2).choose
  have hs := hQ.of_minus (f := f) (hQ.pair h.2 (i := 0) (j := 2) (by decide) (by simp) (by simp))
  obtain ⟨t, ht, e⟩ := hu.exists_hasCommonBend hQ hR H hB hQ' hR' hS' H' (v := v) hM hN
    (Hp.isDiagramFamily 0) (Hp.isDiagramFamily 2) (Hp.crosses 0 2 (by decide)) hp hp' hs hl hl' h.1
    h.2
  obtain ⟨t', ht', e'⟩ := hw.exists_hasCommonBend hQ hR H hB hQ' hR' hS' H' (v := v) hM hN
    (Hp.isDiagramFamily 0) (Hp.isDiagramFamily 2) (Hp.crosses 0 2 (by decide)) hp hp' hs hl hl' h'.1
    h'.2
  have e₁ : HasCommonBend hQ hR hB hQ' hR' v _ _ := fun _ _ _ _ hg hg' =>
    vertexIso_comp_of_isBendHom_surface hQ hR H hS' H' hN ht _ ht' _ hg hg'
  exact (e.trans e₁ ((ht.shrunk hM₁).exists_isBendHom hQ hR H hB hQ' hR' hN₁ (ht.shrunk hN)
    v)).trans e'.symm ((ht'.shrunk hM₁).exists_isBendHom hQ hR H hB hQ' hR' hN₁ (ht'.shrunk hN) v)

end Coherence

/-- **There is one bend** of any two vertices, and it is an isomorphism. -/
theorem existsUnique_isBend {L₀ : NeckPlace E}
    (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64))
    (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') :
    ∃ g : v.complex ≅ v'.complex, IsBend L hQ hR hB hQ' hR' v v' g.hom ∧
      ∀ g', IsBend L hQ hR hB hQ' hR' v v' g' → g' = g.hom := by
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (r := 1 / 8) (l := 1 / 8)
    (by norm_num at hL ⊢; exact hL) (by norm_num) (by norm_num)
  have hbend : ∀ {w : CircleVertex m f S Q a₀ b₀} (hw : w.IsGood L) (hw' : w.IsGood N),
      ∃ g, IsBendHom hB hQ' hR' hw' v' g := fun hw _ =>
    (hw.shrunk hM).exists_isBendHom hQ hR H hB hQ' hR' hN _ v'
  obtain ⟨u, hu⟩ := v.exists_isGood hQ hR H hL₀
  obtain ⟨g, hg⟩ := hbend hu (hu.shrunk hL)
  have := hg.isIso
  refine ⟨vertexIso hQ hR v u ≪≫ asIso g, fun w hw hw' => ?_, fun g' hg' => ?_⟩
  · obtain ⟨g₁, hg₁⟩ := hbend hw hw'
    have e := hw.hasCommonBend hQ hR H hB hQ' hR' hS' H' hL hu hw' _ g₁ g hg₁ hg
    rw [Iso.trans_hom, asIso_hom, ← Category.assoc, vertexIso_comp, e]
    exact hg₁
  · have e := hu.hasCommonBend hQ hR H hB hQ' hR' hS' H' hL hu _ _ _ g (hg' u hu (hu.shrunk hL)) hg
    rw [vertexIso_self] at e
    rw [Iso.trans_hom, asIso_hom, show g = _ from (Category.id_comp g).symm.trans e,
      ← Category.assoc, vertexIso_comp, vertexIso_self]
    exact (Category.id_comp g').symm

end FurtherProofs.FloerNaturality
