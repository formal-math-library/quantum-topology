/-
The placements of the dual handlebody in the proofs are official chain-mail links.
-/
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Links2.Proofs.ChainMail.Height
import Canon.Lemmas.Links2.Proofs.Knot.TubeFramings
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Placement

/-!
# Placements of the dual handlebody

In the proofs the dual handlebody of a triangulated 3-manifold is placed in space along a framed
link.  Officially a chain-mail link is the image of the attaching curves and the meridians under an
embedding of the handlebody, with bands parallel to its surface.  A placement is such an embedding
of the part below the height `2 / 3` that keeps the orientation and has tubes whose lower half
planes are the parts below the surfaces of the curves.

## Main results

* `Published2.Links.ChainMail.nonempty_placement_iff`: the official embeddings that are placements.
* `Published2.Links.ChainMail.isChainMail`: a placement gives an official chain-mail link.
-/

open Canon.ChainMail Published2.ChainMail Published2.Links.OpenTubeFamily
  Published2.Pseudomanifold Set
open scoped Manifold

noncomputable section

namespace Published2.Links.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] (T : Canon.OrientedSingularManifold V)

/-- The ordered simplices of the proofs are the faces of the complex. -/
def faceEquiv (k : ℕ) :
    T.Simplex k ≃ {s ∈ T.toAbstractSimplicialComplex.faces | s.card = k + 1} :=
  Equiv.ofBijective (fun s => ⟨s.vertices, s.2.2, s.card_vertices⟩)
    ⟨fun _ _ h => Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      (congrArg Subtype.val h), fun s =>
      (T.toOrderedSimplicialComplex.exists_simplex s.2.1 s.2.2).imp fun _ h => Subtype.ext h⟩

/-- The edges and the triangles. -/
abbrev CurveIndex : Type :=
  {e ∈ T.toAbstractSimplicialComplex.faces | e.card = 2} ⊕
    {f ∈ T.toAbstractSimplicialComplex.faces | f.card = 3}

/-- The attaching curves of the edges and the meridians of the triangles. -/
def curve : CurveIndex T → Set T.toAbstractSimplicialComplex.stdRealization :=
  Sum.elim (fun e => attachingCurve T.toAbstractSimplicialComplex e)
    fun f => meridian T.toAbstractSimplicialComplex f

/-- The indices of the rings. -/
def ringEquiv : T.Simplex 1 ⊕ T.Simplex 2 ≃ CurveIndex T :=
  (faceEquiv T 1).sumCongr (faceEquiv T 2)

/-- The rings of the proofs are the official curves. -/
theorem ring_eq (c : T.Simplex 1 ⊕ T.Simplex 2) : ring T c = curve T (ringEquiv T c) := by
  rcases c with e | s
  exacts [edgeRing_eq e, triangleRing_eq s]

/-- The height of the surface on which the curve with a given index lies. -/
def level : CurveIndex T → ℝ :=
  Sum.elim (fun _ => 1 / 2) fun _ => 3 / 5

/-- The heights of the rings. -/
theorem ringHeight_eq (c : T.Simplex 1 ⊕ T.Simplex 2) :
    ringHeight T c = level T (ringEquiv T c) := by
  rcases c with e | s <;> rfl

/-- The rings lie below the height `2 / 3`. -/
theorem ringHeight_le (c : T.Simplex 1 ⊕ T.Simplex 2) : ringHeight T c ≤ 3 / 5 := by
  rcases c with e | s
  · show (1 / 2 : ℝ) ≤ 3 / 5
    norm_num
  · exact le_rfl

/-- The curves lie on the surfaces of these heights. -/
theorem height_eq_level {i} {x : T.toAbstractSimplicialComplex.stdRealization}
    (hx : x ∈ curve T i) : height T.toAbstractSimplicialComplex x = level T i := by
  rcases i with e | s
  exacts [hx.2, hx.2]

/-- The part below the height `2 / 3`. -/
abbrev Handlebody : Type :=
  {x // height T.toAbstractSimplicialComplex x ≤ 2 / 3}

variable [Nontrivial V]

/-- The dual handlebody in the proofs is the part below the height `2 / 3`. -/
def handlebodyEquiv : lowSet T (2 / 3) ≃ₜ Handlebody T :=
  Homeomorph.setCongr (Set.ext (mem_lowSet_iff (by norm_num)))

/-- The inner simplex of a tetrahedron in the dual handlebody. -/
def innerSimplex (t : T.Simplex 3) : C(stdSimplex ℝ (Fin 4), Handlebody T) :=
  ⟨fun u => handlebodyEquiv T ⟨tetSimplex t u, tetSimplex_mem_lowSet t u⟩,
    (handlebodyEquiv T).continuous.comp ((tetSimplex t).continuous.subtype_mk _)⟩

/-- The framed link `L` is the image of the attaching curves and the meridians under the embedding
`h` of the part below the height `c`, the curve with index `i` giving the component `σ i`, with
bands in the tube `τ`. -/
def IsImage {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : ℝ)
    (h : {x // height T.toAbstractSimplicialComplex x ≤ c} → EuclideanSpace ℝ (Fin 3))
    (σ : CurveIndex T ≃ Fin n) (τ : Knot.Tube L.toLink) : Prop :=
  Topology.IsEmbedding h ∧ ∀ i,
    (∀ x ∈ curve T i, height T.toAbstractSimplicialComplex x < c) ∧
    range (L.toLink (σ i)) = h '' {x | x.1 ∈ curve T i} ∧
    (∀ t, ∀ r ∈ Icc (0 : ℝ) 1, τ (σ i) (t, r) ∈ h '' {x | ∃ y ∈ curve T i,
      height T.toAbstractSimplicialComplex x = height T.toAbstractSimplicialComplex y}) ∧
    (τ.corePair (σ i)).linkingNumber 0 1 = L.framing (σ i)

omit [Nontrivial V] in
/-- A singular manifold has no boundary. -/
theorem interiorSimplices_eq :
    interiorSimplices T.toPreAbstractSimplicialComplex 3 = T.toAbstractSimplicialComplex.faces := by
  refine Subset.antisymm (fun s hs => hs.1) fun s hs => ⟨hs, fun ⟨_, t, ht, _, h3, u, _, hu⟩ => ?_⟩
  obtain ⟨v, w, hvw, hl⟩ := ncard_eq_two.1 (T.isSingularManifold.triangle_link t ht h3)
  have hv : v ∈ Canon.SimplicialComplex.linkVertices T.toAbstractSimplicialComplex t :=
    hl ▸ mem_insert v {w}
  have hw : w ∈ Canon.SimplicialComplex.linkVertices T.toAbstractSimplicialComplex t :=
    hl ▸ mem_insert_of_mem v rfl
  have h : insert v t = insert w t :=
    (hu _ ⟨hv.2, Finset.subset_insert v t, by rw [Finset.card_insert_of_notMem hv.1, h3]⟩).trans
      (hu _ ⟨hw.2, Finset.subset_insert w t, by rw [Finset.card_insert_of_notMem hw.1, h3]⟩).symm
  exact (Finset.mem_insert.1 (h ▸ Finset.mem_insert_self v t)).elim hvw hv.1

omit [Nontrivial V] in
/-- The official chain-mail links are the images of the attaching curves and the meridians. -/
theorem isChainMail_iff {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    IsChainMail T.toAbstractSimplicialComplex L ↔ ∃ c h σ τ, IsImage T L c h σ τ := by
  rw [IsChainMail, interiorSimplices_eq]
  rfl

variable {T} {L : Canon.SpatialFramedLink} {n : ℕ}

/-- The image of a part of the dual handlebody in the proofs and officially. -/
theorem image_handlebodyEquiv {Y : Type*} (f : lowSet T (2 / 3) → Y) (S : Set (Space T)) :
    (fun x => f ((handlebodyEquiv T).symm x)) '' {x | x.1 ∈ S} = f '' {x | x.1 ∈ S} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(handlebodyEquiv T).symm x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨handlebodyEquiv T x, hx, rfl⟩

/-- The linking number of a component with its parallel does not change in the sphere. -/
theorem linkingNumber_corePair_eq {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (τ : Knot.Tube K) (i : Fin n) : (τ.corePair i).linkingNumber 0 1 =
      (τ.toSphere.corePair i).sphereLinkingNumber 0 1 := by
  have h : τ.toSphere.corePair i = (τ.corePair i).toSphere := Knot.Link.ext fun _ _ => rfl
  rw [h, Knot.Link.sphereLinkingNumber_toSphere]

/-- An embedding of the dual handlebody in space keeps the orientation of every tetrahedron. -/
def KeepsOrientation (h : C(Handlebody T, EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ t : T.Simplex 3, Canon.HasLocalOrientationClass (n := 3) (Canon.standardOrientation 3)
    (h (innerSimplex T t Canon.SimplexSphere.barycentre))
    ((T.sign t : ℤ) • Canon.SingularSimplex.toChain (h.comp (innerSimplex T t)))

/-- Each tube round the image of a curve stays near the image of the surface of that curve, and its
lower half planes are the part below this surface. -/
def IsAdapted (h : Handlebody T → EuclideanSpace ℝ (Fin 3)) (σ : CurveIndex T ≃ Fin n)
    (τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i p, τ (σ i) p ∈ h '' {x | |height T.toAbstractSimplicialComplex x - level T i| ≤ 1 / 25} ∧
    ∀ x, h x = τ (σ i) p →
      (height T.toAbstractSimplicialComplex x ≤ level T i ↔ p.2.im ≤ 0) ∧
      (level T i ≤ height T.toAbstractSimplicialComplex x ↔ 0 ≤ p.2.im)

/-- **Placements of the dual handlebody.**  For every triangulated oriented singular 3-manifold with
more than one vertex and every framed link `L` of `ℝ³`, its components numbered by `e`: the dual
handlebody has a placement along `L` in the sense of the proofs exactly when an embedding of the
part below the height `2 / 3` makes `L` an official chain-mail link, keeps the orientation and is
adapted to the tubes round the components. -/
theorem nonempty_placement_iff (e : Fin n ≃ Fin L.numComponents) : Nonempty (Placement T L) ↔
    ∃ (h : C(Handlebody T, EuclideanSpace ℝ (Fin 3))) (σ : CurveIndex T ≃ Fin n)
      (τ : Knot.Tube (Knot.IntFramedLink.ofPeriodOne L e).toLink),
      IsImage T (Knot.IntFramedLink.ofPeriodOne L e) (2 / 3) h σ τ ∧ KeepsOrientation h ∧
      IsAdapted h σ τ := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨τ, hτ, hf⟩ := (hasTubeFramings_iff e).1 P.hasTubeFramings
    let h := P.map.comp ⟨_, (handlebodyEquiv T).symm.continuous⟩
    have hh : Topology.IsEmbedding h :=
      P.isClosedEmbedding.isEmbedding.comp (handlebodyEquiv T).symm.isEmbedding
    have hcomp : ∀ c, e ((P.comp.trans e.symm) c) = P.comp c := fun c => e.apply_symm_apply _
    have htube : ∀ c p, τ ((P.comp.trans e.symm) c) p =
        P.tube (P.comp c) ((2 * Real.pi)⁻¹ * p.1, p.2) := fun c p => by
      rw [← hcomp, hτ, mul_inv_cancel_left₀ (by positivity)]
    have hadapted : ∀ c p, τ ((P.comp.trans e.symm) c) p ∈
          h '' {x | |height T.toAbstractSimplicialComplex x - ringHeight T c| ≤ 1 / 25} ∧
        ∀ x, h x = τ ((P.comp.trans e.symm) c) p →
          (height T.toAbstractSimplicialComplex x ≤ ringHeight T c ↔ p.2.im ≤ 0) ∧
          (ringHeight T c ≤ height T.toAbstractSimplicialComplex x ↔ 0 ≤ p.2.im) := fun c p => by
      have hc := ringHeight_le T c
      rw [htube]
      constructor
      · obtain ⟨x, ⟨h1, h2⟩, hx⟩ := P.tube_height c (mem_range_self ((2 * Real.pi)⁻¹ * p.1, p.2))
        have h : |height T.toAbstractSimplicialComplex x.1 - ringHeight T c| ≤ 1 / 25 :=
          abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((mem_lowSet_iff (by linarith) x.1).1 h1),
            sub_le_comm.1 ((mem_highSet_iff (by linarith) x.1).1 h2)⟩
        exact ⟨handlebodyEquiv T x, h, hx⟩
      · intro x hx
        exact ⟨(mem_lowSet_iff (by linarith) x.1).symm.trans
            (P.mem_lowSet_iff c ((2 * Real.pi)⁻¹ * p.1, p.2) ((handlebodyEquiv T).symm x) hx),
          (mem_highSet_iff (by linarith) x.1).symm.trans
            (P.mem_highSet_iff c ((2 * Real.pi)⁻¹ * p.1, p.2) ((handlebodyEquiv T).symm x) hx)⟩
    refine ⟨h, (ringEquiv T).symm.trans (P.comp.trans e.symm), τ, ⟨hh, fun i => ?_⟩,
      fun t => P.oriented t, fun i p => ?_⟩
    · obtain ⟨c, rfl⟩ := (ringEquiv T).surjective i
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      have hrange : range ((Knot.IntFramedLink.ofPeriodOne L e).toLink ((P.comp.trans e.symm) c)) =
          h '' {x | x.1 ∈ curve T (ringEquiv T c)} := by
        refine Eq.trans ?_ ((P.range_curve c).trans ?_)
        · rw [← hcomp]
          exact (mul_left_surjective₀ (by positivity)).range_comp (L.curve _)
        · rw [← ring_eq]
          exact (image_handlebodyEquiv (T := T) P.map (ring T c)).symm
      refine ⟨fun x hx => ?_, hrange, fun t r _ => ?_, ?_⟩
      · rw [height_eq_level T hx, ← ringHeight_eq]
        linarith [ringHeight_le T c]
      · obtain ⟨y, hy, -⟩ := hrange ▸ mem_range_self (f := (Knot.IntFramedLink.ofPeriodOne L
          e).toLink ((P.comp.trans e.symm) c)) 0
        obtain ⟨⟨x, -, hx⟩, h2⟩ := hadapted c (t, r)
        refine ⟨x, ⟨y, hy, ?_⟩, hx⟩
        rw [height_eq_level T hy, ← ringHeight_eq]
        exact le_antisymm ((h2 x hx).1.2 (by simp)) ((h2 x hx).2.2 (by simp))
      · exact (linkingNumber_corePair_eq τ _).trans (hf _)
    · obtain ⟨c, rfl⟩ := (ringEquiv T).surjective i
      rw [← ringHeight_eq]
      simpa using hadapted c p
  · rintro ⟨h, σ, τ, H, ho, ha⟩
    have htube : ∀ c p, (tubeEquiv L.toLink e τ).1 (e (σ (ringEquiv T c))) p =
        τ (σ (ringEquiv T c)) (2 * Real.pi * p.1, p.2) := fun c p => tubeEquiv_apply _ _ _ _ _ _
    exact ⟨{
      map := h.comp ⟨handlebodyEquiv T, (handlebodyEquiv T).continuous⟩
      injective := H.1.injective.comp (handlebodyEquiv T).injective
      oriented := ho
      comp := (ringEquiv T).trans (σ.trans e)
      range_curve := fun c => by
        refine Eq.trans ?_ ((H.2 (ringEquiv T c)).2.1.trans ?_)
        · exact ((mul_left_surjective₀ (by positivity)).range_comp (L.curve _)).symm
        · rw [← ring_eq]
          exact image_handlebodyEquiv (T := T) (fun x => h (handlebodyEquiv T x)) (ring T c)
      tube := (tubeEquiv L.toLink e τ).1
      hasTubeFramings := (hasTubeFramings_iff e).2 ⟨τ, fun i t w => tubeEquiv_apply _ _ _ _ _ _,
        fun i => by
          obtain ⟨i, rfl⟩ := σ.surjective i
          exact (linkingNumber_corePair_eq τ _).symm.trans (H.2 i).2.2.2⟩
      tube_height := fun c => by
        have hc := ringHeight_le T c
        rintro _ ⟨p, rfl⟩
        obtain ⟨x, hx, hxp⟩ := (ha (ringEquiv T c) (2 * Real.pi * p.1, p.2)).1
        have h1 := abs_sub_le_iff.1 (mem_ofPred_eq ▸ hx)
        rw [← ringHeight_eq] at h1
        exact ⟨(handlebodyEquiv T).symm x, ⟨(mem_lowSet_iff (by linarith) x.1).2 (by linarith),
          (mem_highSet_iff (by linarith) x.1).2 (by linarith)⟩, hxp.trans (htube c p).symm⟩
      mem_lowSet_iff := fun c p x hx => by
        have hc := ringHeight_le T c
        rw [mem_lowSet_iff (by linarith), ringHeight_eq]
        exact ((ha (ringEquiv T c) _).2 _ (hx.trans (htube c p))).1
      mem_highSet_iff := fun c p x hx => by
        have hc := ringHeight_le T c
        rw [mem_highSet_iff (by linarith), ringHeight_eq]
        exact ((ha (ringEquiv T c) _).2 _ (hx.trans (htube c p))).2 }⟩

/-- **Placements give chain-mail links.**  A framed link along which the dual handlebody of a
triangulation has a placement in the sense of the proofs is an official chain-mail link of this
triangulation. -/
theorem isChainMail (P : Placement T L) (e : Fin n ≃ Fin L.numComponents) :
    IsChainMail T.toAbstractSimplicialComplex (Knot.IntFramedLink.ofPeriodOne L e) := by
  obtain ⟨h, σ, τ, H, -⟩ := (nonempty_placement_iff e).1 ⟨P⟩
  exact (isChainMail_iff T).2 ⟨_, h, σ, τ, H⟩

end Published2.Links.ChainMail
