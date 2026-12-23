/-
The marks of a part of a closed manifold next to the tori at its boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.FreeTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.MirrorModels
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SeamMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.UnionCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.UnionSeam

/-!
# The marks next to the tori at the boundary

A part of a closed three-manifold is cut along tori.  At a component of its boundary there are marks
that are visible in this component.  If such a mark is beside a torus at the vertex of the component
in one closed manifold with this part, then it is the mark next to this torus.

## Main results

* `UniversalPairing.IsTorusSide.nearMark_eq_of_isBeside`: the mark next to a torus at the boundary.
* `UniversalPairing.IsTorusSide.nearMark_eq_of_isFibre`: classes in the group of the torus that are
  visible in the boundary.
-/

open Set Function MulAction BordismB FieldTheoryResults.UniversalPairing
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

section Vertices

variable {G Γ V U Q N D : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]
  [MulAction G D] [MulAction Γ N] {f : G →* Γ} {T : SimpleGraph V} {R : SimpleGraph U}
  {u : V → V → U} {r : V → Q} {κ : U → Q}

namespace IsSeamMap

variable {S : SimpleGraph N} {o : N} {ε : D → N} {τ : D → V} (hS : IsSeamMap f T r S o ε τ)
include hS

/-- The vertices of the components of the boundary are equivariant. -/
theorem smul_vertex (h : IsSideMap f T R u r κ) (hT : IsTorusTree G T) (hR : IsTorusTree Γ R)
    {a b : V} (hab : T.Adj a b) (x : G) (e : D) : τ (x • e) = x • τ e := by
  obtain ⟨c, hc⟩ : ∃ c, T.Adj (τ e) c := by
    by_cases hea : τ e = a
    · exact ⟨b, hea ▸ hab⟩
    · obtain ⟨c, hc, -⟩ := hT.exists_adj hea
      exact ⟨c, hc⟩
  refine h.region_injective hR.isTree hT.isTree ((hS.region_eq (hS.smul_edge x e)).trans ?_)
  exact (h.region_smul (fun x _ _ => hT.smul_adj x) hc x).symm

/-- The group of a component of the boundary keeps the vertex of the part and its neighbour. -/
theorem map_stabilizer_edge (e : D) : (stabilizer G e).map f = stabilizer Γ (o, ε e) := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact Prod.ext (hS.smul_eq g) (hS.map_mem_stabilizer.2 hg)
  · intro hx
    obtain ⟨g, rfl⟩ := hS.range_eq.ge (congrArg Prod.fst hx)
    exact ⟨g, hS.map_mem_stabilizer.1 (congrArg Prod.snd hx), rfl⟩

end IsSeamMap

end Vertices

/-- The visible footprints of the marks of a closed manifold are marks of its part. -/
theorem IsPart.footprint_mem {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
    {a : ∀ x, (A x).carrier} {x : Bool} {X : ClosedOrientedManifold 3}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i)
    (m : Mark (FundamentalGroup X.carrier (i (a x))))
    (hm : (m.footprint (FundamentalGroup.map i (a x))).IsVisible) :
    m.footprint (FundamentalGroup.map i (a x)) ∈ sideMarks a x :=
  ⟨hm, X, i, hi, m, rfl⟩

namespace IsTorusSide

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
  [∀ x, ConnectedSpace (A x).carrier] [Nonempty S.carrier] {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} (hA : MarksAgree A)
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
  {x : Bool} {C : TwoSidedCut (A x).carrier} (h : IsTorusSide C (g x))
  {a' b' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier} {X : ClosedOrientedManifold 3}
  {i j : (A x).carrier → X.carrier} {h₀ : (A x).IsUnionAlong (A x) a' b' X i j}
  [ConnectedSpace X.carrier] {U Q : Type}
  [MulAction (FundamentalGroup X.carrier (unionLeft h₀ (a x))) U]
  [MulAction (FundamentalGroup X.carrier (unionLeft h₀ (a x))) Q]
  {ν : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → sideMarks a x}
  {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}
  {R : SimpleGraph U} {u r} {κ : U → Q}
  (hT : IsSideTree (FundamentalGroup.map (unionLeft h₀) (a x)) (h.edgeMarks ν near torus)
    (range Sum.inr) R u r κ)
  {τ : Piece (a x) (range (boundaryInclusion (A x))) →
    Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}
  (hS : IsSeamMap (FundamentalGroup.map (unionLeft h₀) (a x)) h.tree r
    (seamGraph (range (unionLeft h₀)) (range (unionRight h₀)) (unionLeft h₀ (a x)))
    (leftVertex h₀ (a x)) (edgeLeft h₀ (.refl _)) τ)
  (hτ : ∀ {y} (hy : y ∈ range (boundaryInclusion (A x))) (γ : Path (a x) y),
    τ (Piece.of hy (qmk γ)) = boundaryVertex (h.range_subset_compl hy) γ)
  (w : sideMarks a x) {l : ConnectedComponents S.carrier}
  {c : FundamentalGroup (A x).carrier (a x)} (z : seamMarks g l)
  {d : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier))}
  (hc : c • h.vertex l = d.1)
include hT hS hτ hc

/-- **The mark next to a torus at the boundary** is the one that is visible in the boundary, if this
mark is beside the torus in some closed manifold. -/
theorem nearMark_eq_of_isBeside (hd : h.tree.Adj d.1 d.2) {X' : ClosedOrientedManifold 3}
    {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i')
    (hb : (sideMark hA hi (c • seamMark g hA hinj x l z)).IsBeside
      ((stabilizer (FundamentalGroup (A x).carrier (a x)) d).map
        (FundamentalGroup.map i' (a x)))) :
    nearMark (FundamentalGroup.map (unionLeft h₀) (a x)) R u d w =
      c • seamMark g hA hinj x l z := by
  let f := FundamentalGroup.map (unionLeft h₀) (a x)
  -- the component of the boundary, and the mark there
  let e₀ : Piece (a x) (range (boundaryInclusion (A x))) :=
    Piece.of (mem_range_self _) (qmk (g x l))
  let m₀ := sideMark hA (isPart_left h₀) (seamMark g hA hinj x l z)
  have hm₀ : m₀.footprint f = (seamMark g hA hinj x l z).1 := footprint_sideMark hA _ _
  have hm : (m₀.map (MulAut.conj (f c))).footprint f = (c • seamMark g hA hinj x l z).1 :=
    (Mark.footprint_map_conj f c m₀).trans (congrArg (c • ·) hm₀)
  have he : τ (c • e₀) = d.1 := by
    rw [hS.smul_vertex hT.isSideMap h.isTorusTree hT.isTorusTree hd, hτ]
    exact hc
  have hv : m₀.IsVisibleIn ((stabilizer (FundamentalGroup (A x).carrier (a x)) e₀).map f) := by
    have h1 : stabilizer (FundamentalGroup (A x).carrier (a x)) e₀ =
        (peripheral (boundaryInclusion (A x)) (g x l)).range :=
      stabilizer_of_range (A x).isBoundary_boundaryMap.2.1 _ _
    have h2 : Injective (f.comp (peripheral (boundaryInclusion (A x)) (g x l))) :=
      (hA.injective_map (isPart_left h₀) _).comp ((peripheral_injective_iff _ _).2 (hinj x _))
    rw [h1, ← MonoidHom.range_comp]
    refine (Mark.isVisible_footprint_iff h2).1 ?_
    rw [Mark.footprint_comp, hm₀, comap_seamMark]
    exact z.2.1
  have hd' : d.1 ∈ boundaryVertices (FundamentalGroup (A x).carrier (a x)) h.vertex := ⟨l, c, hc⟩
  refine Subtype.ext ?_
  rw [hT.coe_nearMark (isPart_left h₀).footprint_mem w hd (.inr hd'), ← hm]
  refine hT.nearFootprint_eq_of_isBeside hS (exists_mirrorModel h₀ (hinj x)) (fun e q hq => ?_)
    (fun _ => h.isCuspVertex) ?_ ?_ ?_ ?_ hd hd' he (hA.injective_map hi _)
      ((footprint_sideMark hA hi _).trans hm.symm) hb ?_
  · exact (hS.smul_vertex hT.isSideMap h.isTorusTree hT.isTorusTree hd q e).symm.trans
      (congrArg τ hq)
  · rintro (v | v) ⟨-, hv⟩
    · obtain ⟨y, hy, q, rfl⟩ := v.exists_of
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      obtain ⟨p, q, hp, hq, hpq⟩ := h.exists_loops hy
      obtain ⟨p, q, hp, hq, hpq⟩ := exists_not_commute_of_loops hy hp hq hpq γ
      exact ⟨p, q, congrArg Sum.inl hp, congrArg Sum.inl hq, hpq⟩
    · exact (hv ⟨v, rfl⟩).elim
  · rintro _ ⟨b, rfl⟩ p hp q hq
    exact h.commute_of_leaf (Sum.inr_injective hp) (Sum.inr_injective hq)
  · rintro _ ⟨b, rfl⟩ p q hp hq
    exact (torusTree_adj_inr.1 hq).trans (torusTree_adj_inr.1 hp).symm
  · intro e e' he he'
    obtain ⟨y, hy, q, rfl⟩ := e.exists_of
    obtain ⟨y', hy', q', rfl⟩ := e'.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective q'
    rw [hτ] at he he'
    rw [hτ] at he'
    have key {y} (hy : y ∈ range (boundaryInclusion (A x))) (γ : Path (a x) y)
        (hγ : boundaryVertex (h.range_subset_compl hy) γ ∈ range Sum.inr) :
        ∃ hy' : y ∈ torusBoundary (A x).carrier,
          boundaryVertex (h.range_subset_compl hy) γ = .inr (Piece.of hy' (qmk γ)) := by
      by_cases hy' : y ∈ torusBoundary (A x).carrier
      · exact ⟨hy', boundaryVertex_of_mem _ hy' γ⟩
      · rw [boundaryVertex_of_notMem _ hy'] at hγ
        simp at hγ
    obtain ⟨h1, h2⟩ := key hy γ he
    obtain ⟨h3, h4⟩ := key hy' γ' (he' ▸ he)
    rw [h2, h4] at he'
    exact congrArg (Piece.ofSubset fun y hy => (range_boundaryMap (A x)).superset hy.1)
      (Sum.inr_injective he')
  · rw [hS.map_stabilizer_edge] at hv ⊢
    rw [hS.smul_edge, ← hS.smul_eq c]
    exact hv.smul (f c)

/-- **A fibre class in the group of a torus**, or the torus itself, is not visible in the boundary,
unless it is the mark next to the torus. -/
theorem nearMark_eq_of_isFibre (hd : h.tree.Adj d.1 d.2) {v : sideMarks a x}
    (hv : (∃ y ∈ stabilizer (FundamentalGroup (A x).carrier (a x)) d, v.1.IsFibre y) ∨
      v.1 = torusFootprint d) (hvz : v = c • seamMark g hA hinj x l z) :
    nearMark (FundamentalGroup.map (unionLeft h₀) (a x)) R u d w = v := by
  subst hvz
  refine h.nearMark_eq_of_isBeside hA hinj hT hS hτ w z hc hd (isPart_left h₀)
    (.inr (Mark.isAt_map ?_ ((footprint_sideMark hA (isPart_left h₀) _).symm ▸ hv)))
  rw [← hT.isSideMap.stabilizer_inf_eq hd]
  exact hT.isTorusTree.isFlat hT.mem_or hT.not_isKleinVertex_of_adj (hT.isSideMap.adj hd)

end IsTorusSide

end UniversalPairing
