/-
The marks next to the tori at the boundary of a part are seen in this boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.BoundaryMarks

/-!
# Marks at the boundary are seen there

A part of a closed three-manifold is cut along tori, and some of these tori bound the pieces at the
boundary of the part.  Next to such a torus, on the side of the boundary, there is a piece of the
closed manifold that crosses the boundary.  So its mark is visible in a component of the boundary at
the same piece.

## Main results

* `UniversalPairing.IsSideTree.exists_isVisibleIn`: the mark next to an outer torus is visible in
  the boundary.
* `UniversalPairing.exists_smul_seamMark`: marks that are visible in the boundary.
* `UniversalPairing.IsTorusSide.exists_nearMark_eq`: the marks next to the tori at the boundary.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)

noncomputable section

namespace UniversalPairing

section Tree

variable {G Γ V U Q W N D : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U]
  [MulAction Γ Q] [MulAction Γ N] [MulAction G D] {f : G →* Γ} {E : EdgeMarks V W} {L : Set V}
  {R : SimpleGraph U} {u : V → V → U} {r : V → Q} {κ : U → Q} {S : SimpleGraph N} {o : N}
  {ε : D → N} {τ : D → V}

/-- **The mark next to an outer torus is visible in the boundary**, in a component at the vertex of
the torus. -/
theorem IsSideTree.exists_isVisibleIn (h : IsSideTree f E L R u r κ)
    (hS : IsSeamMap f E.tree r S o ε τ) {d : V × V} (hd : E.tree.Adj d.1 d.2) (ho : d.1 ∈ E.outer)
    {e : D} (he : τ e = d.1)
    (hL : d.1 ∈ L → stabilizer G d.1 ≤ stabilizer G e ∧
      ∀ x ∈ stabilizer G d.1, ∀ y ∈ stabilizer G d.1, Commute x y)
    (hL' : d.1 ∉ L → IsCuspVertex G E.tree d.1 ∧ (∃ k : Γ, k • ε e = ε e ∧ k • o ≠ o) ∧
      ∃ x y : G, x • d.1 = d.1 ∧ y • d.1 = d.1 ∧ ¬ Commute x y) :
    ∃ e, τ e = d.1 ∧ ∃ m : Mark Γ, m.footprint f = nearFootprint f R u d ∧
      m.IsVisibleIn ((stabilizer G e).map f) := by
  obtain ⟨a, b⟩ := d
  have hR := h.isTorusTree
  have hT := h.isTorusTree_part
  have hs := h.isSideMap
  by_cases haL : a ∈ L
  · obtain ⟨hea, hcomm⟩ := hL haL
    obtain ⟨m, -, hm⟩ := h.exists_footprint_eq hd (.inr ho)
    have hcol : (nearFootprint f R u (a, b)).colour = m.colour := hm ▸ Mark.colour_toFootprint m
    refine ⟨e, he, m, hm, ?_⟩
    cases m with
    | fibre c hc =>
      obtain ⟨x, hx, -, hxc⟩ := hs.exists_mem_of_colour_eq_zero hd hcol
      rw [stabilizer_prod] at hx
      exact .inl ⟨f x, ⟨x, hea hx.1, rfl⟩, (hm ▸ hxc :)⟩
    | rigid K hK =>
      obtain ⟨h1, x, y, hx, hy, hxy⟩ := h.solid hd hcol
      exact (hxy (hcomm x (h1 x hx) y (h1 y hy))).elim
    | torus A hA =>
      obtain ⟨-, h1, -⟩ := h.leaf (d := (a, b)) (e := (b, a))
        ⟨hd, hd.symm, .inr ho, (h.mem_of_adj hd haL).1, hd.ne, .inl rfl⟩ hcol
      obtain ⟨x, hx1, hx, -⟩ := hT.exists_mk_ne hd (.mk 1)
      have hxA : f x ∈ A := (congrArg Footprint.keeper (hm.trans h1)).ge (Prod.ext hx.1 hx.2)
      exact fun h0 => hx1 (hS.injective ((Subgroup.mem_bot.1 (h0.le ⟨hxA, x, hea hx.1, rfl⟩)).trans
        (map_one f).symm))
  · obtain ⟨hc, ⟨k, hk, hko⟩, x, y, hx, hy, hxy⟩ := hL' haL
    obtain ⟨m, hm, h1, h2⟩ := h.exists_isEndFootprint hd ⟨.inr ho, haL⟩
    cases m with
    | fibre c hc' =>
      obtain ⟨t, ht, rfl⟩ := id hm
      obtain ⟨e, he, hto, hte⟩ := hS.exists_smul_eq_of_isSeifertVertex hs hT hR hd hc ht
      obtain ⟨x, rfl⟩ := hS.range_eq.ge hto
      exact ⟨e, he, _, h2.symm, .inl ⟨f x, ⟨x, hS.injective_edge ((hS.smul_edge x e).trans hte),
        rfl⟩, rfl⟩⟩
    | rigid K hK =>
      obtain ⟨hl, rfl⟩ := id hm
      obtain ⟨e, he, g, k, hg, hk, hge, hke, hgk⟩ := hS.exists_not_commute_of_isLatticeVertex hs
        hT hR hd h.mem_or h.not_isKleinVertex_of_adj hc hl he hk hko hx hy hxy
      obtain ⟨x, rfl⟩ := hS.range_eq.ge hge.1
      obtain ⟨y, rfl⟩ := hS.range_eq.ge hke.1
      exact ⟨e, he, _, h2.symm, f x, ⟨hg, x, hS.injective_edge ((hS.smul_edge x e).trans hge.2),
        rfl⟩, f y, ⟨hk, y, hS.injective_edge ((hS.smul_edge y e).trans hke.2), rfl⟩, hgk⟩
    | torus => exact hm.elim

end Tree

section Group

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}

/-- **The group of a component of the boundary** is smaller than that of the manifold, if there are
tori. -/
theorem IsTorusSide.exists_smul_ne [ConnectedSpace A.carrier] [Nonempty S.carrier]
    (h : IsTorusSide C g) {v w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hvw : h.tree.Adj v w) (e : Piece a (range (boundaryInclusion A))) :
    ∃ x : FundamentalGroup A.carrier a, x • e ≠ e := by
  by_contra! hall
  have hr : range (boundaryInclusion A) = manifoldBoundary 3 A.carrier := range_boundaryMap A
  obtain ⟨y, hy, q, rfl⟩ := e.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hall' (x : FundamentalGroup A.carrier a) : x • Piece.of (hr.subset hy) (qmk γ) =
      Piece.of (hr.subset hy) (qmk γ) :=
    (Piece.ofSubset_smul hr.subset x _).symm.trans (congrArg _ (hall x))
  obtain ⟨e⟩ := h.isTorusTree.edge hvw
  have hy' : y ∈ torusBoundary A.carrier := mem_torusBoundary_of_range_le
    isOrientableManifold_carrier h.isPi1Injective (hr.subset hy) γ
    (f := (Subgroup.subtype _).comp e.symm.toMonoidHom)
    ((Subgroup.subtype_injective _).comp e.symm.injective) fun x _ => hall' x
  have key (x : FundamentalGroup A.carrier a) : x • Piece.of hy' (qmk γ) = Piece.of hy' (qmk γ) :=
    (stabilizer_of_torusBoundary hy' (qmk γ)).ge (hall' x)
  obtain ⟨x, y, hxy⟩ := h.exists_not_commute
  exact hxy (h.commute_of_leaf (key x) (key y))

end Group

section Part

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  (g : ∀ x (k : ConnectedComponents S.carrier), Path (a x) (boundaryInclusion (A x)
    (Quotient.out k))) (hA : MarksAgree A)
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))

/-- The lifted components of the boundary are translates of those at the given arcs. -/
theorem exists_smul_arc_eq {A : SigmaManifold S} {a : A.carrier}
    (g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k)))
    (e : Piece a (range (boundaryInclusion A))) : ∃ (c : FundamentalGroup A.carrier a) (k : _),
      c • Piece.of (mem_range_self _) (qmk (g k)) = e := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  obtain ⟨_, ⟨s, rfl⟩, q, rfl⟩ := e.exists_of
  obtain ⟨η⟩ : Joined (Quotient.out (s : ConnectedComponents S.carrier)) s :=
    (connectedComponent_eq_iff_joined _ _).1 (ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _))
  obtain ⟨c, hc⟩ := exists_smul_of (mem_range_self (f := boundaryInclusion A) _)
    (qmk (g (s : ConnectedComponents S.carrier)))
    (q.trans (qmk (η.symm.map (boundaryInclusion A).continuous)))
  exact ⟨c, s, hc.trans (of_range_trans q η.symm)⟩

/-- **The marks that are seen in the boundary** are those of its components. -/
theorem exists_smul_seamMark {x : Bool} {X : ClosedOrientedManifold 3}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) {t : sideMarks a x}
    {m : Mark (FundamentalGroup X.carrier (i (a x)))}
    (hm : m.footprint (FundamentalGroup.map i (a x)) = t.1)
    {e : Piece (a x) (range (boundaryInclusion (A x)))}
    (hv : m.IsVisibleIn ((stabilizer (FundamentalGroup (A x).carrier (a x)) e).map
      (FundamentalGroup.map i (a x)))) :
    ∃ (c : FundamentalGroup (A x).carrier (a x)) (k : _) (u : seamMarks g k),
      c • Piece.of (mem_range_self _) (qmk (g x k)) = e ∧ c • seamMark g hA hinj x k u = t := by
  obtain ⟨c, k, rfl⟩ := exists_smul_arc_eq (g x) e
  have hφ := (peripheral_injective_iff (boundaryInclusion (A x)) (g x k)).2 (hinj x _)
  let φ : FundamentalGroup S.carrier (Quotient.out k) →* FundamentalGroup (A x).carrier (a x) :=
    (MulAut.conj c).toMonoidHom.comp (peripheral (boundaryInclusion (A x)) (g x k))
  have h1 : ((c⁻¹ • t).1.comap (peripheral (boundaryInclusion (A x)) (g x k))).IsVisible := by
    have h2 : (c⁻¹ • t).1.comap (peripheral (boundaryInclusion (A x)) (g x k)) =
        m.footprint ((FundamentalGroup.map i (a x)).comp φ) := by
      rw [Mark.footprint_comp, hm, ← Footprint.comap_comap]
      exact congrArg _ ((Footprint.smul_def _ _).trans (by rw [inv_inv]))
    refine h2 ▸ (Mark.isVisible_footprint_iff (f := (FundamentalGroup.map i (a x)).comp φ)
      ((hA.injective_map hi _).comp ((MulAut.conj c).injective.comp hφ))).2 ?_
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_of_range
      (A x).isBoundary_boundaryMap.2.1] at hv
    rw [MonoidHom.range_comp, MonoidHom.range_comp]
    exact hv
  let u : seamMarks g k := ⟨_, h1, x, _, (c⁻¹ • t).2, rfl⟩
  refine ⟨c, k, u, rfl, eq_inv_smul_iff.1 (Subtype.ext ?_)⟩
  exact (existsUnique_sideMarks g hA hinj u x).unique
    ⟨(seamMark g hA hinj x k u).2, comap_seamMark g hA hinj x k u⟩ ⟨(c⁻¹ • t).2, rfl⟩

namespace IsTorusSide

variable [∀ x, ConnectedSpace (A x).carrier] [Nonempty S.carrier] {g} {x : Bool}
  {C : TwoSidedCut (A x).carrier} (h : IsTorusSide C (g x))
  {a' b' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier} {X : ClosedOrientedManifold 3}
  {i j : (A x).carrier → X.carrier} {h₀ : (A x).IsUnionAlong (A x) a' b' X i j}
  [ConnectedSpace X.carrier]
  {U Q : Type} [MulAction (FundamentalGroup X.carrier (unionLeft h₀ (a x))) U]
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
include hT hS hτ

/-- **The marks next to the tori at the boundary** are those of components of the boundary at the
same vertices. -/
theorem exists_nearMark_eq (w : sideMarks a x) {k : ConnectedComponents S.carrier}
    {v : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}
    (hv : h.tree.Adj (h.vertex k) v) : ∃ (l : ConnectedComponents S.carrier)
      (c : FundamentalGroup (A x).carrier (a x)) (z : _), c • h.vertex l = h.vertex k ∧
        nearMark (FundamentalGroup.map (unionLeft h₀) (a x)) R u (h.vertex k, v) w =
          c • seamMark g hA hinj x l z := by
  have hk : h.vertex k ∈ boundaryVertices (FundamentalGroup (A x).carrier (a x)) h.vertex :=
    ⟨k, 1, one_smul _ _⟩
  suffices key : ∃ e, τ e = h.vertex k ∧ ∃ m : Mark (FundamentalGroup X.carrier _),
      m.footprint (FundamentalGroup.map (unionLeft h₀) (a x)) =
          nearFootprint _ R u (h.vertex k, v) ∧
        m.IsVisibleIn ((stabilizer (FundamentalGroup (A x).carrier (a x)) e).map _) by
    obtain ⟨e, he, m, hm, hme⟩ := key
    rw [← hT.coe_nearMark (isPart_left h₀).footprint_mem w (d := (h.vertex k, v)) hv
      (.inr hk)] at hm
    obtain ⟨c, l, z, rfl, hz⟩ := exists_smul_seamMark g hA hinj (isPart_left h₀) hm hme
    refine ⟨l, c, z, Eq.trans ?_ he, hz.symm⟩
    rw [hS.smul_vertex hT.isSideMap h.isTorusTree hT.isTorusTree hv, hτ]
  refine hT.exists_isVisibleIn hS (d := (h.vertex k, v)) hv hk
    (e := Piece.of (mem_range_self _) (qmk (g x k))) (hτ _ _) ?_ ?_
  · rintro ⟨b, hb⟩
    by_cases ht : boundaryInclusion (A x) (Quotient.out k) ∈ torusBoundary (A x).carrier
    · have h1 : h.vertex k = .inr (Piece.of ht (qmk (g x k))) := boundaryVertex_of_mem _ ht _
      refine ⟨fun c hc => ?_, fun c hc d hd => ?_⟩
      · rw [h1] at hc
        exact (Piece.ofSubset_smul (fun _ hw => (range_boundaryMap (A x)).superset (And.left hw))
          c _).symm.trans (congrArg _ (Sum.inr_injective hc))
      · rw [h1] at hc hd
        exact h.commute_of_leaf (Sum.inr_injective hc) (Sum.inr_injective hd)
    · exact (Sum.inr_ne_inl (hb.trans (boundaryVertex_of_notMem _ ht (g x k)))).elim
  · intro hv'
    -- an element of the mirror image that is not in the part
    obtain ⟨f', ε', h1, h2, -⟩ := exists_mirrorModel h₀ (hinj x)
      (Piece.of (mem_range_self _) (qmk (g x k)))
    obtain ⟨c, hc⟩ := h.exists_smul_ne hv (Piece.of (mem_range_self _) (qmk (g x k)))
    refine ⟨h.isCuspVertex hk, ⟨f' c, h1.smul_eq c, fun h3 => hc (h1.injective_edge ?_)⟩, ?_⟩
    · rw [h1.smul_edge, h2, h3]
    · rcases hk' : h.vertex k with p | b
      · obtain ⟨c, d, hc, hd, hcd⟩ := h.exists_not_commute_of_piece p
        exact ⟨c, d, congrArg Sum.inl hc, congrArg Sum.inl hd, hcd⟩
      · exact (hv' ⟨b, hk'.symm⟩).elim

end IsTorusSide

end Part

end UniversalPairing
