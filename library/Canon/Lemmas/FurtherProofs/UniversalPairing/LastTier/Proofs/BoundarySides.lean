/-
The marks next to the tori at the boundary of two manifolds correspond.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.MarksKept
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.OuterMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.OuterTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.EnlargedPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.FreeVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.BoundaryEdges

/-!
# Common completions respect the boundary

Two three-manifolds with the same boundary are cut along tori, and next to each torus at the
boundary there is a mark of their unions that is seen on the boundary.  In a common profinite
completion over the components of the boundary the tori at the boundary correspond, and the marks
next to corresponding tori are the same marks of the boundary.

## Main definitions

* `UniversalPairing.IsTorusSide.SeesSeam`: the marks next to the tori at the boundary are seen
  there.

## Main results

* `UniversalPairing.near_eq_seamMark`: marks next to corresponding tori.
* `UniversalPairing.respectsBoundary`: common completions respect the boundary.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing FundamentalGroup
open NormalSurfaces.TorusUniqueness (TopBandFamily)
open Canon (Piece TwoSidedCut)
open LowDimensionalTopology.Chambers

noncomputable section

namespace UniversalPairing

/-- The groups of corresponding points in corresponding subgroups. -/
theorem CarriesStabilizer.map_comap {P X Y V V' H : Type*} [Group P] [Group X] [Group Y] [Group H]
    [MulAction X V] [MulAction Y V'] {i : X →* P} {j : Y →* P} {v : V} {v' : V'} {p : P}
    (h : CarriesStabilizer i j v v' p) (hj : Injective j) {θ : H →* X} {θ' : H →* Y}
    (hθ : ∀ c, j (θ' c) = p * i (θ c) * p⁻¹) (hv : stabilizer X v ≤ θ.range) :
    ((stabilizer X v).comap θ).map θ' = stabilizer Y v' := by
  ext y
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨y, hy, e⟩ := h.exists_right hc
    exact hj ((hθ c).trans e.symm) ▸ hy
  · intro hy
    obtain ⟨x, hx, e⟩ := h.exists_left hy
    obtain ⟨c, rfl⟩ := hv hx
    exact ⟨c, hx, hj ((hθ c).trans e.symm)⟩

variable {S : ClosedOrientedManifold 2}

section Bands

variable {A : SigmaManifold S} {C : TwoSidedCut A.carrier} {F : TopBandFamily A.carrier}
  (hF : IsOuterBands C F) {a : A.carrier}
include hF

/-- The group of a vertex at the boundary is that of a piece at the boundary. -/
theorem IsOuterBands.stabilizer_vertex {ι : Type*} {s : ι → S.carrier}
    {g : ∀ k, Path a (boundaryInclusion A (s k))} (h : IsTorusSide C g) (k : ι) :
    stabilizer (FundamentalGroup A.carrier a) (h.vertex k) = (peripheral
      (inclusionMap (boundaryPart A F)) (s := boundaryPartMap A F (s k)) (g k)).range := by
  have hs := cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem (s k))
  ext c
  exact (hF.mem_pieceArcs_iff hs hs (g k) (g k) c).symm.trans
    (iff_of_eq (congrArg (c ∈ ·) (pieceArcs_self (x := boundaryPartMap A F (s k)) (g k))))

/-- What carries a leaf to a vertex at the boundary is a loop of the torus. -/
theorem IsOuterBands.exists_peripheral_eq
    {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
    (h : IsTorusSide C g) {k l : ConnectedComponents S.carrier} (hk : k ∉ nonTori S)
    {c : FundamentalGroup A.carrier a} (hc : c • h.vertex k = h.vertex l) :
    k = l ∧ ∃ β, c = peripheral (boundaryInclusion A) (g k) β := by
  have hs (k : ConnectedComponents S.carrier) :=
    cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem (Quotient.out k))
  obtain ⟨p, rfl⟩ := (range_arcLoop (x := boundaryPartMap A F (Quotient.out k))
    (y := boundaryPartMap A F (Quotient.out l)) (g k) (g l)).ge
      ((hF.mem_pieceArcs_iff (hs k) (hs l) (g k) (g l) c).2 hc)
  have hout (k : ConnectedComponents S.carrier) : ConnectedComponents.mk (Quotient.out k) = k :=
    Quotient.out_eq k
  obtain ⟨β, rfl⟩ := hF.hasTorusCollars (Quotient.out k) (Quotient.out l) ((hout k).symm ▸ hk) p
  obtain rfl : k = l := (hout k).symm.trans ((ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range β.continuous).subset_connectedComponent ⟨1, β.target⟩
      ⟨0, β.source⟩)).trans (hout l))
  exact ⟨rfl, FundamentalGroup.fromPath (.mk β), arcLoop_map (boundaryPartMap A F) (g k)
    (FundamentalGroup.fromPath (.mk β))⟩

end Bands

variable {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))}
  {hA : MarksAgree A} {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}

section Side

variable {x : Bool} {C : TwoSidedCut (A x).carrier}

/-- **The marks next to the tori at the boundary** of a part are those of components of the
boundary, and no other mark of such a component is beside the torus. -/
structure IsTorusSide.SeesSeam (h : IsTorusSide C (g x)) (hA : MarksAgree A)
    (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
    {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i)
    (near : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
      (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x) :
    Prop where
  isBeside {k v} : h.tree.Adj (h.vertex k) v → (sideMark hA hi (near (h.vertex k, v))).IsBeside
    ((stabilizer (FundamentalGroup (A x).carrier (a x)) (h.vertex k, v)).map
      (FundamentalGroup.map i (a x)))
  exists_eq_smul {k v} : h.tree.Adj (h.vertex k) v →
    ∃ (l : ConnectedComponents S.carrier) (c : FundamentalGroup (A x).carrier (a x)) (z : _),
      c • h.vertex l = h.vertex k ∧ near (h.vertex k, v) = c • seamMark g hA hinj x l z
  eq_of_isBeside {k v z} : h.tree.Adj (h.vertex k) v →
    (sideMark hA hi (seamMark g hA hinj x k z)).IsBeside
      ((stabilizer (FundamentalGroup (A x).carrier (a x)) (h.vertex k, v)).map
        (FundamentalGroup.map i (a x))) → near (h.vertex k, v) = seamMark g hA hinj x k z
  exists_eq_inr {k v} : h.tree.Adj (h.vertex k) v → (near (h.vertex k, v)).1.colour = 2 →
    ∃ b, h.vertex k = .inr b

namespace IsTorusSide.SeesSeam

variable {h : IsTorusSide C (g x)} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)}
  {hi : IsPart A x i} {near : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
      (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}
  (hn : h.SeesSeam hA hinj hi near) {k : ConnectedComponents S.carrier}
  {v : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}
  (hv : h.tree.Adj (h.vertex k) v) {z : seamMarks g k}
include hn hv

/-- A mark of a component of the boundary with a colour that is not that of a torus is next to a
torus at this component when it is the mark next to it. -/
theorem eq_iff (hz : z.1.colour ≠ 2) : near (h.vertex k, v) = seamMark g hA hinj x k z ↔
    (seamMark g hA hinj x k z).1.IsNextTo
      (stabilizer (FundamentalGroup (A x).carrier (a x)) (h.vertex k, v)) := by
  have e := footprint_sideMark hA hi (seamMark g hA hinj x k z)
  have hc : ((sideMark hA hi (seamMark g hA hinj x k z)).footprint
      (FundamentalGroup.map i (a x))).colour ≠ 2 := fun h2 => hz
    ((congrArg Footprint.colour (comap_seamMark g hA hinj x k z)).symm.trans
      ((congrArg Footprint.colour e).symm.trans h2))
  rw [← e, Mark.isNextTo_footprint_iff hc]
  refine ⟨fun h1 => ?_, fun h1 => hn.eq_of_isBeside hv (.inl h1)⟩
  have h2 := hn.isBeside hv
  rw [h1] at h2
  generalize sideMark hA hi (seamMark g hA hinj x k z) = m at h2 hc
  cases m with
  | fibre c hc' => exact h2.elim id id
  | rigid K hK => exact h2.resolve_right id
  | torus => exact (hc rfl).elim

/-- The mark next to a torus of the boundary is that of this torus. -/
theorem exists_seamMark {F : TopBandFamily (A x).carrier} (hF : IsOuterBands C F)
    (hk : k ∉ nonTori S) : ∃ z, near (h.vertex k, v) = seamMark g hA hinj x k z := by
  obtain ⟨l, c, z, hc, e⟩ := hn.exists_eq_smul hv
  obtain ⟨rfl, β, hβ⟩ := hF.exists_peripheral_eq h hk (inv_smul_eq_iff.2 hc.symm)
  obtain rfl : c = peripheral (boundaryInclusion (A x)) (g x k) β⁻¹ := by
    rw [map_inv, ← hβ, inv_inv]
  have h1 : (near (h.vertex k, v)).1.comap (peripheral (boundaryInclusion (A x)) (g x k)) =
      β⁻¹ • z.1 := by
    rw [e]
    exact (Footprint.comap_smul _ _ _).trans (congrArg _ (comap_seamMark g hA hinj x k z))
  let z' : seamMarks g k := ⟨_, h1 ▸ z.2.1.smul β⁻¹, x, _, (near (h.vertex k, v)).2, rfl⟩
  exact ⟨z', Subtype.ext ((existsUnique_sideMarks g hA hinj z' x).unique
    ⟨(near (h.vertex k, v)).2, rfl⟩
      ⟨(seamMark g hA hinj x k z').2, comap_seamMark g hA hinj x k z'⟩)⟩

/-- A torus of the boundary that is a mark is the whole torus. -/
theorem eq_of_colour [ConnectedSpace (A x).carrier] {b} (hk : h.vertex k = .inr b)
    (hz : z.1.colour = 2) (e : near (h.vertex k, v) = seamMark g hA hinj x k z) :
    z.1 = ⟨2, univ, ⊤⟩ := by
  have : Nonempty S.carrier := ⟨Quotient.out k⟩
  -- the only neighbour of a leaf
  have hleaf : ∀ {w}, h.tree.Adj (h.vertex k) w → w = v := by
    rw [hk] at hv ⊢
    rintro (w | w) hw
    · rcases v with v | v
      · exact congrArg Sum.inl ((show _ = w from hw).symm.trans hv)
      · exact hv.elim
    · exact hw.elim
  have hle : ∀ β, peripheral (boundaryInclusion (A x)) (g x k) β ∈
      stabilizer (FundamentalGroup (A x).carrier (a x)) (h.vertex k, v) := fun β => by
    have h1 := h.peripheral_smul_vertex k β
    have h2 := h.isTorusTree.smul_adj (peripheral (boundaryInclusion (A x)) (g x k) β) hv
    rw [h1] at h2
    exact Prod.ext h1 (hleaf h2)
  have h1 := hn.isBeside hv
  have h2 := footprint_sideMark hA hi (seamMark g hA hinj x k z)
  have h3 := comap_seamMark g hA hinj x k z
  rw [e] at h1
  rw [← h2] at h3
  rw [← h3] at hz ⊢
  generalize sideMark hA hi (seamMark g hA hinj x k z) = m at h1 hz
  cases m with
  | fibre => exact absurd (show (0 : Fin 3) = 2 from hz) (by decide)
  | rigid => exact absurd (show (1 : Fin 3) = 2 from hz) (by decide)
  | torus T hT =>
    have h4 : T = _ := h1.resolve_left id
    exact Footprint.ext rfl (eq_univ_of_forall fun β => h4.ge ⟨_, hle β, rfl⟩)
      (eq_top_iff.2 fun β _ => h4.ge ⟨_, hle β, rfl⟩)

end IsTorusSide.SeesSeam

end Side

variable [Nonempty S.carrier] [∀ x, ConnectedSpace (A x).carrier]
    (hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x)))
    (htor : ∀ {x} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)},
      IsPart A x i → IsToral X)
    (hT : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
    (htf : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j)
      (γ : FundamentalGroup X.carrier (unionLeft h (a x))), IsOfFinOrder γ → γ = 1)
    {F : ∀ x, TopBandFamily (A x).carrier} {C : ∀ x, TwoSidedCut (A x).carrier}
    (hF : ∀ x, IsOuterBands (C x) (F x))
    (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true)))
    (h : ∀ x, IsTorusSide (C x) (g x))
    {j : FundamentalGroup (A true).carrier (a true) →*
      permLimit (FundamentalGroup (A false).carrier (a false))}
    {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup (A false).carrier (a false))}
    (hj : IsCompletionMap j)
    (hq : ∀ k c, j (peripheral (boundaryInclusion (A true)) (g true k) c) =
      q k * toPermLimit _ (peripheral (boundaryInclusion (A false)) (g false k) c) * (q k)⁻¹)
include hfin htor hT htf hF φ hj hq

/-- **Marks of the boundary next to corresponding tori.** -/
theorem isNextTo_stabilizer_iff {k : ConnectedComponents S.carrier}
    {v : Piece (a false) (C false).surfaceᶜ ⊕ Piece (a false) (torusBoundary (A false).carrier)}
    {v' : Piece (a true) (C true).surfaceᶜ ⊕ Piece (a true) (torusBoundary (A true).carrier)}
    (hc : CarriesStabilizer (toPermLimit _) j ((h false).vertex k, v) ((h true).vertex k, v') (q k))
    {z : seamMarks g k} (hz : z.1.colour ≠ 2) :
    (seamMark g hA hinj false k z).1.IsNextTo
        (stabilizer (FundamentalGroup (A false).carrier (a false)) ((h false).vertex k, v)) ↔
      (seamMark g hA hinj true k z).1.IsNextTo
        (stabilizer (FundamentalGroup (A true).carrier (a true)) ((h true).vertex k, v')) := by
  have hle : ∀ x (v : Piece (a x) (C x).surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)),
      stabilizer (FundamentalGroup (A x).carrier (a x)) ((h x).vertex k, v) ≤
      (peripheral (inclusionMap (boundaryPart (A x) (F x)))
        (s := boundaryPartMap (A x) (F x) (Quotient.out k)) (g x k)).range := fun x v c hc =>
    ((hF x).stabilizer_vertex (h x) k).le (Prod.ext_iff.1 hc).1
  have hθ : ∀ c, j (peripheral (inclusionMap (boundaryPart (A true) (F true)))
      (s := boundaryPartMap (A true) (F true) (Quotient.out k)) (g true k) (φ.groupEquiv _ c)) =
        q k * toPermLimit _ (peripheral (inclusionMap (boundaryPart (A false) (F false)))
          (s := boundaryPartMap (A false) (F false) (Quotient.out k)) (g false k) c) * (q k)⁻¹ :=
    fun c => (congrArg j (arcLoop_self (x := boundaryPartMap (A true) (F true) (Quotient.out k))
      (g true k) _).symm).trans ((φ.apply_arcLoop (h false).isIrreducible (h true).isIrreducible
        (hinj false) (hinj true) (hF false).isGeomAtoroidal (hF true).isGeomAtoroidal
        (hF false).hasTorusCollars (hF true).hasTorusCollars hj (g false) (g true) hq k k c).trans
        (congrArg (fun x => q k * toPermLimit _ x * (q k)⁻¹) (arcLoop_self
          (x := boundaryPartMap (A false) (F false) (Quotient.out k)) (g false k) c)))
  have := (h false).residuallyFinite
  have := (h true).residuallyFinite
  have h1 := hc.map_comap hj.injective (θ' := (peripheral
    (inclusionMap (boundaryPart (A true) (F true)))
      (s := boundaryPartMap (A true) (F true) (Quotient.out k)) (g true k)).comp
        (φ.groupEquiv _).toMonoidHom) hθ (hle false v)
  have h2 := Subgroup.map_comap_eq_self (hle false v)
  have h3 := hc.symm.map_comap (isCompletionMap_toPermLimit (X := FundamentalGroup (A false).carrier
    (a false))).injective (θ := peripheral (inclusionMap (boundaryPart (A true) (F true)))
      (s := boundaryPartMap (A true) (F true) (Quotient.out k)) (g true k)) (θ' := (peripheral
    (inclusionMap (boundaryPart (A false) (F false)))
      (s := boundaryPartMap (A false) (F false) (Quotient.out k)) (g false k)).comp
        (φ.symm.groupEquiv _).toMonoidHom) (fun c => ?_) (hle true v')
  have h4 := Subgroup.map_comap_eq_self (hle true v')
  · constructor
    · intro hn
      rw [← h2] at hn
      exact h1 ▸ isNextTo_seamMark hfin htor hT htf φ z hz hn
    · intro hn
      rw [← h4] at hn
      exact h3 ▸ isNextTo_seamMark hfin htor hT htf φ.symm z hz hn
  · have h5 := hθ (φ.symm.groupEquiv _ c)
    rw [show φ.groupEquiv _ (φ.symm.groupEquiv _ c) = c from
      (φ.toEquiv _ _).apply_symm_apply c] at h5
    rw [h5]
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    rfl

variable {X : Bool → ClosedOrientedManifold 3} {i : ∀ x, C((A x).carrier, (X x).carrier)}
  {hi : ∀ x, IsPart A x (i x)}
  {near : ∀ x, (Piece (a x) (C x).surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) (C x).surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}

/-- **The marks next to corresponding tori at the boundary** are the same marks of the boundary. -/
theorem near_eq_seamMark (hn : ∀ x, (h x).SeesSeam hA hinj (hi x) (near x))
    {k : ConnectedComponents S.carrier}
    {v : Piece (a false) (C false).surfaceᶜ ⊕ Piece (a false) (torusBoundary (A false).carrier)}
    {v' : Piece (a true) (C true).surfaceᶜ ⊕ Piece (a true) (torusBoundary (A true).carrier)}
    (hv : (h false).tree.Adj ((h false).vertex k) v)
    (hv' : (h true).tree.Adj ((h true).vertex k) v')
    (hc : CarriesStabilizer (toPermLimit _) j ((h false).vertex k, v) ((h true).vertex k, v') (q k))
    {z : seamMarks g k} (e : near false ((h false).vertex k, v) = seamMark g hA hinj false k z) :
    near true ((h true).vertex k, v') = seamMark g hA hinj true k z := by
  by_cases hz : z.1.colour = 2
  · have hcol : (near false ((h false).vertex k, v)).1.colour = 2 :=
      e ▸ (congrArg Footprint.colour (comap_seamMark g hA hinj false k z)).trans hz
    obtain ⟨b, hb⟩ := (hn false).exists_eq_inr hv hcol
    -- a torus of the boundary
    have hs (x : Bool) := cutSet_subset_compl (C x)
      ((h x).isLeastCut.boundaryInclusion_mem (Quotient.out k))
    have ht : Nonempty (connectedComponent (Quotient.out k) ≃ₜ Circle × Circle) := by
      refine (boundaryInclusion_mem_torusBoundary_iff (A := A false)).1 (by_contra fun ht => ?_)
      have h1 := (boundaryVertex_of_notMem (hs false) ht (g false k)).symm.trans hb
      exact Sum.inl_ne_inr h1
    have hb' := boundaryVertex_of_mem (hs true) (boundaryInclusion_mem_torusBoundary_iff.2 ht)
      (g true k)
    have hk : k ∉ nonTori S := fun hk => (not_isEmpty_iff.2 ht) hk
    obtain ⟨z', e'⟩ := (hn true).exists_seamMark hv' (hF true) hk
    by_cases hz' : z'.1.colour = 2
    · rw [e', Subtype.ext (((hn true).eq_of_colour hv' hb' hz' e').trans
        ((hn false).eq_of_colour hv hb hz e).symm)]
    · have h1 := e.symm.trans (((hn false).eq_iff hv hz').2
        ((isNextTo_stabilizer_iff hfin htor hT htf hF φ h hj hq hc hz').2
          (((hn true).eq_iff hv' hz').1 e')))
      have h2 := comap_seamMark g hA hinj false k z
      rw [h1, comap_seamMark] at h2
      exact (hz' (h2 ▸ hz)).elim
  · exact ((hn true).eq_iff hv' hz).2 ((isNextTo_stabilizer_iff hfin htor hT htf hF φ h hj hq hc
      hz).1 (((hn false).eq_iff hv hz).1 e))

omit hj hq in
/-- **Common completions of two marked manifolds respect the boundary.** -/
theorem respectsBoundary (hn : ∀ x, (h x).SeesSeam hA hinj (hi x) (near x)) {Λ : Type*}
    {Q P P' : Λ → Type} [∀ l, MulAction (FundamentalGroup (A false).carrier (a false)) (P l)]
    [∀ l, MulAction (FundamentalGroup (A true).carrier (a true)) (P' l)]
    {p : PieceMarking (fun _ : Λ => Bool) Q (Fin 3)
      (FundamentalGroup (A false).carrier (a false)) (sideMarks a false) P}
    {p' : PieceMarking (fun _ : Λ => Bool) Q (Fin 3)
      (FundamentalGroup (A true).carrier (a true)) (sideMarks a true) P'} {K R : Set Λ} {κ : Λ}
    {r : Q κ} {w : ∀ x, sideMarks a x} {torus torus'}
    (hp : (h false).IsMarked p K R r ((h false).innerMark (w false)) (near false) torus)
    (hp' : (h true).IsMarked p' K R r ((h true).innerMark (w true)) (near true) torus')
    {ι : Type} {l : ι → Λ} {β}
    (hm : IsMarkedCompletion (p.comp l).total
      (fun k => peripheral (boundaryInclusion (A false)) (g false k))
      (fun k z => .inl (seamMark g hA hinj false k z)) (p'.comp l).total
      (fun k => peripheral (boundaryInclusion (A true)) (g true k))
      (fun k z => .inl (seamMark g hA hinj true k z)) j q β) :
    (h false).RespectsBoundary (h true) (fun v => .inl ((h false).innerMark (w false) v))
      (fun d => .inl (near false d)) (fun v => .inl ((h true).innerMark (w true) v))
      (fun d => .inl (near true d)) j q β := by
  have hj := hm.isCompletionMap
  have hq := hm.apply_eq_conj
  have key := fun k => (h false).exists_carriesStabilizer (h true) hj hq k
  have hcor := fun {k v v'} => (h false).corresponds_near (h true) hm
    (near := fun d => .inl (near false d)) (near' := fun d => .inl (near true d))
    (fun x k v hv => congrArg Sum.inl (hp.isEdgeMarking.near_smul x
      (d := ((h false).vertex k, v)) hv (.inr ⟨k, 1, one_smul _ _⟩)))
    (fun x k v hv => congrArg Sum.inl (hp'.isEdgeMarking.near_smul x
      (d := ((h true).vertex k, v)) hv (.inr ⟨k, 1, one_smul _ _⟩)))
    (fun k v hv => by
      obtain ⟨l, c, z, hc, e⟩ := (hn false).exists_eq_smul hv
      exact ⟨l, c, z, hc, congrArg Sum.inl e⟩)
    (fun k v v' z hv hv' hc e => congrArg Sum.inl (near_eq_seamMark hfin htor hT htf hF φ h hj hq hn
      hv hv' hc (Sum.inl_injective e))) (k := k) (v := v) (v' := v')
  refine ⟨fun k v hv => ?_, fun k v' hv' => ?_, fun hv hv' hr => ?_⟩
  · obtain ⟨v', hv', hc⟩ := (key k).1 v hv
    exact ⟨v', hv', hcor hv hv' hc, hc⟩
  · obtain ⟨v, hv, hc⟩ := (key k).2 v' hv'
    exact ⟨v, hv, hcor hv hv' hc, hc⟩
  · exact (h false).mem_freeVertices_iff (w false) (h true) (p := p.comp l) (p' := p'.comp l)
      (hp.isSeifertMarking.col_eq_iff hv) (hp'.isSeifertMarking.col_eq_iff hv') hm hr hv hv'

end UniversalPairing
