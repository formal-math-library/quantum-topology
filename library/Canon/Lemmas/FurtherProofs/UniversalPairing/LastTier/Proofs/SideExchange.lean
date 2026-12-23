/-
The exchange of one part of a union for exceptional fibres.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.CommonParts
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NearPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideInclusion
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.UnionPartTree

/-!
# Exchange of one part of a union for exceptional fibres

Two three-manifolds have the same incompressible boundary, and look the same from it.  Let pieces be
homomorphisms with two fibre classes, as exceptional fibres and framed tori are, and let the pieces
of a union that belong to its first part alone be known from this part.  Then the first part of a
union can be exchanged: the sum over the other pieces does not change.

## Main results

* `UniversalPairing.isExchange_unionMarks`: the statement above.
* `UniversalPairing.isExchange_exceptionalFibres`: the exchange for exceptional fibres.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing FundamentalGroup
open NormalSurfaces.TorusUniqueness (TopBandFamily)
open Canon (Piece)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace UniversalPairing

/-- The footprint of a fibre class that comes from a subgroup. -/
theorem Mark.footprint_fibre_map {H G : Type} [Group H] [Group G] {f : H →* G} (hf : Injective f)
    {x : H} (hx : IsFibreClass (PowerClass.mk (f x))) : (Mark.fibre _ hx).footprint f =
      ⟨0, {y | PowerClass.mk y = .mk x}, stabilizer H (PowerClass.mk x)⟩ :=
  Footprint.ext rfl (Set.ext fun y => (PowerClass.map_injective hf).eq_iff
    (a := .mk y) (b := .mk x))
    (PowerClass.comap_stabilizer_map hf (.mk x))

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))}
  {hA : MarksAgree A} {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}

/-- **The fibre classes of a common part** are the same in all unions. -/
theorem MarksAgree.isFibreClass_map (hA : MarksAgree A) {x : Bool} {X X' : ClosedOrientedManifold 3}
    {i : C((A x).carrier, X.carrier)} {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i)
    (hi' : IsPart A x i') {p : (A x).carrier} {l : FundamentalGroup (A x).carrier p}
    (h : IsFibreClass (PowerClass.mk (FundamentalGroup.map i p l))) :
    IsFibreClass (PowerClass.mk (FundamentalGroup.map i' p l)) := by
  obtain ⟨w, hw⟩ := hA.exists_footprint_eq hi hi' p (.fibre _ h) (.inl ⟨l, rfl⟩)
  have h1 : (w.footprint (FundamentalGroup.map i' p)).IsFibre l := hw ▸ ⟨rfl, rfl⟩
  exact (Mark.isFibre_footprint.1 h1).1

/-- **Fibre classes that come from a common subgroup** are the same marks of the common part. -/
theorem exists_sideMark_eq {x : Bool} {X X' : ClosedOrientedManifold 3}
    {i : C((A x).carrier, X.carrier)} {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i)
    (hi' : IsPart A x i') {H : Type} [Group H] {k : FundamentalGroup (A x).carrier (a x) →* H}
    {f : H →* FundamentalGroup X.carrier (i (a x))}
    {f' : H →* FundamentalGroup X'.carrier (i' (a x))} (hf : Injective f) (hf' : Injective f')
    (hk : f.comp k = FundamentalGroup.map i (a x))
    (hk' : f'.comp k = FundamentalGroup.map i' (a x)) {y : H} {w w'} (hw : Mark.IsFibre (f y) w)
    (hw' : Mark.IsFibre (f' y) w') (hv : (w.footprint (FundamentalGroup.map i (a x))).IsVisible) :
    ∃ t : sideMarks a x, w = sideMark hA hi t ∧ w' = sideMark hA hi' t := by
  have e : w'.footprint (FundamentalGroup.map i' (a x)) =
      w.footprint (FundamentalGroup.map i (a x)) := by
    obtain ⟨_, rfl⟩ := hw
    obtain ⟨_, rfl⟩ := hw'
    rw [← hk, ← hk', Mark.footprint_comp, Mark.footprint_comp, Mark.footprint_fibre_map hf,
      Mark.footprint_fibre_map hf']
  exact ⟨⟨_, hv, X, i, hi, w, rfl⟩, eq_sideMark hA hi rfl, eq_sideMark hA hi' e⟩

/-- The homomorphism of the second part of a union. -/
theorem peripheral_refl {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (i : C(Y, Z))
    (p : Y) : peripheral i (.refl (i p)) = FundamentalGroup.map i p := by
  rw [peripheral, mulEquivOfPath_refl]
  rfl

/-- **The two trees of a union**, for the tree of the surface and the vertex of the second part. -/
theorem exists_isPartTree_right [∀ x, ConnectedSpace (A x).carrier]
    (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)) {x y a₁ b₁}
    {X : ClosedOrientedManifold 3} {i j} [ConnectedSpace X.carrier]
    (h : (A x).IsUnionAlong (A y) a₁ b₁ X i j) (p : (A y).carrier)
    (htree : IsSurfaceTree (FundamentalGroup X.carrier (unionRight h p))
      (seamGraph (range i) (range j) (unionRight h p))) {H W : Type} [Group H]
    [MulAction (FundamentalGroup X.carrier (unionRight h p)) W] {F : SimpleGraph W} {v : W}
    {f : H →* FundamentalGroup X.carrier (unionRight h p)} (hf : IsVertexMap F v f)
    {k : FundamentalGroup (A y).carrier p →* H}
    (hk : f.comp k = FundamentalGroup.map (unionRight h) p) :
    ∃ a : Piece (unionRight h p) (range i),
      IsPartTree (FundamentalGroup X.carrier (unionRight h p)) (seamGraph (range i) (range j) _)
        (.inl a) (.inr (Piece.of (mem_range_self (f := j) p) (qmk (.refl _)))) F v := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h1 := (isVertexModel_right h (hinj x) (hinj y) (.refl (unionRight h p))).range_eq
  have r : (A x).carrier := Classical.arbitrary _
  let δ : Path (unionRight h p) (unionLeft h r) := PathConnectedSpace.somePath _ _
  obtain ⟨a | a, ha⟩ := htree.exists_isPartTree hf Sum.inr_ne_inl
    (exists_smul_eq_vertex h δ (.refl (unionRight h p))) (h1.symm.trans_le (by
      rw [peripheral_refl, ← hk, MonoidHom.range_comp]
      exact Subgroup.map_le_range f _))
  · exact ⟨a, ha⟩
  · exact absurd ha.adj not_seamGraph_adj_inr_inr

variable {F : ∀ x, TopBandFamily (A x).carrier}
  (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true)))
  [∀ x, ConnectedSpace (A x).carrier] {hglue} {Q : Type} [CommGroup Q]
  {L : GroupPieces marks Bool Q} {p q : Q}

/-- **The exchange of one part of a union** for pieces that are homomorphisms with two fibre
classes. -/
theorem isExchange_unionMarks (hL : L.IsFibreKind p q)
    (hK : ∀ {G G' V V' W W' H Λ E : Type} [Group G] [Group G'] [MulAction G V] [MulAction G' V']
      [MulAction G W] [MulAction G' W'] {T : SimpleGraph V} {T' : SimpleGraph V'}
      {F : SimpleGraph W} {F' : SimpleGraph W'} {a b : V} {a' b' : V'} {v : W} {v' : W'} [Group H]
      [Group Λ] [MulAction Λ E] {k : Λ →* H} {f : H →* G} {f' : H →* G'} {ε : E → V} {ε' : E → V'},
      IsPartTree G T a b F v → IsPartTree G' T' a' b' F' v' →
        IsCommonPart T b v T' b' v' k f f' ε ε' → ∀ {η : Q →* H}, L.Carries (f.comp η) →
          IsNear T b (f.comp η) p q → L.Carries (f'.comp η))
    (htoral : ∀ {x : Bool} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)},
      IsPart A x i → IsToral X)
    (htree : ∀ {x y a b} {X : ClosedOrientedManifold 3} {i j},
      (A x).IsUnionAlong (A y) a b X i j → ∀ x₀,
        IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀))
    (hLfin : ∀ {x y a b X i j}, (A x).IsUnionAlong (A y) a b X i j →
      Finite (L.SpacePiece X.carrier))
    {P : ∀ x, FreePieces (basedMarks g hA hinj hfin (s := fun r => r.2.1) (t := fun r => r.1)
      (outerLoop φ g) x) Bool Q}
    (hP : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      ∃ inc, (unionMarks hglue).IsInclusion L (P x) (isPart_left h) inc ∧
        (range fun p => L.spacePiece (inc p)) =
          {z | L.IsOwn (range i) (range j) (unionRight h (a y)) z}) :
    (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := fun r => r.2.1)
      (t := fun r => r.1) (outer := outerLoop φ g) hglue).IsExchange L P := by
  intro G D _ _ _ _ d hd u x x' y a₁ b₁ X i j a₂ b₂ X' i' j' h h' ρ ρ' m m' hρ hm harc
  have := (htoral (isPart_right h)).connectedSpace
  have := (htoral (isPart_right h')).connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X'.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace X'.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hLfin h
  have := hLfin h'
  obtain ⟨H, _, k, f, f', hk, hk', ⟨_, _, F₁, v, hf⟩, ⟨_, _, F₂, v', hf'⟩, hol⟩ :=
    exists_commonPart h h' (injective_map_union h (hinj x) (hinj y)).1
      (injective_map_union h' (hinj x') (hinj y)).1 (φ.between x x') (a y)
  obtain ⟨a₃, hG⟩ := exists_isPartTree_right hinj h (a y) (htree h _) hf hk
  obtain ⟨a₄, hG'⟩ := exists_isPartTree_right hinj h' (a y) (htree h' _) hf' hk'
  have hb := isVertexModel_right h (hinj x) (hinj y) (.refl (unionRight h (a y)))
  have hb' := isVertexModel_right h' (hinj x') (hinj y) (.refl (unionRight h' (a y)))
  rw [peripheral_refl, ← hk] at hb
  rw [peripheral_refl, ← hk'] at hb'
  have hH : IsCommonPart _ _ v _ _ v' k f f' _ _ :=
    ⟨hb, hb', hf.injective, hf'.injective, hf.range_eq, hf'.range_eq, fun l => by
      rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hk, hk']
      exact ⟨hA.isFibreClass_map (isPart_right h) (isPart_right h'),
        hA.isFibreClass_map (isPart_right h') (isPart_right h)⟩⟩
  obtain ⟨inc, h1, h2⟩ := hP h
  obtain ⟨inc', h1', h2'⟩ := hP h'
  have h3 := hL.isPartnership hG hG' hH (hK hG hG' hH) (range fun p => L.spacePiece (inc' p))
  have h3' := hL.isPartnership hG' hG hH.symm (hK hG' hG hH.symm)
    (range fun p => L.spacePiece (inc p))
  rw [← h2] at h3
  rw [← h2', ← GroupPieces.flip_nearRel] at h3'
  refine h1.pieceSum_sub_eq u h1' h3 h3' m m' fun hz => hL.value_eq u
    (hol ρ ρ' hρ (sameMark_of_isUnionAlong φ g h h' hρ harc)) (fun ξ hξ w w' hw hw' => ?_) hz
  obtain ⟨t, rfl, rfl⟩ := exists_sideMark_eq (hA := hA) (isPart_right h) (isPart_right h')
    hf.injective hf'.injective hk hk' hw hw' (by
      obtain ⟨hc, rfl⟩ := hw
      rw [Mark.isVisible_footprint_iff (hA.injective_map (isPart_right h) _), ← hk, hb.range_eq]
      exact (hG.tied.livesAt_iff_meets_or_isLarge hc).1 hξ)
  exact hm t

/-- **The exchange of one part of a union for exceptional fibres.** -/
theorem isExchange_exceptionalFibres
    (htoral : ∀ {x : Bool} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)},
      IsPart A x i → IsToral X)
    (htree : ∀ {x y a b} {X : ClosedOrientedManifold 3} {i j},
      (A x).IsUnionAlong (A y) a b X i j → ∀ x₀,
        IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀))
    (hfinite : ∀ {x y a b X i j}, (A x).IsUnionAlong (A y) a b X i j →
      Finite (exceptionalFibres.SpacePiece X.carrier)) :
    (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := fun r => r.2.1)
      (t := fun r => r.1) (outer := outerLoop φ g) hglue).IsExchange exceptionalFibres
        (innerFibres g hA hinj hfin _ _ (outerLoop φ g)) :=
  isExchange_unionMarks φ (hglue := hglue) isFibreKind_exceptionalFibres
    (fun hG hG' hH _ => exceptionalFibres_carries hG hG' hH) htoral htree hfinite fun h =>
      have := (htoral (isPart_left h)).connectedSpace
      exists_isInclusion_innerFibres h (htree h) _

end UniversalPairing
