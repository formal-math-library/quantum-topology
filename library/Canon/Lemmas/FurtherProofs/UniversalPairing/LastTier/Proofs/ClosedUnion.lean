/-
The closed unions of two manifolds with an incompressible torus.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Connected
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.FiniteMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NotSolvable
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.VisibleMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.UnionMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClosedTorusTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClosedTree

/-!
# Closed unions with an incompressible torus

Let two connected irreducible three-manifolds `A` and `B` be bounded by a surface `S` whose
fundamental groups inject in theirs, one of its components with infinite index.  If a component of
`S` is a torus, or `A` contains an incompressible torus, then the union of `A` and `B` is
irreducible, it contains an incompressible torus, and its fundamental group is not solvable.  So
this group acts on a tree of tori.  Hence its fibre classes are known by large subgroups of their
stabilisers, its marks by their visible footprints, and it has finitely many marks and pieces.

## Main definitions

* `UniversalPairing.IsToral`: closed manifolds with these properties.

## Main results

* `UniversalPairing.IsToral.exists_isTorusTree`: the tree of tori.
* `UniversalPairing.IsToral.eq_of_isLarge`, `UniversalPairing.IsToral.eq_of_isFlat`,
  `UniversalPairing.IsToral.eq_of_footprint_eq`: fibre classes, flats and marks.
* `UniversalPairing.IsToral.isFiniteAt_marks`, `UniversalPairing.IsToral.isFiniteAt_pieces`:
  finitely many marks and pieces.
* `UniversalPairing.isToral_of_isUnionAlong`, `UniversalPairing.IsPart.isToral`: the unions.
-/

noncomputable section

open Set Function Topology BordismB Manifold MulAction FieldTheoryResults.UniversalPairing
open NormalSurfaces.TorusUniqueness (IsInnerTorus)
open scoped Manifold ContDiff

namespace UniversalPairing

/-- **Toral manifolds**: closed, connected and irreducible, with an incompressible torus and a
fundamental group that is not solvable. -/
structure IsToral (X : ClosedOrientedManifold 3) : Prop where
  connectedSpace : ConnectedSpace X.carrier
  isIrreducible : Manifold3.IsIrreducible X.carrier
  exists_isInnerTorus : ∃ F : Set X.carrier, IsInnerTorus F
  not_isSolvable (x : X.carrier) : ¬ Group.IsSolvable (FundamentalGroup X.carrier x)

namespace IsToral

variable {X : ClosedOrientedManifold 3} (h : IsToral X) (x : X.carrier)
include h

/-- **The tree of tori** of a toral manifold. -/
theorem exists_isTorusTree : ∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier x) V)
    (T : SimpleGraph V), IsTorusTree (FundamentalGroup X.carrier x) T ∧
      (∀ v, IsLatticeVertex (FundamentalGroup X.carrier x) T v ∨
        (∃ t : FundamentalGroup X.carrier x, IsSeifertVertex T v t) ∨
          IsKleinVertex (FundamentalGroup X.carrier x) T v) ∧
      ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex (FundamentalGroup X.carrier x) T v →
        ¬ IsKleinVertex (FundamentalGroup X.carrier x) T w := by
  have := h.connectedSpace
  obtain ⟨F, hF⟩ := h.exists_isInnerTorus
  exact exists_isTorusTree_of_isInnerTorus ⟨X.orientation⟩ h.isIrreducible hF x (h.not_isSolvable x)

/-- **Fibre classes are known by a large subgroup** of their stabiliser. -/
theorem eq_of_isLarge {c d : PowerClass (FundamentalGroup X.carrier x)} (hc : IsFibreClass c)
    (hd : IsFibreClass d) (hcd : IsLarge (stabilizer (FundamentalGroup X.carrier x) c ⊓
      stabilizer (FundamentalGroup X.carrier x) d)) : c = d := by
  have := h.connectedSpace
  obtain ⟨F, hF⟩ := h.exists_isInnerTorus
  obtain ⟨V, _, T, s, hT, -, -⟩ := hasFibreTree_of_isInnerTorus ⟨X.orientation⟩ h.isIrreducible hF x
  exact hT.eq_of_isLarge hc hd hcd

/-- **Different flats meet in fibre classes.** -/
theorem eq_of_isFlat {P Q : Subgroup (FundamentalGroup X.carrier x)} (hP : IsFlat P) (hQ : IsFlat Q)
    {l : FundamentalGroup X.carrier x} (hlP : l ∈ P) (hlQ : l ∈ Q) (hl : l ≠ 1)
    (hc : ¬ IsFibreClass (PowerClass.mk l)) : P = Q := by
  obtain ⟨V, _, T, hT, hV, hKK⟩ := h.exists_isTorusTree x
  exact hT.eq_of_isFlat hV hKK hl (fun v t hv e => hc (e ▸ hv.isFibreClass)) hP hQ hlP hlQ

/-- **Visible footprints determine marks.** -/
theorem eq_of_footprint_eq {P : Type} [Group P] {f : P →* FundamentalGroup X.carrier x}
    (hf : Injective f) {w w' : Mark (FundamentalGroup X.carrier x)}
    (hw : (w.footprint f).IsVisible) (e : w'.footprint f = w.footprint f) : w' = w := by
  refine Mark.eq_of_footprint_eq (h.eq_of_isLarge x) (fun {P Q} hP hQ hne => ?_) hf hw e
  obtain ⟨⟨l, hlP, hlQ⟩, hl⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
  exact h.eq_of_isFlat x hP.toIsFlat hQ.toIsFlat hlP hlQ (fun e => hl (Subtype.ext e))
    (hP.not_isFibreClass hlP)

/-- **Finitely many marks** up to conjugation. -/
theorem isFiniteAt_marks : marks.IsFiniteAt (FundamentalGroup X.carrier x) := by
  obtain ⟨V, _, T, hT, hV, hKK⟩ := h.exists_isTorusTree x
  exact hT.isFiniteAt_marks hV hKK

/-- **Finitely many pieces of each kind** up to conjugation. -/
theorem isFiniteAt_pieces (k : PieceKind) :
    k.pieces.IsFiniteAt (FundamentalGroup X.carrier x) := by
  obtain ⟨V, _, T, hT, hV, hKK⟩ := h.exists_isTorusTree x
  exact PieceKind.isFiniteAt hT hV hKK k

end IsToral

section Union

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
  (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
include h hSA hSB

/-- A surface that injects in a part of a union injects in the union. -/
theorem isPi1Injective_range_unionLeft {Y : Type*} [TopologicalSpace Y] {f : C(Y, A.carrier)}
    (hf : IsEmbedding f) (hinj : ∀ y, Injective (FundamentalGroup.map f y)) :
    Manifold3.IsPi1Injective (range fun y => i (f y)) := by
  refine isPi1Injective_range (f := (unionLeft h).comp f)
    ((h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding.comp hf) fun y => ?_
  intro c c' hc
  refine ((injective_map_union h hSA hSB).1 _).comp (hinj y) ?_
  simpa [Path.Homotopic.Quotient.map_comp] using hc

/-- **A torus of the surface** is an incompressible torus of the union. -/
theorem isInnerTorus_component {p : S.carrier} (e : connectedComponent p ≃ₜ Circle × Circle) :
    IsInnerTorus (i '' (boundaryInclusion A '' connectedComponent p)) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hK : IsClopen (connectedComponent p) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let k : C(Circle × Circle, S.carrier) := ⟨fun z => e.symm z, by fun_prop⟩
  have hk : IsOpenEmbedding k := hK.isOpen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  -- the surface retracts to the torus
  let r : C(S.carrier, Circle × Circle) :=
    ⟨fun x => if hx : x ∈ connectedComponent p then e ⟨x, hx⟩ else 1, by
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ connectedComponent p
      · refine (hK.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1 ?_
        exact e.continuous.continuousAt.congr (.of_forall fun y => by simp)
      · exact (continuousAt_const (y := 1)).congr (Filter.eventually_of_mem
          (hK.compl.isOpen.mem_nhds hx) fun y hy => by
            dsimp only
            rw [dif_neg hy])⟩
  have hr : r.comp k = .id _ := ContinuousMap.ext fun z =>
    (dif_pos (e.symm z).2).trans (e.apply_symm_apply z)
  have hF : i '' (boundaryInclusion A '' connectedComponent p) =
      range fun z => i (boundaryInclusion A (k z)) := by
    rw [image_image, ← Subtype.range_coe (s := connectedComponent p), ← range_comp]
    exact (e.symm.surjective.range_comp _).symm
  rw [hF]
  refine ⟨⟨fun z => SigmaManifold.unionBicollar a b i j (z.2, k z.1), ?_, ?_, ?_⟩, ?_⟩
  · exact (isOpenEmbedding_unionBicollar h).comp
      ((IsOpenEmbedding.id.prodMap hk).comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  · rw [Canon.manifoldInterior_eq_univ_of_chartedSpace]
    exact subset_univ _
  · exact congrArg range (funext fun z => (if_pos le_rfl).trans (by rw [neg_zero, h.1.2.2]; rfl))
  · refine isPi1Injective_range_unionLeft h hSA hSB (f := (boundaryInclusion A).comp k)
      (A.isBoundary_boundaryMap.2.1.comp hk.isEmbedding) fun z c c' hc => ?_
    refine (hSA (k z)).comp (Canon.fundamentalGroup_map_injective_of_comp (g := r) (f := k) (x := z)
      (by rw [hr]; exact Canon.fundamentalGroup_map_id_injective z)) ?_
    simpa [Path.Homotopic.Quotient.map_comp] using hc

/-- **An incompressible torus of a part** is an incompressible torus of the union. -/
theorem isInnerTorus_image {F : Set A.carrier} (hF : IsInnerTorus F) : IsInnerTorus (i '' F) := by
  obtain ⟨⟨c, hc, hcA, rfl⟩, hinj⟩ := hF
  have hi := h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1
  have hf : IsEmbedding fun z : Circle × Circle => c (z, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  refine ⟨⟨i ∘ c, ⟨hi.isEmbedding.comp hc.isEmbedding, ?_⟩, ?_, range_comp i _⟩, ?_⟩
  · -- the complement consists of the rest of the one part and of the other part
    rw [range_comp, ← isClosed_compl_iff]
    convert (hi.isClosedMap _ hc.isOpen_range.isClosed_compl).union
      (isCompact_range h.2.2.2.1.continuous).isClosed using 1
    ext x
    constructor
    · intro hx
      rcases h.2.2.2.2.2.2.1.symm.subset (mem_univ x) with ⟨y, rfl⟩ | hy
      exacts [.inl ⟨y, fun hy => hx ⟨y, hy, rfl⟩, rfl⟩, .inr hy]
    · rintro (⟨y, hy, rfl⟩ | ⟨y, rfl⟩) ⟨z, hz, e⟩
      · exact hy (h.2.2.2.2.1 e ▸ hz)
      · obtain ⟨p, rfl, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 e
        have hp := A.isBoundary_boundaryMap.2.2.1.subset (mem_range_self p)
        rw [← Canon.manifoldBoundary_eq_boundary] at hp
        exact hp (hcA hz)
  · rw [Canon.manifoldInterior_eq_univ_of_chartedSpace]
    exact subset_univ _
  · rw [← range_comp]
    exact isPi1Injective_range_unionLeft h hSA hSB (f := ⟨_, hf.continuous⟩) hf
      (NormalSurfaces.TorusUniqueness.injective_map_of_isPi1Injective_range hf hinj)

/-- **The union of two manifolds with an incompressible torus**, if a component of the surface has
infinite index in the groups of both. -/
theorem isToral_of_isUnionAlong [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    (hA : Manifold3.IsIrreducible A.carrier) (hB : Manifold3.IsIrreducible B.carrier)
    (htorus : (∃ p : S.carrier, Nonempty (connectedComponent p ≃ₜ Circle × Circle)) ∨
      ∃ F : Set A.carrier, IsInnerTorus F) {s : S.carrier}
    (hsA : ¬ (FundamentalGroup.map (boundaryInclusion A) s).range.FiniteIndex)
    (hsB : ¬ (FundamentalGroup.map (boundaryInclusion B) s).range.FiniteIndex) : IsToral X := by
  have : Nonempty S.carrier := ⟨s⟩
  have : ConnectedSpace X.carrier := connectedSpace_union ⟨a, b, i, j, h⟩
  refine ⟨this, isIrreducible_of_isUnionAlong h hA hB hSA hSB, ?_,
    not_isSolvable_union h hSA hSB hsA hsB⟩
  rcases htorus with ⟨p, ⟨e⟩⟩ | ⟨F, hF⟩
  exacts [⟨_, isInnerTorus_component h hSA hSB e⟩, ⟨_, isInnerTorus_image h hSA hSB hF⟩]

end Union

/-- **All closed unions of two manifolds with incompressible tori** are toral, if a component of the
surface has infinite index in the groups of both. -/
theorem IsPart.isToral {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
    [∀ x, ConnectedSpace (A x).carrier] (hirr : ∀ x, Manifold3.IsIrreducible (A x).carrier)
    (hinj : ∀ x p, Injective (FundamentalGroup.map (boundaryInclusion (A x)) p))
    (htorus : (∃ p : S.carrier, Nonempty (connectedComponent p ≃ₜ Circle × Circle)) ∨
      ∀ x, ∃ F : Set (A x).carrier, IsInnerTorus F) {s : S.carrier}
    (hs : ∀ x, ¬ (FundamentalGroup.map (boundaryInclusion (A x)) s).range.FiniteIndex)
    {x : Bool} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)}
    (hi : IsPart A x i) : IsToral X := by
  have key : ∀ {x y a b i j}, (A x).IsUnionAlong (A y) a b X i j → IsToral X :=
    fun {x y _ _ _ _} h => isToral_of_isUnionAlong h (hinj x) (hinj y) (hirr x) (hirr y)
      (htorus.imp_right fun h => h x) (hs x) (hs y)
  obtain ⟨y, j, ⟨a, b, h⟩ | ⟨a, b, h⟩⟩ := hi
  exacts [key h, key h]

end UniversalPairing
