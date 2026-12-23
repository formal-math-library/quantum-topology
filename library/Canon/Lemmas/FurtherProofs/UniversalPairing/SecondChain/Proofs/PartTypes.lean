/-
The types of the fibre classes of the common part of two unions.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Extension
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.PartVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.VisibleClass

/-!
# The types of the fibre classes of a common part

Two manifolds `A` and `A'` with the same boundary are cut along bands, so that the pieces at the
boundary correspond, and also the ends of the bands there.  Let the pieces on the other sides of
these bands be Seifert pieces whose fibres do not come from the boundary.  Then the fibre classes of
`B` have the same types in the unions of `A` and `A'` with `B`.

## Main definitions

* `UniversalPairing.HasFreeSides`: the pieces on the other sides of the bands.
* `UniversalPairing.KeepsVisibleTypes`: the types of visible fibre classes in two groups.

## Main results

* `UniversalPairing.exists_typedCommonPart`: the common part of two unions, with the types.
-/

open BordismB Function MulAction NormalSurfaces.TorusUniqueness Set FieldTheoryResults.UniversalPairing

open scoped Manifold

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A A' B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {a' : EuclideanHalfSpace 1 × S.carrier → A'.carrier}
  {b b' : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X X' : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} {i' : A'.carrier → X'.carrier}
  {j' : B.carrier → X'.carrier} (h : A.IsUnionAlong B a b X i j)
  (h' : A'.IsUnionAlong B a' b' X' i' j') {F E : TopBandFamily A.carrier}
  {F' E' : TopBandFamily A'.carrier}
  (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
  (hi' : ∀ p, Injective (FundamentalGroup.map (unionLeft h') p))

variable (E) in
/-- **The bands lead from the part that contains `B` to free Seifert pieces**, and the groups of the
bands are boundary flats there. -/
structure HasFreeSides (c : B.carrier) : Prop where
  isPieceVertex : IsPieceVertex (FundamentalGroup X.carrier (unionRight h c))
    ((bandCut (unionBands h E hi)).graph (unionRight h c)) (partVertex h E hi c)
  exists_isFibreVertex (w) :
    ((bandCut (unionBands h E hi)).graph (unionRight h c)).Adj (partVertex h E hi c) w →
      ∃ d : PowerClass (FundamentalGroup X.carrier (unionRight h c)),
        IsFibreVertex ((bandCut (unionBands h E hi)).graph (unionRight h c)) w d ∧
          ¬ d.Meets (FundamentalGroup.map (unionRight h) c).range

/-- **Two homomorphisms keep the types of the fibre classes** that are visible in a subgroup. -/
def KeepsVisibleTypes {H Γ Γ' : Type} [Group H] [Group Γ] [Group Γ'] (K : Subgroup Γ) (f : H →* Γ)
    (f' : H →* Γ') : Prop :=
  ∀ {t u : H}, (PowerClass.mk (f t)).Meets K ∨
      IsLarge (stabilizer Γ (PowerClass.mk (f t)) ⊓ K) →
    ∀ {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ},
      HasSeifertType ε g α β (f t) (f u) → HasSeifertType ε g α β (f' t) (f' u)

/-- The inclusion of a smaller part of a union in a larger one. -/
def partialInclusion {O P : Set A.carrier} (hOP : O ⊆ P) : C(partialUnion h O, partialUnion h P) :=
  ⟨inclusion (union_subset_union_left _ (image_mono hOP)), continuous_inclusion _⟩

/-- The group of a smaller part in the group of the union. -/
theorem partialHom_map (hFE : boundaryPart A F ⊆ boundaryPart A E) (c : B.carrier)
    (x : FundamentalGroup (partialUnion h (boundaryPart A F)) (partialRight h _ c)) :
    partialHom h E c (FundamentalGroup.map (partialInclusion h hFE) _ x) = partialHom h F c x := by
  induction x using Quotient.inductionOn with
  | _ γ => rfl

variable {h hi} in
/-- **Visible fibre classes** of the union are fibre classes of the piece that contains `B`. -/
theorem HasFreeSides.isFibreClass [ConnectedSpace B.carrier] [ConnectedSpace X.carrier]
    {c : B.carrier} (hE : HasFreeSides h E hi c)
    {t : FundamentalGroup (partialUnion h (boundaryPart A E)) (partialRight h _ c)}
    (ht : IsFibreClass (.mk (partialHom h E c t)))
    (hv : (PowerClass.mk (partialHom h E c t)).Meets (FundamentalGroup.map (unionRight h) c).range ∨
      IsLarge (stabilizer _ (PowerClass.mk (partialHom h E c t)) ⊓
        (FundamentalGroup.map (unionRight h) c).range)) : IsFibreClass (.mk t) := by
  have hf : Injective (partialHom h E c) := injective_map_partialUnion h E hi _
  have hK : (FundamentalGroup.map (unionRight h) c).range ≤
      stabilizer (FundamentalGroup X.carrier (unionRight h c)) (partVertex h E hi c) := by
    rw [← range_partialHom h E hi c]
    rintro _ ⟨l, rfl⟩
    refine ⟨FundamentalGroup.map (partialRight h _) c l, ?_⟩
    induction l using Quotient.inductionOn with
    | _ γ => rfl
  have h1 := hE.isPieceVertex.stabilizer_le_of_meets hK hE.exists_isFibreVertex ht hv
  rw [← range_partialHom h E hi c] at h1
  refine ⟨fun e => ht.ne_one ((congrArg (PowerClass.map (partialHom h E c)) e).trans
    (congrArg PowerClass.mk (map_one _))), (isLarge_map_iff hf).1 ?_⟩
  exact (PowerClass.stabilizer_map (c := .mk t) hf h1) ▸ ht.isLarge

variable [ConnectedSpace B.carrier] [ConnectedSpace X.carrier] [ConnectedSpace X'.carrier]
  {c : B.carrier} (hFE : boundaryPart A F ⊆ boundaryPart A E)
  (hFE' : boundaryPart A' F' ⊆ boundaryPart A' E')
  {φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap A' F')}
  {ψ : ArcEquiv (boundaryPartMap A E) (boundaryPartMap A' E')}
  (hψ : ArcEquiv.Extends (σ := boundaryPartMap A F) (σ' := boundaryPartMap A' F')
    (ε := .inclusion hFE) (ε' := .inclusion hFE') ψ φ)
  (hends : ∀ s D, D.map (ψ.groupEquiv s).toMonoidHom ∈
      arcSubgroups (interMap E'.ends (boundaryPart A' E')) (boundaryPartMap A' E' s) ↔
    D ∈ arcSubgroups (interMap E.ends (boundaryPart A E)) (boundaryPartMap A E s))

include hi hi' hψ hends

/-- **The types of the fibre classes** that come from the common part. -/
theorem hasSeifertType_exchange_iff
    {ξ : FundamentalGroup (partialUnion h (boundaryPart A F)) (partialRight h _ c) ≃*
      FundamentalGroup (partialUnion h' (boundaryPart A' F')) (partialRight h' _ c)}
    (hρ : ∀ {G : Type} [Group G] (ρ : PathTransport (partialUnion h (boundaryPart A F)) G)
      (ρ' : PathTransport (partialUnion h' (boundaryPart A' F')) G),
      ρ.comap (partialRight h _) = ρ'.comap (partialRight h' _) →
        φ.SameMark (ρ.comap (partialLeft h _)) (ρ'.comap (partialLeft h' _)) →
          ∀ x, ρ.holonomyHom _ x = ρ'.holonomyHom _ (ξ x))
    (hE : HasFreeSides h E hi c) (hE' : HasFreeSides h' E' hi' c)
    {t u : FundamentalGroup (partialUnion h (boundaryPart A F)) (partialRight h _ c)}
    (ht : IsFibreClass (.mk (FundamentalGroup.map (partialInclusion h hFE) _ t)) ∨
      IsFibreClass (.mk (FundamentalGroup.map (partialInclusion h' hFE') _ (ξ t))))
    {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} :
    HasSeifertType ε g α β (partialHom h F c t) (partialHom h F c u) ↔
      HasSeifertType ε g α β (partialHom h' F' c (ξ t)) (partialHom h' F' c (ξ u)) := by
  obtain ⟨ζ, -, hζ, harc⟩ := exists_exchange_partialUnion h h' ψ c
  have hσ : Injective (boundaryPartMap A E) := fun s t hst =>
    A.isBoundary_boundaryMap.2.1.injective (congrArg Subtype.val hst)
  have := pathConnectedSpace_partialUnion h' (F := E')
  -- the two exchanges agree
  have hmap : ∀ x, ζ (FundamentalGroup.map (partialInclusion h hFE) _ x) =
      FundamentalGroup.map (partialInclusion h' hFE') _ (ξ x) := fun x =>
    IsFlatUnion.exchange_map (σ := boundaryPartMap A F) (σ' := boundaryPartMap A' F')
      (ε := .inclusion hFE) (ε' := .inclusion hFE')
      (j := partialRight h (boundaryPart A F)) (j' := partialRight h' (boundaryPart A' F'))
      (i := partialLeft h (boundaryPart A F)) (i' := partialLeft h' (boundaryPart A' F'))
      (e := partialInclusion h hFE) (e' := partialInclusion h' hFE')
      (isFlatUnion_boundaryPart h E) (isFlatUnion_boundaryPart h' E')
      (exists_joined_boundaryPart A E) hσ rfl rfl hψ hρ hζ x
  have ht' : IsFibreClass (.mk (FundamentalGroup.map (partialInclusion h hFE) _ t)) :=
    ht.elim id fun h' => (isFibreClass_map_equiv_iff ζ).1 (by rwa [← hmap] at h')
  -- the edges at the two vertices
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) B.carrier
  have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hedge : edgeSubgroups ((bandCut (unionBands h E hi)).graph (unionRight h c))
      (partialHom h E c) (partVertex h E hi c) =
      edgeSubgroups ((bandCut (unionBands h' E' hi')).graph (unionRight h' c))
        ((partialHom h' E' c).comp ζ.toMonoidHom) (partVertex h' E' hi' c) := by
    ext D
    have h1 := IsFlatUnion.map_mem_arcSubgroups_iff (φ := ψ) (isFlatUnion_boundaryPart h E)
      (isFlatUnion_boundaryPart h' E') (exists_joined_boundaryPart A E)
      (exists_joined_boundaryPart A' E') harc hends (D := D)
    rw [← edgeSubgroups_partVertex h E hi, ← edgeSubgroups_partVertex h' E' hi'] at h1
    refine h1.symm.trans (exists_congr fun w => and_congr_right fun _ => ?_)
    rw [Subgroup.map_map]
  have key := hasSeifertType_map_iff_of_edgeSubgroups_eq hE.isPieceVertex hE'.isPieceVertex
    (injective_map_partialUnion h E hi _)
    ((injective_map_partialUnion h' E' hi' _).comp ζ.injective) (range_partialHom h E hi c)
    (by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 ζ.surjective, ← MonoidHom.range_eq_map,
      range_partialHom h' E' hi' c])
    hedge ht' (ε := ε) (g := g) (α := α) (β := β)
    (u := FundamentalGroup.map (partialInclusion h hFE) _ u)
  have hval' : ∀ x, (partialHom h' E' c).comp ζ.toMonoidHom
      (FundamentalGroup.map (partialInclusion h hFE) _ x) = partialHom h' F' c (ξ x) := fun x =>
    (congrArg (partialHom h' E' c) (hmap x)).trans (partialHom_map h' hFE' c _)
  rw [partialHom_map, partialHom_map, hval', hval'] at key
  exact key

/-- **The common part of two unions** with the same second part `B` keeps the types of the fibre
classes that are visible in `B`. -/
theorem exists_typedCommonPart (hE : HasFreeSides h E hi c) (hE' : HasFreeSides h' E' hi' c) :
    ∃ (H : Type) (_ : Group H) (k : FundamentalGroup B.carrier c →* H)
      (f : H →* FundamentalGroup X.carrier (unionRight h c))
      (f' : H →* FundamentalGroup X'.carrier (unionRight h' c)),
      f.comp k = FundamentalGroup.map (unionRight h) c ∧
      f'.comp k = FundamentalGroup.map (unionRight h') c ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (unionRight h c)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v f) ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X'.carrier (unionRight h' c)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v f') ∧
      (KeepsVisibleTypes (FundamentalGroup.map (unionRight h) c).range f f' ∧
        KeepsVisibleTypes (FundamentalGroup.map (unionRight h') c).range f' f) ∧
      ∀ {G : Type} [Group G] (ρ : PathTransport X.carrier G) (ρ' : PathTransport X'.carrier G),
        ρ.comap (unionRight h) = ρ'.comap (unionRight h') →
        φ.SameMark ((ρ.comap (unionLeft h)).comap (inclusionMap (boundaryPart A F)))
          ((ρ'.comap (unionLeft h')).comap (inclusionMap (boundaryPart A' F'))) →
        ∀ x, ρ.holonomyHom _ (f x) = ρ'.holonomyHom _ (f' x) := by
  obtain ⟨ξ, hξ, hρ, -⟩ := exists_exchange_partialUnion h h' φ c
  obtain ⟨h1, h2, h3, h4, h5⟩ := commonPart_of_exchange h h' hi hi' hξ hρ
  refine ⟨_, inferInstance, _, _, _, h1, h2, h3, h4, ⟨fun hv _ _ _ _ _ ht => ?_,
    fun hv _ _ _ _ _ ht => ?_⟩, h5⟩
  · refine (hasSeifertType_exchange_iff h h' hi hi' hFE hFE' hψ hends hρ hE hE' (.inl ?_)).1 ht
    have h6 := partialHom_map h hFE c
    exact hE.isFibreClass (by rw [h6]; exact ht.1) (by rw [h6]; exact hv)
  · refine (hasSeifertType_exchange_iff h h' hi hi' hFE hFE' hψ hends hρ hE hE' (.inr ?_)).2 ht
    have h6 := partialHom_map h' hFE' c
    exact hE'.isFibreClass (by rw [h6]; exact ht.1) (by rw [h6]; exact hv)

end UniversalPairing
