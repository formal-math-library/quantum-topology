/-
The path classes of the outer pieces are determined by the boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.BoundaryAutomorphisms
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.BoundaryPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Detection

/-!
# Uniqueness of the correspondence of the outer pieces

Let `A` be an irreducible three-manifold with boundary `S`, cut along tori so that the pieces that
meet `S` in a component of higher genus are atoroidal and those at the tori of `S` are collars.  Let
the classes of the paths between points of `S` in these pieces correspond to those of another space,
so that paths in `S` correspond to themselves.  There is only one such correspondence.

## Main results

* `UniversalPairing.OuterArcs.apply_eq_and_eq_one`: automorphisms of the group of an outer piece.
* `UniversalPairing.ArcEquiv.toEquiv_eq`: two correspondences are equal.
-/

open BordismB CategoryTheory Function NormalSurfaces.TorusUniqueness Set Topology
  FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

/-- **Two ways to read the arrows of a groupoid as elements of a group** differ by an automorphism
of the group, which is the identity up to conjugation by elements that belong to the objects. -/
theorem exists_mulEquiv_of_arrows {C I Λ : Type*} [Groupoid C] {o : I → C} [Group Λ]
    {e e' : ∀ i k, (o i ⟶ o k) ≃ Λ} (he : ∀ i k l p r, e i l (p ≫ r) = e k l r * e i k p)
    (he' : ∀ i k l p r, e' i l (p ≫ r) = e' k l r * e' i k p) (i : I) :
    ∃ (Φ : Λ ≃* Λ) (r : I → Λ), r i = 1 ∧
      (∀ k p, Φ (e k k p) = r k * e' k k p * (r k)⁻¹) ∧
        ((∀ x, Φ x = x) → (∀ k, r k = 1) → ∀ k p, e' i k p = e i k p) := by
  have h1 : ∀ {e : ∀ i k, (o i ⟶ o k) ≃ Λ}, (∀ i k l p r, e i l (p ≫ r) = e k l r * e i k p) →
      ∀ k, e k k (𝟙 _) = 1 := fun {e} he k => by simpa using he k k k (𝟙 _) (𝟙 _)
  have hinv : ∀ {e : ∀ i k, (o i ⟶ o k) ≃ Λ}, (∀ i k l p r, e i l (p ≫ r) = e k l r * e i k p) →
      ∀ k l p, e l k (inv p) = (e k l p)⁻¹ := fun {e} he k l p =>
    eq_inv_of_mul_eq_one_left (by rw [← he, IsIso.hom_inv_id, h1 he])
  let u : ∀ k, o i ⟶ o k := fun k => (e i k).symm 1
  have hu : ∀ k, e i k (u k) = 1 := fun k => (e i k).apply_symm_apply 1
  have hui : u i = 𝟙 _ := (e i i).injective ((hu i).trans (h1 he i).symm)
  let Φ : Λ ≃* Λ := { (e i i).symm.trans (e' i i) with
    map_mul' := fun x y => by
      obtain ⟨p, rfl⟩ := (e i i).surjective x
      obtain ⟨r, rfl⟩ := (e i i).surjective y
      simp [← he, he'] }
  have hΦ : ∀ p, Φ (e i i p) = e' i i p := fun p => congrArg (e' i i) ((e i i).symm_apply_apply p)
  refine ⟨Φ, fun k => (e' i k (u k))⁻¹, ?_, fun k p => ?_, fun h hr k p => ?_⟩
  · beta_reduce
    rw [hui, h1 he', inv_one]
  · have h2 : e i i (u k ≫ p ≫ inv (u k)) = e k k p := by
      rw [he i k, he k k, hinv he, hu, inv_one, one_mul, mul_one]
    rw [← h2, hΦ, he' i k, he' k k, hinv he', inv_inv]
  · have h3 : e' i k (u k) = 1 := inv_eq_one.1 (hr k)
    have h4 : e' i i (p ≫ inv (u k)) = e i i (p ≫ inv (u k)) := (hΦ _).symm.trans (h _)
    rwa [he' i k, he i k, hinv he', hinv he, h3, hu, inv_one, one_mul, one_mul] at h4

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {F : TopBandFamily A.carrier}
  {a : A.carrier}

/-- **Automorphisms of the group of an outer piece over the boundary are trivial**: those which are
inner on the groups of all components of the boundary, and the identity on one of them. -/
theorem OuterArcs.apply_eq_and_eq_one (hA : Manifold3.IsIrreducible A.carrier)
    {v : OuterPiece A F} (hv : IsGeomAtoroidal v.1) (Γ : OuterArcs A F a)
    {φ : FundamentalGroup v.1 (Γ.point v) ≃* FundamentalGroup v.1 (Γ.point v)}
    {r : {i // outerPiece A F i = v} → FundamentalGroup v.1 (Γ.point v)}
    (hφ : ∀ i c, φ (Γ.componentHom v i c) = r i * Γ.componentHom v i c * (r i)⁻¹)
    {i : {i // outerPiece A F i = v}} (hi : r i = 1) : (∀ y, φ y = y) ∧ ∀ k, r k = 1 := by
  obtain ⟨hV, hirr, _, _⟩ := isOrientableManifold_outerPiece hA v
  have hpc (i : {i // outerPiece A F i = v}) := pathConnectedSpace_component (Quotient.out i.1.1)
  have (i : {i // outerPiece A F i = v}) := (hpc i).1
  have (i : {i // outerPiece A F i = v}) := (hpc i).2
  have hφ' (i : {i // outerPiece A F i = v}) (c) : φ (peripheral (outerMap i) (Γ.inner v i) c) =
      r i * peripheral (outerMap i) (Γ.inner v i) c * (r i)⁻¹ := by
    obtain ⟨c', hc⟩ : peripheral (outerMap i) (Γ.inner v i) c ∈ (Γ.componentHom v i).range :=
      range_componentHom Γ v i ▸ ⟨c, rfl⟩
    rw [← hc]
    exact hφ i c'
  exact apply_eq_and_eq_one_of_peripheral hV hirr hv
    (fun i => isEmbedding_componentMap (boundaryInclusion_mem_outerPiece i))
    connectedComponentIn_outerMap (fun i j => disjoint_range_outerMap) (fun i => i.1.2)
    (fun y hy h => exists_mem_range_outerMap hy h) (Γ.inner v) hφ' hi

/-- The loop of a path class in the pieces that meet the boundary, along the arcs to the surface. -/
def OuterArcs.loop (Γ : OuterArcs A F a) (i k : nonTori S)
    (p : FundamentalGroupoid.mk (boundaryPartMap A F (Quotient.out i.1)) ⟶
      .mk (boundaryPartMap A F (Quotient.out k.1))) : FundamentalGroup A.carrier a :=
  arcLoop (P := boundaryPart A F) (x := boundaryPartMap A F (Quotient.out i.1))
    (y := boundaryPartMap A F (Quotient.out k.1)) (Γ.toSurface i) (Γ.toSurface k) p

/-- If there is such a path, both components lie in one piece, and the loops are its group. -/
theorem OuterArcs.mem_range_loop (Γ : OuterArcs A F a) {i k : nonTori S}
    {l : FundamentalGroup A.carrier a} : l ∈ range (Γ.loop i k) ↔
      outerPiece A F k = outerPiece A F i ∧ l ∈ (Γ.pieceHom (outerPiece A F i)).range := by
  have h : range (Γ.loop i k) = pieceArcs (boundaryPart A F) (Γ.toSurface i) (Γ.toSurface k) :=
    range_arcLoop _ _
  rw [h, pieceArcs_boundaryPart]
  exact Γ.mem_pieceArcs_toSurface

/-- The path classes of an outer piece as elements of its group. -/
theorem exists_arrowEquiv_outerPiece (Γ : OuterArcs A F a) (v : OuterPiece A F) :
    ∃ e : ∀ i k : {i // outerPiece A F i = v},
        (FundamentalGroupoid.mk (boundaryPartMap A F (Quotient.out i.1.1)) ⟶
          .mk (boundaryPartMap A F (Quotient.out k.1.1))) ≃ FundamentalGroup v.1 (Γ.point v),
      (∀ i k l p r, e i l (p ≫ r) = e k l r * e i k p) ∧
        ∀ i c, e i i (FundamentalGroup.map (boundaryPartMap A F) _ c) = Γ.componentHom v i c := by
  have hv : Injective (Γ.pieceHom v) := peripheral_outerPiece_injective (Γ.arc v)
  have hL (i k : nonTori S) : Injective (Γ.loop i k) :=
    arcLoop_injective _ _ (injective_map_boundaryPart _)
  have hr (i k : {i // outerPiece A F i = v}) {l : FundamentalGroup A.carrier a} :
      l ∈ range (Γ.loop i.1 k.1) ↔ l ∈ (Γ.pieceHom v).range := by
    obtain ⟨i, rfl⟩ := i
    exact Γ.mem_range_loop.trans (and_iff_right k.2)
  choose f hf using fun (i k : {i // outerPiece A F i = v}) p => (hr i k).1 ⟨p, rfl⟩
  refine ⟨fun i k => .ofBijective (f i k) ⟨fun p r h => hL i.1 k.1 ?_, fun x => ?_⟩,
    fun i k l p r => hv ?_, fun i c => hv ?_⟩
  · rw [← hf, ← hf, h]
  · obtain ⟨p, hp⟩ := (hr i k).2 ⟨x, rfl⟩
    exact ⟨p, hv ((hf i k p).trans hp)⟩
  · refine (hf i l _).trans ((arcLoop_comp _ (Γ.toSurface k.1) _ p r).trans ?_)
    exact (congrArg₂ (· * ·) (hf k l r) (hf i k p)).symm.trans (map_mul _ _ _).symm
  · exact (hf i i _).trans ((arcLoop_map _ _ c).trans (Γ.pieceHom_componentHom v i c).symm)

/-- **The correspondence of the path classes is unique.** -/
theorem ArcEquiv.toEquiv_eq [ConnectedSpace A.carrier] (hA : Manifold3.IsIrreducible A.carrier)
    (hF : ∀ v : OuterPiece A F, IsGeomAtoroidal v.1) (hT : HasTorusCollars A F) {O : Type}
    [TopologicalSpace O] {σ : C(S.carrier, O)} (φ φ' : ArcEquiv (boundaryPartMap A F) σ)
    (s t : S.carrier) : φ.toEquiv s t = φ'.toEquiv s t := by
  have hloc : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨a⟩ : Nonempty A.carrier := inferInstance
  obtain ⟨Γ⟩ := OuterArcs.nonempty A F a
  refine Equiv.ext fun p => ?_
  by_cases hs : ConnectedComponents.mk s ∈ nonTori S; swap
  · obtain ⟨β, rfl⟩ := hT s t hs p
    rw [φ.map_boundary, φ'.map_boundary]
  by_cases ht : ConnectedComponents.mk t ∈ nonTori S; swap
  · obtain ⟨β, rfl⟩ := exists_pathArrow_eq (hT t s ht) p
    rw [φ.map_boundary, φ'.map_boundary]
  have hj (s : S.carrier) : Joined (Quotient.out (ConnectedComponents.mk s)) s :=
    (connectedComponent_eq_iff_joined _ _).1
      (ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _))
  let i : nonTori S := ⟨_, hs⟩
  let k : nonTori S := ⟨_, ht⟩
  let β : Path (Quotient.out i.1) s := (hj s).somePath
  let γ : Path t (Quotient.out k.1) := (hj t).somePath.symm
  let p' := pathArrow (β.map (boundaryPartMap A F).continuous) ≫ p ≫
    pathArrow (γ.map (boundaryPartMap A F).continuous)
  have hp (φ : ArcEquiv (boundaryPartMap A F) σ) : φ.toEquiv _ _ p' =
      pathArrow (β.map σ.continuous) ≫ φ.toEquiv s t p ≫ pathArrow (γ.map σ.continuous) := by
    rw [φ.map_comp, φ.map_comp, φ.map_boundary, φ.map_boundary]
  suffices h : φ.toEquiv _ _ p' = φ'.toEquiv _ _ p' by
    rw [hp, hp] at h
    exact (cancel_mono (pathArrow (γ.map σ.continuous))).1
      ((cancel_epi (pathArrow (β.map σ.continuous))).1 h)
  have hik : outerPiece A F k = outerPiece A F i := (Γ.mem_range_loop.1 ⟨p', rfl⟩).1
  obtain ⟨e, he, hec⟩ := exists_arrowEquiv_outerPiece Γ (outerPiece A F i)
  obtain ⟨Φ, r, hr, hΦ, H⟩ := exists_mulEquiv_of_arrows
    (o := fun i : {k // outerPiece A F k = outerPiece A F i} =>
      FundamentalGroupoid.mk (boundaryPartMap A F (Quotient.out i.1.1))) he
    (e' := fun i k => (φ.toEquiv _ _).trans ((φ'.symm.toEquiv _ _).trans (e i k)))
    (fun i k l p r => by
      simp only [Equiv.trans_apply, φ.map_comp, φ'.symm.map_comp, he]) ⟨i, rfl⟩
  obtain ⟨h1, h2⟩ := Γ.apply_eq_and_eq_one hA (hF _) (φ := Φ) (r := r) (fun k c => by
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    rw [← hec]
    refine (hΦ k _).trans (congrArg (fun x => r k * e k k x * (r k)⁻¹) ?_)
    exact (φ'.toEquiv _ _).symm_apply_eq.2 ((φ.map_boundary δ).trans (φ'.map_boundary δ).symm)) hr
  exact (φ'.toEquiv _ _).symm_apply_eq.1 ((e _ _).injective (H h1 h2 ⟨k, hik⟩ p'))

end UniversalPairing
