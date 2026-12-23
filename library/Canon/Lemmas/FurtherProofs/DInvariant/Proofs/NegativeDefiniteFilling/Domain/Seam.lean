import Canon.Lemmas.NegativeDefiniteFilling.Domain.Excision
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Radical

/-!
# A cut which keeps the classes of degree two

Let a filling `X` of a manifold without rational classes of degree one be cut into a filling `Z`
of `N` and a bordism `W₂` from `N`, so that `Z` has no rational classes of degree one and those
of degree two of `X` restrict isomorphically to `Z`.  Then classes of degree one of `N` extend
over `W₂`; those of degree two of `W₂` are orthogonal to them on `N`, so vanish there; so the
classes of `Z` lift uniquely relative to `N`, `N` has no classes of degree one and `W₂` none of
degree two.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.isRelativeRestrictionBijective_seam`: unique lifts on
  `Z`.
* `FurtherProofs.DInvariant.FloerAnalysis.subsingleton_seam`: no classes of degree one on `N`.
* `FurtherProofs.DInvariant.FloerAnalysis.subsingleton_piece`: no classes of degree two on `W₂`.
  -/

open scoped Manifold ContDiff

open Set Function Topology AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- The rational classes of a space, relative to nothing. -/
@[reducible]
private def H (U : Type) [TopologicalSpace U] (k : ℕ) := relativeCohomology ℚ U ℚ (∅ : Set U) k

/-- Pull-back of absolute classes. -/
@[reducible]
private def res {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (f : C(U, V)) (k : ℕ) :
    H V k →ₗ[ℚ] H U k :=
  relativeCohomology.map ℚ ℚ k f (mapsTo_empty _ _)

/-- A class on an embedded space is the pull-back of one on the image. -/
private theorem exists_range_map_eq {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {k : ℕ}
    (i : C(U, V)) (hi : IsEmbedding i) (u : H U k) :
    ∃ u' : relativeCohomology ℚ ↥(range i) ℚ (Subtype.val ⁻¹' (∅ : Set V)) k,
      relativeCohomology.map ℚ ℚ k ⟨fun x => ⟨i x, mem_range_self x⟩,
        i.continuous.subtype_mk _⟩ (mapsTo_empty _ _) u' = u := by
  let e : C(↥(range i), U) := hi.toHomeomorph.symm
  refine ⟨relativeCohomology.map ℚ ℚ k e (fun _ hx => hx.elim) u, ?_⟩
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show singularCochainMap ℚ ℚ k _ (singularCochainMap ℚ ℚ k e φ.1) = φ.1
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
  let s : C(U, ↥(range i)) := ⟨fun x => ⟨i x, mem_range_self x⟩, i.continuous.subtype_mk _⟩
  refine Eq.trans (congrArg (fun g : C(U, U) => singularCochainMap ℚ ℚ k g φ.1)
    (show e.comp s = ContinuousMap.id U from
      ContinuousMap.ext fun x => hi.toHomeomorph.symm_apply_apply x)) ?_
  rw [singularCochainMap_id, LinearMap.id_apply]

variable {N P : BordismB.ClosedOrientedManifold 3}
  {Z : BordismB (BordismB.ClosedOrientedManifold.empty 3) N} {W₂ : BordismB N P}
  {X : BordismB (BordismB.ClosedOrientedManifold.empty 3) P} {j₁ : Z.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} (h : BordismB.IsGluing Z W₂ X j₁ j₂)
  [Subsingleton (H Z.carrier 1)]

include h

/-- A class of degree one of the seam extends over the second piece. -/
theorem surjective_restrict_seam (hinj : Injective (res ⟨j₁, h.continuous_left⟩ 2)) :
    Surjective (res W₂.inEnd 1) := by
  intro u
  let f₁ : C(Z.carrier, X.carrier) := ⟨j₁, h.continuous_left⟩
  let f₂ : C(W₂.carrier, X.carrier) := ⟨j₂, h.continuous_right⟩
  have hS : MapsTo f₁ (range Z.outEnd) (range f₂) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y).symm⟩
  obtain ⟨u', rfl⟩ := exists_range_map_eq Z.outEnd Z.isClosedEmbedding_outCollar_zero.isEmbedding u
  obtain ⟨e, he⟩ := (h.bijective_relativeCohomology_left ℚ 2 hS).2
    (relativeCohomology.connecting ℚ ℚ (range Z.outEnd) _ 1 u')
  have hid : MapsTo (ContinuousMap.id X.carrier) (∅ : Set X.carrier) (range f₂) :=
    mapsTo_empty _ _
  have hz : relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X.carrier) hid e = 0 := by
    refine hinj ?_
    rw [map_zero, ← relativeCohomology.map_id_connecting ℚ ℚ (T := (∅ : Set Z.carrier)) 1
      (mapsTo_empty _ _) u']
    show _ = relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) _
      (relativeCohomology.connecting ℚ ℚ _ _ 1 u')
    rw [← he]
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ e
    rfl
  obtain ⟨u'', rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℚ ℚ 1 hid e hz
  let f' : C(↥(range Z.outEnd), ↥(range f₂)) :=
    ⟨fun s => ⟨f₁ s, hS s.2⟩, (f₁.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let t : C(W₂.carrier, ↥(range f₂)) :=
    ⟨fun x => ⟨f₂ x, mem_range_self x⟩, f₂.continuous.subtype_mk _⟩
  rw [relativeCohomology.map_connecting ℚ ℚ f₁ hS f' (fun _ => rfl)
    (T' := Subtype.val ⁻¹' (∅ : Set Z.carrier)) (fun _ hx => hx.elim) 1 u''] at he
  have hι : MapsTo ((ContinuousMap.id Z.carrier).restrict (range Z.outEnd))
      (Subtype.val ⁻¹' (∅ : Set Z.carrier)) (∅ : Set Z.carrier) := fun _ hx => hx
  obtain ⟨w, hw⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℚ ℚ 1
    (empty_subset _) hι (u' - relativeCohomology.map ℚ ℚ 1 f' (fun _ hx => hx.elim) u'')
    (by rw [map_sub, he, sub_self])
  rw [Subsingleton.elim w 0, map_zero, eq_comm, sub_eq_zero] at hw
  refine ⟨relativeCohomology.map ℚ ℚ 1 t (mapsTo_empty _ _) u'', ?_⟩
  rw [hw]
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ u''
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show singularCochainMap ℚ ℚ 1 W₂.inEnd (singularCochainMap ℚ ℚ 1 t φ.1) =
    singularCochainMap ℚ ℚ 1 _ (singularCochainMap ℚ ℚ 1 f' φ.1)
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
    ← singularCochainMap_comp]
  exact congrArg (fun g : C(N.carrier, _) => singularCochainMap ℚ ℚ 1 g φ.1)
    (ContinuousMap.ext fun y =>
      Subtype.ext (DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y).symm)

omit [Subsingleton (H Z.carrier 1)] h in
/-- The value of the cup product of two classes on a cycle. -/
private theorem exists_cupValue {U : Type} [TopologicalSpace U] {y : singularChain U (2 + 1)}
    (hy : singularChainBoundary U (2 + 1) y = 0) :
    ∃ B : H U 2 →ₗ[ℚ] H U 1 →ₗ[ℚ] ℚ, ∀ φ ψ, B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 1 φ.1 ψ.1) y :=
  ⟨(relativeCupProduct (LinearMap.mul ℚ ℚ)).compr₂
    (relativeCohomology.evalChain ℚ ℚ y (by rw [hy]; exact Submodule.zero_mem _)),
    fun _ _ => rfl⟩

variable [Subsingleton (H P.carrier 1)] (hres : Bijective (res ⟨j₁, h.continuous_left⟩ 2))

include hres

/-- A class of degree two of the second piece vanishes on the seam. -/
theorem map_inEnd_eq_zero (c : H W₂.carrier 2) : res W₂.inEnd 2 c = 0 := by
  have hO : IsOrientation fun (z : singularChain N.carrier (2 + 1)) x =>
      Manifold.IsLocalCycleAt N.orientation z x :=
    Manifold.isOrientation_isLocalCycleAt N.orientation finrank_euclideanSpace_fin (by norm_num)
      fun _ => BoundarylessManifold.isInteriorPoint
  have hbd : ∀ (M : BordismB.ClosedOrientedManifold 3) (y : singularChain M.carrier (2 + 1)),
      Manifold.IsFundamentalCycle M.orientation y → singularChainBoundary M.carrier (2 + 1) y = 0 :=
    fun M y hy => eq_zero_of_mem_singularChainsIn_of_disjoint (S := (∅ : Set M.carrier))
      (T := ∅) (by simp) ((ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M.carrier)) ▸ hy.2.1)
      ((ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M.carrier)) ▸ hy.2.1)
  obtain ⟨y, hy⟩ := N.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := P.exists_isFundamentalCycle
  obtain ⟨w, -, hw⟩ := W₂.exists_isFundamentalCycle_boundary_eq hy hy'
  obtain ⟨B, hB⟩ := exists_cupValue (hbd N y hy)
  obtain ⟨B', hB'⟩ := exists_cupValue (hbd P y' hy')
  -- orthogonal to the classes of degree one
  have horth : ∀ u, B (res W₂.inEnd 2 c) u = 0 := fun u => by
    obtain ⟨v, rfl⟩ := surjective_restrict_seam h hres.1 u
    have h0 : B' (res W₂.outEnd 2 c) (res W₂.outEnd 1 v) = 0 := by
      rw [Subsingleton.elim (res W₂.outEnd 1 v) 0, map_zero]
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    set χ := cochainCup (LinearMap.mul ℚ ℚ) 2 1 φ.1 ψ.1
    have hδ : singularCoboundary ℚ W₂.carrier ℚ (2 + 1) χ = 0 :=
      mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ) φ.2.2 ψ.2.2)
    have hχ : Finsupp.linearCombination ℤ χ (singularChainBoundary W₂.carrier (2 + 1 + 1) w) =
        0 := by
      rw [← linearCombination_singularCoboundaryTo (R := ℚ) (2 + 1 + 1) χ w]
      show Finsupp.linearCombination ℤ (singularCoboundary ℚ W₂.carrier ℚ (2 + 1) χ) w = 0
      rw [hδ, linearCombination_zero_cochain]
    have key : ∀ {U : Type} [TopologicalSpace U] (i : C(U, W₂.carrier))
        (B : H U 2 →ₗ[ℚ] H U 1 →ₗ[ℚ] ℚ) (z : singularChain U (2 + 1)),
        (∀ φ ψ, B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 1 φ.1 ψ.1) z) →
        B (res i 2 (Submodule.Quotient.mk φ)) (res i 1 (Submodule.Quotient.mk ψ)) =
          Finsupp.linearCombination ℤ χ (singularChainPush (2 + 1) i z) := fun i B z hB => by
      rw [show res i 2 (Submodule.Quotient.mk φ) =
          Submodule.Quotient.mk (relativeCocycleMap ℚ ℚ 2 i (mapsTo_empty _ _) φ) from rfl,
        show res i 1 (Submodule.Quotient.mk ψ) =
          Submodule.Quotient.mk (relativeCocycleMap ℚ ℚ 1 i (mapsTo_empty _ _) ψ) from rfl, hB,
        ← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCup]
      rfl
    rw [hw, map_sub, ← key W₂.outEnd B' y' hB', ← key W₂.inEnd B y hB, h0, zero_sub,
      neg_eq_zero] at hχ
    exact hχ
  -- Poincaré duality
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (res W₂.inEnd 2 c)
  rw [← hx] at horth ⊢
  have hxc : (x.1 : singularCochain N.carrier ℚ 2) ∈ cocyclesOn (univ : Set N.carrier) 2 := by
    rw [cocyclesOn_univ]
    exact x.2.2
  have hmem := (Oriented.isPoincareDualityOn_univ hO (by norm_num)).mem_coboundariesOn hxc
    fun q hq φ hφ => by
      obtain rfl : q = 1 := by omega
      rw [Oriented.cupPairing_eq hO isOpen_univ hq hxc hφ.2 isCompact_univ (subset_univ _)
        (fun σ hσ => (hσ (stdSimplex.vertex 0) (mem_univ _)).elim)
        ((mem_singularChainsIn_iff y).2 fun _ _ _ => mem_univ _)
        ⟨(hbd N y hy) ▸ Submodule.zero_mem _,
          fun p _ => hy.2.2 p BoundarylessManifold.isInteriorPoint⟩]
      exact (hB x ⟨φ, mem_relativeCochains_iff_forall.2 fun σ hσ =>
        (hσ (stdSimplex.vertex 0)).elim, hφ.2⟩).symm.trans (horth _)
  refine (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).1 ?_
  rw [map_zero]
  exact (singularCohomologyB.mk_eq_zero_iff (φ := ⟨x.1, x.2.2⟩)).2
    (by rw [coboundariesOn_univ] at hmem; exact hmem)

/-- **Unique lifts on the first piece.** -/
theorem isRelativeRestrictionBijective_seam :
    IsRelativeRestrictionBijective ℚ Z.carrier ℚ ((𝓡∂ 4).boundary Z.carrier) 2 := by
  refine isRelativeRestrictionBijective_of_surjective Z fun a => ?_
  obtain ⟨a, rfl⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).2 a
  have ha : res Z.outEnd 2 a = 0 := by
    obtain ⟨c, rfl⟩ := hres.2 a
    refine Eq.trans ?_ (map_inEnd_eq_zero h hres (res ⟨j₂, h.continuous_right⟩ 2 c))
    rw [relativeCohomology.map_map ℚ ℚ 2 _ _ _ _ _ (mapsTo_empty _ _),
      relativeCohomology.map_map ℚ ℚ 2 _ _ _ _ _ (mapsTo_empty _ _)]
    simp only [h.comp_outEnd_eq_comp_inEnd]
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_eq_zero ℚ 2 Z.inEnd Z.outEnd
    Z.isClosedEmbedding_inCollar_zero Z.isClosedEmbedding_outCollar_zero
    (by rw [range_eq_empty Z.inEnd]; exact disjoint_bot_left) a
    (by
      obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (res Z.inEnd 2 a)
      rw [← hφ, show φ = 0 from Subtype.ext (funext fun σ =>
        isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0)))]
      rfl) ha
  rw [relativeCohomology.forget_map_id]
  exact ⟨relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _)
    (fun x hx => (boundary_eq_range_ends Z).le hx) d,
    relativeCohomology.forget_map_id ℚ ℚ 2 _ d⟩

/-- **The seam has no rational classes of degree one.** -/
theorem subsingleton_seam : Subsingleton (H N.carrier 1) := by
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨u', rfl⟩ := exists_range_map_eq Z.outEnd Z.isClosedEmbedding_outCollar_zero.isEmbedding u
  have hb : (𝓡∂ 4).boundary Z.carrier = range Z.outEnd := by
    rw [boundary_eq_range_ends, range_eq_empty Z.inEnd, empty_union]
  have hinj := (isRelativeRestrictionBijective_seam h hres).1
  rw [hb] at hinj
  have h0 : relativeCohomology.connecting ℚ ℚ (range Z.outEnd)
      (Subtype.val ⁻¹' (∅ : Set Z.carrier)) 1 u' = 0 := by
    refine hinj ?_
    rw [map_zero, ← relativeCohomology.forget_map_id ℚ ℚ 2 (mapsTo_empty _ _),
      relativeCohomology.map_id_connecting ℚ ℚ 1 (mapsTo_empty _ _), map_zero]
  obtain ⟨w, rfl⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℚ ℚ 1
    (empty_subset _) (fun _ hx => hx) u' h0
  rw [Subsingleton.elim w 0, map_zero, map_zero]

/-- **The second piece has no rational classes of degree two.** -/
theorem subsingleton_piece : Subsingleton (H W₂.carrier 2) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  let f₁ : C(Z.carrier, X.carrier) := ⟨j₁, h.continuous_left⟩
  have hS : MapsTo (⟨j₂, h.continuous_right⟩ : C(W₂.carrier, X.carrier)) (range W₂.inEnd)
      (range f₁) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y⟩
  have hi : IsEmbedding W₂.inEnd := W₂.isClosedEmbedding_inCollar_zero.isEmbedding
  let s : C(↥(range W₂.inEnd), N.carrier) := hi.toHomeomorph.symm
  have hι : MapsTo ((ContinuousMap.id W₂.carrier).restrict (range W₂.inEnd))
      (Subtype.val ⁻¹' (∅ : Set W₂.carrier)) (∅ : Set W₂.carrier) := fun _ hx => hx
  have hv : relativeCohomology.map ℚ ℚ 2 _ hι v = 0 := by
    have e : W₂.inEnd.comp s = (ContinuousMap.id W₂.carrier).restrict (range W₂.inEnd) :=
      ContinuousMap.ext fun x => congrArg Subtype.val
        (hi.toHomeomorph.apply_symm_apply x)
    have h' : relativeCohomology.map ℚ ℚ 2 (W₂.inEnd.comp s) (e ▸ hι) v = 0 := by
      rw [← relativeCohomology.map_map ℚ ℚ 2 W₂.inEnd s (mapsTo_empty _ ∅) (fun _ hx => hx.elim)]
      rw [map_inEnd_eq_zero h hres, map_zero]
    simpa only [e] using h'
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℚ ℚ 2
    (mapsTo_empty _ _) hι v hv
  obtain ⟨e, rfl⟩ := (h.bijective_relativeCohomology_right ℚ 2 hS).2 d
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  have hε : relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X.carrier)
      (mapsTo_empty _ (range f₁)) (Submodule.Quotient.mk φ) = 0 := by
    refine hres.1 ?_
    rw [map_zero]
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
    show singularCochainMap ℚ ℚ 2 f₁ φ.1 = 0
    funext σ
    exact mem_relativeCochains_iff_forall.1 φ.2.1 _ fun t => by
      rw [toMap_toSSet_map]
      exact mem_range_self _
  refine Eq.trans ?_ ((congrArg (res ⟨j₂, h.continuous_right⟩ 2) hε).trans (map_zero _))
  rfl

end FurtherProofs.DInvariant.FloerAnalysis

end
