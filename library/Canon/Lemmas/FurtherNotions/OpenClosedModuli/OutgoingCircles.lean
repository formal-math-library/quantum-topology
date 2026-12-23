/-
The cohomology of the outgoing circles of a family of surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CollarCircle
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.EndCohomology
import Canon.Lemmas.RelativeCohomology.DisjointUnion
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TripleGluing

/-!
# The cohomology of outgoing circles

The cohomology of the outgoing collars of a family of surfaces, relative to the open ones, is that
of its outgoing circles.  It is determined by values at points in degree `0` and by values on the
circles in degree `1`.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_dualEquiv`: the two cohomology groups of the outgoing circles
  are isomorphic.
-/

open AlgebraicTopology ChainFactorization Function Module Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- The cohomology of a disjoint union is the product of that of its parts. -/
theorem bijective_map_sigmaMk {ι : Type} {Y : ι → Type} [∀ k, TopologicalSpace (Y k)] (i : ℕ) :
    Bijective fun (x : relativeCohomology ℤ (Σ k, Y k) ℤ ∅ i) k => relativeCohomology.map ℤ ℤ i
      (.sigmaMk k) (mapsTo_empty (Sigma.mk k) (∅ : Set (Σ k, Y k))) x := by
  constructor
  · intro x y h
    rw [← sub_eq_zero]
    refine relativeCohomology.eq_zero_of_forall_map_sigmaMk_eq_zero fun k => ?_
    rw [map_sub, sub_eq_zero]
    exact congrFun h k
  · intro x
    choose φ hφ using fun k => Submodule.Quotient.mk_surjective _ (x k)
    obtain ⟨η, hη⟩ := exists_forall_singularCochainMap_sigmaMk_eq (R := ℤ) fun k => (φ k).1
    refine ⟨Submodule.Quotient.mk ⟨η, ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
      (hσ (stdSimplex.vertex 0)).elim, ?_⟩⟩, funext fun k => ?_⟩
    · refine singularCochain_ext_sigmaMk (R := ℤ) fun k => ?_
      rw [singularCochainMap_singularCoboundary, hη, map_zero]
      exact (φ k).2.2
    · refine (relativeCohomology.map_mk ℤ ℤ _ _ _ _).trans (Eq.trans ?_ (hφ k))
      exact congrArg Submodule.Quotient.mk (Subtype.ext (hη k))

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

theorem isOpenEmbedding_circleMap (X : OpenClosedFamily α β n) :
    Topology.IsOpenEmbedding (circleMap X) := by
  refine .of_continuous_injective_isOpenMap (circleMap X).continuous ?_
    (isOpenMap_sigma.2 fun k => (isOpenEmbedding_endMap X (.inl k)).isOpenMap)
  rintro ⟨k, p⟩ ⟨l, q⟩ h
  obtain rfl : k = l := by
    by_contra hkl
    exact endMap_ne X _ _ (Sum.inl_injective.ne hkl) p q h
  exact congrArg (Sigma.mk k) ((isOpenEmbedding_endMap X _).injective h)

open FurtherNotions in
/-- A family is glued from itself and its outgoing closed collars. -/
theorem isPairGluing_circleMap (X : OpenClosedFamily α β n) :
    IsPairGluing (outgoingEnds X) (∅ : Set (Σ k, ClosedCollar β n k)) X.outgoingPart
      (.id _ : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × X.carrier)) (circleMap X) where
  left := .id
  right := isOpenEmbedding_circleMap X
  mem_range z := .inl ⟨z, rfl⟩
  isOpen := by
    rw [show X.outgoingPart = ⋃ k, range (endMap X (.inr k)) from ext fun q => by
      rw [X.mem_outgoingPart, mem_iUnion]
      rfl]
    exact isOpen_iUnion fun k => (isOpenEmbedding_endMap X _).isOpen_range
  mem_left q := by
    refine mem_outgoingEnds.trans ⟨?_, ?_⟩
    · rintro ⟨k | k, p, h⟩
      · exact .inr ⟨⟨k, p⟩, h⟩
      · exact .inl ((X.mem_outgoingPart q).2 ⟨k, p, h⟩)
    · rintro (h | ⟨p, h⟩)
      · exact ((X.mem_outgoingPart q).1 h).imp' .inr fun _ => id
      · exact ⟨_, p.2, h⟩
  mem_right q := by
    refine ⟨False.elim, fun h => ?_⟩
    obtain ⟨k, p, h⟩ := (X.mem_outgoingPart _).1 h
    exact endMap_ne X _ _ Sum.inr_ne_inl p q.2 h
  exists_cocycle c := by
    obtain ⟨e, he⟩ := X.exists_cocycle_outgoing fun k => k.rec
      (fun k => (relRestrict (.sigmaMk k) (mapsTo_empty (Sigma.mk k) ∅)).φ₁ c) fun _ => 0
    have hc : (relRestrict (circleMap X) (mapsTo_empty _ ∅)).φ₁ e = c := by
      refine sub_eq_zero.1 (Subtype.ext (funext fun x => funext fun y => funext fun p =>
        IsRelCocycle.eq_zero_of_iUnion (Subtype.prop _) (W := fun k => range (Sigma.mk k))
          (fun k => isOpen_range_sigmaMk) (B := univ) (fun q _ => mem_iUnion.2 ⟨q.1, q.2, rfl⟩)
            (fun k x y q _ hq => sub_eq_zero.2 ?_) p fun _ => trivial))
      let r := liftPath Topology.IsOpenEmbedding.sigmaMk q hq
      refine (VanKampen.congr_of_forall_eq e.1 _ (r.map (endMap X (.inl k)).continuous)
        fun t => ?_).trans ((he (.inl k) r).trans
          (VanKampen.congr_of_forall_eq c.1 _ _ fun t => ?_))
      · exact congrArg (circleMap X) (apply_liftPath Topology.IsOpenEmbedding.sigmaMk q hq t).symm
      · exact apply_liftPath Topology.IsOpenEmbedding.sigmaMk q hq t
    refine ⟨⟨e.1, e.2.trans, e.2.homotopic, fun p hp => ?_⟩, fun {x y x' y'} p q h => ?_⟩
    · refine e.2.eq_zero_of_iUnion (W := fun k => range (endMap X (.inr k)))
        (fun k => (isOpenEmbedding_endMap X _).isOpen_range)
          (fun q hq => mem_iUnion.2 ((X.mem_outgoingPart q).1 hq)) (fun k x y q _ hq => ?_) p hp
      refine (VanKampen.congr_of_forall_eq e.1 _ _ fun t => (apply_liftPath
        (isOpenEmbedding_endMap X _) q hq t).symm).trans (he (.inr k) _)
    · refine (VanKampen.congr_of_forall_eq e.1 p (q.map (circleMap X).continuous) h).trans ?_
      exact congrFun (congrFun (congrFun (congrArg Subtype.val hc) _) _) q

theorem outgoingEnds_eq (X : OpenClosedFamily α β n) :
    outgoingEnds X = X.outgoingPart ∪ range (circleMap X) :=
  ext fun q => (isPairGluing_circleMap X).mem_left q

/-- The restriction of classes on the closed collars to one of them. -/
abbrev restrictCollar (i : ℕ) (k : Fin β.numClosed) :
    relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ i →ₗ[ℤ]
      relativeCohomology ℤ (ClosedCollar β n k) ℤ ∅ i :=
  relativeCohomology.map ℤ ℤ i (.sigmaMk k) (mapsTo_empty (Sigma.mk k) ∅)

/-- The cohomology of the closed collars in degree `0` is that in degree `1`. -/
theorem exists_dualEquiv (β : OpenClosedBoundary L) (n : ℕ) :
    ∃ D : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 0 ≃ₗ[ℤ]
      relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 1, (∀ a b, AreDual a b ↔ D a = b) ∧
        Nonempty (Basis (Fin β.numClosed) ℤ
          (relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 0)) := by
  choose f hf using fun k : Fin β.numClosed => exists_collarValue (n := n) k
  let b : ExtendedSimplex n := Classical.arbitrary _
  let e : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 0 ≃ₗ[ℤ] (Fin β.numClosed → ℤ) :=
    .ofBijective (LinearMap.pi fun k => (f k).toLinearMap ∘ₗ restrictCollar 0 k)
      ((Bijective.piMap fun k => (f k).bijective).comp (bijective_map_sigmaMk 0))
  let g : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 1 ≃ₗ[ℤ] (Fin β.numClosed → ℤ) :=
    .ofBijective (LinearMap.pi fun k =>
        relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b) ∘ₗ restrictCollar 1 k)
      ((Bijective.piMap fun k => bijective_evalLoop_circlePath k b).comp (bijective_map_sigmaMk 1))
  refine ⟨e.trans g.symm, fun x y => ?_, ⟨.ofEquivFun e⟩⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  exact ⟨fun h => funext fun k => (hf k _ _).1 (h k b), fun h k p => (hf k _ _).2
    ((congrFun h k).trans (LinearMap.congr_fun (evalLoop_circlePath_eq k b p) _))⟩

end FurtherNotions.OpenClosedModuli
