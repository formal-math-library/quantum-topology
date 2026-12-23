/-
Isomorphisms of marked connections which lift to determinant one off collared hypersurfaces.
-/
import Canon.Lemmas.FurtherProofs.Excision.Obstruction
import Canon.Lemmas.FurtherProofs.Excision.TwistedSymmetry

/-!
# Isomorphisms twisted by the duals of collared hypersurfaces

An isomorphism of marked bifold connections which lifts to determinant one off collared
hypersurfaces is twisted by their duals, if the marked part of each hypersurface is connected.  The
tori of an excision are of this kind: the curve crosses them in finitely many points.

## Main results

* `FarTopology.Excision.isTwistedIso_iff_of_collars`
* `FarTopology.Excision.isTwistedIso_tori_iff`
-/

open scoped Manifold
open Set Topology InstantonWeb

namespace FarTopology.Excision

section Collars

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {K w D : Set M} {A : BifoldAtlas n I M K}

/-- **Isomorphisms twisted by the duals of collared hypersurfaces** are those which lift to
determinant one off the hypersurfaces. -/
theorem isTwistedIso_iff_of_collars {ι : Type*} [Finite ι] {Z : ι → Type*}
    [∀ k, TopologicalSpace (Z k)] {c : ∀ k, Z k × ℝ → M} (hc : ∀ k, IsOpenEmbedding (c k))
    (hdisj : Pairwise fun k l => Disjoint (range (c k)) (range (c l)))
    (hclosed : ∀ k, IsClosed (c k '' (univ ×ˢ Icc (-1) 1)))
    (hconn : ∀ k, IsPreconnected {p | c k (p, 0) ∉ K ∪ w})
    (hD : ⋃ k, (range fun p => c k (p, 0)) = D) {α α' : MarkedConnection A univ w}
    {τ : FrameZeroForm A} :
    IsTwistedIso (dualClasses D) α α' τ ↔
      α.bundle.IsBundleIso α'.bundle τ ∧ Carries τ α.form α'.form ∧
        α.spin.IsCompatible α'.spin ((univ \ (K ∪ w)) \ D) τ := by
  subst hD
  refine ⟨fun h => ⟨h.1, h.2.1, h.isCompatible (isClosed_iUnion_of_finite fun k => ?_)⟩,
    fun h => ⟨h.1, h.2.1, exists_hasObstruction_of_collars hc hdisj hclosed hconn _ _ h.1 h.2.2⟩⟩
  convert (hclosed k).sdiff ((hc k).isOpenMap _
    (isOpen_univ.prod (isOpen_compl_singleton (x := 0))))
  rw [← image_sdiff (hc k).injective]
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p, 0), by simp, rfl⟩
  · rintro ⟨⟨p, s⟩, ⟨-, h⟩, rfl⟩
    obtain rfl : s = 0 := by simpa using h
    exact ⟨p, rfl⟩

end Collars

/-- A torus less finitely many points is connected. -/
theorem isPreconnected_compl_feet (F : Finset (Circle × Circle)) :
    IsPreconnected (F : Set (Circle × Circle))ᶜ := by
  have h1 : ∀ a : Circle, (Circle.exp ⁻¹' {a}).Countable := fun a =>
    (countable_range fun m : ℤ => Complex.arg a + m * (2 * Real.pi)).mono fun x hx => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((mem_singleton_iff.1 hx).trans (Circle.exp_arg a).symm)
      exact ⟨m, hm.symm⟩
  have h2 : (Prod.map Circle.exp Circle.exp ⁻¹' (F : Set (Circle × Circle))).Countable := by
    rw [← biUnion_of_singleton (F : Set (Circle × Circle)), preimage_iUnion₂]
    refine F.countable_toSet.biUnion fun p _ => ?_
    rw [← singleton_prod_singleton]
    exact (h1 p.1).prod (h1 p.2)
  have h3 : Function.Surjective (Prod.map Circle.exp Circle.exp) :=
    Function.Surjective.prodMap (fun a => ⟨_, Circle.exp_arg a⟩) fun a => ⟨_, Circle.exp_arg a⟩
  rw [← image_preimage_eq (F : Set (Circle × Circle))ᶜ h3]
  exact (h2.isConnected_compl_of_one_lt_rank (by norm_num)).isPreconnected.image _ (by fun_prop)

variable {X X' : TwistedLink}

/-- **Isomorphisms twisted by the duals of the tori** of an excision are those which lift to
determinant one off the tori. -/
theorem isTwistedIso_tori_iff (D : TorusExcision X X') {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
    {c c' : MarkedConnection A univ X.curve} {τ : FrameZeroForm A} :
    IsTwistedIso (dualClasses D.tori) c c' τ ↔
      c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧
        c.spin.IsCompatible c'.spin ((univ \ (X.link ∪ X.curve)) \ D.tori) τ := by
  refine isTwistedIso_iff_of_collars (c := D.collar) (fun k => (D.isCollarPair.1 k).1) ?_
    (fun k => ((isCompact_univ.prod isCompact_Icc).image
      (D.isCollarPair.1 k).1.continuous).isClosed) (fun k => ?_) rfl
  · intro k l h
    fin_cases k <;> fin_cases l
    exacts [absurd rfl h, D.isCollarPair.2, D.isCollarPair.2.symm, absurd rfl h]
  · convert isPreconnected_compl_feet D.feet using 1
    ext p
    have h1 : D.collar k (p, 0) ∉ X.link := disjoint_left.1 (D.isCollarPair.1 k).2.2.2.1 ⟨_, rfl⟩
    have h2 := congrArg ((p, (0 : ℝ)) ∈ ·) (D.isCollarPair.1 k).2.2.2.2
    simpa [h1] using not_congr (iff_of_eq h2)

end FarTopology.Excision
