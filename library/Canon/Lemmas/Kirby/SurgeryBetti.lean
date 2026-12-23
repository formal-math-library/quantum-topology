/-
The first Betti number of the result of a surgery.
-/
import Canon.Lemmas.FloerAnalysis.INV.FirstBetti
import Canon.Lemmas.Kirby.TraceUnique
import Canon.Lemmas.FurtherProofs.LaszloTransport.SurgeryNullity

/-!
# The first Betti number of the result of a surgery

The first Betti number of the result of surgery on a framed link is the nullity of the linking
matrix, as both are the dimension of the space of real characters of the fundamental group.

## Main results

* `AlgebraicTopology.finrank_characters`: the real characters of the fundamental group.
* `Kirby.toNat_bettiNumber_add_inertia`: the first Betti number of the result of a surgery.
-/

open AlgebraicTopology Metric Module
open scoped Manifold ContDiff TensorProduct

universe u

/-- The first Betti number of a path-connected space is the dimension of the space of real
characters of its fundamental group. -/
theorem AlgebraicTopology.finrank_characters {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) :
    finrank ℝ (Additive (FundamentalGroup X x) →+ ℝ) = (bettiNumber 1 X).toNat := by
  let A := Additive (Abelianization (FundamentalGroup X x))
  let q : (A →+ ℝ) →ₗ[ℝ] (Additive (FundamentalGroup X x) →+ ℝ) :=
    { toFun := fun f => f.comp (MonoidHom.toAdditive Abelianization.of)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hq : Function.Bijective q := by
    refine ⟨fun f g h => AddMonoidHom.ext fun a => ?_, fun f => ?_⟩
    · obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (s := commutator _) a.toMul
      have h1 := DFunLike.congr_fun h (Additive.ofMul y)
      rw [← ofMul_toMul a, ← hy]
      exact h1
    · exact ⟨AddMonoidHom.toMultiplicativeRight.symm (Abelianization.lift
        (AddMonoidHom.toMultiplicativeRight f)), AddMonoidHom.ext fun a => rfl⟩
  rw [← (LinearEquiv.ofBijective q hq).finrank_eq,
    ((addMonoidHomLequivInt ℝ).trans (LinearMap.liftBaseChangeEquiv ℝ)).finrank_eq,
    Subspace.dual_finrank_eq, (TensorProduct.isBaseChange ℤ A ℝ).finrank_eq,
    FloerAnalysis.INV.bettiNumber_one_eq_rank_abelianization x]
  rfl

/-- **The first Betti number of the result of surgery** on a framed link is the nullity of the
linking matrix. -/
theorem Kirby.toNat_bettiNumber_add_inertia {M : Type*} [TopologicalSpace M] {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L.toLink} (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (e : M ≃ₜ Trace.surgeredSphere (attachingMap T)) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B = (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)) :
    (bettiNumber 1 M).toNat + (B.posInertia + B.negInertia) = n := by
  obtain ⟨S, hS, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨r, s, hdet⟩ := Manifold3.exists_det_eq_one_of_isCoprime
    (p := fun _ : Fin n => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨o, hs⟩ :=
    Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) S hS hdet
  obtain ⟨eS, -⟩ := Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ S 0 1 o).1 hs
  obtain ⟨e'⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T S
    fun i => (hT i).trans (hf i).symm
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube S) : PathConnectedSpace L.toLink.complement)
  have := hφ.1
  have := hφ.isOrientedDehnSurgery.pathConnectedSpace
  let f := ((e.trans e').trans eS.symm).symm
  have : PathConnectedSpace M := f.surjective.pathConnectedSpace f.continuous
  obtain ⟨x⟩ : Nonempty (Manifold3.surgeryRegluing S _ _ r s hdet).Space := inferInstance
  obtain ⟨k⟩ := hφ.nonempty_linearEquiv_ker x
  rw [show L.framing = fun i => (S.corePair i).sphereLinkingNumber 0 1 from
    funext fun i => (hf i).symm] at hB
  have hsym : B.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [hB, Matrix.map_apply, Matrix.map_apply, star_trivial]
    exact congrArg _ ((L.toLink.linkingMatrix_isSymm _).apply i j)
  have hr := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun, hB, ← k.finrank_eq, finrank_characters, ← hB,
    FloerAnalysis.INV.bettiNumber_one_eq_rank_abelianization x] at hr
  rw [hsym.posInertia_add_negInertia, add_comm,
    FloerAnalysis.INV.bettiNumber_one_eq_rank_abelianization (f x)]
  exact (congrArg (B.rank + ·) (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective
    f x)).abelianizationCongr.toAdditive.toIntLinearEquiv.finrank_eq.symm).trans hr
