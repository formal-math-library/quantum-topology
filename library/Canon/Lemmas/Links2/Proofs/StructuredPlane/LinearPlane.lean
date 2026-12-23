import Canon.CobordismProgram.TangentialStructure
import Canon.CobordismProgram.Theta.Proofs.LinearStructure
import Canon.Published2.ThetaGrassmannian

/-!
# Linear planes with a tangential structure

For a tangential structure `θ : X → BO(d)` the proofs record a `θ`-structure on a `d`-plane `L` of
`ℝ^N` by a point `x` and the linear map `ℝ^N → ℝ^∞` that is zero on the complement of `L` and an
isomorphism from `L` to the plane `θ x`.  Officially it is the isomorphism of `L` with the fibre at
`x` of the bundle of `θ`, a `Published2.StructuredPlane`.

## Main results

* `Published2.Links.StructuredPlane.homeomorph`: the spaces of planes with a structure.
* `Published2.Links.StructuredPlane.isStructure_iff`: the structures on a given plane.
-/

open CobordismProgram CobordismProgram.Theta Topology

noncomputable section

namespace Published2.Links.StructuredPlane

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)} {N : ℕ}

variable (θ N) in
/-- The planes of `ℝ^N` with an official `θ`-structure. -/
abbrev ThetaPlane : Type :=
  StructuredPlane d (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) (EuclideanSpace ℝ (Fin N))

/-- The columns of the linear map to `ℝ^∞` that projects to the plane and applies the structure. -/
def columns (p : ThetaPlane θ N) (i : Fin N) : ℕ → ℝ :=
  (p.equiv (p.plane.1.rangeRestrict (EuclideanSpace.single i 1))).vec

/-- The value on a basis vector of the linear map with given columns. -/
theorem combine_single (A : Fin N → ℕ → ℝ) (i : Fin N) :
    combine A (EuclideanSpace.single i 1) = A i := by
  funext m
  simp [combine_apply]

/-- The linear map with these columns. -/
theorem combine_columns (p : ThetaPlane θ N) (u : EuclideanSpace ℝ (Fin N)) :
    combine (columns p) u = (p.equiv (p.plane.1.rangeRestrict u)).vec := by
  have h : combine (columns p) = TangentialFibre.coords p.point ∘ₗ p.equiv.toLinearMap ∘ₗ
      p.plane.1.toLinearMap.rangeRestrict :=
    (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext fun i => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact combine_single _ i
  exact congr($h u)

/-- An official structure is a structure for the proofs. -/
theorem isStructure_columns (p : ThetaPlane θ N) : IsStructure θ p.plane p.point (columns p) := by
  simp only [IsStructure, combine_columns]
  refine ⟨fun u => ?_, fun u => ⟨_, TangentialFibre.vec_mem _, rfl⟩, fun u hu => ?_⟩
  · rw [show p.plane.1.rangeRestrict (p.plane.1 u) = p.plane.1.rangeRestrict u from
      Subtype.ext (projection_idem p.plane u)]
  · have h : p.equiv (p.plane.1.rangeRestrict u) = 0 :=
      TangentialFibre.vec_injective (DFunLike.coe_injective hu)
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 h)

/-- Every structure of the proofs is an official one. -/
theorem exists_columns_eq {L : RealGrassmannian d (EuclideanSpace ℝ (Fin N))} {x : X}
    {A : Fin N → ℕ → ℝ} (h : IsStructure θ L x A) :
    ∃ p : ThetaPlane θ N, p.plane = L ∧ p.point = x ∧ columns p = A := by
  choose f hf hfA using h.2.1
  have hfix : ∀ u : L.toSubmodule, L.1 u = u := by
    rintro ⟨_, u, rfl⟩
    exact projection_idem L u
  let g : L.toSubmodule →ₗ[ℝ] TangentialFibre θ x :=
    { toFun := fun u => ⟨f u, hf u⟩
      map_add' := fun u v => TangentialFibre.vec_injective <| DFunLike.coe_injective <|
        (hfA _).trans (by rw [Submodule.coe_add, map_add, ← hfA, ← hfA]; rfl)
      map_smul' := fun c u => TangentialFibre.vec_injective <| DFunLike.coe_injective <|
        (hfA _).trans (by rw [Submodule.coe_smul, map_smul, ← hfA]; rfl) }
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun u hu => Subtype.ext ?_, fun w => ?_⟩
    · rw [← hfix]
      exact h.2.2 _ ((hfA _).symm.trans congr(⇑(TangentialFibre.vec $hu)))
    · obtain ⟨u, hu, huw⟩ := structure_range θ h (TangentialFibre.vec_mem w)
      exact ⟨⟨u, u, hu⟩, TangentialFibre.vec_injective (DFunLike.coe_injective
        ((hfA _).trans huw))⟩
  exact ⟨⟨L, x, .ofBijective g hg⟩, rfl, rfl, funext fun i =>
    (hfA _).trans ((h.1 _).trans (combine_single A i))⟩

/-- **Structures on a plane.**  On every `d`-plane `L` of `ℝ^N` and over every point `x` of `X`, the
`θ`-structures of the proofs are the official ones: the linear maps to `ℝ^∞` that are given by an
isomorphism of `L` with the fibre at `x` of the bundle of `θ`. -/
theorem isStructure_iff {L : RealGrassmannian d (EuclideanSpace ℝ (Fin N))} {x : X}
    {A : Fin N → ℕ → ℝ} :
    IsStructure θ L x A ↔ ∃ p : ThetaPlane θ N, p.plane = L ∧ p.point = x ∧ columns p = A :=
  ⟨exists_columns_eq, by rintro ⟨p, rfl, rfl, rfl⟩; exact isStructure_columns p⟩

/-- A plane with an official structure as one of the proofs. -/
def toLinearPlane (p : ThetaPlane θ N) : LinearPlane θ N :=
  ⟨(p.plane, p.point, columns p), isStructure_columns p⟩

/-- The total space of the bundle of `θ` is a subspace of `X × ℝ^∞`. -/
theorem isEmbedding_incl : IsEmbedding (TangentialFibre.incl (θ := θ)) := by
  refine ⟨.induced _, ?_⟩
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := congrArg Prod.fst h
  exact congrArg _ (TangentialFibre.vec_injective (DFunLike.coe_injective (congrArg Prod.snd h)))

/-- The topologies of the two spaces of planes with a structure agree. -/
theorem isEmbedding_toLinearPlane : IsEmbedding (toLinearPlane (θ := θ) (N := N)) := by
  let Φ (p : ThetaPlane θ N) : RealGrassmannian d (EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N) → X × (ℕ → ℝ)) :=
    (p.plane, fun u => (p.point, (p.equiv (p.plane.1.rangeRestrict u)).vec))
  have hΦ : IsEmbedding Φ :=
    (IsEmbedding.id.prodMap (.piMap fun _ => isEmbedding_incl)).comp
      (StructuredPlane.isEmbedding (E := TangentialFibre θ))
  let G (q : LinearPlane θ N) : RealGrassmannian d (EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N) → X × (ℕ → ℝ)) :=
    (q.1.1, fun u => (q.1.2.1, combine q.1.2.2 u))
  have hG : G ∘ toLinearPlane = Φ := funext fun p =>
    Prod.ext rfl (funext fun u => Prod.ext rfl (combine_columns p u))
  refine .of_comp (.subtype_mk (hΦ.continuous.fst.prodMk (.prodMk ?_ (continuous_pi fun i => ?_)))
    _) (g := G) ?_ (hG ▸ hΦ)
  · exact ((continuous_apply 0).comp hΦ.continuous.snd).fst
  · exact ((continuous_apply (EuclideanSpace.single i 1)).comp hΦ.continuous.snd).snd
  · have h : Continuous fun q : LinearPlane θ N => q.1 := continuous_subtype_val
    refine h.fst.prodMk (continuous_pi fun u => h.snd.fst.prodMk (continuous_pi fun m => ?_))
    simp only [combine_apply]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_apply m).comp ((continuous_apply i).comp h.snd.snd))

/-- **Planes with a structure.**  The space of the `d`-planes of `ℝ^N` with an official
`θ`-structure is that of the proofs. -/
def homeomorph : ThetaPlane θ N ≃ₜ LinearPlane θ N :=
  isEmbedding_toLinearPlane.toHomeomorphOfSurjective fun ⟨⟨L, x, A⟩, h⟩ => by
    obtain ⟨p, rfl, rfl, rfl⟩ := exists_columns_eq h
    exact ⟨p, rfl⟩

end Published2.Links.StructuredPlane
