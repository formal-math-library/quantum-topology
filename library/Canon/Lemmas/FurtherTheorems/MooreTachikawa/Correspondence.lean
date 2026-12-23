/-
Correspondences as moment algebras.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Hamiltonian
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# Correspondences as moment algebras

The symmetries of a correspondence are the pairs of points of the source and the target, and its
moments are the values of the two comoment maps.  Isomorphisms and composites of correspondences
are those of moment algebras.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Correspondence.toMoment`: the moment algebra of a correspondence.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.isomorphic_iff`,
  `FurtherTheorems.MooreTachikawa.Correspondence.isComposite_iff`: the comparison.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace FurtherTheorems.MooreTachikawa

/-- The adjoint action of the points of a group. -/
def adjoint (G : ComplexAlgebraicGroup) : WithConv G.Point →* Module.End ℂ G.LieAlg where
  toFun g := PointDerivation.adjoint g.ofConv
  map_one' := LinearMap.ext PointDerivation.adjoint_one
  map_mul' _ _ := LinearMap.ext fun ξ ↦ (PointDerivation.adjoint_adjoint _ _ ξ).symm

/-- The adjoint action of a point. -/
@[simp]
theorem adjoint_apply {G : ComplexAlgebraicGroup} (g : WithConv G.Point) (ξ : G.LieAlg) :
    adjoint G g ξ = PointDerivation.adjoint g.ofConv ξ :=
  rfl

namespace Correspondence

variable {G H K : ComplexAlgebraicGroup}

/-- The moment algebra of a correspondence. -/
abbrev toMoment (X : Correspondence G H) : MomentAlgebra (adProd (adjoint G) (adjoint H)) where
  carrier := X.carrier
  poisson := X.poisson
  act :=
    { toFun := fun s ↦ (X.source.act s.1.ofConv).comp (X.target.act s.2.ofConv)
      map_one' := AlgHom.ext fun x ↦ (X.source.act_unitPoint _).trans (X.target.act_unitPoint x)
      map_mul' := fun s s' ↦ AlgHom.ext fun x ↦ by
        simp only [AlgHom.comp_apply, AlgHom.mul_apply, Prod.fst_mul, Prod.snd_mul]
        rw [← X.act_comm s'.1.ofConv, X.source.act_act, X.target.act_act] }
  act_bracket s a b := by
    simp [HamiltonianAction.act_bracket_apply]
  scale := X.scaling.act
  act_scale s c a := by
    simp [X.scale_source, X.scale_target]
  moment := X.source.comoment.coprod X.target.comoment
  act_moment s r := by
    simp [X.source_comoment, X.target_comoment, HamiltonianAction.act_comoment_adjoint]

/-- A point of the source acts. -/
theorem toMoment_act_left (X : Correspondence G H) (g : WithConv G.Point) :
    X.toMoment.act (g, 1) = X.source.act g.ofConv :=
  AlgHom.ext fun x ↦ congrArg (X.source.act g.ofConv) (X.target.act_unitPoint x)

/-- A point of the target acts. -/
theorem toMoment_act_right (X : Correspondence G H) (h : WithConv H.Point) :
    X.toMoment.act (1, h) = X.target.act h.ofConv :=
  AlgHom.ext fun _ ↦ X.source.act_unitPoint _

/-- The source of a correspondence. -/
theorem isHamiltonian_source (X : Correspondence G H) :
    X.toMoment.IsHamiltonian (fun g : WithConv G.Point ↦ (g, 1)) fun ξ ↦ (ξ, 0) :=
  ⟨X.source, fun g ↦ (X.toMoment_act_left g).symm, fun ξ ↦ by simp⟩

/-- The target of a correspondence. -/
theorem isHamiltonian_target (X : Correspondence G H) :
    X.toMoment.IsHamiltonian (fun h : WithConv H.Point ↦ (1, h)) fun η ↦ (0, η) :=
  ⟨X.target, fun h ↦ (X.toMoment_act_right h).symm, fun η ↦ by simp⟩

/-- Correspondences are isomorphic exactly when their moment algebras are. -/
theorem isomorphic_iff {X Y : Correspondence G H} :
    X.Isomorphic Y ↔ X.toMoment.Isomorphic Y.toMoment := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, he.bracket, fun s a ↦ (he.source_act _ _).trans (congrArg _ (he.target_act _ _)),
      he.scaling_act, fun r ↦ (map_add e _ _).trans
        (congrArg₂ (· + ·) (he.source_comoment _) (he.target_comoment _))⟩
  · rintro ⟨e, h₁, h₂, h₃, h₄⟩
    refine ⟨e, h₁, fun g a ↦ ?_, fun h a ↦ ?_, fun ξ ↦ ?_, fun η ↦ ?_, h₃⟩
    · have := h₂ (toConv g, 1) a
      rwa [id_eq, toMoment_act_left, toMoment_act_left] at this
    · have := h₂ (1, toConv h) a
      rwa [id_eq, toMoment_act_right, toMoment_act_right] at this
    · simpa using h₄ (ξ, 0)
    · simpa using h₄ (0, η)

/-- The points of the diagonal copy of the middle group. -/
def middlePoints (G H K : ComplexAlgebraicGroup) :
    Set ((WithConv G.Point × WithConv H.Point) × (WithConv H.Point × WithConv K.Point)) :=
  Set.range fun h ↦ ((1, h), (h, 1))

/-- The Lie algebra of the diagonal copy of the middle group. -/
def middleLie (G H K : ComplexAlgebraicGroup) :
    Set ((G.LieAlg × H.LieAlg) × (H.LieAlg × K.LieAlg)) :=
  Set.range fun η ↦ ((0, η), (η, 0))

/-- A composite is a reduction of the product by the diagonal middle group. -/
theorem isComposite_iff {X : Correspondence G H} {Y : Correspondence H K}
    {Z : Correspondence G K} : X.IsComposite Y Z ↔
      (X.toMoment.tensor Y.toMoment).IsReduction (middlePoints G H K) (middleLie G H K) Z.toMoment
        (fun s ↦ ((s.1, 1), (1, s.2))) (fun r ↦ ((r.1, 0), (0, r.2))) := by
  let M := X.toMoment.tensor Y.toMoment
  have hS : M.fixed (middlePoints G H K) = invariants X Y := SetLike.ext fun x ↦ by
    rw [MomentAlgebra.mem_fixed, middlePoints, Set.forall_mem_range, invariants, Algebra.mem_iInf]
    refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
    · have := h (toConv g)
      rwa [MomentAlgebra.tensor_act, toMoment_act_right, toMoment_act_left] at this
    · rw [MomentAlgebra.tensor_act, toMoment_act_right, toMoment_act_left]
      exact h g.ofConv
  have hI : (M.momentIdeal (middleLie G H K)).radical = zeroLocusIdeal X Y := by
    rw [MomentAlgebra.momentIdeal, middleLie, ← Set.range_comp, zeroLocusIdeal]
    exact congrArg (fun v ↦ (Ideal.span (Set.range v)).radical) (funext fun η ↦ by simp [M])
  let φ := Subalgebra.equivOfEq _ _ hS
  have hact : ∀ (s : WithConv G.Point × WithConv K.Point) (x : X.carrier ⊗[ℂ] Y.carrier),
      M.act ((s.1, 1), (1, s.2)) x = Algebra.TensorProduct.map (X.source.act s.1.ofConv)
        (AlgHom.id ℂ Y.carrier) (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier)
          (Y.target.act s.2.ofConv) x) := fun s x ↦ by
    rw [MomentAlgebra.tensor_act, toMoment_act_right, toMoment_act_left,
      ← AlgHom.comp_apply (Algebra.TensorProduct.map _ _), ← Algebra.TensorProduct.map_comp]
    rfl
  have hmom : ∀ r : G.LieAlg × K.LieAlg, M.moment ((r.1, 0), (0, r.2)) =
      X.source.comoment r.1 ⊗ₜ 1 + 1 ⊗ₜ Y.target.comoment r.2 := fun r ↦ by simp [M]
  constructor
  · rintro ⟨π, h⟩
    have key : ∀ (r : invariants X Y) (x : X.carrier ⊗[ℂ] Y.carrier) (z : Z.carrier),
        r.1 = x → π r = z → ∃ q : M.fixed (middlePoints G H K), (q : X.carrier ⊗[ℂ] Y.carrier) = x ∧
          π.comp φ.toAlgHom q = z := fun r x z hx hz ↦
      ⟨φ.symm r, hx, (congrArg π (φ.apply_symm_apply r)).trans hz⟩
    refine ⟨π.comp φ.toAlgHom, h.surjective.comp φ.surjective,
      fun x ↦ (h.eq_zero_iff (φ x)).trans (by rw [hI]; rfl), fun x y ↦ ?_, fun s x ↦ ?_,
      fun c x ↦ ?_, fun r ↦ ?_⟩
    · obtain ⟨r, hr, hr'⟩ := h.bracket (φ x) (φ y)
      exact key r _ _ hr hr'
    · obtain ⟨r, hr, hr'⟩ := h.target_act s.2.ofConv (φ x)
      obtain ⟨q, hq, hq'⟩ := h.source_act s.1.ofConv r
      exact key q _ _ (hq.trans ((congrArg _ hr).trans (hact s x).symm))
        (hq'.trans (congrArg _ hr'))
    · obtain ⟨r, hr, hr'⟩ := h.scaling_act c (φ x)
      exact key r _ _ hr hr'
    · obtain ⟨x, hx, hx'⟩ := h.source_comoment r.1
      obtain ⟨y, hy, hy'⟩ := h.target_comoment r.2
      exact key (x + y) _ _ ((congrArg₂ (· + ·) hx hy).trans (hmom r).symm)
        ((map_add π x y).trans (congrArg₂ (· + ·) hx' hy'))
  · rintro ⟨π, h⟩
    have key : ∀ (q : M.fixed (middlePoints G H K)) (x : X.carrier ⊗[ℂ] Y.carrier) (z : Z.carrier),
        q.1 = x → π q = z → ∃ r : invariants X Y, (r : X.carrier ⊗[ℂ] Y.carrier) = x ∧
          π.comp φ.symm.toAlgHom r = z := fun r x z hx hz ↦
      ⟨φ r, hx, (congrArg π (φ.symm_apply_apply r)).trans hz⟩
    refine ⟨π.comp φ.symm.toAlgHom, h.surjective.comp φ.symm.surjective,
      fun x ↦ (h.eq_zero_iff (φ.symm x)).trans (by rw [hI]; rfl), fun x y ↦ ?_, fun g x ↦ ?_,
      fun k x ↦ ?_, fun ξ ↦ ?_, fun ζ ↦ ?_, fun c x ↦ ?_⟩
    · obtain ⟨r, hr, hr'⟩ := h.bracket (φ.symm x) (φ.symm y)
      exact key r _ _ hr hr'
    · obtain ⟨r, hr, hr'⟩ := h.act (toConv g, 1) (φ.symm x)
      rw [toMoment_act_left] at hr'
      exact key r _ _ (hr.trans (DFunLike.congr_fun (congrArg₂ Algebra.TensorProduct.map
        (X.toMoment_act_left (toConv g)) (map_one Y.toMoment.act)) _)) hr'
    · obtain ⟨r, hr, hr'⟩ := h.act (1, toConv k) (φ.symm x)
      rw [toMoment_act_right] at hr'
      exact key r _ _ (hr.trans (DFunLike.congr_fun (congrArg₂ Algebra.TensorProduct.map
        (map_one X.toMoment.act) (Y.toMoment_act_right (toConv k))) _)) hr'
    · obtain ⟨r, hr, hr'⟩ := h.moment (ξ, 0)
      exact key r _ _ (hr.trans ((hmom _).trans (by simp))) (hr'.trans (by simp))
    · obtain ⟨r, hr, hr'⟩ := h.moment (0, ζ)
      exact key r _ _ (hr.trans ((hmom _).trans (by simp))) (hr'.trans (by simp))
    · obtain ⟨r, hr, hr'⟩ := h.scale c (φ.symm x)
      exact key r _ _ hr hr'

end Correspondence

end FurtherTheorems.MooreTachikawa
