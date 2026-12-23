/-
Lemmas only: the torsion of a surgery from that of the exterior of the link.
-/
import Canon.Lemmas.CWComplex.SurgeryTorsion.Gluing
import Canon.Lemmas.Kirby.SurgerySolidTorus

/-!
# The torsion of a surgery

Let `g` exhibit `M` as the result of surgery along a tube `T` of an integrally framed link.  In a
covering of `M` with commutative group let `t i` be the monodromy of the meridian
`x ↦ g (T i (0, e^{2π i x}))`, which is isotopic to the core of the new solid torus.  If no
`φ (t i)` is one, the torsion of `M` is that of the closed exterior over `∏ (φ (t i) - 1)`.

## Main results

* `Kirby.IsSurgeryExterior.isModelTorsion`.
-/

open scoped Manifold ContDiff Topology
open Metric Set MulAction Topology Topology.RelCWComplex

noncomputable section

namespace Kirby.IsSurgeryExterior

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L.toLink} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The surgery formula**: the torsion of a covering of the surgered manifold is that over the
closed exterior times `∏ (φ (t i) - 1)⁻¹`, `t i` the monodromies of the meridians. -/
theorem isModelTorsion (hx : IsSurgeryExterior L T M o g) {F G : Type} [TopologicalSpace F]
    [CommGroup G] [MulAction G F] [ContinuousConstSMul G F] {q : F → M}
    (hq : IsQuotientCoveringMap q G) {K : Type} [Field K] (φ : MonoidAlgebra ℤ G →+* K)
    (Λ : Fin n → C(ℝ, F)) (t : Fin n → G)
    (hΛ : ∀ i (x : ℝ), q (Λ i x) = g (T i (0, (Circle.exp (2 * Real.pi * x) : ℂ))))
    (ht : ∀ i, Λ i 1 = t i • Λ i 0) (hφ : ∀ i, φ (MonoidAlgebra.of ℤ G (t i)) ≠ 1) {τA : K}
    (hA : IsModelTorsion
      (preimageSubMulAction (fun s e => hq.map_smul s (e := e)) (g '' T.exterior)) φ τA) :
    IsModelTorsion F φ (τA * ∏ i, (φ (MonoidAlgebra.of ℤ G (t i)) - 1)⁻¹) := by
  have := hx.t2Space
  obtain ⟨Ψ, hinj, hdisj, hcov, hiff, hval⟩ := hx.exists_solidTori
  let θ : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hΨ : ∀ i, IsEmbedding (Ψ i) := fun i =>
    ((Ψ i).continuous.isClosedEmbedding (hinj i)).isEmbedding
  -- the tori
  let κ : Fin n → (UnitAddCircle × UnitAddCircle) × Icc (1 : ℝ) 2 → M := fun i p =>
    Ψ i (θ p.1.1, ⟨((p.2 : ℝ) : ℂ) * (θ p.1.2 : ℂ), mem_closedBall_zero_iff.2 (by
      simp [Circle.norm_coe, abs_of_nonneg (zero_le_one.trans p.2.2.1), p.2.2.2])⟩)
  have hn : ∀ p : (UnitAddCircle × UnitAddCircle) × Icc (1 : ℝ) 2,
      ‖((p.2 : ℝ) : ℂ) * (θ p.1.2 : ℂ)‖ = p.2 := fun p => by
    simp [Circle.norm_coe, abs_of_nonneg (zero_le_one.trans p.2.2.1)]
  have hκ : ∀ i, IsEmbedding (κ i) := fun i => by
    refine (Continuous.isClosedEmbedding (by fun_prop) fun p p' h => ?_).isEmbedding
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hinj i h)
    have h₂' := congrArg Subtype.val h₂
    have hs : (p.2 : ℝ) = p'.2 := (hn p).symm.trans ((congrArg norm h₂').trans (hn p'))
    simp only [hs] at h₂'
    exact Prod.ext (Prod.ext (θ.injective h₁) (θ.injective (Subtype.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (one_pos.trans_le p'.2.2.1).ne') h₂')))) (Subtype.ext hs)
  have hκr : ∀ i, range (κ i) = g '' T.exterior ∩ range (Ψ i) := fun i => by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(hiff i _).2 ((hn p).symm ▸ p.2.2.1), mem_range_self _⟩
    · rintro ⟨hy, ⟨z, a⟩, rfl⟩
      have h1 : 1 ≤ ‖(a : ℂ)‖ := (hiff i (z, a)).1 hy
      refine ⟨((θ.symm z, θ.symm (Circle.exp (Complex.arg a))),
        ⟨‖(a : ℂ)‖, h1, mem_closedBall_zero_iff.1 a.2⟩), congrArg (Ψ i) ?_⟩
      refine Prod.ext (θ.apply_symm_apply z) (Subtype.ext ?_)
      show ((‖(a : ℂ)‖ : ℝ) : ℂ) * (θ (θ.symm (Circle.exp (Complex.arg a))) : ℂ) = a
      rw [θ.apply_symm_apply, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have key : ∀ i (y : range (Ψ i)) p, (y : M) = Ψ i p → (hΨ i).toHomeomorph.symm y = p :=
    fun i y p hy => (hΨ i).toHomeomorph.symm_apply_eq.2 (Subtype.ext hy)
  have : ContractibleSpace (closedBall (0 : ℂ) 2) :=
    (convex_closedBall (0 : ℂ) 2).contractibleSpace ⟨0, mem_closedBall_self zero_le_two⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 2) :=
    (convex_closedBall (0 : ℂ) 2).locallyPathConnectedSpace
  have : ContractibleSpace (Icc (1 : ℝ) 2) :=
    (convex_Icc (1 : ℝ) 2).contractibleSpace ⟨1, left_mem_Icc.2 one_le_two⟩
  have : LocallyPathConnectedSpace (Icc (1 : ℝ) 2) :=
    (convex_Icc (1 : ℝ) 2).locallyPathConnectedSpace
  refine IsModelTorsion.glueSolidTori hq φ (B := fun i => range (Ψ i)) hcov hdisj
    (fun i => (hΨ i).toHomeomorph.symm.trans (θ.symm.prodCongr (Homeomorph.refl _)))
    (fun i => (Homeomorph.setCongr (hκr i).symm).trans (hκ i).toHomeomorph.symm)
    (fun i w => ?_) Λ t (fun i x => ?_) ht hφ hA
  · obtain ⟨p, rfl⟩ := ((Homeomorph.setCongr (hκr i).symm).trans
      (hκ i).toHomeomorph.symm).symm.surjective w
    rw [Homeomorph.apply_symm_apply]
    exact (congrArg (fun z => θ.symm z.1) (key i ⟨κ i p, mem_range_self _⟩ _ rfl)).trans
      (θ.symm_apply_apply _)
  · have e : q (Λ i x) = Ψ i (Circle.exp (2 * Real.pi * x),
        ⟨((1 : ℝ) : ℂ) * ((1 : Circle) : ℂ), by simp⟩) := by
      rw [hΛ, hval i _ 1 _ 1 le_rfl rfl]
      simp
    refine ⟨⟨_, e.symm⟩, (congrArg (fun z : Circle × closedBall (0 : ℂ) 2 => θ.symm z.1)
      (key i ⟨_, ⟨_, e.symm⟩⟩ _ e)).trans ?_⟩
    rw [θ.symm_apply_eq]
    show _ = AddCircle.homeomorphCircle one_ne_zero (x : UnitAddCircle)
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

end Kirby.IsSurgeryExterior
