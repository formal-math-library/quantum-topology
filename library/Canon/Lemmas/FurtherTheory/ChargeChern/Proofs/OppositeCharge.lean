/-
The difference of a presented Euler structure and that of the opposite field.
-/
import Canon.Bridge.Proofs.EulerStructure.CopyQuotient
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.MeridianClasses
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.OppositeFieldCharge

/-!
# The difference of opposite structures

If the structure of `-u` is presented by the charge `k` on a tube, it is the translate of the
structure of `u` by the class `∑ j, (k j - 1) μ j` of the meridians: Turaev's (1.5.c), read in the
torsor of Euler structures.  The field `u` has a charge `2 - k` and `-u` the charge `k` on a
reading of the tube in space, both up to twice the image of the linking matrix, which the meridians
annihilate.

## Main results

* `FurtherTheory.ChargeChern.sub_eq_sum_of_isChargeStructure`
-/

noncomputable section

open AlgebraicTopology FundamentalGroup Set Function Matrix
open Topology Topology.CWComplex
open scoped Manifold ContDiff Topology
open Metric (sphere)
open CGP.IsQuadraticLinkingValue (framedLinkingMatrix)

namespace FurtherTheory.ChargeChern

/-- Combinations by the image of a symmetric matrix vanish on elements which its rows annihilate. -/
theorem sum_mulVec_zsmul_eq_zero {G ι : Type*} [AddCommGroup G] [Fintype ι] {B : Matrix ι ι ℤ}
    (hB : B.IsSymm) {x : ι → G} (hx : ∀ j, ∑ i, B j i • x i = 0) (d : ι → ℤ) :
    ∑ j, (B *ᵥ d) j • x j = 0 := by
  simp only [mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show ∑ j, (B j i * d i) • x j = d i • ∑ j, B i j • x j from by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hB.apply i j, mul_comm, mul_smul]]
  rw [hx, smul_zero]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The opposite of a presented structure.**  If every structure `S` is canonical for the
translate by `δ S` of one combinatorial structure and the structure of `-u` is presented by the
charge `k`, the coordinates of the structures of `-u` and `u` differ by `∑ j, (k j - 1) μ j`. -/
theorem sub_eq_sum_of_isChargeStructure {T : TriangulationB M} [CWComplex (univ : Set M)]
    [CWComplex.Finite (univ : Set M)] {e₀ : EulerStructure M}
    {δ : SmoothEulerStructure (𝓡 3) M ≃ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hcan : ∀ S, SmoothEulerStructure.IsCanonical (𝓡 3) T (δ S +ᵥ e₀) S)
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : Fin n → ℤ}
    {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hneg : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun x => -u x)
    (h : Manifold3.IsChargeStructure o Tb φ k (SmoothEulerStructure.mk (fun x => -u x) hneg))
    (μ : Fin n → C(stdSimplex ℝ (Fin 2), M))
    (hμ : ∀ j s, μ j s =
      φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) :
    δ (SmoothEulerStructure.mk (fun x => -u x) hneg) - δ (SmoothEulerStructure.mk u hu) =
      ∑ j, (k j - 1) • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ j)) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let X : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  -- the fields
  let e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := Diffeomorph.refl (𝓡 3) M ∞
  set v := SmoothEulerStructure.pullField e u hu
  set w := SmoothEulerStructure.pullField e (fun x => -u x) hneg
  have hfield : ∀ (a : ∀ x : M, TangentSpace (𝓡 3) x)
      (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a) (x : M),
      SmoothEulerStructure.pullField e a ha x = a x := fun a ha x => by
    have h := SmoothEulerStructure.mfderiv_pullField e a ha x
    rw [Diffeomorph.coe_refl, mfderiv_id] at h
    exact h
  have hwv : ∀ x, w x = -v x := fun x => by rw [hfield, hfield]
  have hv' : (fun x => -(v x)) = fun x => -u x := funext fun x => by rw [hfield]
  have hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun x => -(v x) := hv' ▸ hneg
  have h' : Manifold3.IsChargeStructure o Tb φ k
      (SmoothEulerStructure.mk (fun x => -(v x)) hv) := by
    convert h using 2
  -- the charges
  obtain ⟨S, σ, kv, d, g, hkv, hkd⟩ := CGP.exists_hasCharge_of_isChargeStructure v hv h'
  obtain ⟨kw, hkw⟩ := g.exists_hasCharge w
  obtain ⟨d', hd'⟩ := exists_add_eq_of_hasCharge_neg S.hasTubeFramings
    (S.tubeSign_eq_one h.1.2.1) hwv hkv hkw
  -- the classes
  have hcont : ∀ j, Continuous fun z : Circle => φ (Tb j (0, (z : ℂ))) := fun j => by
    obtain ⟨-, -, -, -, -, he, -⟩ := id h.1
    exact he.continuous.comp (f := fun z : Circle =>
      (⟨Tb j (0, (z : ℂ)), Tb.mem_complement j 0 z.coe_ne_zero⟩ : L.complement))
      (Continuous.subtype_mk ((Tb.contMDiff j).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)) _)
  let ν : Fin n → C(Circle, M) := fun j => ⟨_, hcont j⟩
  have hcls : ∀ j, cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (μ j)) = Canon.curveLoopClass (ν j) := fun j =>
    cycleClass_eq_curveLoopClass (ν j) _ fun s => by
      rw [hμ]
      show _ = φ (Tb j (0, ((Circle.exp _ : Circle) : ℂ)))
      rw [Circle.coe_exp]
      push_cast
      rfl
  simp only [hcls]
  obtain ⟨m, hm, hm'⟩ := (hcan (SmoothEulerStructure.mk _ hneg)).exists_vadd_eq_of_hasCharge
    (hcan (SmoothEulerStructure.mk u hu)) X e S.link S.tube _ σ S.hasTubeFramings
    _ hneg rfl u hu rfl hkw hkv (fun i => Canon.curveLoopClass (ν (S.index.symm i)))
    fun i γ γ' hγ hγ' => by
      obtain ⟨j, rfl⟩ := S.index.surjective i
      rw [Equiv.symm_apply_apply,
        ← curveLoopClass_eq_of_isMeridianLoop h.1 S j hγ hγ' fun _ => rfl]
      rfl
  rw [vadd_vadd] at hm'
  refine sub_eq_iff_eq_add.2 (((EulerStructure.existsUnique_vadd_eq e₀ _).unique rfl hm'.symm).trans
    (congrArg (· + _) ?_))
  -- twice the image of the matrix
  have hm_eq : ∀ j, m (S.index j) =
      (k j - 1) + (framedLinkingMatrix Tb *ᵥ ((fun j => d' (S.index j)) - 2 • d)) j :=
      fun j => by
    have hB : (S.link.linkingMatrix *ᵥ d') (S.index j) =
        (framedLinkingMatrix Tb *ᵥ fun j => d' (S.index j)) j := by
      simp only [mulVec, dotProduct]
      rw [← S.index.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [S.linkingMatrix_eq]
    have h1 := hm (S.index j)
    have h2 := hd' (S.index j)
    have h3 := hkd j
    rw [hB] at h2
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    linarith
  rw [← S.index.sum_comp]
  simp only [Equiv.symm_apply_apply, hm_eq]
  refine (Finset.sum_congr rfl fun j _ => add_zsmul _ _ _).trans (Finset.sum_add_distrib.trans ?_)
  refine (congrArg (_ + ·) ?_).trans (add_zero _)
  exact sum_mulVec_zsmul_eq_zero (L.linkingMatrix_isSymm _)
    (sum_linkingMatrix_zsmul_eq_zero h.1 ν fun _ _ => rfl) _

end FurtherTheory.ChargeChern
