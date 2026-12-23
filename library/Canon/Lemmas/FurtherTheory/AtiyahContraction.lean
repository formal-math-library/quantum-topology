import Canon.DerivedGeometry.DG.AtiyahNaturality

/-!
# Naturality of the contracted Atiyah class in every degree

For a class `ξ` of maps `Ω → R[q]` the contraction of the Atiyah class with `ξ` commutes with the
class of every map `f` of semifree modules up to the sign `(-1)^(|f| (q + 1))`: it is an
endomorphism of degree `q + 1` of the identity functor.

* `FurtherTheory.AtiyahContraction.contractAtiyah_natural_of_degree`
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.DG

namespace FurtherTheory.AtiyahContraction

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {F G : SemifreeModule R.obj} {n p : ℤ}
  {ξ : (differentials R).carrier →+ (DGModule.self R.obj).carrier}
  {f : F.toDGModule.carrier →+ G.toDGModule.carrier}

/-- The map `ξ ⊗ 1`, followed by `R ⊗ F = F`, is a cycle if `ξ` is one. -/
theorem contraction_mem_homCycles (F : SemifreeModule R.obj)
    (hξ : ξ ∈ homCycles (differentials R) (DGModule.self R.obj) p) :
    contraction F ξ ∈ homCycles ((differentials R).tensorSemifree F) F.toDGModule p := by
  refine comp_mem_homCycles (add_zero p) (selfTensor F).2 ⟨tensorMap_mem_gradedHom F hξ.1, ?_⟩
  change homD _ _ p (tensorMap F ξ) = 0
  rw [homD_tensorMap F hξ.1, show homD _ _ p ξ = 0 from hξ.2]
  exact AddMonoidHom.ext fun _ => Finsupp.ext fun _ => rfl

/-- Contracting with a map `ξ` of degree `p` commutes with a map `f` of degree `n` up to the sign
`(-1)^(n p)`. -/
theorem contraction_comp_oneTensor (hf : f ∈ gradedHom F.toDGModule G.toDGModule n)
    (hξ : ξ ∈ gradedHom (differentials R) (DGModule.self R.obj) p) :
    (contraction G ξ).comp (oneTensor n f) =
      ((n * p).negOnePow : ℤ) • f.comp (contraction F ξ) := by
  let ξ' : (differentials R).carrier →+ R.obj.carrier := ξ
  let f' : (F.basis →₀ R.obj.carrier) →+ (G.basis →₀ R.obj.carrier) := f
  let L : (F.basis →₀ (differentials R).carrier) →+ (G.basis →₀ R.obj.carrier) :=
    (contraction G ξ).comp (oneTensor n f)
  let L' : (F.basis →₀ (differentials R).carrier) →+ (G.basis →₀ R.obj.carrier) :=
    ((n * p).negOnePow : ℤ) • f.comp (contraction F ξ)
  suffices H : ∀ x, L x = L' x from AddMonoidHom.ext H
  intro x
  induction x using tensor_induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m c hc =>
    refine Finsupp.ext fun j => ?_
    let v : (firstNeighbourhood R).obj.carrier := c.1
    have hv : v ∈ (firstNeighbourhood R).obj.deg m := hc
    let r : R.obj.carrier := f' (Finsupp.single i 1) j
    let a : R.obj.carrier := ((n * m).negOnePow : ℤ) • Twist.twistPow R.obj m r
    have hL : L (Finsupp.single i c) j = ξ' (a • c) := by
      have hi : (inclusionMap F (Finsupp.single i c) :
          F.basis →₀ (firstNeighbourhood R).obj.carrier) = Finsupp.single i v :=
        Finsupp.mapRange_single (hf := rfl) ..
      let T : (F.basis →₀ (firstNeighbourhood R).obj.carrier) →+
        (G.basis →₀ (firstNeighbourhood R).obj.carrier) := jetMap n f
      change ξ' (retraction (T (inclusionMap F (Finsupp.single i c)) j)) = ξ' (a • c)
      refine congrArg ξ' (Subtype.ext ?_)
      rw [hi, show T (Finsupp.single i v) = _ from
        SemifreeModule.homBaseChange_single (F := F) (G := G) (φ := (derivationSection R).hom) i v]
      change Twist.twistPow (firstNeighbourhood R).obj n v * (derivationSection R).hom.toAlgHom r -
        (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom
          (Twist.twistPow (firstNeighbourhood R).obj n v * (derivationSection R).hom.toAlgHom r)) =
        (zeroSection R).hom.toAlgHom a * v
      rw [map_mul (augmentation R).hom.toAlgHom, SemifreeModule.twistPow_map,
        show (augmentation R).hom.toAlgHom v = 0 from c.2, map_zero, zero_mul, map_zero, sub_zero,
        Twist.twistPow_apply n hv, smul_mul_assoc, mul_derivationSection_eq c.2,
        Twist.mul_eq_twistPow_mul (R := firstNeighbourhood R) hv, ← SemifreeModule.twistPow_map,
        map_zsmul, smul_mul_assoc]
    have hL' : L' (Finsupp.single i c) j =
        ((n * p).negOnePow : ℤ) • (Twist.twistPow R.obj n (ξ' c) * r) := by
      let C : (F.basis →₀ (differentials R).carrier) →+ (F.basis →₀ R.obj.carrier) :=
        contraction F ξ
      have hc' : C (Finsupp.single i c) = ξ' c • Finsupp.single i 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        exact Finsupp.mapRange_single (hf := map_zero ξ) ..
      change ((n * p).negOnePow : ℤ) • (f' (C (Finsupp.single i c)) j) = _
      rw [hc']
      exact congrArg (fun z : G.basis →₀ R.obj.carrier => ((n * p).negOnePow : ℤ) • z j)
        (map_smul_twist (M := F.toDGModule) (N := G.toDGModule) hf (ξ' c) (Finsupp.single i 1))
    have hξc : ξ' c ∈ R.obj.deg (m + p) := hξ.1 hc
    rw [hL, hL', show ξ' (a • c) = Twist.twistPow R.obj p a * ξ' c from map_smul_twist hξ a c,
      show Twist.twistPow R.obj p a =
        ((n * m).negOnePow : ℤ) • Twist.twistPow R.obj (m + p) r by
        rw [map_zsmul, Twist.twistPow_twistPow, add_comm p m],
      Twist.twistPow_apply n hξc, smul_mul_assoc, smul_mul_assoc, Twist.mul_eq_twistPow_mul hξc r,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      show n * p + n * (m + p) = n * m + 2 * (n * p) by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one]

/-- The contraction of the Atiyah class with a class of maps `Ω → R[q]` is natural in the graded
sense: it commutes with a class of degree `n` up to the sign `(-1)^(n (q + 1))`. -/
theorem contractAtiyah_natural_of_degree {q : ℕ} {l : ℤ} (h1 : n + -(q + 1 : ℕ) = l)
    (h2 : -(q + 1 : ℕ) + n = l)
    (x : homHomology (differentials R) (DGModule.self R.obj) (-q))
    (y : homHomology F.toDGModule G.toDGModule n) :
    homComp h1 (contractAtiyah G x) y =
      ((n * (q + 1)).negOnePow : ℤ) • homComp h2 y (contractAtiyah F x) := by
  induction x using QuotientAddGroup.induction_on with
  | H ξ =>
    induction y using QuotientAddGroup.induction_on with
    | H f =>
      refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
      change ((contraction G ξ.1).comp (boundaryMap G)).comp f.1 -
        ((n * (q + 1)).negOnePow : ℤ) • f.1.comp ((contraction F ξ.1).comp (boundaryMap F)) ∈
          homBoundaries F.toDGModule G.toDGModule l
      have h := comp_boundary_right (P := G.toDGModule)
        (show n - 1 + -(q : ℤ) = l by rw [← h1]; push_cast; ring)
        (contraction_mem_homCycles G ξ.2) (boundary_natural f.2)
      rw [AddMonoidHom.comp_sub, show (contraction G ξ.1).comp
          ((n.negOnePow : ℤ) • (oneTensor n f.1).comp (boundaryMap F)) =
          (n.negOnePow : ℤ) • ((contraction G ξ.1).comp (oneTensor n f.1)).comp (boundaryMap F) from
          AddMonoidHom.ext fun z => map_zsmul (contraction G ξ.1) _ _,
        contraction_comp_oneTensor f.2.1 ξ.2.1] at h
      convert h using 1
      congr 1
      refine AddMonoidHom.ext fun z => ?_
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.coe_comp, Function.comp_apply, smul_smul,
        ← Units.val_mul, ← Int.negOnePow_add]
      congr 2
      rw [Int.negOnePow_eq_iff]
      exact ⟨n * q, by ring⟩

end FurtherTheory.AtiyahContraction
