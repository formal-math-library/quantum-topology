/-
The map of an excision is injective on the top summands.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Splitting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Proofs.ModelDuals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.TopTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimeValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TopValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TwoCylinders

/-!
# The map of an excision is injective on the top summands

The part with negative times of the join of the cylinder over two slices is a bilinear map to the
homology of the new manifold.  The part with positive times leads back.  Together they are the join,
which on the top summands is the cylinder, up to numbers which are not zero.

## Main result

* `FurtherProofs.InstantonKnot.Excision.IsModel.injOn`
-/

open scoped Manifold ContDiff TensorProduct
open Set Module Function InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Join (copy)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.Excision

open SliceCrossing

variable {A P B : FloerSlice} {E : Excision A.marked P.marked B.marked}
  {C : SliceCrossing (Sum.elim (fun _ : Unit => A) fun _ : Unit => P) fun _ : Unit => B}
  {e : E.S ≃ₜ C.Surface}

/-- Classes in the top summands of the two manifolds. -/
theorem IsModel.exists_isTop (h : E.IsModel C e) : ∃ D : Bool → C.Source → ℂ,
    ∀ x ∈ topEigenspace (A.orientation.muOfMap E.dualLeft) A.orientation.muPoint E.genus,
      ∀ y ∈ topEigenspace (P.orientation.muOfMap E.dualRight) P.orientation.muPoint E.genus,
        C.IsTop E.genus (Bool.rec (.inr ()) (.inl ())) D (FloerSlice.pair x y) := by
  obtain ⟨D, hD, hD', h1, -, -, h2⟩ := h.exists_dual
  refine ⟨D, fun x hx y hy => ⟨?_, hD, hD', ?_⟩⟩
  · rintro (_ | _) s <;> obtain ⟨s, rfl⟩ := e.surjective s
    · exact ⟨_, (h.collar_false s 0).symm⟩
    · exact ⟨_, (h.collar_true s 0).symm⟩
  · rintro (_ | _)
    · exact (congrArg (fun θ => y ∈ topEigenspace (P.orientation.muOfMap θ) P.orientation.muPoint _)
        (funext h2)).mpr hy
    · exact (congrArg (fun θ => x ∈ topEigenspace (A.orientation.muOfMap θ) A.orientation.muPoint _)
        (funext h1)).mpr hx

/-- **The join is the cylinder** on the top summands. -/
theorem IsModel.exists_value_eq (h : E.IsModel C e) (F : Values) (L : OperatorLaws)
    (hE : ∀ {K : Marked} {θ : K.Y → ℂ}, IsOddSurface K.curve θ E.genus → IsProduct E.S θ →
      ∀ {a : FloerData K.orientation K.curve} (d : OrientationData a),
        finrank ℂ (topEigenspace (d.muOfMap θ) d.muPoint E.genus) ≤ 1) {J : C.Join} {X a S}
    (hX : X.IsLined J.frame J.line univ (fun i p => J.left (C.early i p))
      (fun i p => J.left (C.late i p)) a S) :
    ∃ σ : (Unit ⊕ Unit → ZMod 2) → (Unit ⊕ Unit → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      ∀ x ∈ topEigenspace (A.orientation.muOfMap E.dualLeft) A.orientation.muPoint E.genus,
        ∀ y ∈ topEigenspace (P.orientation.muOfMap E.dualRight) P.orientation.muPoint E.genus,
          ∀ φ ψ p q,
          FloerSlice.HasDegree (FloerSlice.pair x y) p →
            FloerSlice.HasDualDegree (FloerSlice.dualPair φ ψ) q →
              F.value X (FloerSlice.pair x y) (FloerSlice.dualPair φ ψ) = σ p q * (φ x * ψ y) := by
  obtain ⟨θ, hθ, hθ', hθ''⟩ := h.exists_isProjection
  obtain ⟨D, hD⟩ := h.exists_isTop
  obtain ⟨σ, hσ, hσ'⟩ := J.exists_value_eq F L hθ (hE hθ' hθ'' C.product.orientation)
    (fun hT hX => F.exists_value_eq_of_slices hT C.isLineField C.isDivision C.isOfLine
      (Real.exp_pos _).le hX) hX
  refine ⟨σ, hσ, fun x hx y hy φ ψ p q hp hq => ?_⟩
  refine (hσ' _ _ p q hp hq (hD x hx y hy)).trans (congrArg (σ p q * ·) ?_)
  exact (Fintype.prod_sum_type _).trans
    (congrArg₂ (· * ·) (Fintype.prod_unique _) (Fintype.prod_unique _))

/-- A sum over a basis of classes with a degree, for a class of one degree. -/
private theorem sum_coord_mul {β V : Type*} [Fintype β] [AddCommGroup V] [Module ℂ V]
    (b : Basis β ℂ V) {d : β → ZMod 2} {z : V} {t : ZMod 2} (h : ∀ j, b.coord j z ≠ 0 → d j = t)
    (c : ZMod 2 → ℂ) (f : V →ₗ[ℂ] ℂ) :
    ∑ j, c (d j) * b.coord j z * f (b j) = c t * f z := by
  conv_rhs => rw [← b.sum_repr z, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_assoc, Basis.coord_apply]
  by_cases hj : b.repr z j = 0
  · rw [hj, mul_zero, mul_zero]
  · rw [h j hj]

/-- **The join of two slices**: the map `m` of the part with negative times, followed by that of the
part with positive times. -/
theorem exists_apply_eq (F : Values) (L : OperatorLaws) {J : C.Join} {r : TimeCut J} {W}
    (hW : r.IsPast W) {m : A.homology →ₗ[ℂ] P.homology →ₗ[ℂ] B.homology}
    (hm : ∀ x y ξ, ξ () (m x y) = F.value W (FloerSlice.pair x y) ξ) :
    ∃ (X : _) (a : _) (S : _)
      (w : B.homology →ₗ[ℂ] Dual ℂ A.homology →ₗ[ℂ] Dual ℂ P.homology →ₗ[ℂ] ℂ)
      (σ : (Unit ⊕ Unit → ZMod 2) → (Unit ⊕ Unit → ZMod 2) → ℂ),
      X.IsLined J.frame J.line univ (fun i p => J.left (C.early i p))
        (fun i p => J.left (C.late i p)) a S ∧ (∀ p q, σ p q ≠ 0) ∧
      ∀ x y φ ψ p q, FloerSlice.HasDegree (FloerSlice.pair x y) p →
        FloerSlice.HasDualDegree (FloerSlice.dualPair φ ψ) q →
          F.value X (FloerSlice.pair x y) (FloerSlice.dualPair φ ψ) = σ p q * w (m x y) φ ψ := by
  obtain ⟨X, a, S, W', σ, hX, hσ, hσ'⟩ := r.exists_value_eq F hW
  obtain ⟨w, hw⟩ := F.exists_trilinear W'
  obtain ⟨s, hs⟩ := F.exists_degree W
  obtain ⟨β, _, b, d, hb, hb'⟩ := B.exists_basis
  refine ⟨X, a, S, w, fun p q => σ p q fun _ => ∑ i, p i + s, hX, fun _ _ => hσ _ _ _,
    fun x y φ ψ p q hp hq => ?_⟩
  have h1 (j : β) (hj : b.coord j (m x y) ≠ 0) : d j = ∑ i, p i + s :=
    (Fintype.sum_unique _).symm.trans (hs _ (fun _ => b.coord j) p (fun _ => d j) hp
      (fun _ => hb' j) fun h0 => hj ((hm x y _).trans h0))
  refine (hσ' (fun _ => b) (fun _ => d) (fun _ => hb) (fun _ => hb') _ _ p q hp hq).trans
    ((Fintype.sum_equiv (Equiv.funUnique Unit β) _ _ fun i => ?_).trans
      (sum_coord_mul b h1 (fun t => σ p q fun _ => t) ((w.flip φ).flip ψ)))
  exact congrArg₂ (· * ·) (congrArg (_ * ·) (hm x y fun _ => b.coord (i ())).symm)
    (hw (b (i ())) φ ψ).symm

/-- **The map of an excision** is injective on the top summands. -/
theorem IsModel.injOn (h : E.IsModel C e) (F : Values) (L : OperatorLaws)
    (hE : ∀ {K : Marked} {θ : K.Y → ℂ}, IsOddSurface K.curve θ E.genus → IsProduct E.S θ →
      ∀ {a : FloerData K.orientation K.curve} (d : OrientationData a),
        finrank ℂ (topEigenspace (d.muOfMap θ) d.muPoint E.genus) ≤ 1)
    {J : C.Join} {r : TimeCut J} {W} (hW : r.IsPast W)
    {m : A.homology →ₗ[ℂ] P.homology →ₗ[ℂ] B.homology}
    (hm : ∀ x y ξ, ξ () (m x y) = F.value W (FloerSlice.pair x y) ξ) :
    InjOn (TensorProduct.lift m) (Submodule.map₂ (TensorProduct.mk ℂ _ _)
      (topEigenspace (A.orientation.muOfMap E.dualLeft) A.orientation.muPoint E.genus)
      (topEigenspace (P.orientation.muOfMap E.dualRight) P.orientation.muPoint E.genus)) := by
  obtain ⟨X, a, S, w, σ, hX, hσ, hσ'⟩ := exists_apply_eq F L hW hm
  obtain ⟨τ, hτ, hτ'⟩ := h.exists_value_eq F L hE hX
  have h₁ := E.isOddSurface_left.toIsCircleMap
  have h₂ := E.isOddSurface_right.toIsCircleMap
  let D (p q : ZMod 2) : Unit ⊕ Unit → ZMod 2 := Sum.elim (fun _ => p) fun _ => q
  refine injOn_lift_of_apply_eq (L.commute_muPoint A.orientation h₁)
    (L.commute_muPoint P.orientation h₂) (L.isCompl_parityPart A.orientation A.isParity)
    (L.isCompl_parityPart P.orientation P.isParity)
    (L.mu_mem_parityPart A.orientation A.isParity h₁)
    (L.muPoint_mem_parityPart A.orientation A.isParity)
    (L.mu_mem_parityPart P.orientation P.isParity h₂)
    (L.muPoint_mem_parityPart P.orientation P.isParity) (w := w)
    (c := fun p q p' q' => τ (D p q) (D p' q') / σ (D p q) (D p' q'))
    (fun _ _ _ _ => div_ne_zero (hτ _ _) (hσ _ _)) fun p q p' q' x hx y hy hp hq φ ψ hφ hψ => ?_
  have hd : FloerSlice.HasDegree (FloerSlice.pair x y) (D p q) := Sum.rec (fun _ => hp) fun _ => hq
  have hd' : FloerSlice.HasDualDegree (FloerSlice.dualPair φ ψ) (D p' q') :=
    Sum.rec (fun _ => hφ) fun _ => hψ
  rw [div_mul_eq_mul_div, eq_div_iff (hσ _ _), mul_comm, ← hσ' x y φ ψ _ _ hd hd']
  exact hτ' x hx y hy φ ψ _ _ hd hd'

end FurtherProofs.InstantonKnot.Excision
