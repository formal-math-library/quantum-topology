/-
Forms on a glued manifold made of classes of the pieces.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedParts

/-!
# Forms made of classes of the pieces

The forms made of two classes of the pieces and the propagator made of those of the pieces are
determined off the seam.  There they are the combinations of the joined representatives and the
joined propagator.

## Main results

* `FurtherTheorems.BVBFVGluing.IsGluedFieldA.eq_offSeam`, `IsGluedFieldB.eq_offSeam`,
  `IsGluedPropagator.eq_offSeam`: **uniqueness off the seam.**
* `FurtherTheorems.BVBFVGluing.isGluedFieldA_sum`, `isGluedFieldB_sum`, `isGluedPropagator_joined`:
  **existence.**
-/

open Module Set
open BVBFV QuantisationTheory.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}

/-- A point over the seam of the first piece lies on it. -/
theorem notMem_seamFst {x : P₁.M} (h : G.fold (Sum.inl x) ∉ range G.seam) :
    x ∉ range (seamPointFst G) := fun ⟨s, hs⟩ => h ⟨s, by rw [← hs, fold_seamPointFst]⟩

/-- A point over the seam of the second piece lies on it. -/
theorem notMem_seamSnd {x : P₂.M} (h : G.fold (Sum.inr x) ∉ range G.seam) :
    x ∉ range (seamPointSnd G) := fun ⟨s, hs⟩ => h ⟨s, by rw [← hs, fold_seamPointSnd]⟩

/-- Points of the glued manifold come from the pieces. -/
theorem exists_fold_eq (z : P.M) : (∃ x, G.fold (Sum.inl x) = z) ∨ ∃ x, G.fold (Sum.inr x) = z := by
  obtain ⟨-, -, -, -, -, ⟨-, -, hsurj, -⟩, -⟩ := G.isCutAlong
  obtain ⟨x | x, rfl⟩ := hsurj z
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

/-- A form is determined by its values on the images of a bijective map. -/
theorem compContinuousLinearMap_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ} {a b : F [⋀^Fin q]→L[ℝ] ℝ} {A : E →L[ℝ] F}
    (hA : Function.Surjective A)
    (h : a.compContinuousLinearMap A = b.compContinuousLinearMap A) : a = b := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  choose w hw using fun i => hA (v i)
  obtain rfl : A ∘ w = v := funext hw
  exact DFunLike.congr_fun h w

section A

variable {p : ℕ} {a₁ : P₁.cohomologyA p} {a₂ : P₂.cohomologyA p} {χ χ' : Form P p}

/-- The form made of two classes is determined off the seam. -/
theorem IsGluedFieldA.eq_offSeam (h : IsGluedFieldA G g₁ g₂ a₁ a₂ χ)
    (h' : IsGluedFieldA G g₁ g₂ a₁ a₂ χ') {z : P.M} (hz : z ∉ range G.seam) : χ z = χ' z := by
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_fold_eq (G := G) z
  · exact compContinuousLinearMap_injective (bijective_foldTangentFst G x).2
      ((h.1 x hz).trans (h'.1 x hz).symm)
  · exact compContinuousLinearMap_injective (bijective_foldTangentSnd G x).2
      (ContinuousAlternatingMap.ext fun u => (h.2 x hz u).trans (h'.2 x hz u).symm)

end A

section B

variable {q : ℕ} {b₁ : P₁.cohomologyB q} {b₂ : P₂.cohomologyB q} {χ χ' : Form P q}

/-- The form made of two classes is determined off the seam. -/
theorem IsGluedFieldB.eq_offSeam (h : IsGluedFieldB G g₁ g₂ b₁ b₂ χ)
    (h' : IsGluedFieldB G g₁ g₂ b₁ b₂ χ') {z : P.M} (hz : z ∉ range G.seam) : χ z = χ' z := by
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_fold_eq (G := G) z
  · exact compContinuousLinearMap_injective (bijective_foldTangentFst G x).2
      (ContinuousAlternatingMap.ext fun u => (h.2 x hz u).trans (h'.2 x hz u).symm)
  · exact compContinuousLinearMap_injective (bijective_foldTangentSnd G x).2
      ((h.1 x hz).trans (h'.1 x hz).symm)

end B

/-- The differential of two folding maps. -/
theorem mfderiv_prodMap_fold {Q Q' : PolarisedManifold n} {f : Q.M → P.M} {f' : Q'.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hf' : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f')
    (x : Q.M) (y : Q'.M) :
    mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f') (x, y) =
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x).prodMap (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f' y) :=
  mfderiv_prodMap (hf.mdifferentiableAt (by simp)) (hf'.mdifferentiableAt (by simp))

/-- The propagator made of those of the pieces is determined off the seam. -/
theorem IsGluedPropagator.eq_offSeam {η η' : P.PairForm n} (h : IsGluedPropagator G g₁ g₂ η)
    (h' : IsGluedPropagator G g₁ g₂ η') {z z' : P.M} (hz : z ∉ range G.seam)
    (hz' : z' ∉ range G.seam) : η (z, z') = η' (z, z') := by
  have key : ∀ {Q Q' : PolarisedManifold n} {f : Q.M → P.M} {f' : Q'.M → P.M}
      (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
      (hf' : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f') {x : Q.M} {y : Q'.M}
      (_ : Function.Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x))
      (_ : Function.Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f' y)),
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map f f') η (x, y) =
        Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map f f') η' (x, y) → η (f x, f' y) = η' (f x, f' y) := by
    intro Q Q' f f' hf hf' x y hx hy e
    let A : PointVector n →L[ℝ] PointVector n := mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x
    let B : PointVector n →L[ℝ] PointVector n := mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f' y
    have hd : ∀ θ : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ,
        θ.compContinuousLinearMap (mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f f') (x, y)) =
        θ.compContinuousLinearMap (A.prodMap B) := fun θ =>
      congrArg θ.compContinuousLinearMap (mfderiv_prodMap_fold hf hf' x y)
    exact compContinuousLinearMap_injective (A := A.prodMap B) (hx.2.prodMap hy.2)
      ((hd _).symm.trans (e.trans (hd _)))
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_fold_eq (G := G) z <;>
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := exists_fold_eq (G := G) z'
  · exact key G.contMDiff_fold_inl G.contMDiff_fold_inl (bijective_foldTangentFst G x)
      (bijective_foldTangentFst G y) ((h.1 x y hz hz').trans (h'.1 x y hz hz').symm)
  · exact (h.2.2.1 x y hz hz').trans (h'.2.2.1 x y hz hz').symm
  · exact key G.contMDiff_fold_inr G.contMDiff_fold_inl (bijective_foldTangentSnd G x)
      (bijective_foldTangentFst G y) (ContinuousAlternatingMap.ext fun u =>
        (h.2.2.2 x y hz hz' u).trans (h'.2.2.2 x y hz hz' u).symm)
  · exact key G.contMDiff_fold_inr G.contMDiff_fold_inr (bijective_foldTangentSnd G x)
      (bijective_foldTangentSnd G y) ((h.2.1 x y hz hz').trans (h'.2.1 x y hz hz').symm)

/-- The pullback of a sum of combinations of forms. -/
theorem comp_add_sum_smul {Q : PolarisedManifold n} {q : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (t : κ → ℝ) (t' : κ' → ℝ) (φ : κ → Form Q q) (φ' : κ' → Form Q q) (x : Q.M)
    (A : PointVector n →L[ℝ] PointVector n) :
    (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from ((∑ j, t j • φ j) + ∑ j, t' j • φ' j) x
        ).compContinuousLinearMap A =
      (∑ j, t j • (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from φ j x).compContinuousLinearMap A) +
        ∑ j, t' j • (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from φ' j x).compContinuousLinearMap A :=
  congrArg₂ (· + ·) (compContinuousLinearMap_sum_smul rfl x A)
    (compContinuousLinearMap_sum_smul rfl x A)

section Joined

variable {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)

include hJ

/-- **The form made of two classes** is the combination of the joined representatives. -/
theorem isGluedFieldA_sum (p : Fin (n + 2)) (a₁ : P₁.cohomologyA p) (a₂ : P₂.cohomologyA p) :
    IsGluedFieldA G g₁ g₂ a₁ a₂
      ((∑ j, (c₁.basisA p).repr a₁ j • (chi (Sum.inl ⟨p, j⟩) : Form P p)) +
        ∑ j, (c₂.basisA p).repr a₂ j • (chi (Sum.inr ⟨p, j⟩) : Form P p)) := by
  constructor
  · intro x hx
    have hx' := notMem_seamFst hx
    refine (comp_add_sum_smul _ _ _ _ _ (foldTangentFst G x)).trans ?_
    rw [repA_eq_sum c₁ p a₁, Finset.sum_apply]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => congrArg (_ • ·)
      (hJ.chi_fst ⟨p, j⟩ x hx')) (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
    refine (congrArg (_ • ·) (congrArg (ContinuousAlternatingMap.compContinuousLinearMap ·
      (foldTangentFst G x)) (hJ.chi_opposite ⟨p, j⟩ x hx'))).trans (smul_zero _)
  · intro x hx u
    have hx' := notMem_seamSnd hx
    rw [fibreIntegral_repA G c₁ c₂ p a₁ hx' u]
    refine (DFunLike.congr_fun (comp_add_sum_smul _ _ _ _ _ (foldTangentSnd G x)) u).trans
      ((add_comm _ _).trans (congrArg₂ (· + ·) (DFunLike.congr_fun (?_ : _ =
        (show PointVector n [⋀^Fin p]→L[ℝ] ℝ from (g₂.repA p a₂).1.1 x)) u) ?_))
    · rw [repA_eq_sum c₂ p a₂, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hJ.chi_snd ⟨p, j⟩ x hx')
    · refine (ContinuousAlternatingMap.sum_apply _ _).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => (congrArg ((c₁.basisA p).repr a₁ j * ·)
        (DFunLike.congr_fun (hJ.chi_cross ⟨p, j⟩ x hx') u)).trans ?_
      show (c₁.basisA p).repr a₁ j * ((-1) ^ (n * ((p : ℕ) + 1)) *
        seamFibre G.seamOrientation p (crossLeafA G c₁ c₂ ⟨p, j⟩ x) u) = _
      ring

/-- **The dual form made of two classes** is the combination of the joined dual representatives. -/
theorem isGluedFieldB_sum (p : Fin (n + 2)) (b₁ : P₁.cohomologyB (n + 1 - p))
    (b₂ : P₂.cohomologyB (n + 1 - p)) :
    IsGluedFieldB G g₁ g₂ b₁ b₂
      ((∑ j, (c₁.basisB p).repr b₁ j • (chiDual (Sum.inl ⟨p, j⟩) : Form P (n + 1 - p))) +
        ∑ j, (c₂.basisB p).repr b₂ j • (chiDual (Sum.inr ⟨p, j⟩) : Form P (n + 1 - p))) := by
  constructor
  · intro x hx
    have hx' := notMem_seamSnd hx
    refine (comp_add_sum_smul _ _ _ _ _ (foldTangentSnd G x)).trans ?_
    rw [repB_eq_sum c₂ p b₂, Finset.sum_apply]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ => ?_) (Finset.sum_congr rfl fun j _ =>
      congrArg (_ • ·) (hJ.chiDual_snd ⟨p, j⟩ x hx'))).trans (zero_add _)
    exact (congrArg (_ • ·) (congrArg (ContinuousAlternatingMap.compContinuousLinearMap ·
      (foldTangentSnd G x)) (hJ.chiDual_opposite ⟨p, j⟩ x hx'))).trans (smul_zero _)
  · intro x hx u
    have hx' := notMem_seamFst hx
    rw [fibreIntegral_repB G c₁ c₂ p b₂ hx' u]
    refine (DFunLike.congr_fun (comp_add_sum_smul _ _ _ _ _ (foldTangentFst G x)) u).trans
      (congrArg₂ (· + ·) (DFunLike.congr_fun (?_ : _ =
        (show PointVector n [⋀^Fin (n + 1 - p)]→L[ℝ] ℝ from (g₁.repB _ b₁).1.1 x)) u) ?_)
    · rw [repB_eq_sum c₁ p b₁, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hJ.chiDual_fst ⟨p, j⟩ x hx')
    · exact (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun j _ =>
        congrArg ((c₂.basisB p).repr b₂ j * ·)
          (DFunLike.congr_fun (hJ.chiDual_cross ⟨p, j⟩ x hx') u))

/-- **The joined propagator** is made of those of the pieces. -/
theorem isGluedPropagator_joined : IsGluedPropagator G g₁ g₂ eta := by
  have hd : ∀ {Q Q' : PolarisedManifold n} {f : Q.M → P.M} {f' : Q'.M → P.M}
      (_ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
      (_ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f') (x : Q.M) (y : Q'.M),
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map f f') eta (x, y) =
        (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
          eta (f x, f' y)).compContinuousLinearMap
          ((show PointVector n →L[ℝ] PointVector n from
              mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x).prodMap
            (show PointVector n →L[ℝ] PointVector n from
              mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f' y)) := fun hf hf' x y =>
    congrArg (ContinuousAlternatingMap.compContinuousLinearMap
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from eta _))
      (mfderiv_prodMap_fold hf hf' x y)
  refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy u => ?_⟩
  · exact (hd G.contMDiff_fold_inl G.contMDiff_fold_inl x y).trans
      (hJ.eta_fst x y (notMem_seamFst hx) (notMem_seamFst hy))
  · exact (hd G.contMDiff_fold_inr G.contMDiff_fold_inr x y).trans
      (hJ.eta_snd x y (notMem_seamSnd hx) (notMem_seamSnd hy))
  · exact hJ.eta_opposite x y (notMem_seamFst hx) (notMem_seamSnd hy)
  · rw [fibreIntegral_edges G c₁ c₂ (notMem_seamSnd hx) (notMem_seamFst hy) u, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    exact (DFunLike.congr_fun (hd G.contMDiff_fold_inr G.contMDiff_fold_inl x y) u).trans
      (DFunLike.congr_fun (hJ.eta_cross x y (notMem_seamSnd hx) (notMem_seamFst hy)) u)

end Joined

end FurtherTheorems.BVBFVGluing

end
