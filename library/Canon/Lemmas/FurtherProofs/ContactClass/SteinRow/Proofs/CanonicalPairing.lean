/-
The pairings of structures with the closed page of a surgery on a binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibredPlusGroup

/-!
# The pairings with the closed page

In the wound diagram of a surgery on a binding the angle of the pages has one real argument that
jumps along the last lower circle, and another one that jumps along the wound longitude.  Their
difference is the periodic domain of the closed page.  A map dual to it has on the surface the
coefficients of the fibration, so each structure has on it the value that its first Chern class
takes on the fibre.

## Main result

* `FurtherProofs.ContactClass.BookFrame.eq_of_hasChernPairing`: the value.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy FloerAnalysis.SpinAdmissible

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function with integer jumps along a cut that does not separate is the sum of a continuous
function and a multiple of the cut function. -/
private theorem exists_eq_add_mul {X : Type*} [TopologicalSpace X] {C : Set X} {a c : X → ℝ}
    (h : IsCutFunction C c) (hC : IsConnected C) (hC' : IsPreconnected Cᶜ) (ha : ContinuousOn a Cᶜ)
    (ha' : Continuous fun x => (a x : AddCircle (1 : ℝ))) :
    ∃ (k : ℤ) (g : C(X, ℝ)), (∀ x, (a x : AddCircle (1 : ℝ)) =
      ((g x + k * c x : ℝ) : AddCircle (1 : ℝ))) ∧ ∀ x ∉ C, a x = g x + k * c x := by
  obtain ⟨k, g, hg⟩ := exists_coe_eq_add_mul h hC ha ha'
  have hint (x : X) : ∃ n : ℤ, a x - (g x + k * c x) = n := by
    have h1 := sub_eq_zero.2 (hg x)
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, by simpa using hn.symm⟩
  choose n hn using hint
  have h1 : ContinuousOn n Cᶜ := Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 <|
    (ha.sub (g.continuous.continuousOn.add (continuousOn_const.mul h.continuousOn))).congr
      fun x _ => (hn x).symm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ x ∉ C, n x = m := by
    rcases Cᶜ.eq_empty_or_nonempty with h2 | ⟨p, hp⟩
    · exact ⟨0, fun x hx => (h2.subset hx).elim⟩
    · exact ⟨n p, fun x hx => hC'.constant h1 hx hp⟩
  refine ⟨k, g + ContinuousMap.const X (m : ℝ), fun x => ?_, fun x hx => ?_⟩
  · rw [hg, ContinuousMap.add_apply, ContinuousMap.const_apply, add_right_comm,
      AddCircle.coe_add _ _ (m : ℝ)]
    simp
  · rw [ContinuousMap.add_apply, ContinuousMap.const_apply, ← hm x hx, ← hn]
    ring

/-- One circle of a family that does not disconnect a surface does not either. -/
private theorem isPreconnected_compl_curve {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (C : CutFamily X ι) (hC : IsPreconnected C.unionᶜ) (i : ι) : IsPreconnected (C.curve i)ᶜ :=
  hC.subset_closure (compl_subset_compl.2 (subset_iUnion C.curve i))
    (C.dense_compl_union.closure_eq.symm ▸ subset_univ _)

/-- Minus the conjugate of a point of the circle. -/
private theorem eq_exp_of_eq_neg_conj {A : Circle} {ρ : ℂ} {f c : ℝ} (hA : (A : ℂ) = -conj ρ)
    (h : A = Circle.exp (2 * π * (f + c))) : ρ = Circle.exp (2 * π * (1 / 2 - f + -c)) := by
  rw [← Complex.conj_conj ρ, ← neg_eq_iff_eq_neg.2 hA, h,
    show 2 * π * (1 / 2 - f + -c) = π + -(2 * π * (f + c)) by ring, Circle.exp_add, Circle.coe_mul,
    Circle.exp_neg, Circle.coe_inv_eq_conj, map_neg]
  simp

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}

/-- **The pairing of a structure with the closed page** is the value of its first Chern class on the
fibre. -/
theorem BookFrame.eq_of_hasChernPairing {S : BindingSurgery X K ρ} (B : BookFrame S)
    {F : WindingFrame B.Surface (B.number + 1)} (hF : B.IsFrame F) {A : C(B.Surface, Circle)}
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {n : ℕ} {z : B.Surface}
    (hz : z ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n))) {a b : B.Surface → ℝ}
    (ha : ContinuousOn a (range (F.lower (Fin.last B.number)))ᶜ)
    (hb : ContinuousOn b (range (F.wound (bumpShift n) F.μ))ᶜ) (hea : ∀ p, Circle.exp (a p) = A p)
    (heb : ∀ p, Circle.exp (b p) = A p) {P : B.Surface → ℤ} {m : ℤ}
    (hP : ∀ p, (P p : ℝ) * (2 * π) = b p - a p + m * (2 * π)) (hPz : P z = 0)
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier} {k k' : ℤ}
    (hk : HasChernPairing (-S.result.orientation) B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift n) i)
      (extend B.placed P 0) s k)
    (hs : MonopoleFloer.HasChernValue (-S.result.orientation) s S.fibration k') : k = k' := by
  have hD := (hF.isComplexHeegaardDiagram hz).complexStructure
  have hf := isShift_bumpShift n
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  have hπ := Real.two_pi_pos.ne'
  -- the cuts
  obtain ⟨C, hC⟩ := exists_cutFamily_of_circles F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨W, hW⟩ := exists_cutFamily_of_circles (F.isSmoothEmbedding_wound hf)
    (F.isCurveFamily_wound hf).disjoint
  have hCu : C.union = circleSet F.lower := by simp only [circleSet, CutFamily.union, hC]
  have hWu : W.union = circleSet (F.wound (bumpShift n)) := by
    simp only [circleSet, CutFamily.union, hW]
  -- the pairing of the structure
  obtain ⟨e, he, u, hu, ho, rfl, hus, hθ, hθ1, hdeg⟩ := hs
  obtain ⟨h, hh, hval⟩ := exists_isPairingFunction hD.isEmbedding.continuous
    (liftsFromSurface_of_isHeegaardSplitting hD.isHeegaardSplitting hD.isEmbedding hD.range_eq) C
    he ho hu hus hθ hθ1 hdeg
  -- the two arguments
  have hexp {f : B.Surface → ℝ} (hf : ∀ p, Circle.exp (f p) = A p) (p : B.Surface) :
      Circle.exp (2 * π * (f p / (2 * π))) = A p := by
    rw [mul_div_cancel₀ _ hπ, hf]
  have hcoe {f : B.Surface → ℝ} (hf : ∀ p, Circle.exp (f p) = A p) :
      Continuous fun p => ((f p / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
    refine (AddCircle.homeomorphCircle one_ne_zero).isInducing.continuous_iff.2
      (A.continuous.congr fun p => ?_)
    rw [Function.comp_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one,
      hexp hf]
  obtain ⟨κ, f, hf1, hf2⟩ := exists_eq_add_mul (C.isCut (Fin.last _)) (C.isConnected _)
    (isPreconnected_compl_curve C (hCu ▸ F.lower_isPreconnected) _)
    ((hC _ ▸ ha).div_const (2 * π)) (hcoe hea)
  obtain ⟨κ', f', hf1', hf2'⟩ := exists_eq_add_mul (W.isCut F.μ) (W.isConnected _)
    (isPreconnected_compl_curve W (hWu ▸ F.isPreconnected_wound hf) _)
    ((hW _ ▸ hb).div_const (2 * π)) (hcoe heb)
  -- the lift of the domain
  have hPx (x : B.Surface) : (P x : ℝ) = b x / (2 * π) - a x / (2 * π) + m := by
    rw [← sub_div, div_add' _ _ _ hπ, ← hP, mul_div_cancel_right₀ _ hπ]
  let L : C(B.Surface, ℝ) := ⟨fun x => f' x - f x + m, by fun_prop⟩
  have hv (x : B.Surface) (hx : x ∉ C.union ∪ W.union) :
      liftValue C W (Pi.single (Fin.last _) κ) (Pi.single F.μ (-κ')) L x =
        extend B.placed P 0 (B.placed x) := by
    rw [hD.isEmbedding.injective.extend_apply, hPx,
      hf2 x fun h => hx (.inl (C.mem_union.2 ⟨_, h⟩)),
      hf2' x fun h => hx (.inr (W.mem_union.2 ⟨_, h⟩)), liftValue, CutFamily.combo_single,
      CutFamily.combo_single, Int.cast_neg]
    show f' x - f x + m - _ = _
    ring
  have hper : IsPeriodicLift C W {z} (Pi.single (Fin.last _) κ) (Pi.single F.μ (-κ')) L := by
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · have h1 := congrArg₂ (· - ·) (hf1' x) (hf1 x)
      simp only [← AddCircle.coe_sub] at h1
      rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1 ⊢
      obtain ⟨i, hi⟩ := h1
      refine ⟨i + P x, ?_⟩
      rw [add_smul, hi, zsmul_one, hPx, CutFamily.combo_single, CutFamily.combo_single,
        Int.cast_neg]
      show _ = f' x - f x + m - _
      ring
    · obtain rfl : y = z := hy
      rw [hv y (hCu ▸ hWu ▸ hz), hD.isEmbedding.injective.extend_apply, hPz, Int.cast_zero]
  have hco : HasCoefficient B.placed C S.fibration (-Pi.single (Fin.last _) κ) := by
    refine ⟨⟨fun x => 1 / 2 - f x, by fun_prop⟩, fun x => ?_⟩
    rw [B.fibration_placed, ← Pi.single_neg, CutFamily.combo_single, Int.cast_neg, neg_mul]
    exact eq_exp_of_eq_neg_conj (hA x) ((hexp hea x).symm.trans (exp_eq_of_coe_eq (hf1 x)))
  exact_mod_cast ((IsPairingFunction.eq_of_lift (hh _ _) hD.isEmbedding hD.range_eq.symm
    F.isCurveFamily_lower (F.isCurveFamily_wound hf) (F.isWoundProfile_bumpShift n).crosses_lower
      hCu hWu hper hv).1 hk).trans (hval _ hco)

end FurtherProofs.ContactClass

end
