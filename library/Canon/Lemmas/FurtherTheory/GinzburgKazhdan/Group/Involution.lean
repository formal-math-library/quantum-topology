/-
The involution of a connected semisimple group that negates a principal nilpotent.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.TorusRestriction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootCurve
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.PrincipalPinning
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# An involution that negates a principal nilpotent

Let `(e, h, f)` be an `sl₂`-triple with `e` regular in the Lie algebra of a connected semisimple
group.  The Chevalley involution of a pinning exchanges `e` and `f` and is `-1` on the torus, and
the point `exp e · exp (-f) · exp e` sends `e` to `-f`.  Their composite is an involution that fixes
`h`, negates `e` and `f`, and carries an invariant function `F` to `x ↦ F (-x)`.

## Main results

* `HopfAlgebra.TriangularFrame.exists_chevalleyInvolution`: the Chevalley involution.
* `HopfAlgebra.exists_involution_comp_of_isSl2Triple`: the involution.
-/

noncomputable section

open Module RootPairing SatakeTheory WithConv

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Exponential

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A homomorphism carries exponentials to exponentials. -/
theorem expPoint_comp (Φ : H →ₐc[k] H) {ξ η : PointDerivation k H}
    (h : PointDerivation.map Φ ξ = η) (hξ : ∀ a, ∃ n, (invariantDerivation k H ξ)^[n] a = 0)
    (hη : ∀ a, ∃ n, (invariantDerivation k H η)^[n] a = 0) (s : k) :
    (expPoint ξ hξ s).comp (Φ : H →ₐ[k] H) = expPoint η hη s := by
  have hpow : ∀ n, toConv (PointDerivation.toForm k H η) ^ n = toConv
      ((toConv (PointDerivation.toForm k H ξ) ^ n).ofConv ∘ₗ (Φ : H →ₗ[k] H)) := fun n ↦ by
    induction n with
    | zero =>
      refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
      simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      refine ofConv_injective (Eq.trans ?_
        (LinearMap.convMul_comp_coalgHom_distrib _ _ (Φ : H →ₗc[k] H)).symm)
      subst h
      rfl
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, expPoint_apply, expPoint_apply]
  congr 1
  refine Polynomial.ext fun n ↦ ?_
  rw [coeff_expCurve, coeff_expCurve, hpow]
  rfl

/-- The exponential of a multiple of a vector. -/
theorem expPoint_smul (ξ : PointDerivation k H)
    (hξ : ∀ a, ∃ n, (invariantDerivation k H ξ)^[n] a = 0) (c : k)
    (hξ' : ∀ a, ∃ n, (invariantDerivation k H (c • ξ))^[n] a = 0) (s : k) :
    expPoint (c • ξ) hξ' s = expPoint ξ hξ (c * s) := by
  refine AlgHom.ext fun a ↦ ?_
  have h : expCurve (c • ξ) hξ' a = (expCurve ξ hξ a).comp (Polynomial.C c * Polynomial.X) := by
    refine Polynomial.ext fun n ↦ ?_
    rw [Polynomial.comp_C_mul_X_coeff, coeff_expCurve, coeff_expCurve, map_smul, toConv_smul,
      smul_pow, ofConv_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  simp [expPoint_apply, h, Polynomial.eval_comp]

omit [CharZero k] in
/-- An endomorphism of the group intertwines conjugations. -/
theorem pointConjugation_bialgHom (ω : H →ₐc[k] H) (g : H →ₐ[k] k) (a : H) :
    pointConjugation g (ω a) = ω (pointConjugation (g.comp (ω : H →ₐ[k] H)) a) := by
  have hinv : toConv (pointInv (g.comp (ω : H →ₐ[k] H))) =
      toConv ((pointInv g).comp (ω : H →ₐ[k] H)) := by
    rw [toConv_pointInv]
    refine inv_eq_of_mul_eq_one_right (ofConv_injective
      ((AlgHom.convMul_comp_bialgHom_distrib (toConv g) (toConv (pointInv g)) ω).symm.trans ?_))
    rw [toConv_pointInv, mul_inv_cancel]
    exact AlgHom.ext fun x ↦ by simp [AlgHom.convOne_def]
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ ↦ ?_)
  rw [map_sub, sub_eq_zero]
  have h1 := apply_pointConjugation g (toConv χ) (ω a)
  have h2 := apply_pointConjugation (g.comp (ω : H →ₐ[k] H))
    (toConv (χ ∘ₗ (ω : H →ₗc[k] H).toLinearMap)) a
  refine h1.trans (Eq.trans ?_ h2.symm)
  have h3 := LinearMap.convMul_comp_coalgHom_distrib (toConv g.toLinearMap * toConv χ)
    (toConv (pointInv g).toLinearMap) (ω : H →ₗc[k] H)
  rw [LinearMap.convMul_comp_coalgHom_distrib (toConv g.toLinearMap) (toConv χ)] at h3
  refine (LinearMap.congr_fun h3 a).trans ?_
  rw [toConv_injective hinv]
  rfl

variable [IsAlgClosed k] [Algebra.FiniteType k H]

/-- The exponentials of opposite multiples of a vector are inverse. -/
theorem expPoint_mul_expPoint_neg (ξ : PointDerivation k H)
    (hξ : ∀ a, ∃ n, (invariantDerivation k H ξ)^[n] a = 0) (s : k) :
    toConv (expPoint ξ hξ s) * toConv (expPoint ξ hξ (-s)) = 1 := by
  have h := congrArg Points.toConvForm (rootPoint_expCurve_add_apply ξ hξ s (-s))
  rw [Points.toConvForm_mul, add_neg_cancel] at h
  refine ofConv_injective (AlgHom.toLinearMap_injective (toConv_injective (h.symm.trans ?_)))
  refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
  change expPoint ξ hξ 0 a = _
  rw [expPoint_apply, ← Polynomial.coeff_zero_eq_eval_zero, coeff_expCurve]
  simp

variable {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : ∀ a, ∃ n, (invariantDerivation k H e)^[n] a = 0)
  (hf : ∀ a, ∃ n, (invariantDerivation k H f)^[n] a = 0)

include t in
/-- The reflection of an `sl₂`-triple exchanges the nilpotent elements up to a sign and negates the
neutral one. -/
theorem adjoint_reflectionPoint_triple :
    PointDerivation.adjoint (reflectionPoint e f he hf) e = -f ∧
      PointDerivation.adjoint (reflectionPoint e f he hf) h = -h ∧
        PointDerivation.adjoint (reflectionPoint e f he hf) f = -e := by
  have h1 : ⁅e, f⁆ = h := t.lie_e_f
  have h2 : ⁅h, e⁆ = (2 : k) • e := t.lie_h_e_smul k
  have h3 : ⁅h, f⁆ = -((2 : k) • f) := t.lie_lie_smul_f k
  have h4 : ⁅f, e⁆ = -h := by rw [← lie_skew, h1]
  have h5 : ⁅e, h⁆ = -((2 : k) • e) := by rw [← lie_skew, h2]
  have h6 : ⁅f, h⁆ = (2 : k) • f := by rw [← lie_skew, h3, neg_neg]
  have ee := adjoint_expPoint_of_lie_lie_eq_zero he 1 (x := e) (by simp)
  have eh := adjoint_expPoint_of_lie_lie_eq_zero he 1 (x := h) (by simp [h5])
  have ef := adjoint_expPoint_of_lie_lie_lie_eq_zero he 1 (x := f) (by simp [h1, h5])
  have fe := adjoint_expPoint_of_lie_lie_lie_eq_zero hf (-1) (x := e) (by simp [h4, h6])
  have fh := adjoint_expPoint_of_lie_lie_eq_zero hf (-1) (x := h) (by simp [h6])
  have ff := adjoint_expPoint_of_lie_lie_eq_zero hf (-1) (x := f) (by simp)
  simp only [lie_self, h1, h4, h5, h6, lie_neg] at ee eh ef fe fh ff
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [reflectionPoint, ← PointDerivation.adjoint_adjoint, ← PointDerivation.adjoint_adjoint]
    simp only [map_add, map_neg, map_smul, map_zero, ee, eh, ef, fe, fh, ff]
    module

include t in
/-- An endomorphism that exchanges the nilpotent elements of an `sl₂`-triple inverts its
reflection. -/
theorem reflectionPoint_mul_comp (ω : H →ₐc[k] H) (hωe : PointDerivation.map ω e = f)
    (hωf : PointDerivation.map ω f = e) :
    toConv (reflectionPoint e f he hf) *
      toConv ((reflectionPoint e f he hf).comp (ω : H →ₐ[k] H)) = 1 := by
  have hω : toConv ((reflectionPoint e f he hf).comp (ω : H →ₐ[k] H)) = toConv (expPoint f hf 1) *
      (toConv (expPoint e he (-1)) * toConv (expPoint f hf 1)) := by
    rw [reflectionPoint]
    refine ofConv_injective ((AlgHom.convMul_comp_bialgHom_distrib _ _ ω).trans ?_)
    rw [AlgHom.convMul_comp_bialgHom_distrib, ofConv_toConv, ofConv_toConv,
      expPoint_comp ω hωe he hf, expPoint_comp ω hωf hf he, toConv_ofConv]
  have hc : toConv (reflectionPoint e f he hf) * toConv (expPoint f hf 1) =
      toConv (expPoint e he (-1)) * toConv (reflectionPoint e f he hf) := by
    have hη := exists_iterate_invariantDerivation_eq_zero (h := h) (ξ := (-1 : k) • e)
      (two_ne_zero (α := k)) (by rw [lie_smul, t.lie_h_e_smul k, smul_comm])
    have h := expPoint_comp (pointConjugationEquiv (reflectionPoint e f he hf) : H →ₐc[k] H)
      (η := (-1 : k) • e) (by
        rw [map_pointConjugationEquiv, lieAdjointRepresentation_apply, ofConv_toConv,
          (adjoint_reflectionPoint_triple t he hf).2.2, neg_one_smul]) hf hη 1
    rw [expPoint_smul e he, mul_one] at h
    rw [← h, ← mul_inv_eq_iff_eq_mul]
    refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
    exact (apply_pointConjugation (reflectionPoint e f he hf)
      (toConv (expPoint f hf 1).toLinearMap) a).symm
  have h1 := expPoint_mul_expPoint_neg e he 1
  have h2 := expPoint_mul_expPoint_neg f hf (-1)
  have h3 := expPoint_mul_expPoint_neg e he (-1)
  rw [neg_neg] at h2 h3
  rw [hω, ← mul_assoc, hc, mul_assoc, reflectionPoint, toConv_ofConv, mul_assoc, mul_assoc,
    ← mul_assoc (toConv (expPoint e he 1)) (toConv (expPoint e he (-1))), h1, one_mul, h2, mul_one,
    h3]

end Exponential

section Frame

variable {k : Type u} [Field k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type u} [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}

variable (φ) in
/-- A torus with the characters negated. -/
def negTorus : H →ₐc[k] AddMonoidAlgebra k X :=
  (AddMonoidAlgebra.mapDomainBialgHom k (negAddMonoidHom : X →+ X)).comp φ

/-- The Lie algebra of a torus with the characters negated. -/
theorem torusLie_negTorus (l : X →+ k) : torusLie (negTorus φ) l = -torusLie φ l := by
  rw [← torusLieHom_apply φ, ← map_neg]
  refine PointDerivation.ext fun a ↦ ?_
  rw [torusLieHom_apply, toForm_torusLie, toForm_torusLie]
  refine (characterForm_mapDomainBialgHom _ _ _).trans ?_
  congr 2
  exact AddMonoidHom.ext fun x ↦ map_neg l x

/-- A frame with its two families exchanged, and rescaled inversely. -/
def TriangularFrame.opposite (F : TriangularFrame φ b) {c : b.support → k} (hc : ∀ i, c i ≠ 0) :
    TriangularFrame (negTorus φ) b where
  e i := c i • F.f i
  f i := (c i)⁻¹ • F.e i
  surjective := by
    refine Function.Surjective.comp (g := AddMonoidAlgebra.mapDomainBialgHom k
      (negAddMonoidHom : X →+ X)) (fun z ↦ ⟨AddMonoidAlgebra.mapDomainBialgHom k
      (negAddMonoidHom : X →+ X) z, ?_⟩) F.surjective
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | single x r => simp
  lie_torus_e l i := by
    rw [torusLie_negTorus, neg_lie, lie_smul, F.lie_torus_f, neg_smul, smul_neg, neg_neg, smul_comm]
  lie_torus_f l i := by
    rw [torusLie_negTorus, neg_lie, lie_smul, F.lie_torus_e, smul_comm, neg_smul]
  lie_e_f i j := by
    rw [torusLie_negTorus, smul_lie, lie_smul, ← lie_skew, F.lie_e_f]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, smul_smul, mul_inv_cancel₀ (hc i), one_smul]
    · rw [if_neg h, if_neg (Ne.symm h), neg_zero, smul_zero, smul_zero]
  lieSpan_eq_top := by
    refine top_le_iff.1 (F.lieSpan_eq_top.ge.trans (LieSubalgebra.lieSpan_le.2 ?_))
    rintro _ ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rw [← neg_neg (torusLie φ l), ← torusLie_negTorus]
      exact neg_mem (LieSubalgebra.subset_lieSpan (.inl (.inl ⟨l, rfl⟩)))
    · rw [← one_smul k (F.e i), ← mul_inv_cancel₀ (hc i), mul_smul]
      exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩))
    · rw [← one_smul k (F.f i), ← inv_mul_cancel₀ (hc i), mul_smul]
      exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (.inl (.inr ⟨i, rfl⟩)))

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Fintype ι] [P.IsReduced]

/-- **The Chevalley involution.** -/
theorem TriangularFrame.exists_chevalleyInvolution (F : TriangularFrame φ b) (hH : IsReductive k H)
    {c : b.support → k} (hc : ∀ i, c i ≠ 0) :
    ∃ ω : H →ₐc[k] H, (∀ a, ω (ω a) = a) ∧
      (∀ l, PointDerivation.map ω (torusLie φ l) = -torusLie φ l) ∧
      (∀ i, PointDerivation.map ω (F.e i) = c i • F.f i) ∧
        ∀ i, PointDerivation.map ω (F.f i) = (c i)⁻¹ • F.e i := by
  obtain ⟨Φ, ⟨ht, he, hf⟩, -⟩ := F.existsUnique_bialgEquiv (F.opposite hc) (AddEquiv.refl X)
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hH hH
  have ht' : ∀ l, PointDerivation.map (Φ : H →ₐc[k] H) (torusLie φ l) = -torusLie φ l := fun l ↦ by
    rw [← torusLie_negTorus]
    exact PointDerivation.ext fun a ↦ ht l a
  have he' : ∀ i, PointDerivation.map (Φ : H →ₐc[k] H) (F.e i) = c i • F.f i := fun i ↦
    PointDerivation.ext fun a ↦ he i a
  have hf' : ∀ i, PointDerivation.map (Φ : H →ₐc[k] H) (F.f i) = (c i)⁻¹ • F.e i := fun i ↦
    PointDerivation.ext fun a ↦ hf i a
  refine ⟨Φ, fun a ↦ ?_, ht', he', hf'⟩
  let v := Sum.elim (torusLie φ) (Sum.elim F.e F.f)
  have hv : ∀ s, PointDerivation.map ((Φ : H →ₐc[k] H).comp (Φ : H →ₐc[k] H)) (v s) = v s := by
    rintro (l | i | i)
    · show PointDerivation.map _ (torusLie φ l) = torusLie φ l
      rw [map_comp, ht', map_neg, ht', neg_neg]
    · show PointDerivation.map _ (F.e i) = F.e i
      rw [map_comp, he', map_smul, hf', smul_smul, mul_inv_cancel₀ (hc i), one_smul]
    · show PointDerivation.map _ (F.f i) = F.f i
      rw [map_comp, hf', map_smul, he', smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  exact DFunLike.congr_fun (eq_of_forall_toForm_eq v v F.lieSpan_generators
    (φ := (Φ : H →ₐc[k] H).comp (Φ : H →ₐc[k] H)) (ψ := BialgHom.id k H)
    (fun s a ↦ by rw [← PointDerivation.toForm_map, hv]) fun _ _ ↦ rfl) a

end Frame

section Involution

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.HasTrivialRadical k (PointDerivation k H)]

/-- The involution of a principal triple, as a Chevalley involution after a conjugation. -/
theorem exists_involution_comp_of_isSl2Triple {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) e)) =
      LieAlgebra.rank k (PointDerivation k H)) :
    ∃ (ω : H →ₐc[k] H) (s : H →ₐ[k] k), (∀ a, ω (ω a) = a) ∧
      (∃ (c : Submodule k (PointDerivation k H)) (m : ℕ) (v : Fin m → PointDerivation k H)
        (α : Fin m → Dual k c), LieAlgebra.IsRootSpanned c v α ∧
          ∀ x ∈ c, PointDerivation.map ω x = -x) ∧
      ∃ θ : H →ₐc[k] H, θ = ω.comp (pointConjugationHom s) ∧
      (∀ a, θ (θ a) = a) ∧ PointDerivation.map θ e = -e ∧
      PointDerivation.map θ h = h ∧ PointDerivation.map θ f = -f ∧
        ∀ F ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions,
          ∀ x, F (PointDerivation.map θ x) = F (-x) := by
  have hH : IsReductive k H := isReductive_of_isSemisimple
  obtain ⟨X, _, _, _, P, ι, _, R, b, _, hP, rfl, rfl⟩ := exists_pinning_of_isSl2Triple t he
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hP
  obtain ⟨T, hT, -⟩ := P.exists_triangularFrame_borel F₀ hP
  obtain ⟨c, hc⟩ := exists_twoRhoCheckMap_eq_sum (k := k) (b := b)
  set l := twoRhoCheckMap k b
  have hsimple : ∀ i : b.support, l (R.root i) = 2 := fun i ↦ by
    rw [twoRhoCheckMap_root, b.height_one_of_mem_support i.2]; norm_num
  have hsum : P.principalNilpotent = ∑ i, T.e i := by
    rw [SatakeTheory.principalNilpotent_eq_sum P hP, hT]
  -- the other nilpotent element in the frame
  have hprim : ∀ {h e f x : PointDerivation k H} (t : IsSl2Triple h e f), ⁅e, x⁆ = 0 →
      ⁅h, x⁆ = (-2 : k) • x → x = 0 := fun {h e f x} t hex hhx ↦ by
    by_contra hx
    obtain ⟨n, hn⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t) ⟨hx, hhx, hex⟩
    have := Int.cast_injective (α := k) (a₁ := -2) (a₂ := n) (by exact_mod_cast hn)
    omega
  have hfsum : f = ∑ i, (c i : k) • T.f i := by
    refine sub_eq_zero.1 (hprim t ?_ ?_)
    · rw [lie_sub, t.lie_e_f, sub_eq_zero, hsum, hc, ← torusLieHom_apply, map_sum, sum_lie]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lie_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [lie_smul, T.lie_e_f, if_neg (Ne.symm hj), smul_zero]) (by simp), lie_smul, T.lie_e_f,
        if_pos rfl, map_smul, torusLieHom_apply]
    · rw [lie_sub, t.lie_lie_smul_f k, lie_sum, smul_sub, neg_smul, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lie_smul, T.lie_torus_f, hsimple, smul_comm]
  have hc0 : ∀ i, (c i : k) ≠ 0 := fun i hi ↦ by
    refine (P.rootVector_ne_zero_iff (R.root i)).2
      (hP.image_support ▸ Set.mem_image_of_mem R.root i.2) ?_
    rw [← congrFun hT i]
    refine hprim t.symm ?_ (by rw [neg_lie, T.lie_torus_e, hsimple, neg_smul])
    rw [hfsum, sum_lie]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_lie, ← lie_skew, T.lie_e_f]
    split_ifs with hij
    · rw [← hij, hi, zero_smul]
    · rw [neg_zero, smul_zero]
  obtain ⟨ω, hω, hωt, hωe, hωf⟩ := T.exists_chevalleyInvolution hH hc0
  have hωe' : PointDerivation.map ω P.principalNilpotent = f := by
    rw [hsum, map_sum, hfsum]
    exact Finset.sum_congr rfl fun i _ ↦ hωe i
  have hωf' : PointDerivation.map ω f = P.principalNilpotent := by
    rw [hfsum, map_sum, hsum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, hωf, smul_smul, mul_inv_cancel₀ (hc0 i), one_smul]
  have hne := exists_iterate_invariantDerivation_eq_zero two_ne_zero (t.lie_h_e_smul k)
  have hnf := exists_iterate_invariantDerivation_eq_zero (neg_ne_zero.2 (two_ne_zero (α := k)))
    ((t.lie_lie_smul_f k).trans (neg_smul _ _).symm)
  set s := reflectionPoint P.principalNilpotent f hne hnf
  obtain ⟨hse, hsh, hsf⟩ := adjoint_reflectionPoint_triple t hne hnf
  have hmap : ∀ x, PointDerivation.map (ω.comp (pointConjugationHom s)) x =
      PointDerivation.adjoint s (PointDerivation.map ω x) := fun x ↦ by
    rw [map_comp]
    exact map_pointConjugationEquiv s (PointDerivation.map ω x)
  refine ⟨ω, s, hω, ⟨_, _, _, _, F₀.isRootSpanned, fun x hx ↦ ?_⟩,
    ω.comp (pointConjugationHom s), rfl, fun a ↦ ?_, ?_, ?_, ?_, fun F hF x ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : x ∈ LinearMap.range (torusLieHom P.torus) := range_torusLieHom P.torus ▸ hx
    exact hωt m
  · show ω (pointConjugation s (ω (pointConjugation s a))) = a
    rw [pointConjugation_bialgHom, hω, ← AlgHom.comp_apply, conjugation_comp_conjugation,
      reflectionPoint_mul_comp t hne hnf ω hωe' hωf', pointConjugation, pointInv_one,
      leftShift_one, rightShift_one]
    rfl
  · rw [hmap, hωe', hsf]
  · rw [hmap, hωt, map_neg, hsh, neg_neg]
  · rw [hmap, hωf', hse]
  · rw [hmap]
    refine (hF.2 (toConv s) _).trans ?_
    let j := -(PointDerivation.map ω).toLinearMap
    have hj : F ∘ j ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions := by
      refine ⟨comp_mem_polynomialFunctions hF.1 j, fun g x ↦ ?_⟩
      refine Eq.trans (congrArg F ?_) (hF.2 (toConv (g.ofConv.comp (ω : H →ₐ[k] H))) (j x))
      rw [lieAdjointRepresentation_apply, lieAdjointRepresentation_apply, ofConv_toConv]
      show -PointDerivation.map ω _ = PointDerivation.adjoint _ (-PointDerivation.map ω x)
      rw [map_neg]
      refine congrArg _ (PointDerivation.ext fun a ↦ ?_)
      rw [PointDerivation.toForm_map, PointDerivation.adjoint_apply, PointDerivation.adjoint_apply,
        PointDerivation.toForm_map, pointConjugation_bialgHom]
    have h0 := eq_zero_of_forall_map_eq_zero F₀.isRootSpanned (sub_mem hj hF) fun x ↦ by
      obtain ⟨m, hm⟩ : PointDerivation.map P.torus x ∈ LinearMap.range (torusLieHom P.torus) :=
        range_torusLieHom P.torus ▸ ⟨x, rfl⟩
      rw [← hm, Pi.sub_apply, sub_eq_zero]
      exact congrArg F (neg_eq_iff_eq_neg.2 (hωt m))
    have hx : PointDerivation.map ω x = j (-x) := by simp [j]
    rw [hx]
    exact sub_eq_zero.1 (congrFun h0 (-x))

end Involution

end HopfAlgebra

end
