/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.VirtualBundle
import Canon.Lemmas.KTheory.AlgebraBundleTotal
import Canon.Lemmas.KTheory.CliffordBimodule
import Canon.Lemmas.KTheory.CliffordGradeElement

/-!
# Trivial twistings of virtual bundles

If `V₊` and `V₋` are isometric, the Clifford algebras of `V₊` form a graded vector bundle on which
`V₊` acts by multiplication from the left and `V₋` by multiplication from the right, up to the sign
of the degree.  This trivialises the twisting of `V₊ - V₋`.

In a trivialisation the grade involution is given by elements of the Clifford algebras of
`V₊ - V₋`.  These are constant in the frames over a connected set, and a reflection of `V₊` changes
their signs.  So the twisting of the Möbius line minus a trivial line is not trivial.

## Main results

* `Bundle.VirtualBundle.isTwistingTrivial_of_isometry`: the twisting of a difference of isometric
  bundles is trivial.
* `Bundle.VirtualBundle.isTwistingTrivial_add_negate`: so is that of `V + (-V)`.
* `Bundle.VirtualBundle.not_isTwistingTrivial_of_reflection`: a twisting that is not trivial.
-/

noncomputable section

open Bundle KTheory CliffordAlgebra TensorProduct Topology

namespace KTheory.LinearAtlas

variable {S : Type} [TopologicalSpace S] {P N : S → Type} [∀ s, AddCommGroup (P s)]
  [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)] {A : LinearAtlas P}
  {B : LinearAtlas N}

/-- The trivialisations of a Clifford twisting commute with the grade involutions. -/
theorem involute_cliffordTriv_symm (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (c : A.Chart)
    (d : B.Chart) (s : S) (hs : s ∈ A.dom c ∩ B.dom d)
    (a : CliffordAlgebra ((modelForm (A.rank c) (B.rank d)).baseChange ℂ)) :
    involute ((cliffordTriv hA hB c d s hs).symm a) =
      (cliffordTriv hA hB c d s hs).symm (involute a) := by
  have h : involute.comp (cliffordTriv hA hB c d s hs).symm.toAlgHom =
      (cliffordTriv hA hB c d s hs).symm.toAlgHom.comp involute := by
    ext v <;> simp [cliffordTriv]
  exact congrArg (· a) h

/-- The form of a bundle is that of its difference with the bundle of rank `0`. -/
def subZero (A : LinearAtlas P) (s : S) :
    (A.fiberForm s).IsometryEquiv (virtualForm A (.trivial S 0) s) where
  toLinearEquiv := LinearEquiv.prodUnique.symm
  map_app' v := by
    have h : (LinearEquiv.prodUnique (R := ℝ) (M := P s) (M₂ := Fin 0 → ℝ)).symm v = (v, 0) :=
      Prod.ext rfl (Subsingleton.elim _ _)
    refine (congrArg (virtualForm A (.trivial S 0) s) h).trans ?_
    rw [virtualForm, QuadraticMap.prod_apply, neg_apply, QuadraticMap.map_zero, neg_zero, add_zero]

theorem subZero_apply (A : LinearAtlas P) (s : S) (v : P s) : A.subZero s v = (v, 0) :=
  Prod.ext rfl (Subsingleton.elim _ _)

theorem nondegenerate_subZero (A : LinearAtlas P) (s : S) :
    (virtualForm A (.trivial S 0) s).Nondegenerate :=
  QuadraticMap.nondegenerate_iff_radical_eq_bot.2 ((Submodule.eq_bot_iff _).2 fun x hx => by
    obtain ⟨v, rfl⟩ := (A.subZero s).toLinearEquiv.surjective x
    have h := ((A.subZero s).map_app v).symm.trans (QuadraticMap.mem_radical_iff'.1 hx).1
    rw [(posDef_fiberForm A s).anisotropic v h, map_zero])

/-- Products with vectors in the trivialisations of a Clifford twisting. -/
theorem cliffordTriv_symm_mul_add (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (c : A.Chart)
    (d : B.Chart) (s : S) (hs : s ∈ A.dom c ∩ B.dom d) (v w : P s)
    (b : CliffordAlgebra ((modelForm (A.rank c) (B.rank d)).baseChange ℂ)) :
    (cliffordTriv hA hB c d s hs).symm (ι _ (1 ⊗ₜ ((A.frame c s hs.1).symm v, 0)) * b +
        involute b * ι _ (1 ⊗ₜ ((A.frame c s hs.1).symm w, 0))) =
      ι _ (1 ⊗ₜ (v, 0)) * (cliffordTriv hA hB c d s hs).symm b +
        involute ((cliffordTriv hA hB c d s hs).symm b) * ι _ (1 ⊗ₜ (w, 0)) := by
  rw [map_add, map_mul, map_mul, involute_cliffordTriv_symm,
    AlgebraTwist.cliffordTwisting_triv_symm_ι, AlgebraTwist.cliffordTwisting_triv_symm_ι,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_zero]

/-- Products with vectors from the left and from the right depend continuously on the vectors. -/
theorem continuous_vector_mul_add {T : Type*} [TopologicalSpace T] {r : ℕ} {u w : T → Fin r → ℝ}
    (hu : Continuous u) (hw : Continuous w) (b b' : CliffordAlgebra ((modelForm r 0).baseChange ℂ))
    (f : CliffordAlgebra ((modelForm r 0).baseChange ℂ) →ₗ[ℂ] ℂ) :
    Continuous fun t => f (ι _ (1 ⊗ₜ (u t, 0)) * b + b' * ι _ (1 ⊗ₜ (w t, 0))) := by
  let v : (Fin r → ℝ) →ₗ[ℝ] CliffordAlgebra ((modelForm r 0).baseChange ℂ) :=
    ((ι _).restrictScalars ℝ).comp ((TensorProduct.mk ℝ ℂ _ 1).comp (LinearMap.inl ℝ _ _))
  have h (g : CliffordAlgebra ((modelForm r 0).baseChange ℂ) →ₗ[ℂ] ℂ) :
      Continuous fun x => g (v x) :=
    LinearMap.continuous_of_finiteDimensional ((g.restrictScalars ℝ).comp v)
  simp only [map_add]
  exact ((h (f ∘ₗ LinearMap.mulRight ℂ b)).comp hu).add ((h (f ∘ₗ LinearMap.mulLeft ℂ b')).comp hw)

/-- The form of a Whitney sum is the sum of the forms. -/
theorem IsOrthogonal.fiberForm_sum (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (s : S) (v : P s)
    (w : N s) :
    (A.sum B).fiberForm s (v, w) = A.fiberForm s v + B.fiberForm s w := by
  obtain ⟨c, hc⟩ := A.exists_mem_dom s
  obtain ⟨d, hd⟩ := B.exists_mem_dom s
  obtain ⟨v, rfl⟩ := (A.frame c s hc).surjective v
  obtain ⟨w, rfl⟩ := (B.frame d s hd).surjective w
  have e : (A.sum B).frame (c, d) s ⟨hc, hd⟩ (Fin.append v w) =
      (A.frame c s hc v, B.frame d s hd w) :=
    (sumFrame_apply _ _ _).trans (by simp)
  refine (congrArg _ e.symm).trans (((hA.sum hB).fiberForm_frame (c := (c, d)) ⟨hc, hd⟩ _).trans
    ((sumSquares_apply _).trans ((Fin.sum_univ_add _).trans ?_)))
  rw [hA.fiberForm_frame, hB.fiberForm_frame, sumSquares_apply, sumSquares_apply]
  simp

/-- The exchange of the summands of a Whitney sum is continuous in the frames. -/
theorem continuous_swap (A : LinearAtlas P) (B : LinearAtlas N) (c : (A.sum B).Chart)
    (d : (B.sum A).Chart) (w : Fin ((B.sum A).rank d) → ℝ) :
    Continuous fun s : ↥((A.sum B).dom c ∩ (B.sum A).dom d) =>
      ((A.sum B).frame c s s.2.1).symm ((B.sum A).frame d s s.2.2 w).swap := by
  have h₁ := (A.continuous_transition d.2 c.1 fun i => w (i.natAdd _)).comp
    (continuous_subtype_val.subtype_mk fun s : ↥((A.sum B).dom c ∩ (B.sum A).dom d) =>
      ⟨s.2.2.2, s.2.1.1⟩)
  have h₂ := (B.continuous_transition d.1 c.2 fun i => w (i.castAdd _)).comp
    (continuous_subtype_val.subtype_mk fun s : ↥((A.sum B).dom c ∩ (B.sum A).dom d) =>
      ⟨s.2.2.1, s.2.1.2⟩)
  refine (continuous_pi fun i => i.addCases (fun i => ?_) fun i => ?_).congr fun s =>
    (sumFrame_symm_apply _ _ _ _).symm
  · exact ((continuous_apply i).comp h₁).congr fun s => (Fin.append_left _ _ i).symm
  · exact ((continuous_apply i).comp h₂).congr fun s => (Fin.append_right _ _ i).symm

/-- The vectors in the trivialisations of a Clifford twisting. -/
theorem cliffordTriv_ι (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (c : A.Chart) (d : B.Chart)
    (s : S) (hs : s ∈ A.dom c ∩ B.dom d) (v : P s × N s) :
    cliffordTriv hA hB c d s hs (ι ((virtualForm A B s).baseChange ℂ) (1 ⊗ₜ v)) =
      ι _ (1 ⊗ₜ ((A.frame c s hs.1).symm v.1, (B.frame d s hs.2).symm v.2)) := by
  rw [← AlgEquiv.eq_symm_apply, AlgebraTwist.cliffordTwisting_triv_symm_ι,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Elements that anticommute with the vectors do so in the trivialisations. -/
theorem cliffordTriv_mul_ι (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (c : A.Chart) (d : B.Chart)
    (s : S) (hs : s ∈ A.dom c ∩ B.dom d) {ω : CliffordAlgebra ((virtualForm A B s).baseChange ℂ)}
    (h : ∀ v, ω * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * ω))
    (v : (Fin (A.rank c) → ℝ) × (Fin (B.rank d) → ℝ)) :
    cliffordTriv hA hB c d s hs ω * ι _ (1 ⊗ₜ v) =
      -(ι _ (1 ⊗ₜ v) * cliffordTriv hA hB c d s hs ω) := by
  rw [(AlgEquiv.symm_apply_eq _).1 (AlgebraTwist.cliffordTwisting_triv_symm_ι hA hB c d s hs v),
    ← map_mul, ← map_mul, ← map_neg, h]

/-- The elements that implement the grade involutions over two points agree up to sign in the
trivialisations. -/
theorem cliffordTriv_eq_or_eq_neg (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) {c : A.Chart}
    {d : B.Chart} {p q : S} (hp : p ∈ A.dom c ∩ B.dom d) (hq : q ∈ A.dom c ∩ B.dom d)
    {ω : CliffordAlgebra ((virtualForm A B p).baseChange ℂ)}
    {ω' : CliffordAlgebra ((virtualForm A B q).baseChange ℂ)} (h₁ : ω * ω = 1)
    (h₁' : ω' * ω' = 1) (h : ∀ v, ω * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * ω))
    (h' : ∀ v, ω' * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * ω')) :
    cliffordTriv hA hB c d q hq ω' = cliffordTriv hA hB c d p hp ω ∨
      cliffordTriv hA hB c d q hq ω' = -cliffordTriv hA hB c d p hp ω := by
  have key := AlgebraTwist.eq_or_eq_neg_of_mul (isCentralSimple_cliffordTwisting hA hB p)
    (ω' := (cliffordTriv hA hB c d p hp).symm (cliffordTriv hA hB c d q hq ω')) h₁
    (by rw [← map_mul, ← map_mul, h₁', map_one, map_one]) h fun v => by
      rw [← (AlgEquiv.symm_apply_eq _).2 (cliffordTriv_ι hA hB c d p hp v).symm, ← map_mul,
        ← map_mul, cliffordTriv_mul_ι hA hB c d q hq h', map_neg]
  exact key.imp (AlgEquiv.symm_apply_eq _).1 fun h =>
    ((AlgEquiv.symm_apply_eq _).1 h).trans (map_neg _ _)

/-- If the changes between two frames of `P` at two points differ by a reflection, no elements that
implement the grade involutions have the same coordinates at the two points. -/
theorem false_of_reflection (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) {p q : S}
    {ω : CliffordAlgebra ((virtualForm A B p).baseChange ℂ)}
    {ω' : CliffordAlgebra ((virtualForm A B q).baseChange ℂ)} (h₁ : ω * ω = 1)
    (h₂ : ∀ v, ω * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * ω)) {c c' : A.Chart} {d : B.Chart}
    (hp : p ∈ A.dom c ∩ B.dom d) (hq : q ∈ A.dom c ∩ B.dom d) (hp' : p ∈ A.dom c' ∩ B.dom d)
    (hq' : q ∈ A.dom c' ∩ B.dom d)
    (h₃ : cliffordTriv hA hB c d p hp ω = cliffordTriv hA hB c d q hq ω')
    (h₄ : cliffordTriv hA hB c' d p hp' ω = cliffordTriv hA hB c' d q hq' ω')
    {e : Fin (A.rank c) → ℝ} (he : ∑ i, e i ^ 2 = 1)
    (h : ∀ v, (A.frame c' q hq'.1).symm (A.frame c q hq.1 v) =
      (A.frame c' p hp'.1).symm (A.frame c p hp.1 (v - (2 * ∑ i, v i * e i) • e))) : False := by
  have hs := AlgebraTwist.map_reflection_eq_neg (ω := cliffordTriv hA hB c d p hp ω)
    (by rw [← map_mul, h₁, map_one]) (cliffordTriv_mul_ι hA hB c d p hp h₂)
    (e := (e, 0)) (by simp [modelForm, sumSquares_apply, he])
    ((((cliffordTriv hA hB c d q hq).symm.trans (cliffordTriv hA hB c' d q hq')).trans
      (cliffordTriv hA hB c' d p hp').symm).trans (cliffordTriv hA hB c d p hp)).toAlgHom
    (fun v => by
      have hv : QuadraticMap.polar (modelForm (A.rank c) (B.rank d)) v (e, 0) =
          2 * ∑ i, v.1 i * e i := by
        simp only [QuadraticMap.polar, modelForm, QuadraticMap.prod_apply, Prod.fst_add,
          Prod.snd_add, add_zero, neg_apply, QuadraticMap.map_zero, sumSquares_apply, Pi.add_apply,
          add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        ring
      have hv' : (A.frame c p hp.1).symm (A.frame c' p hp'.1 ((A.frame c' q hq'.1).symm
          (A.frame c q hq.1 v.1))) = v.1 - (2 * ∑ i, v.1 i * e i) • e := by
        rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      change cliffordTriv hA hB c d p hp ((cliffordTriv hA hB c' d p hp').symm
        (cliffordTriv hA hB c' d q hq' ((cliffordTriv hA hB c d q hq).symm (ι _ (1 ⊗ₜ v))))) = _
      rw [AlgebraTwist.cliffordTwisting_triv_symm_ι, cliffordTriv_ι,
        AlgebraTwist.cliffordTwisting_triv_symm_ι, cliffordTriv_ι, hv', hv,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      exact congrArg (fun w => ι _ (1 ⊗ₜ w)) (Prod.ext rfl (by simp)))
  have h₅ : cliffordTriv hA hB c d p hp ω = -cliffordTriv hA hB c d p hp ω := by
    refine Eq.trans ?_ hs
    simp [h₃, ← h₄]
  exact AlgebraTwist.ne_neg_of_mul_self (by rw [← map_mul, h₁, map_one]) h₅

end KTheory.LinearAtlas

namespace Bundle.ComplexVectorBundle

variable {X : Type} [TopologicalSpace X]

/-- Two continuous families of operators on the fibres agree over a closed set. -/
theorem isClosed_setOf_eq (ξ : ComplexVectorBundle X) {U : Set X}
    {f g : ∀ x : U, ξ.E x →ₗ[ℂ] ξ.E x}
    (hf : Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
      (⟨p.1.proj, f ⟨_, p.2⟩ p.1.snd⟩ : TotalSpace ℂ ξ.E))
    (hg : Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
      (⟨p.1.proj, g ⟨_, p.2⟩ p.1.snd⟩ : TotalSpace ℂ ξ.E)) :
    IsClosed {x | f x = g x} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨w, hw⟩ := not_forall.1 fun h => hx (LinearMap.ext h)
  obtain ⟨F, i₁, i₂, i₃, O, φ, ψ, hO, hxO, h₁, h₂, c, c'⟩ := ξ.locallyTrivial x
  have key {f : ∀ x : U, ξ.E x →ₗ[ℂ] ξ.E x}
      (hf : Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
        (⟨p.1.proj, f ⟨_, p.2⟩ p.1.snd⟩ : TotalSpace ℂ ξ.E)) :
      ContinuousAt (fun y : U => φ y (f y (ψ y (φ x w)))) x := by
    have h₃ : ContinuousAt (fun y : U => (⟨y, ψ y (φ x w)⟩ : TotalSpace ℂ ξ.E)) x :=
      (c'.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨hxO, Set.mem_univ _⟩)).comp
        (f := fun y : U => ((y : X), φ x w)) (by fun_prop)
    have h₄ : ContinuousAt (fun y : U => (⟨⟨y, ψ y (φ x w)⟩, y.2⟩ :
        {p : TotalSpace ℂ ξ.E // p.proj ∈ U})) x :=
      IsInducing.subtypeVal.continuousAt_iff.2 h₃
    exact continuous_snd.continuousAt.comp ((c.continuousAt
      ((hO.preimage ξ.continuous_proj).mem_nhds hxO)).comp (hf.continuousAt.comp h₄))
  filter_upwards [((key hf).ne_iff_eventually_ne (key hg)).1 fun h => hw
    (by simpa [h₁ x hxO] using congrArg (ψ x) h)] with y hy h
  exact hy (congrArg (fun k => φ y (k (ψ y (φ x w)))) h)

end Bundle.ComplexVectorBundle

namespace Bundle.VirtualBundle

variable {X : Type} [TopologicalSpace X] {V : VirtualBundle X}

/-- **The twisting of a difference of isometric bundles is trivial.** -/
theorem isTwistingTrivial_of_isometry (hV : V.IsEuclidean)
    (e : ∀ x, (V.minusAtlas.fiberForm x).IsometryEquiv (V.plusAtlas.fiberForm x))
    (he : ∀ c d w, Continuous fun x : ↥(V.plusAtlas.dom c ∩ V.minusAtlas.dom d) =>
      (V.plusAtlas.frame c x x.2.1).symm (e x (V.minusAtlas.frame d x x.2.2 w))) :
    V.IsTwistingTrivial hV := by
  have h0 : (LinearAtlas.trivial X 0).IsOrthogonal := (isEuclidean_trivial 0 0).plus
  let C := LinearAtlas.cliffordTwisting hV.plus h0
  have hfin : ∀ x, Module.Finite ℝ (V.plus x × (Fin 0 → ℝ)) := fun x =>
    haveI := Module.Finite.equiv
      (V.plusAtlas.frame (V.plusAtlas.chartAt x) x (V.plusAtlas.mem_dom_chartAt x))
    inferInstance
  let F : ∀ x, CliffordAlgebra ((LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ)
      ≃ₐ[ℂ] Module.End ℂ (CliffordAlgebra
        ((LinearAtlas.virtualForm V.plusAtlas (.trivial X 0) x).baseChange ℂ)) := fun x =>
    AlgebraTwist.cliffordEndEquiv (V.plusAtlas.subZero x) ((e x).trans (V.plusAtlas.subZero x))
      (V.plusAtlas.nondegenerate_subZero x)
  have hF (x : X) (i : V.plusAtlas.Chart) (j : V.minusAtlas.Chart)
      (hx : x ∈ V.plusAtlas.dom i ∩ V.minusAtlas.dom j)
      (v : (Fin (V.plusAtlas.rank i) → ℝ) × (Fin (V.minusAtlas.rank j) → ℝ))
      (a : CliffordAlgebra ((LinearAtlas.virtualForm V.plusAtlas (.trivial X 0) x).baseChange ℂ)) :
      F x ((LinearAtlas.cliffordTriv hV.plus hV.minus i j x hx).symm (ι _ (1 ⊗ₜ v))) a =
        ι _ (1 ⊗ₜ (V.plusAtlas.frame i x hx.1 v.1, 0)) * a +
          involute a * ι _ (1 ⊗ₜ (e x (V.minusAtlas.frame j x hx.2 v.2), 0)) := by
    rw [AlgebraTwist.cliffordTwisting_triv_symm_ι, ← V.plusAtlas.subZero_apply,
      ← V.plusAtlas.subZero_apply]
    exact AlgebraTwist.cliffordEndEquiv_ι _ _ _ _ a
  refine ⟨{
    bundle := C.toVectorBundle
    grade := fun x => involute.toLinearMap
    grade_grade := fun x => involute_involute
    continuous_grade := ?_
    fiberIso := F
    grade_fiberIso := fun x i a ha w => ?_
    continuous_fiberIso := fun c a => ?_ }⟩
  · have h := C.continuous_fiberMap (U := Set.univ) (fun x => involute.toLinearMap)
      fun c a f => (continuous_const (y := f (involute a))).congr fun x => congrArg f
        ((AlgEquiv.symm_apply_eq _).1
          (LinearAtlas.involute_cliffordTriv_symm hV.plus h0 c.1 c.2 x x.2.2 a).symm)
    exact h.comp (continuous_id.subtype_mk fun _ => Set.mem_univ _)
  · exact AlgebraTwist.graded_of_anticommute (ρ := (F x).toAlgHom) (ε := involute.toLinearMap)
      involute_involute (fun v w => AlgebraTwist.involute_cliffordEndEquiv_ι _ _ _ v w) i ha w
  · refine AlgebraTwist.continuous_clifford_action C.toVectorBundle
      (fun x : ↥(V.plusAtlas.dom c.1 ∩ V.minusAtlas.dom c.2) => (F x).toAlgHom.comp
        (LinearAtlas.cliffordTriv hV.plus hV.minus c.1 c.2 x x.2).symm.toAlgHom) (fun v => ?_) a
    refine C.continuous_fiberMap (U := V.plusAtlas.dom c.1 ∩ V.minusAtlas.dom c.2)
      (fun x => F x ((LinearAtlas.cliffordTriv hV.plus hV.minus c.1 c.2 x x.2).symm
        (ι _ (1 ⊗ₜ v)))) fun d b f => ?_
    refine (LinearAtlas.continuous_vector_mul_add
      ((V.plusAtlas.continuous_transition c.1 d.1 v.1).comp
        (continuous_subtype_val.subtype_mk fun x : ↥((V.plusAtlas.dom c.1 ∩ V.minusAtlas.dom c.2) ∩
          (V.plusAtlas.dom d.1 ∩ Set.univ)) => ⟨x.2.1.1, x.2.2.1⟩))
      ((he d.1 c.2 v.2).comp
        (continuous_subtype_val.subtype_mk fun x : ↥((V.plusAtlas.dom c.1 ∩ V.minusAtlas.dom c.2) ∩
          (V.plusAtlas.dom d.1 ∩ Set.univ)) => ⟨x.2.2.1, x.2.1.2⟩)) b (involute b) f).congr
      fun x => congrArg f ((AlgEquiv.symm_apply_eq _).1 (Eq.trans ?_ (hF _ _ _ _ _ _).symm))
    exact LinearAtlas.cliffordTriv_symm_mul_add hV.plus h0 d.1 () x x.2.2 _ _ b

/-- **The twisting of `V + (-V)` is trivial.** -/
theorem isTwistingTrivial_add_negate (hV : V.IsEuclidean) :
    (V.add V.negate).IsTwistingTrivial (hV.add hV.negate) :=
  isTwistingTrivial_of_isometry _ (fun x =>
    { toLinearEquiv := LinearEquiv.prodComm ℝ _ _
      map_app' := fun _ => (hV.plus.fiberForm_sum hV.minus x _ _).trans ((add_comm _ _).trans
        (hV.minus.fiberForm_sum hV.plus x _ _).symm) })
    fun c d w => LinearAtlas.continuous_swap _ _ c d w

namespace TwistingTrivialization

variable {hV : V.IsEuclidean} (T : V.TwistingTrivialization hV)

/-- The element of the Clifford algebra over a point that acts as the grade involution. -/
def gradeElement (x : X) :
    CliffordAlgebra ((LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ) :=
  (T.fiberIso x).symm (T.grade x)

theorem fiberIso_gradeElement (x : X) : T.fiberIso x (T.gradeElement x) = T.grade x :=
  (T.fiberIso x).apply_symm_apply _

theorem gradeElement_mul_self (x : X) : T.gradeElement x * T.gradeElement x = 1 :=
  (T.fiberIso x).injective ((map_mul (T.fiberIso x) _ _).trans
    (Eq.trans (by rw [fiberIso_gradeElement]; exact LinearMap.ext (T.grade_grade x))
      (map_one (T.fiberIso x)).symm))

/-- It anticommutes with the vectors. -/
theorem gradeElement_mul_ι (x : X) (v : V.plus x × V.minus x) :
    T.gradeElement x * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * T.gradeElement x) :=
  (T.fiberIso x).injective ((map_mul (T.fiberIso x) _ _).trans (Eq.trans (by
    rw [fiberIso_gradeElement]
    exact LinearMap.ext fun w => (T.grade_fiberIso x 1 _ (ι_mem_evenOdd_one _ _) w).trans (by
      rw [ZMod.val_one, pow_one, neg_one_smul]
      exact congrArg Neg.neg (LinearMap.congr_fun ((map_mul (T.fiberIso x) _ _).trans
        (congrArg (_ * ·) (T.fiberIso_gradeElement x))) w).symm)) (map_neg (T.fiberIso x) _).symm))

/-- It is constant over a connected set in the trivialisations. -/
theorem cliffordTriv_gradeElement {c : V.plusAtlas.Chart} {d : V.minusAtlas.Chart} {C : Set X}
    (hC : IsPreconnected C) (hc : C ⊆ V.plusAtlas.dom c ∩ V.minusAtlas.dom d) {x y : X}
    (hx : x ∈ C) (hy : y ∈ C) :
    LinearAtlas.cliffordTriv hV.plus hV.minus c d x (hc hx) (T.gradeElement x) =
      LinearAtlas.cliffordTriv hV.plus hV.minus c d y (hc hy) (T.gradeElement y) := by
  let f (z : C) := LinearAtlas.cliffordTriv hV.plus hV.minus c d z (hc z.2) (T.gradeElement z)
  have hcl (a : CliffordAlgebra ((LinearAtlas.modelForm (V.plusAtlas.rank c)
      (V.minusAtlas.rank d)).baseChange ℂ)) : IsClosed {z | f z = a} := by
    have h := (T.bundle.isClosed_setOf_eq (U := V.plusAtlas.dom c ∩ V.minusAtlas.dom d)
      (f := fun z => T.grade z)
      (g := fun z => T.fiberIso z ((LinearAtlas.cliffordTriv hV.plus hV.minus c d z z.2).symm a))
      (T.continuous_grade.comp continuous_subtype_val) (T.continuous_fiberIso (c, d) a)).preimage
        (continuous_subtype_val.subtype_mk fun z : C => hc z.2)
    convert h using 1
    ext z
    exact (LinearAtlas.cliffordTriv hV.plus hV.minus c d z (hc z.2)).eq_symm_apply.symm.trans
      (T.fiberIso z).symm_apply_eq
  have hor (z : C) : f z = f ⟨y, hy⟩ ∨ f z = -f ⟨y, hy⟩ :=
    LinearAtlas.cliffordTriv_eq_or_eq_neg hV.plus hV.minus (hc hy) (hc z.2)
      (T.gradeElement_mul_self y) (T.gradeElement_mul_self z) (T.gradeElement_mul_ι y)
      (T.gradeElement_mul_ι z)
  have hne : f ⟨y, hy⟩ ≠ -f ⟨y, hy⟩ := AlgebraTwist.ne_neg_of_mul_self
    ((map_mul _ _ _).symm.trans ((congrArg _ (T.gradeElement_mul_self y)).trans (map_one _)))
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  have hop : IsOpen {z | f z = f ⟨y, hy⟩} := by
    convert (hcl (-f ⟨y, hy⟩)).isOpen_compl using 1
    ext z
    exact ⟨fun h h' => hne (h.symm.trans h'), (hor z).resolve_right⟩
  exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hcl _, hop⟩ ⟨⟨y, hy⟩, rfl⟩) ⟨x, hx⟩

end TwistingTrivialization

/-- **The twisting is not trivial if the changes between two frames of `V₊` over connected sets
differ by a reflection.** -/
theorem not_isTwistingTrivial_of_reflection (hV : V.IsEuclidean) {C C' : Set X}
    (hC : IsPreconnected C) (hC' : IsPreconnected C') {c c' : V.plusAtlas.Chart}
    {d : V.minusAtlas.Chart} (h₁ : C ⊆ V.plusAtlas.dom c ∩ V.minusAtlas.dom d)
    (h₂ : C' ⊆ V.plusAtlas.dom c' ∩ V.minusAtlas.dom d) {p q : X} (hp : p ∈ C) (hq : q ∈ C)
    (hp' : p ∈ C') (hq' : q ∈ C') {e : Fin (V.plusAtlas.rank c) → ℝ} (he : ∑ i, e i ^ 2 = 1)
    (h : ∀ v, (V.plusAtlas.frame c' q (h₂ hq').1).symm (V.plusAtlas.frame c q (h₁ hq).1 v) =
      (V.plusAtlas.frame c' p (h₂ hp').1).symm
        (V.plusAtlas.frame c p (h₁ hp).1 (v - (2 * ∑ i, v i * e i) • e))) :
    ¬ V.IsTwistingTrivial hV := fun ⟨T⟩ =>
  LinearAtlas.false_of_reflection hV.plus hV.minus (T.gradeElement_mul_self p)
    (T.gradeElement_mul_ι p) _ _ _ _ (T.cliffordTriv_gradeElement hC h₁ hp hq)
    (T.cliffordTriv_gradeElement hC' h₂ hp' hq') he h

end Bundle.VirtualBundle

end
