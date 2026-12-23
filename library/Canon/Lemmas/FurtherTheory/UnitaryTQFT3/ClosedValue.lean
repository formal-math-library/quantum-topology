/-
The number of a closed 3-manifold in a unitary theory.
-/
import Canon.Bordism.UnitaryTQFT3.Strict
import Canon.Lemmas.Bordism.UnitaryTQFT3.BordismMaps
import Canon.Lemmas.Bordism.UnitaryTQFT3.CylinderNorm
import Canon.Lemmas.Bordism.UnitaryTQFT3.RegionNorm
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The number of a closed manifold

The number of a closed manifold is that of every closed bordism diffeomorphic to it.  So its value
is read off every gluing: disjoint unions multiply it, the opposite orientation conjugates it, a
loop of slices gives the dimension of the space of the slice and the mapping torus of `f` the trace
of `U f`, all up to phases, and exactly in a strict theory.

## Main results

* `FurtherTheory.closedValue_eq_of_diffeomorph`: the number depends on the diffeomorphism class.
* `FurtherTheory.closedValue_eq_inner_of_isGluing`: the number of a manifold cut in two.
* `FurtherTheory.closedValue_reverse`, `FurtherTheory.closedValue_sum`.
* `FurtherTheory.closedValue_loop`, `FurtherTheory.closedValue_mappingTorus`.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct ComplexConjugate

noncomputable section

namespace FurtherTheory

variable {T : UnitaryTQFT3}

/-- A closed manifold is, in the bordism category, every bordism between empty surfaces to which
an orientation-preserving diffeomorphism carries it. -/
theorem mk_toBordism_eq (M : ClosedOrientedManifold 3) (W : BordismB (empty 2) (empty 2))
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : M.orientation.Preserves W.orientation ψ) :
    (Hom.mk M.toBordism : Hom (empty 2) (empty 2)) = Hom.mk W := by
  let d := Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞
  exact Hom.mk_eq_mk <| equiv_of_boundary (W := M.toBordism) (d.symm.trans ψ)
    (fun x => (hψ (d.symm x)).comp
      (Manifold.ModelChange.preserves_equiv_symm _ _ M.orientation x)
      (ψ.mdifferentiable (by simp) _) (d.symm.mdifferentiable (by simp) x))
    (fun x => isEmptyElim x) (fun x => isEmptyElim x)

/-- The number of a closed manifold is that of every bordism between empty surfaces to which an
orientation-preserving diffeomorphism carries it. -/
theorem closedValue_eq_of_diffeomorph (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3)
    (W : BordismB (empty 2) (empty 2))
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : M.orientation.Preserves W.orientation ψ) :
    T.closedValue M = T.unit (T.vec (Hom.mk W)) :=
  congrArg (fun s => T.unit (T.vec s)) (mk_toBordism_eq M W ψ hψ)

/-- Closed manifolds with an orientation-preserving diffeomorphism have one number. -/
theorem closedValue_congr (T : UnitaryTQFT3) (M N : ClosedOrientedManifold 3)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier) (hψ : M.orientation.Preserves N.orientation ψ) :
    T.closedValue M = T.closedValue N := by
  let d := Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞
  exact closedValue_eq_of_diffeomorph T M N.toBordism (ψ.trans d) fun x =>
    (Manifold.ModelChange.preserves_equiv _ _ N.orientation _).comp (hψ x)
      (d.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) x)

/-- The empty manifold has the number of the identity of the empty surface. -/
theorem closedValue_empty (T : UnitaryTQFT3) :
    T.closedValue (empty 3) = T.unit (T.vec (Hom.id (empty 2))) := by
  have : IsEmpty (empty 3).carrier := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (cylinder (empty 2)).carrier :=
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × Empty))
  exact closedValue_eq_of_diffeomorph T (empty 3) (cylinder (empty 2))
    { toEquiv := _root_.Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }
    fun x => isEmptyElim x

/-- The number of a closed manifold glued from two parts is, up to a phase, the inner product of
their vectors. -/
theorem closedValue_eq_inner_of_isGluing (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3)
    {L : ClosedOrientedManifold 2} {W₁ W₂ : BordismB (empty 2) L}
    {j₁ : W₁.carrier → M.toBordism.carrier} {j₂ : W₂.carrier → M.toBordism.carrier}
    (hg : IsGluing W₁ W₂.reverse M.toBordism j₁ j₂) :
    EqUpToPhase (T.closedValue M) (inner ℂ (T.vec (Hom.mk W₂)) (T.vec (Hom.mk W₁))) ∧
      (T.IsStrict →
        T.closedValue M = inner ℂ (T.vec (Hom.mk W₂)) (T.vec (Hom.mk W₁))) := by
  have h : (Hom.mk W₁).comp (Hom.mk W₂).reverse = Hom.mk M.toBordism :=
    Hom.mk_comp_mk_eq_of_isGluing hg
  refine ⟨?_, fun hT => ?_⟩
  · have := T.vec_glue (Hom.mk W₁) (Hom.mk W₂)
    rw [h] at this
    exact this
  · have := hT.vec_glue_eq (Hom.mk W₁) (Hom.mk W₂)
    rw [h] at this
    exact this

/-- The inner product of two vectors of the empty surface in numbers. -/
theorem inner_unit (T : UnitaryTQFT3) (x y : T.H (empty 2)) :
    inner ℂ x y = T.unit y * conj (T.unit x) :=
  (T.unit.inner_map_map x y).symm

/-- The class of the reversed bordism of a closed manifold has the number of the manifold with the
opposite orientation. -/
theorem closedValue_reverse_eq (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3) :
    T.closedValue M.reverse = T.unit (T.vec (Hom.mk M.toBordism).reverse) := by
  refine closedValue_eq_of_diffeomorph T M.reverse M.toBordism.reverse
    (Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞) fun x => ?_
  exact (Manifold.ModelChange.preserves_equiv _ _ M.orientation x).neg_neg

/-- Reversing the orientation conjugates the number, up to a phase, and exactly in a strict
theory. -/
theorem closedValue_reverse (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3) :
    EqUpToPhase (T.closedValue M.reverse) (conj (T.closedValue M)) ∧
      (T.IsStrict → T.closedValue M.reverse = conj (T.closedValue M)) := by
  have hid : (Hom.id (empty 2)).comp (Hom.mk M.toBordism).reverse =
      (Hom.mk M.toBordism).reverse := Hom.id_comp _
  refine ⟨?_, fun hT => ?_⟩
  · obtain ⟨c, hc, h⟩ := T.vec_glue (Hom.id (empty 2)) (Hom.mk M.toBordism)
    obtain ⟨a, ha, he⟩ := T.vec_empty
    refine ⟨c * a, by rw [norm_mul, hc, ha, one_mul], ?_⟩
    rw [hid, inner_unit T, he] at h
    rw [closedValue_reverse_eq T M, h, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_assoc]
    rfl
  · have h := hT.vec_glue_eq (Hom.id (empty 2)) (Hom.mk M.toBordism)
    rw [hid, inner_unit T, hT.vec_empty_eq, one_mul] at h
    exact (closedValue_reverse_eq T M).trans h

/-- In the bordism category a disjoint union of closed manifolds is a composite. -/
theorem comp_toBordism_eq_sum (M N : ClosedOrientedManifold 3) :
    (Hom.mk M.toBordism).comp (Hom.mk N.toBordism) = Hom.mk (M.sum N).toBordism := by
  let dM := Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞
  let dN := Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞
  let d := Manifold.OverHalfSpace.diffeomorph 3 (M.sum N).carrier ∞
  refine Hom.mk_comp_mk_eq_of_isGluing
    (j₁ := fun x => d (Sum.inl (dM.symm x))) (j₂ := fun x => d (Sum.inr (dN.symm x)))
    (IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact d.continuous.comp (continuous_inl.comp dM.symm.continuous)
  · exact d.continuous.comp (continuous_inr.comp dN.symm.continuous)
  · exact d.injective.comp (Sum.inl_injective.comp dM.symm.injective)
  · exact d.injective.comp (Sum.inr_injective.comp dN.symm.injective)
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨p, rfl⟩ := d.surjective y
    rcases p with x | x
    · exact Or.inl ⟨dM x, congrArg (fun z => d (Sum.inl z)) (dM.symm_apply_apply x)⟩
    · exact Or.inr ⟨dN x, congrArg (fun z => d (Sum.inr z)) (dN.symm_apply_apply x)⟩
  · exact fun w₁ w₂ => ⟨fun h => absurd (d.injective h) Sum.inl_ne_inr,
      fun ⟨y, _⟩ => isEmptyElim y⟩
  · intro w _
    obtain ⟨x, rfl⟩ := dM.surjective w
    exact isLocalDiffeomorphAt_toBordism (M := M) (N := M.sum N) (isLocalDiffeomorphAt_inl x)
  · intro w _
    obtain ⟨x, rfl⟩ := dM.surjective w
    exact preservesAt_toBordism (M := M) (N := M.sum N)
      (Manifold.Orientation.preserves_inl M.orientation N.orientation x)
      ((isLocalDiffeomorphAt_inl (n := ∞) x).mdifferentiableAt (by simp))
  · intro w _
    obtain ⟨x, rfl⟩ := dN.surjective w
    exact isLocalDiffeomorphAt_toBordism (M := N) (N := M.sum N) (isLocalDiffeomorphAt_inr x)
  · intro w _
    obtain ⟨x, rfl⟩ := dN.surjective w
    exact preservesAt_toBordism (M := N) (N := M.sum N)
      (Manifold.Orientation.preserves_inr M.orientation N.orientation x)
      ((isLocalDiffeomorphAt_inr (n := ∞) x).mdifferentiableAt (by simp))
  · exact fun y => isEmptyElim y
  · exact ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  · exact ⟨1, one_pos, fun p => isEmptyElim p.2⟩

/-- Disjoint unions multiply the numbers, up to a phase, and exactly in a strict theory. -/
theorem closedValue_sum (T : UnitaryTQFT3) (M N : ClosedOrientedManifold 3) :
    EqUpToPhase (T.closedValue (M.sum N)) (T.closedValue M * T.closedValue N) ∧
      (T.IsStrict → T.closedValue (M.sum N) = T.closedValue M * T.closedValue N) := by
  have hN : (Hom.mk N.reverse.toBordism).reverse = (Hom.mk N.toBordism : Hom (empty 2) _) := by
    have hp : (-(-N.orientation)).Preserves N.reverse.toBordism.reverse.orientation
        (Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞) := fun x =>
      (Manifold.ModelChange.preserves_equiv _ _ (-N.orientation) x).neg_neg
    rw [Manifold.Orientation.neg_neg] at hp
    exact (mk_toBordism_eq N N.reverse.toBordism.reverse
      (Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞) hp).symm
  have hc : (Hom.mk M.toBordism).comp (Hom.mk N.reverse.toBordism).reverse =
      Hom.mk (M.sum N).toBordism := by rw [hN, comp_toBordism_eq_sum]
  refine ⟨?_, fun hT => ?_⟩
  · obtain ⟨c, hc₁, h⟩ := T.vec_glue (Hom.mk M.toBordism) (Hom.mk N.reverse.toBordism)
    rw [hc, inner_unit T] at h
    obtain ⟨a, ha, hr⟩ := (closedValue_reverse T N).1
    refine ⟨c * conj a, by rw [norm_mul, RCLike.norm_conj, hc₁, ha, one_mul], ?_⟩
    change T.closedValue (M.sum N) = c • (T.closedValue M * conj (T.closedValue N.reverse)) at h
    rw [h, hr]
    simp only [smul_eq_mul, map_mul, Complex.conj_conj]
    ring
  · have h := hT.vec_glue_eq (Hom.mk M.toBordism) (Hom.mk N.reverse.toBordism)
    rw [hc, inner_unit T] at h
    change T.closedValue (M.sum N) = T.closedValue M * conj (T.closedValue N.reverse) at h
    rw [h, (closedValue_reverse T N).2 hT, Complex.conj_conj]

open Function in
/-- The number of a loop of slices over a surface is, up to a phase, the dimension of the space of
the surface, and exactly in a strict theory. -/
theorem closedValue_loop (T : UnitaryTQFT3) (L : ClosedOrientedManifold 2)
    {M : ClosedOrientedManifold 3} {E : ℝ × L.carrier → M.carrier}
    (hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ E)
    (hor : (Manifold.lineOrientation.prod L.orientation).Preserves M.orientation E)
    (hiff : ∀ (s s' : ℝ) (x x' : L.carrier),
      E (s, x) = E (s', x') ↔ x = x' ∧ ∃ k : ℤ, s - s' = 2 * k)
    (hsurj : Surjective E) :
    EqUpToPhase (T.closedValue M) (Module.finrank ℂ (T.H L) : ℂ) ∧
      (T.IsStrict → T.closedValue M = Module.finrank ℂ (T.H L)) := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hg := isGluing_bentCylinder_loop (M := L) (X := M.toBordism)
    (E := fun p => Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞ (E p))
    (fun p => ClosedOrientedManifold.isLocalDiffeomorphAt_into_toBordism (hloc p))
    (fun p => ClosedOrientedManifold.preservesAt_into_toBordism (hor p)
      ((hloc p).mdifferentiableAt (by simp)))
    (fun s s' x x' => (EquivLike.injective _).eq_iff.trans (hiff s s' x x'))
    ((EquivLike.surjective _).comp hsurj) hβ
  have hc : (Hom.mk (cylinder L).bendIn).comp (Hom.mk (cylinder L).bendIn).reverse =
      Hom.mk M.toBordism := by
    rw [Hom.reverse_mk_bendIn_cylinder, Hom.mk_comp_mk_eq_of_isGluing hg]
  have hn : inner ℂ (T.vec (Hom.mk (cylinder L).bendIn)) (T.vec (Hom.mk (cylinder L).bendIn)) =
      (Module.finrank ℂ (T.H L) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simpa using congrArg (fun r : ℝ => (r : ℂ)) (T.norm_sq_vec_cylinder L)
  refine ⟨?_, fun hT => ?_⟩
  · have h := T.vec_glue (Hom.mk (cylinder L).bendIn) (Hom.mk (cylinder L).bendIn)
    rw [hc, hn] at h
    exact h
  · have h := hT.vec_glue_eq (Hom.mk (cylinder L).bendIn) (Hom.mk (cylinder L).bendIn)
    rw [hc, hn] at h
    exact h

open Function Manifold in
/-- The number of a manifold diffeomorphic to `L × S¹` is the dimension of the space of `L`, up to
a phase, and exactly in a strict theory. -/
theorem closedValue_prod_circle (T : UnitaryTQFT3) (L : ClosedOrientedManifold 2)
    (P : ClosedOrientedManifold 3)
    (ψ : P.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ L.carrier × Circle)
    (hψ : P.orientation.Preserves (L.orientation.prod Surface.circleOrientation) ψ) :
    EqUpToPhase (T.closedValue P) (Module.finrank ℂ (T.H L) : ℂ) ∧
      (T.IsStrict → T.closedValue P = Module.finrank ℂ (T.H L)) := by
  let u : ℝ × L.carrier → L.carrier × Circle := fun p => (p.2, Circle.exp (Real.pi * p.1))
  have hu : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod (𝓡 1)) ∞ u := fun p =>
    ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ L.carrier ∞).isLocalDiffeomorph p).comp _ _
      (((Diffeomorph.refl (𝓡 2) L.carrier ∞).isLocalDiffeomorph p.2).prodMap
        (isLocalDiffeomorph_circleExp_mul Real.pi_ne_zero p.1))
  have huo : (lineOrientation.prod L.orientation).Preserves
      (L.orientation.prod Surface.circleOrientation) u := by
    intro p
    have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (Real.pi * s)) p.1 :=
      ((isLocalDiffeomorph_circleExp_mul (n := ∞) Real.pi_ne_zero) p.1).mdifferentiableAt (by simp)
    have hpi : lineOrientation.PreservesAt Surface.circleOrientation
        (fun s : ℝ => Circle.exp (Real.pi * s)) p.1 :=
      (Surface.preserves_circleExp _).comp
        (preservesAt_lineOrientation_of_deriv_pos (by simp [Real.pi_pos]))
        (contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero)
        (((differentiable_id.const_mul Real.pi) p.1).mdifferentiableAt)
    exact (Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _) hpi
      mdifferentiableAt_id hexp).comp (g := Prod.map id _) (f := Prod.swap)
      (Orientation.preserves_prod_swap_of_even _ _ (by simp) p)
      (mdifferentiableAt_id.prodMap hexp) (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)
  refine closedValue_loop T L (M := P) (E := fun p => ψ.symm (u p))
    (fun p => (hu p).comp _ _ (ψ.symm.isLocalDiffeomorph _))
    (fun p => (hψ.diffeomorph_symm _).comp (huo p) (ψ.symm.mdifferentiable (by simp) _)
      ((hu p).mdifferentiableAt (by simp))) (fun s s' x x' => ?_) fun y => ?_
  · rw [EmbeddingLike.apply_eq_iff_eq]
    refine Prod.mk_inj.trans ?_
    rw [Circle.exp_eq_exp]
    refine and_congr Iff.rfl (exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩)
    · refine mul_left_cancel₀ Real.pi_ne_zero ?_
      linear_combination h
    · linear_combination Real.pi * h
  · obtain ⟨⟨x, w⟩, rfl⟩ := ψ.symm.surjective y
    refine ⟨((w : ℂ).arg / Real.pi, x), ?_⟩
    show ψ.symm (x, Circle.exp (Real.pi * ((w : ℂ).arg / Real.pi))) = _
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
    rfl

/-- The vector of the cylinder pairs with a vector as the trace: with an orthonormal basis it is
the sum of `bᵢ ⊗ b̄ᵢ`, up to a phase. -/
theorem vec_cylinder_eq_sum (T : UnitaryTQFT3) (L : ClosedOrientedManifold 2) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ (T.H L)) :
    EqUpToPhase (T.vec (Hom.mk (cylinder L).bendIn))
      (∑ i, T.tensor L L.reverse (b i ⊗ₜ[ℂ] T.conj L (b i))) := by
  obtain ⟨c, hc, h⟩ := T.vec_cylinder L
  refine ⟨c, hc, ext_inner_left ℂ fun z => ?_⟩
  obtain ⟨z, rfl⟩ := (T.tensor L L.reverse).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x w =>
    obtain ⟨y, rfl⟩ := (T.conj L).surjective w
    rw [inner_smul_right, inner_sum]
    simp only [T.inner_tensor, T.inner_conj_conj, OrthonormalBasis.sum_inner_mul_inner]
    exact congrFun h (x, y)
  | add u v hu hv => rw [map_add, inner_add_left, inner_add_left, hu, hv]

/-- The number of a manifold diffeomorphic to the mapping torus of `f`, the cylinder with its ends
glued through `f`, is up to a phase the trace of `U f`. -/
theorem closedValue_mappingTorus (T : UnitaryTQFT3) (L : ClosedOrientedManifold 2)
    (f : SurfaceDiffeo L L) (hf : L.orientation.Preserves L.orientation f)
    (M : ClosedOrientedManifold 3) (W : BordismB (empty 2) (empty 2))
    (hW : Hom.mk W = (Hom.mk ((cylinder L).bendIn.relabelOut
        (sumCongr (M' := L.reverse) (N' := L.reverse) f
          (Diffeomorph.refl (𝓡 2) L.reverse.carrier ∞))
        (preserves_sumCongr hf (preserves_refl L.reverse)))).comp
      (Hom.mk (cylinder L).bendIn).reverse)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : M.orientation.Preserves W.orientation ψ) :
    EqUpToPhase (T.closedValue M)
      (LinearMap.trace ℂ (T.H L) (T.U f hf).toLinearEquiv.toLinearMap) := by
  set S := (cylinder L).bendIn
  obtain ⟨a, ha, hglue⟩ := T.vec_glue (Hom.mk (S.relabelOut
    (sumCongr (M' := L.reverse) (N' := L.reverse) f
      (Diffeomorph.refl (𝓡 2) L.reverse.carrier ∞))
    (preserves_sumCongr hf (preserves_refl L.reverse)))) (Hom.mk S)
  obtain ⟨c₁, hc₁, hrel⟩ := T.exists_vec_comp_ofDiffeo _
    (preserves_sumCongr (M' := L.reverse) (N' := L.reverse) hf (preserves_refl L.reverse))
    (Hom.mk S)
  rw [Hom.mk_comp_ofDiffeo] at hrel
  obtain ⟨c₂, hc₂, hcyl⟩ := T.vec_cylinder L
  let b := stdOrthonormalBasis ℂ (T.H L)
  obtain ⟨c₃, hc₃, hsum⟩ := vec_cylinder_eq_sum T L b
  obtain ⟨c₄, hc₄, hcongr⟩ :=
    T.exists_U_sumCongr f hf (Diffeomorph.refl (𝓡 2) L.reverse.carrier ∞) (preserves_refl L.reverse)
  obtain ⟨c₅, hc₅, hrefl⟩ := T.exists_U_refl L.reverse
  refine ⟨a * c₁ * c₃ * c₄ * c₅ * conj c₂, by simp [ha, hc₁, hc₂, hc₃, hc₄, hc₅], ?_⟩
  have hv : ∀ x y : T.H L, inner ℂ (T.vec (Hom.mk S))
      (T.tensor L L.reverse (x ⊗ₜ[ℂ] T.conj L y)) = conj c₂ * inner ℂ y x := fun x y => by
    have h : inner ℂ (T.tensor L L.reverse (x ⊗ₜ[ℂ] T.conj L y)) (T.vec (Hom.mk S)) =
        c₂ * inner ℂ x y := congrFun hcyl (x, y)
    rw [← inner_conj_symm, h, map_mul, inner_conj_symm]
  have hU : T.U (sumCongr (M' := L.reverse) (N' := L.reverse) f
      (Diffeomorph.refl (𝓡 2) L.reverse.carrier ∞))
      (preserves_sumCongr hf (preserves_refl L.reverse)) (T.vec (Hom.mk S)) =
      (c₃ * c₄ * c₅) • ∑ i, T.tensor L L.reverse (T.U f hf (b i) ⊗ₜ[ℂ] T.conj L (b i)) := by
    rw [show T.vec (Hom.mk S) = _ from hsum, map_smul, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcongr, TensorProduct.map_tmul]
    change c₃ • c₄ • T.tensor L L.reverse (T.U f hf (b i) ⊗ₜ[ℂ]
      T.U (Diffeomorph.refl (𝓡 2) L.reverse.carrier ∞) (preserves_refl L.reverse)
        (T.conj L (b i))) = _
    rw [hrefl, TensorProduct.tmul_smul, map_smul, smul_smul, smul_smul]
  rw [closedValue_eq_of_diffeomorph T M W ψ hψ, hW, hglue, hrel, hU, inner_smul_right,
    inner_smul_right, inner_sum, LinearMap.trace_eq_sum_inner _ b]
  simp only [hv, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

end FurtherTheory
