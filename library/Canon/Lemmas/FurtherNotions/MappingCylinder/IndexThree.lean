/-
The quantum representation at the index three.
-/
import Canon.Lemmas.Bordism.GluingRegroup
import Canon.Lemmas.FurtherNotions.MappingCylinder.FirstHandlebody
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# The quantum representation at the index three

Let `A` be a primitive sixth root of unity, so that `A + A⁻¹ = 1`.  Every framed link of the sphere
has the bracket one, and so all links of the first handlebody of a Heegaard splitting stand for one
vector.  When every closed 3-manifold with a framed link has the value one, the spaces of surfaces
are lines as well, and the trivial homomorphism is the representation by mapping cylinders.

## Main results

* `FurtherNotions.MappingCylinder.ofLink_eq_ofLink_empty`: the vector of a link.
* `FurtherNotions.MappingCylinder.isSplittingRepresentation_one`: the trivial homomorphism.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.QuantumAction

noncomputable section

namespace FurtherNotions.MappingCylinder

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {p : ℕ} {A : ℂˣ}

include s in
/-- **The second handlebody as a bordism** from the splitting surface to the empty surface. -/
theorem nonempty_bordism_empty {S : ClosedOrientedManifold 2} {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier}
    (he : oF.Preserves S.orientation e) :
    Nonempty (BordismB S (ClosedOrientedManifold.empty 2)) := by
  let Ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  let oX := Manifold.OverHalfSpace.orientation (2 + 1) s.orientation
  have hΨ : s.orientation.Preserves oX Ψ := Manifold.ModelChange.preserves_equiv _ _ _
  let γ : ℝ × S.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => s.bicollar (e.symm p.2, p.1)
  have hγ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ γ := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ S.carrier ∞).trans
        (e.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞))).isLocalDiffeomorph p)
      (s.isLocalDiffeomorph _)
  have hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (Ψ ∘ γ) := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (hγ p) (Ψ.isLocalDiffeomorph _)
  have hβo : (Manifold.lineOrientation.prod S.orientation).Preserves oX (Ψ ∘ γ) := fun p =>
    Manifold.Orientation.PreservesAt.comp (hΨ _) (preserves_bicollar_swap s S he p)
      (Ψ.mdifferentiable (by simp) _) ((hγ p).mdifferentiableAt (by simp))
  have hcl : IsClosed (Ψ '' (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) :=
    (s.lower.2.isClosed_compl.isCompact.image Ψ.continuous).isClosed
  obtain ⟨N, -⟩ := exists_of_bicollars oX S (ClosedOrientedManifold.empty 2) (Ψ ∘ γ)
    (fun p => isEmptyElim p.2)
    (Ψ '' (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) one_pos
    hcl.isCompact (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun p _ => hβ p)
    (fun p => isEmptyElim p.2)
    (fun p _ q _ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (s.injective (Ψ.injective h))
      exact Prod.ext h2 (e.symm.injective h1))
    (fun p => isEmptyElim p.2) (Set.disjoint_right.2 fun x ⟨p, _⟩ => isEmptyElim p.2)
    (fun p _ => Manifold.Orientation.PreservesAt.halfCollar (hβo _)
      ((hβ _).mdifferentiableAt (by simp))) (fun p => isEmptyElim p.2)
    (fun p _ => by
      refine (Function.Injective.mem_set_image (f := Ψ) Ψ.injective).trans ?_
      rw [mem_compl_iff, SetLike.mem_coe, s.isSplittingCollar.mem_left_iff, not_lt])
    (fun p => isEmptyElim p.2)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (Ψ.toHomeomorph.image_frontier _).ge hx
      rw [frontier_compl, s.lower.isOpen.frontier_eq] at hy
      obtain ⟨⟨a, t⟩, ⟨-, rfl⟩, rfl⟩ : y ∈ s.bicollar '' (univ ×ˢ {0}) :=
        s.image_zero ▸ fun h => h.elim hy.2 fun h =>
          Set.disjoint_left.1 (s.isSplittingCollar.disjoint.closure_left s.upper.2) hy.1 h
      exact Or.inl ⟨(0, e a), rfl,
        congrArg (fun b => Ψ (s.bicollar (b, 0))) (e.symm_apply_apply a)⟩)
  exact ⟨N⟩

/-- **All links of the first handlebody stand for one vector** when `A + A⁻¹ = 1`: every framed link
of the sphere has the bracket one. -/
theorem ofLink_eq_ofLink_empty (hA : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1)
    (L : FramedLink (𝓡 3) s.lower) :
    BHMVSpace.ofLink s ℂ A L = BHMVSpace.ofLink s ℂ A ∅ := by
  have hA3 : (A : ℂ) ^ 3 = -1 := by
    have h : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
    linear_combination ((A : ℂ) ^ 2 + A) * hA - ((A : ℂ) + 1) * h
  have hone : ∀ K : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SkeinModule.mk s.orientation ℂ A K = SkeinModule.mk s.orientation ℂ A ∅ := fun K => by
    obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := ℂ) s.orientation A
    have h : SkeinModule.mk s.orientation ℂ A K =
        e (SkeinModule.mk s.orientation ℂ A K) • SkeinModule.mk s.orientation ℂ A ∅ :=
      e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
    have h1 := congrArg (SkeinModule.augmentation s.orientation ℂ A hA3) h
    rw [SkeinModule.augmentation_mk, map_smul, SkeinModule.augmentation_mk_empty, hA, one_pow,
      smul_eq_mul, mul_one] at h1
    rw [h, ← h1, one_smul]
  have hunion := fun L₁ L₂ => FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
    Subtype.val_injective s.preserves_lower contMDiff_subtype_val Subtype.val_injective
    s.preserves_upper (by rw [Subtype.range_coe, Subtype.range_coe]
                          exact s.isSplittingCollar.disjoint) L₁ L₂
  refine (Submodule.Quotient.eq _).2 (LinearMap.mem_ker.2 (SkeinModule.hom_ext _ ℂ A fun K => ?_))
  obtain ⟨X, hX⟩ := hunion L K
  obtain ⟨X', hX'⟩ := hunion ∅ K
  rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero,
    s.isUnionPairing_hopfPairing ℂ A L K X hX, s.isUnionPairing_hopfPairing ℂ A ∅ K X' hX', hone,
    hone X']

/-- Two lines are isomorphic by a map with a given value. -/
theorem exists_linearEquiv_of_span_eq_top {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0)
    (hV : Submodule.span ℂ {v} = ⊤) (hW : Submodule.span ℂ {w} = ⊤) : ∃ Θ : W ≃ₗ[ℂ] V, Θ w = v := by
  let φ := (LinearEquiv.toSpanNonzeroSingleton ℂ V v hv).trans (LinearEquiv.ofTop _ hV)
  let ψ := (LinearEquiv.toSpanNonzeroSingleton ℂ W w hw).trans (LinearEquiv.ofTop _ hW)
  have hφ : φ 1 = v := one_smul ℂ v
  have hψ : ψ 1 = w := one_smul ℂ w
  exact ⟨ψ.symm.trans φ, by rw [LinearEquiv.trans_apply, ← hψ, ψ.symm_apply_apply, hφ]⟩

section Values

variable (hv : ∀ {E E' : ExtendedSurface} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
  (X : ExtendedBordismB E E') (L : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
  IsExtendedValue p A X L z ↔ z = 1)

include hv

/-- Where all values are one, so are those of gluings. -/
theorem isGluedValue_iff {E S E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
    (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (N : ExtendedBordismB S E')
    (K : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (z : ℂ) :
    IsGluedValue p A M L N K z ↔ z = 1 := by
  refine ⟨fun ⟨X, LX, _, _, _, _, h⟩ => (hv X LX z).1 h, fun h => ?_⟩
  obtain ⟨X, j₁, j₂, hg⟩ := ExtendedBordismB.exists_extendedGluing M N
  obtain ⟨LX, hLX⟩ := BandedPoints.IsTangle.exists_framedLink_union hg.1
    ((PointStateSpace.isTangle_empty_outCollar_iff M _).2 ⟨L, rfl⟩)
    ((PointStateSpace.isTangle_empty_inCollar_iff N _).2 ⟨K, rfl⟩)
  exact ⟨X, LX, j₁, j₂, hg, hLX, (hv X LX z).2 h⟩

/-- Where all values are one, all 3-manifolds with one boundary have the same vector. -/
theorem stateSpace_mk_eq_mk {E E' S : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
    (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (M' : ExtendedBordismB E' S)
    (L' : FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier) :
    StateSpace.mk p A M L = StateSpace.mk p A M' L' := by
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [stateKernel, Submodule.mem_iInf]
  rintro ⟨E'', hE⟩ N K ⟨z, hz⟩
  have h1 : ∀ a : Filling S, Finsupp.linearCombination ℂ z (Finsupp.single a 1) = 1 := by
    rintro ⟨⟨E₁, hE₁⟩, M, L⟩
    have h := (hz ⟨⟨E₁, hE₁⟩, M, L⟩).elim (isGluedValue_iff hv M L N K _).1
      fun h => (h.1 ⟨1, (isGluedValue_iff hv M L N K 1).2 rfl⟩).elim
    exact (Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans ((one_smul ℂ _).trans h)
  exact LinearMap.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 ((h1 _).trans (h1 _).symm)))

/-- Where all values are one, the vector of a 3-manifold is not zero when its boundary bounds on the
other side as well. -/
theorem stateSpace_mk_ne_zero {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (N : ExtendedBordismB S ExtendedSurface.empty) (M : ExtendedBordismB E S)
    (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : StateSpace.mk p A M L ≠ 0 := by
  intro h
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h
  simp only [stateKernel, Submodule.mem_iInf] at h1
  have h2 := h1 ⟨ExtendedSurface.empty, inferInstance⟩ N ∅ ⟨fun _ => 1, fun ⟨⟨E₁, hE₁⟩, M, L⟩ =>
    Or.inl ((isGluedValue_iff hv M L N ∅ 1).2 rfl)⟩
  exact one_ne_zero (((Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans (mul_one 1)).symm.trans
    (LinearMap.mem_ker.1 h2))

/-- **The trivial homomorphism** acts by mapping cylinders where all values are one and
`A + A⁻¹ = 1`. -/
theorem isSplittingRepresentation_one (hA : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1) :
    IsSplittingRepresentation s (BHMVSpace.ofLink s ℂ A) (StateSpace.mk p A) 1 := by
  rintro S e H j hj
  obtain ⟨N⟩ := nonempty_bordism_empty s hj.1
  have hW : Submodule.span ℂ {BHMVSpace.ofLink s ℂ A ∅} = ⊤ := by
    rw [← Submodule.ker_mkQ (Submodule.span ℂ {BHMVSpace.ofLink s ℂ A ∅}), LinearMap.ker_eq_top]
    refine Submodule.linearMap_qext _ (SkeinModule.hom_ext _ ℂ A fun L => ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2
      (ofLink_eq_ofLink_empty s hA L ▸ Submodule.mem_span_singleton_self _)
  have hV : Submodule.span ℂ {StateSpace.mk p A H ∅} = ⊤ := by
    rw [← Submodule.ker_mkQ (Submodule.span ℂ {StateSpace.mk p A H ∅}), LinearMap.ker_eq_top]
    refine Submodule.linearMap_qext _
      (Finsupp.lhom_ext' fun ⟨⟨E, hE⟩, M, L⟩ => LinearMap.ext_ring ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2
      (stateSpace_mk_eq_mk hv M L H ∅ ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv_of_span_eq_top
    (stateSpace_mk_ne_zero hv ⟨N, 0⟩ H ∅) (s.mk_mk_empty_ne_zero ℂ A) hV hW
  refine ⟨Θ, fun L K _ => ?_, fun f f' hf' _ => ⟨LinearEquiv.refl ℂ _, rfl, ?_⟩⟩
  · rw [ofLink_eq_ofLink_empty s hA L]
    exact hΘ.trans (stateSpace_mk_eq_mk hv H ∅ H K)
  · intro E _ M X L K j₁ j₂ _ _
    rw [LinearEquiv.refl_toLinearMap, LinearEquiv.conj_id]
    exact stateSpace_mk_eq_mk hv M L X K

end Values

end FurtherNotions.MappingCylinder
