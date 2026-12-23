/-
The subgroup of the oriented bordism group in dimension four that twisted spheres generate.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureCover
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SignatureFunctional
import Canon.Published2.TwistedSphere

/-!
# Twisted spheres of dimension four

A twisted sphere consists of two balls whose boundary spheres are identified by a diffeomorphism.
The proof that the signature determines the oriented bordism class of a closed manifold of
dimension four glues them from two open balls, two copies of four-space, along their ends.

## Main results

* `Published2.Links.TwistedSphere.isTwistedSphere_double`: the manifold that is glued from two
  copies of four-space is a twisted sphere.
* `Published2.Links.TwistedSphere.twistClasses_eq`: the classes of the glued manifolds and the
  classes of all twisted spheres of dimension four generate the same subgroup of the oriented
  bordism group.
-/

open BordismB BordismPresentation.Signature Function Set
open Published2.TwistedSphere
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.TwistedSphere

variable (φ : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier)
    (hφ : (ClosedOrientedManifold.sphere 3).orientation.Preserves
      (ClosedOrientedManifold.sphere 3).orientation φ)

instance : Nonempty (ClosedOrientedManifold.sphere 3).carrier := ⟨Canon.SphereThree.northPole⟩

/-- The gluing of two copies of four-space, whose ends are identified by `φ`. -/
abbrev gluing := Filling.ball.doubleGluing (Filling.ball.map φ hφ)

/-- The gluing identifies a point of the first copy of four-space with a point of the second exactly
when their directions correspond under `φ` and their norms are inverse to each other. -/
theorem inl_eq_inr_iff_exists_exp (x y : EuclideanSpace ℝ (Fin 4)) :
    (gluing φ hφ).inl x = (gluing φ hφ).inr y ↔
      ∃ (t : ℝ) (z : (ClosedOrientedManifold.sphere 3).carrier),
        x = Real.exp t • z.1 ∧ y = Real.exp (-t) • (φ.symm z).1 := by
  refine (gluing φ hφ).inl_eq_inr_iff.trans ⟨?_, ?_⟩
  · rintro ⟨⟨⟨t, z⟩, rfl⟩, h⟩
    refine ⟨t, z, Filling.ball_endMap t z, ?_⟩
    rw [← Filling.ball_endMap, ← h]
    exact Filling.flipMap_endMap Filling.ball (Filling.ball.map φ hφ) t z
  · rintro ⟨t, z, rfl, rfl⟩
    rw [← Filling.ball_endMap, ← Filling.ball_endMap]
    exact ⟨mem_range_self _, Filling.flipMap_endMap Filling.ball (Filling.ball.map φ hφ) t z⟩

/-- In the glued manifold the two closed unit balls meet exactly in their boundary spheres, which
`φ` identifies. -/
theorem inl_eq_inr_iff (x y : ClosedBall 4) : (gluing φ hφ).inl x.val = (gluing φ hφ).inr y.val ↔
    ∃ z, x.val = z.1 ∧ y.val = (φ.symm z).1 := by
  have hle {t : ℝ} (z : (ClosedOrientedManifold.sphere 3).carrier) (x : ClosedBall 4)
      (hx : x.val = Real.exp t • z.1) : t ≤ 0 := by
    have h1 : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    rwa [hx, norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le,
      Real.exp_le_one_iff] at h1
  refine (inl_eq_inr_iff_exists_exp φ hφ _ _).trans ⟨?_, fun ⟨z, hx, hy⟩ =>
    ⟨0, z, by simpa using hx, by simpa using hy⟩⟩
  rintro ⟨t, z, hx, hy⟩
  obtain rfl : t = 0 := le_antisymm (hle z x hx) (neg_nonpos.1 (hle _ y hy))
  exact ⟨z, by simpa using hx, by simpa using hy⟩

/-- The two closed unit balls cover the glued manifold. -/
theorem range_inl_union_range_inr : range (fun x : ClosedBall 4 => (gluing φ hφ).inl x.val) ∪
    range (fun y : ClosedBall 4 => (gluing φ hφ).inr y.val) = univ := by
  have hpolar (x : EuclideanSpace ℝ (Fin 4)) : x ∈ Metric.closedBall 0 1 ∨
      ∃ (t : ℝ) (z : (ClosedOrientedManifold.sphere 3).carrier), 0 < t ∧ x = Real.exp t • z.1 := by
    rcases le_or_gt ‖x‖ 1 with h | h
    · exact .inl (mem_closedBall_zero_iff.2 h)
    have h0 : ‖x‖ ≠ 0 := (one_pos.trans h).ne'
    refine .inr ⟨Real.log ‖x‖, ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 ?_⟩, Real.log_pos h, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    · rw [Real.exp_log (one_pos.trans h), smul_inv_smul₀ h0]
  have hball {t : ℝ} (ht : 0 < t) (z : (ClosedOrientedManifold.sphere 3).carrier) :
      Real.exp (-t) • z.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere z, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.2 ht.le
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨x | x, rfl⟩ := (gluing φ hφ).surjective_proj p <;>
    rcases hpolar x with hx | ⟨t, z, ht, rfl⟩
  · exact .inl ⟨⟨x, hx⟩, rfl⟩
  · exact .inr ⟨⟨_, hball ht (φ.symm z)⟩,
      ((inl_eq_inr_iff_exists_exp φ hφ _ _).2 ⟨t, z, rfl, rfl⟩).symm⟩
  · exact .inr ⟨⟨x, hx⟩, rfl⟩
  · refine .inl ⟨⟨_, hball ht (φ z)⟩, (inl_eq_inr_iff_exists_exp φ hφ _ _).2 ⟨-t, φ z, rfl, ?_⟩⟩
    rw [neg_neg, φ.symm_apply_apply]

/-- A point of the closed unit ball is the point of the boundary over a point of the sphere. -/
theorem eq_collar_iff (x : ClosedBall 4) (z : (ClosedOrientedManifold.sphere 3).carrier) :
    x = ClosedBall.collar (Manifold.halfLineMk 0, z) ↔ x.val = z.1 := by
  refine Subtype.ext_iff.trans ?_
  rw [show (ClosedBall.collar (Manifold.halfLineMk 0, z)).1 = z.1 from
    (ClosedBall.val_collar _).trans (by simp [Manifold.halfLineMk])]
  rfl

/-- **The manifold that the proofs glue from two balls is a twisted sphere.**  The balls are glued
by the diffeomorphism `φ` of the sphere; its inverse is the twist. -/
theorem isTwistedSphere_double :
    IsTwistedSphere (m := 3) (Filling.ball.double (Filling.ball.map φ hφ)) := by
  let D := Filling.ball.double (Filling.ball.map φ hφ)
  let e := Manifold.OverHalfSpace.diffeomorph 4 D.carrier ∞
  have he : D.orientation.Preserves (ClosedBordism.toBordism (m := 3) D).orientation e :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hv := (ClosedBall.isSmoothDomain (n := 4)).contMDiff
  have hl := Filling.ball.isLocalDiffeomorph_inl_double (Filling.ball.map φ hφ)
  have hr := Filling.ball.isLocalDiffeomorph_inr_double (Filling.ball.map φ hφ)
  refine ⟨φ.symm, hφ.diffeomorph_symm, fun x => e ((gluing φ hφ).inl x.val),
    fun x => e ((gluing φ hφ).inr x.val), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  · exact e.contMDiff.comp (hl.contMDiff.comp hv)
  · exact e.contMDiff.comp (hr.contMDiff.comp hv)
  · exact e.injective.comp ((gluing φ hφ).inl_injective.comp Subtype.val_injective)
  · exact e.injective.comp ((gluing φ hφ).inr_injective.comp Subtype.val_injective)
  · exact fun x => (he _).comp ((Filling.ball.preserves_inl_double (Filling.ball.map φ hφ) _).comp
      (ClosedBall.preserves_val x) ((hl _).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp))) (e.mdifferentiable (by simp) _)
      ((hl.contMDiff.comp hv).mdifferentiable (by simp) x)
  · exact fun x => (he _).comp ((Filling.ball.preserves_inr_double (Filling.ball.map φ hφ) _).comp
      (ClosedBall.preserves_val x).neg ((hr _).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp))) (e.mdifferentiable (by simp) _)
      ((hr.contMDiff.comp hv).mdifferentiable (by simp) x)
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨q, rfl⟩ := e.surjective p
    rcases (range_inl_union_range_inr φ hφ).ge (mem_univ q) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]
  · exact fun x y => e.injective.eq_iff.trans ((inl_eq_inr_iff φ hφ x y).trans
      (exists_congr fun z => and_congr (eq_collar_iff x z).symm (eq_collar_iff y (φ.symm z)).symm))

/-- Two Hausdorff spaces that are covered in the same way by two compact spaces are homeomorphic. -/
theorem nonempty_homeomorph_of_cover {A B X X' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace A] [CompactSpace B] [T2Space X]
    [T2Space X'] {i : A → X} {j : B → X} {i' : A → X'} {j' : B → X'} (hi : Continuous i)
    (hj : Continuous j) (hi' : Continuous i') (hj' : Continuous j') (ii : Injective i)
    (ij : Injective j) (ii' : Injective i') (ij' : Injective j') (hX : range i ∪ range j = univ)
    (hX' : range i' ∪ range j' = univ) (h : ∀ a b, i a = j b ↔ i' a = j' b) :
    Nonempty (X ≃ₜ X') := by
  have hs : Surjective (Sum.elim i j) := range_eq_univ.1 ((Sum.elim_range i j).trans hX)
  have hs' : Surjective (Sum.elim i' j') := range_eq_univ.1 ((Sum.elim_range i' j').trans hX')
  let q : C(A ⊕ B, X) := ⟨Sum.elim i j, hi.sumElim hj⟩
  let q' : C(A ⊕ B, X') := ⟨Sum.elim i' j', hi'.sumElim hj'⟩
  have hq : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hs
  have hq' : Topology.IsQuotientMap q' := q'.continuous.isClosedMap.isQuotientMap q'.continuous hs'
  have hker : ∀ s t, Sum.elim i j s = Sum.elim i j t ↔ Sum.elim i' j' s = Sum.elim i' j' t := by
    rintro (a | b) (a' | b')
    · exact ii.eq_iff.trans ii'.eq_iff.symm
    · exact h a b'
    · exact eq_comm.trans ((h a' b).trans eq_comm)
    · exact ij.eq_iff.trans ij'.eq_iff.symm
  have hk : Setoid.ker q = Setoid.ker q' := Setoid.ext hker
  exact ⟨hq.homeomorph.symm.trans (hk ▸ hq'.homeomorph)⟩

/-- The signature of a twisted sphere of dimension four is zero, as two open balls cover it. -/
theorem signature_eq_zero {M : ClosedOrientedManifold 4} (h : IsTwistedSphere (m := 3) M) :
    signature M = 0 := by
  obtain ⟨ψ, hψ, i, j, h⟩ := h
  obtain ⟨φ, rfl⟩ : ∃ φ : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier, φ.symm = ψ := ⟨ψ.symm, rfl⟩
  have hφ := hψ.diffeomorph_symm
  have hv := (ClosedBall.isSmoothDomain (n := 4)).contMDiff.continuous
  let i₀ : ClosedBall 4 → Manifold.OverHalfSpace 4 M.carrier := i
  let j₀ : ClosedBall 4 → Manifold.OverHalfSpace 4 M.carrier := j
  have hi : Continuous i₀ := h.contMDiff_left.continuous
  have hj : Continuous j₀ := h.contMDiff_right.continuous
  have hij (x y : ClosedBall 4) : i₀ x = j₀ y ↔
      (gluing φ hφ).inl x.val = (gluing φ hφ).inr y.val := by
    refine (h.eq_iff x y).trans ((exists_congr fun z => ?_).trans (inl_eq_inr_iff φ hφ x y).symm)
    exact and_congr (eq_collar_iff x z) (eq_collar_iff y (φ.symm z))
  obtain ⟨F⟩ := nonempty_homeomorph_of_cover hi hj ((gluing φ hφ).continuous_inl.comp hv)
    ((gluing φ hφ).continuous_inr.comp hv) h.injective_left h.injective_right
    ((gluing φ hφ).inl_injective.comp Subtype.val_injective)
    ((gluing φ hφ).inr_injective.comp Subtype.val_injective)
    h.range_union (range_inl_union_range_inr φ hφ) hij
  let G : M.carrier ≃ₜ (gluing φ hφ).Space :=
    (Manifold.OverHalfSpace.diffeomorph 4 M.carrier ∞).toHomeomorph.trans F
  have hl := G.symm.isOpenEmbedding.comp (gluing φ hφ).isOpenEmbedding_inl
  have hr := G.symm.isOpenEmbedding.comp (gluing φ hφ).isOpenEmbedding_inr
  have : ContractibleSpace Filling.ball.carrier :=
    inferInstanceAs (ContractibleSpace (EuclideanSpace ℝ (Fin 4)))
  have : ContractibleSpace (Filling.ball.map φ hφ).carrier := this
  have := hl.isEmbedding.toHomeomorph.symm.contractibleSpace
  have := hr.isEmbedding.toHomeomorph.symm.contractibleSpace
  refine signature_eq_zero_of_contractible_cover M _ _ hl.isOpen_range hr.isOpen_range
    (eq_univ_of_forall fun p => ?_)
  obtain ⟨x | y, hp⟩ := (gluing φ hφ).surjective_proj (G p)
  · exact .inl ⟨x, G.symm_apply_eq.2 hp⟩
  · exact .inr ⟨y, G.symm_apply_eq.2 hp⟩

/-- **The two subgroups of twisted spheres agree.**  In the oriented bordism group of dimension
four, the manifolds that the proofs glue from two balls generate the subgroup that all twisted
spheres generate. -/
theorem twistClasses_eq : Filling.twistClasses = bordismSubgroup 3 := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨φ, hφ, rfl⟩
    exact AddSubgroup.subset_closure ⟨_, isTwistedSphere_double φ hφ, rfl⟩
  · rintro _ ⟨M, hM, rfl⟩
    have h0 : BordismGroup.mk M = 0 :=
      signatureHom_eq_zero_iff.1 ((signatureHom_mk M).trans (signature_eq_zero hM))
    exact h0 ▸ zero_mem _

end Published2.Links.TwistedSphere
