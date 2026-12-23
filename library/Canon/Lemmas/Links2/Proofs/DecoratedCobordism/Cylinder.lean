import Canon.Lemmas.SharedLemmasB.Proofs.DegreeCylinder
import Canon.Lemmas.CGP.IdentityCylinder
import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyPoints
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PathPairing

/-!
# Cylinders over decorated surfaces: the two presentations agree

The proofs in `Canon.Other` describe the cylinders over a decorated surface by
`Canon.DecoratedCobordism.IsProductVia`, the product with the interval with vertical strands and
weight zero, and `Canon.DecoratedCobordism.IsIdentity`, such a product with the class pulled back
along the projection. Here, up to diffeomorphism, and under the translation of decorated cobordisms
between the two presentations,

* the identities are the mapping cylinders of the identity map, in the sense of
  `CGP.DecoratedCobordism.IsMappingCylinder`: `Published2.Links.DecoratedCobordism.isIdentity_iff`;
* the products are the degree cylinders, in the sense of `CGP.DecoratedCobordism.IsDegreeCylinder`:
  `Published2.Links.DecoratedCobordism.isProductVia_iff`.

`IsProductVia` also speaks of products between two decorated surfaces, over a diffeomorphism. If
that carries the decorations of one to those of the other, they are those over the identity with the
outgoing surface relabelled: `Published2.Links.DecoratedCobordism.isProductVia_relabel_symm_iff`.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace Published2.Links.DecoratedCobordism

section Product

variable {r : ℕ} [r.AtLeastTwo] {S : Canon.DecoratedSurface r}
  {M : Canon.DecoratedCobordism S S}

/-- A product over a decorated surface is a degree cylinder: of the values that the difference
between its class and the one pulled back along the projection takes on the vertical paths over the
base points. -/
theorem exists_isDegreeCylinder
    {ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (Bordism.cylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        (isOrientationPreserving_id _)).carrier}
    (h : M.IsProductVia (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (isOrientationPreserving_id _) ψ) :
    ∃ ϕ, M.IsDegreeCylinder ϕ := by
  obtain ⟨-, -, -, -, hin, hout, himg, -⟩ := id h
  let χ : M.Carrier ≃ₜ S.surface.carrier × Icc (0 : ℝ) 1 := ψ.toHomeomorph
  have hi : ∀ x, χ (M.bordism.inFace x) = (x, 0) := fun x ↦ (hin x).trans (by
    simp [Bordism.inFace, Bordism.cylinder, Manifold.cylinderCollarBot_zero])
  have ho : ∀ y, χ (M.bordism.outFace y) = (y, 1) := fun y ↦ (hout y).trans (by
    simp [Bordism.outFace, Bordism.cylinder, Manifold.cylinderCollarTop_zero])
  have hχ : ∀ p, (χ p).1 ∈ S.points ↔ p ∈ M.graph.image := fun p ↦
    (Set.ext_iff.1 himg (χ p)).symm.trans χ.injective.mem_set_image
  -- the projection
  let π : C(M.Complement, S.Punctured) :=
    ⟨fun p ↦ ⟨(χ p.1).1, fun hp ↦ p.2 ((hχ p.1).1 hp)⟩,
      (continuous_fst.comp (χ.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hπ : MapsTo π (Subtype.val ⁻¹' M.basePoints) S.baseSet := by
    rintro p (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · show (χ p.1).1 ∈ range S.basePoint
      rwa [← e, hi]
    · show (χ p.1).1 ∈ range S.basePoint
      rwa [← e, ho]
  have hz : ∀ z : S.surface.carrier × Icc (0 : ℝ) 1, z.1 ∉ S.points →
      χ.symm z ∉ M.graph.image := fun z hz h ↦
    hz (by simpa using (hχ (χ.symm z)).2 h)
  have hb : ∀ i, S.basePoint i ∉ S.points := fun i ⟨k, hk⟩ ↦ S.point_ne_basePoint k i hk
  -- the difference of the classes has no value on closed curves
  let δ := M.omega - RelativeCohomologyOne.map π hπ S.omega
  have hδ : RelativeCohomologyOne.map M.inPunctured M.mapsTo_inPunctured δ = 0 := by
    rw [map_sub, M.map_inPunctured_omega, RelativeCohomologyOne.map_map, sub_eq_zero]
    refine (RelativeCohomologyOne.map_id _).symm.trans
      (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun x ↦ Subtype.ext ?_) _ _ _)
    exact (congrArg Prod.fst (hi x.1)).symm
  let H : ContinuousMap.Homotopy (M.inPunctured.comp π) (ContinuousMap.id M.Complement) :=
    { toFun := fun u ↦ ⟨χ.symm ((χ u.2.1).1, u.1 * (χ u.2.1).2), hz _ (π u.2).2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ Subtype.ext (χ.symm_apply_eq.2 (by
        rw [zero_mul]; exact (hi _).symm))
      map_one_left := fun p ↦ Subtype.ext (χ.symm_apply_eq.2 (by rw [one_mul]; rfl)) }
  have h0 : RelativeCohomologyOne.toHomologyHom δ = 0 := by
    have h1 : RelativeCohomologyOne.map (s := ∅) (ContinuousMap.id M.Complement)
        (mapsTo_empty _ _) δ = 0 := by
      rw [← RelativeCohomologyOne.map_eq_of_homotopy (mapsTo_empty _ _) (mapsTo_empty _ _) H
        (fun _ _ h ↦ h.elim) δ, ← RelativeCohomologyOne.map_map π (mapsTo_empty _ S.baseSet)
        M.inPunctured M.mapsTo_inPunctured, hδ, map_zero]
    refine AddMonoidHom.ext fun a ↦ ?_
    have h2 := RelativeCohomologyOne.toHomologyHom_map (s := ∅) (ContinuousMap.id M.Complement)
      (mapsTo_empty _ _) δ a
    rw [h1, singularHomologyMap_id, map_zero] at h2
    exact h2.symm
  -- its values on the vertical paths
  let p₀ : Fin S.numComponents → M.Complement := fun i ↦ M.inPunctured ⟨S.basePoint i, hb i⟩
  let p₁ : Fin S.numComponents → M.Complement := fun i ↦ M.outPunctured ⟨S.basePoint i, hb i⟩
  have h₀ : ∀ i, p₀ i ∈ (Subtype.val ⁻¹' M.basePoints : Set M.Complement) := fun i ↦
    M.mapsTo_inPunctured ⟨i, rfl⟩
  have h₁ : ∀ i, p₁ i ∈ (Subtype.val ⁻¹' M.basePoints : Set M.Complement) := fun i ↦
    M.mapsTo_outPunctured ⟨i, rfl⟩
  let γ : ∀ i, Path (p₀ i) (p₁ i) := fun i ↦
    { toFun := fun t ↦ ⟨χ.symm (S.basePoint i, t), hz _ (hb i)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (χ.symm_apply_eq.2 (hi _).symm)
      target' := Subtype.ext (χ.symm_apply_eq.2 (ho _).symm) }
  let ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun i ↦
    RelativeCohomologyOne.pathValue (γ i) (h₀ i) (h₁ i) δ
  let g := M.topFunction ϕ M.finite_basePoints
  have hg₀ : ∀ p i, p.1.1 = M.bordism.inFace (S.basePoint i) → g p = 0 := fun p i e ↦
    (congrArg (M.topDegree ϕ) e).trans (M.topDegree_inFace ϕ _)
  have hg₁ : ∀ p i, p.1.1 = M.bordism.outFace (S.basePoint i) → g p = ϕ i := fun p i e ↦
    (congrArg (M.topDegree ϕ) e).trans
      ((M.topDegree_outFace ϕ _).trans (S.componentDegree_basePoint ϕ i))
  have hp : ∀ p ∈ (Subtype.val ⁻¹' M.basePoints : Set M.Complement), ∃ i,
      (p = p₀ i ∨ p = p₁ i) ∧ (π p : S.surface.carrier) = S.basePoint i := by
    rintro p (⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩)
    · exact ⟨i, Or.inl (Subtype.ext e.symm), congrArg Prod.fst ((congrArg χ e.symm).trans (hi _))⟩
    · exact ⟨i, Or.inr (Subtype.ext e.symm), congrArg Prod.fst ((congrArg χ e.symm).trans (ho _))⟩
  have hv : ∀ i, RelativeCohomologyOne.pathValue (γ i) (h₀ i) (h₁ i)
      (δ - RelativeCohomologyOne.connecting g) = 0 := fun i ↦ by
    rw [map_sub, PlainTube.pathValue_connecting, hg₁ _ i rfl, hg₀ _ i rfl, sub_zero, sub_self]
  refine ⟨ϕ, ψ, h, π, hπ, g, fun _ ↦ rfl, hg₀, hg₁, eq_add_of_sub_eq' (sub_eq_zero.1
    (RelativeCohomologyOne.eq_zero_of_joined (δ - RelativeCohomologyOne.connecting g) ?_ ?_))⟩
  · rw [map_sub, h0, RelativeCohomologyOne.toHomologyHom_connecting, sub_zero]
  · intro p hp' q hq' hpq
    obtain ⟨i, hpi, ei⟩ := hp p hp'
    obtain ⟨j, hqj, ej⟩ := hp q hq'
    have hij : Joined (S.basePoint i) (S.basePoint j) :=
      ei ▸ ej ▸ hpq.map (continuous_subtype_val.comp π.continuous)
    obtain rfl : i = j := S.bijective_component.1
      (ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component _ hij.symm))
    rcases hpi with rfl | rfl <;> rcases hqj with rfl | rfl
    · exact ⟨Path.refl _, RelativeCohomologyOne.pathValue_of_forall_eq (fun _ ↦ rfl) _ _ _⟩
    · exact ⟨γ i, hv i⟩
    · refine ⟨(γ i).symm, ?_⟩
      have h' := RelativeCohomologyOne.pathValue_trans_symm (γ i) (h₀ i)
        (δ - RelativeCohomologyOne.connecting g)
      rwa [RelativeCohomologyOne.pathValue_trans _ _ _ (h₁ i), hv i, zero_add] at h'
    · exact ⟨Path.refl _, RelativeCohomologyOne.pathValue_of_forall_eq (fun _ ↦ rfl) _ _ _⟩

/-- A cobordism is a product over a relabelling exactly when it becomes one over the identity map
after its outgoing surface is relabelled back. -/
theorem isProductVia_relabel_symm_iff {T : Canon.DecoratedSurface r}
    (K : Canon.DecoratedSurface.Relabelling S T) (N : Canon.DecoratedCobordism S T) :
    (∃ ψ, (N.relabel K.symm).IsProductVia (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (isOrientationPreserving_id _) ψ) ↔ ∃ ψ, N.IsProductVia K.toDiffeomorph K.preserves ψ := by
  constructor
  · rintro ⟨ψ, hw, hl, hc, hψ, hin, hout, himg, hband⟩
    refine ⟨ψ, hw, hl, hc, hψ, hin, fun y ↦ ?_, himg, hband⟩
    exact (congrArg (fun z ↦ ψ (N.bordism.outFace z))
      (K.toDiffeomorph.apply_symm_apply y)).symm.trans (hout (K.toDiffeomorph.symm y))
  · rintro ⟨ψ, hw, hl, hc, hψ, hin, hout, himg, hband⟩
    refine ⟨ψ, hw, hl, hc, hψ, hin, fun y ↦ ?_, himg, hband⟩
    exact (hout (K.toDiffeomorph y)).trans
      (congrArg (Bordism.cylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        (isOrientationPreserving_id _)).outFace (K.toDiffeomorph.symm_apply_apply y))

end Product

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **Products.** Up to diffeomorphism and the translation between the two presentations, the
products of a decorated surface with the interval in the sense of the proofs are its degree
cylinders. -/
theorem isProductVia_iff (S : CGP.DecoratedSurface r)
    (W : Canon.DecoratedCobordism S.toOther S.toOther) :
    (∃ (N : Canon.DecoratedCobordism S.toOther S.toOther) (ψ : _),
      N.IsProductVia (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        (isOrientationPreserving_id _) ψ ∧ W.IsDiffeomorphic N) ↔
      ∃ φ, ∃ M : CGP.DecoratedCobordism S S, M.IsDegreeCylinder φ ∧
        W.IsDiffeomorphic M.toOther := by
  constructor
  · rintro ⟨N, ψ, hN, h⟩
    obtain ⟨ϕ, hϕ⟩ := exists_isDegreeCylinder hN
    refine ⟨fun i ↦ -ϕ i, (SharedLemmasB.isDiffeomorphic_degreeCylinder_iff S _ W).1 ?_⟩
    simpa only [neg_neg] using h.trans hϕ.isDiffeomorphic_degreeCylinder
  · rintro ⟨φ, M, hM, h⟩
    obtain ⟨ψ, hψ, -⟩ := S.toOther.isDegreeCylinder_degreeCylinder fun i ↦ -φ i
    exact ⟨_, ψ, hψ, (SharedLemmasB.isDiffeomorphic_degreeCylinder_iff S φ W).2 ⟨M, hM, h⟩⟩

/-- **Identities.** Up to diffeomorphism and the translation between the two presentations, the
identities of a decorated surface in the sense of the proofs are the mapping cylinders of its
identity map. -/
theorem isIdentity_iff (S : CGP.DecoratedSurface r)
    (W : Canon.DecoratedCobordism S.toOther S.toOther) :
    (∃ I : Canon.DecoratedCobordism S.toOther S.toOther, I.IsIdentity ∧ W.IsDiffeomorphic I) ↔
      ∃ M : CGP.DecoratedCobordism S S,
        M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
          W.IsDiffeomorphic M.toOther := by
  constructor
  · rintro ⟨I, hI, h⟩
    obtain ⟨M, hM⟩ := CGP.DecoratedCobordism.exists_isMappingCylinder_refl S
    exact ⟨M, hM, h.trans ((hI.isDiffeomorphic S.toOther.isIdentity_identityCylinder).trans
      (M.isPlainReading_toOther.isIdentity hM).symm)⟩
  · rintro ⟨M, hM, h⟩
    exact ⟨_, S.toOther.isIdentity_identityCylinder,
      h.trans (M.isPlainReading_toOther.isIdentity hM)⟩

end Published2.Links.DecoratedCobordism

end
