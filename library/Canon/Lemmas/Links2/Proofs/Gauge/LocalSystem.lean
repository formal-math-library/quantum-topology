import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Representation
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Basic

/-!
# Local systems on a triangulated space

The proofs give a local system on a triangulated space by its transition matrices from the faces to
the larger faces.  Officially it is a representation of the fundamental group.  Invertible
transition matrices with the cocycle property are those of a representation, and the complex of
chains with coefficients in the local system is the official twisted chain complex of this
representation.

## Main definitions

* `Published2.Links.Gauge.chainComplexIso`: the chain complexes for the transition matrices of a
  representation.
* `Published2.Links.Gauge.frameIso`: the chain complexes of isomorphic local systems.

## Main results

* `Published2.Links.Gauge.exists_representation`: every local system is that of a representation.
* `Published2.Links.Gauge.exists_iso_twistedChainComplex`: the chain complexes agree, up to a change
  of the frames at the faces.
-/

open Gauge.IsReidemeisterTorsion Matrix NormalSurfaces.EdgeGroup

namespace Published2.Links.Gauge

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {r : ℕ}

/-- A path transport takes the same value on a path and on its image in a homeomorphic space. -/
theorem toFun_comap_map {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    (τ : PathTransport Y G) (e : Y ≃ₜ X) {x y : Y} (p : Path x y) :
    τ.toFun ((p.map e.continuous).map e.symm.continuous) = τ.toFun p := by
  have key : ∀ {x' y' : Y} (hx : x' = x) (hy : y' = y), τ.toFun (p.cast hx hy) = τ.toFun p := by
    rintro _ _ rfl rfl
    rfl
  rw [← key (e.symm_apply_apply x) (e.symm_apply_apply y)]
  congr 1
  ext t
  simp

/-- The holonomy along an edge of a triangulation that is closed up by paths to its ends. -/
theorem holonomyHom_edgeLoop {G : Type*} [Group G] (τ : PathTransport X G) (T : TriangulationB X)
    {γ : ∀ x, Path.Homotopic.Quotient x₀ x} {p : ∀ x, Path x₀ x}
    (hp : ∀ x, Path.Homotopic.Quotient.mk (p x) = γ x) {a b : Fin T.numVertices}
    (h : {a, b} ∈ T.complex.faces) : τ.holonomyHom x₀ (T.edgeLoop γ a b) =
      τ.toFun (p (T.vertex b)) * (τ.toFun (T.edgePath h))⁻¹ * (τ.toFun (p (T.vertex a)))⁻¹ := by
  rw [T.edgeLoop_of_mem γ h, ← hp, ← hp, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    PathTransport.holonomyHom_mk, τ.map_trans, τ.map_trans, τ.toFun_symm]
  group

/-- **Every local system is that of a representation**: invertible transition matrices with the
cocycle property are, up to an isomorphism, those of a representation of the fundamental group. -/
theorem exists_representation (T : TriangulationB X) (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hu : ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → IsUnit (g s s'))
    (hg : ∀ s ∈ faces T, ∀ s' ∈ faces T, ∀ s'' ∈ faces T, s ⊆ s' → s' ⊆ s'' →
      g s' s'' * g s s' = g s s'') :
    ∃ (ρ : FundamentalGroup X x₀ →* GL (Fin r) ℝ)
      (P : Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      (∀ s, IsUnit (P s)) ∧ ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' →
        P s' * g s s' = twistRepresentation T ρ γ s s' * P s := by
  classical
  -- the transposed transition matrices as units
  let V (s s' : Finset (Fin T.numVertices)) : GL (Fin r) ℝ :=
    if h : IsUnit (g s s')ᵀ then h.unit else 1
  have hV {s s'} (hs : s ∈ faces T) (hs' : s' ∈ faces T) (h : s ⊆ s') :
      (V s s' : Matrix (Fin r) (Fin r) ℝ) = (g s s')ᵀ := by
    have h' : IsUnit (g s s')ᵀ := (isUnit_transpose _).2 (hu s hs s' hs' h)
    simp only [V, dif_pos h']
    rfl
  have hVV {s s' s''} (hs : s ∈ faces T) (hs' : s' ∈ faces T) (hs'' : s'' ∈ faces T) (h : s ⊆ s')
      (h' : s' ⊆ s'') : V s s' * V s' s'' = V s s'' :=
    Units.ext <| by
      rw [Units.val_mul, hV hs hs' h, hV hs' hs'' h', hV hs hs'' (h.trans h'), ← transpose_mul,
        hg s hs s' hs' s'' hs'' h h']
  have hv (a) : {a} ∈ faces T := mem_faces.2 (T.singleton_mem a)
  -- the transport along an edge
  let f (p : Fin T.numVertices × Fin T.numVertices) : GL (Fin r) ℝ :=
    if {p.1, p.2} ∈ faces T then V {p.1} {p.1, p.2} * (V {p.2} {p.1, p.2})⁻¹ else 1
  have hf {s a b} (hs : s ∈ faces T) (ha : a ∈ s) (hb : b ∈ s) :
      f (a, b) = V {a} s * (V {b} s)⁻¹ := by
    have hsub : {a, b} ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
    have he : {a, b} ∈ faces T :=
      mem_faces.2 (T.down_closed s (mem_faces.1 hs) _ hsub (Finset.insert_nonempty ..))
    simp only [f, if_pos he]
    rw [← hVV (hv a) he hs (by simp) hsub, ← hVV (hv b) he hs (by simp) hsub]
    group
  let φ : Presentation T.complex →* GL (Fin r) ℝ := PresentedGroup.toGroup (f := f) <| by
    rintro _ (⟨i, j, rfl, hno⟩ | ⟨i, j, k, rfl, s, hs, hi, hj, hk⟩)
    · rw [FreeGroup.lift_apply_of]
      exact if_neg fun h => hno ⟨_, mem_faces.1 h, by simp, by simp⟩
    · have hs := mem_faces.2 hs
      rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, hf hs hi hj, hf hs hj hk, hf hs hi hk]
      group
  let τ : PathTransport X (GL (Fin r) ℝ) :=
    { toFun := fun p => φ ((edgeTransport T.complex).toFun (p.map T.toHomeomorph.symm.continuous))
      map_trans := fun p q => by rw [Path.map_trans, PathTransport.map_trans, map_mul]
      map_homotopic := fun h => congrArg φ ((edgeTransport T.complex).map_homotopic (h.map
        ⟨_, T.toHomeomorph.symm.continuous⟩)) }
  have hτ {a b} (h : {a, b} ∈ T.complex.faces) : τ.toFun (T.edgePath h) = f (a, b) :=
    (congrArg φ ((toFun_comap_map _ T.toHomeomorph _).trans
      (edgeTransport_linePath _ h (by simp) (by simp) _))).trans (PresentedGroup.toGroup.of _)
  choose p hp using fun x => Path.Homotopic.Quotient.mk_surjective (γ x)
  have hloop {s a b} (hs : s ∈ faces T) (ha : a ∈ s) (hb : b ∈ s) :
      τ.holonomyHom x₀ (T.edgeLoop γ a b) =
        τ.toFun (p (T.vertex b)) * f (b, a) * (τ.toFun (p (T.vertex a)))⁻¹ := by
    rw [holonomyHom_edgeLoop τ T hp (T.down_closed s (mem_faces.1 hs) _
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (Finset.insert_nonempty ..)),
      hτ, hf hs ha hb, hf hs hb ha, _root_.mul_inv_rev, inv_inv]
  -- the isomorphism
  let B (s : Finset (Fin T.numVertices)) : GL (Fin r) ℝ :=
    if h : s.Nonempty then τ.toFun (p (T.vertex (s.min' h))) * V {s.min' h} s else 1
  refine ⟨τ.holonomyHom x₀, fun s => ((B s)⁻¹ : GL (Fin r) ℝ).1ᵀ,
    fun s => (isUnit_transpose _).2 (Units.isUnit _), fun s hs s' hs' h => ?_⟩
  have hne := T.nonempty_of_mem s (mem_faces.1 hs)
  have hne' := T.nonempty_of_mem s' (mem_faces.1 hs')
  have hB : V s s' * (B s')⁻¹ =
      (B s)⁻¹ * τ.holonomyHom x₀ (T.edgeLoop γ (s'.min' hne') (s.min' hne)) := by
    have hm := s.min'_mem hne
    rw [hloop hs' (s'.min'_mem hne') (h hm), hf hs' (h hm) (s'.min'_mem hne')]
    simp only [B, dif_pos hne, dif_pos hne']
    rw [← hVV (hv _) hs hs' (Finset.singleton_subset_iff.2 hm) h]
    group
  rw [← transpose_transpose (g s s'), ← hV hs hs' h, ← transpose_mul, ← Units.val_mul, hB,
    Units.val_mul, transpose_mul, twistRepresentation, dif_pos ⟨hne, hne'⟩]

/-- An isomorphism of local systems intertwines the coboundaries. -/
theorem frameChange_mul_coboundary {N : ℕ} {F : Finset (Finset (Fin N))}
    {g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
    {P : Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
    (h : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → P s' * g s s' = g' s s' * P s) (p q : ℕ) :
    frameChange F P p * coboundary F g p q = coboundary F g' p q * frameChange F P q := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have h1 : (frameChange F P p * coboundary F g p q) (a, i) (b, j) =
      ∑ k, P a.1 i k * coboundary F g p q (a, k) (b, j) := by
    simp [Matrix.mul_apply, frameChange, Fintype.sum_prod_type]
  have h2 : (coboundary F g' p q * frameChange F P q) (a, i) (b, j) =
      ∑ k, coboundary F g' p q (a, i) (b, k) * P b.1 k j := by
    simp [Matrix.mul_apply, frameChange, Fintype.sum_prod_type]
  rw [h1, h2]
  simp only [coboundary, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hb
  · have h3 := congrFun (congrFun (h b.1 b.2.1 a.1 a.2.1 (hb ▸ Finset.erase_subset _ _)) i) j
    simp only [Matrix.mul_apply] at h3
    simp only [mul_left_comm (P a.1 i _), mul_assoc, ← Finset.mul_sum, h3]
  · simp

/-- The chains of isomorphic local systems: the frames at the faces are changed by the matrices of
the isomorphism. -/
noncomputable def frameIso {N : ℕ} {F : Finset (Finset (Fin N))}
    {g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
    {P : Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ} (hP : ∀ s, IsUnit (P s))
    (h : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → P s' * g s s' = g' s s' * P s) (hd) (hd') :
    chainComplex F g' hd' ≅ chainComplex F g hd := by
  have hu (q) : IsUnit (frameChange F P q)ᵀ := by
    refine (isUnit_transpose _).2 (isUnit_iff_exists_inv.2 ⟨frameChange F (fun s => (P s)⁻¹) q, ?_⟩)
    ext ⟨a, i⟩ ⟨b, j⟩
    have hs := congrFun (congrFun (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hP a.1))) i) j
    by_cases hab : a = b
    · subst hab
      simpa [Matrix.mul_apply, frameChange, Fintype.sum_prod_type, one_apply] using hs
    · simp [Matrix.mul_apply, frameChange, Fintype.sum_prod_type, hab]
  let e (q) : (Face F q × Fin r → ℝ) ≃ₗ[ℝ] (Face F q × Fin r → ℝ) :=
    .ofBijective (mulVecLin (frameChange F P q)ᵀ)
      ⟨mulVec_injective_iff_isUnit.2 (hu q), mulVec_surjective_iff_isUnit.2 (hu q)⟩
  refine HomologicalComplex.Hom.isoOfComponents (fun q => (e q).toModuleIso) ?_
  rintro _ q rfl
  ext x
  have key (y : Face F (q + 1) × Fin r → ℝ) : (coboundary F g (q + 1) q)ᵀ *ᵥ
      ((frameChange F P (q + 1))ᵀ *ᵥ y) =
        (frameChange F P q)ᵀ *ᵥ ((coboundary F g' (q + 1) q)ᵀ *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← transpose_mul,
      frameChange_mul_coboundary h]
  have h1 := Torsion.matrixComplex_d_apply (ι := fun q => Face F q × Fin r)
    (fun q => (coboundary F g (q + 1) q)ᵀ) (fun q => by rw [← transpose_mul, hd, transpose_zero]) q
    ((frameChange F P (q + 1))ᵀ *ᵥ x)
  have h2 := Torsion.matrixComplex_d_apply (ι := fun q => Face F q × Fin r)
    (fun q => (coboundary F g' (q + 1) q)ᵀ)
    (fun q => by rw [← transpose_mul, hd', transpose_zero]) q x
  exact h1.trans ((key x).trans (congrArg ((frameChange F P q)ᵀ *ᵥ ·) h2).symm)

/-- **The chain complexes agree** for the transition matrices of a representation. -/
noncomputable def chainComplexIso (T : TriangulationB X) (ρ : FundamentalGroup X x₀ →* GL (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    chainComplex (faces T) (twistRepresentation T ρ γ)
      (coboundary_mul_coboundary_twistRepresentation T ρ γ) ≅ T.twistedChainComplex ρ γ :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (chainEquivTwisted T ρ γ i).toModuleIso) <| by
    rintro _ i rfl
    ext x
    exact (chainEquivTwisted_d T ρ γ i x).symm

/-- **The chain complexes agree**: the chains with coefficients in a local system are the official
twisted chains of a representation of the fundamental group.  The isomorphism only changes the
frames at the faces, by invertible matrices. -/
theorem exists_iso_twistedChainComplex (T : TriangulationB X)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hu : ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → IsUnit (g s s'))
    (hg : ∀ s ∈ faces T, ∀ s' ∈ faces T, ∀ s'' ∈ faces T, s ⊆ s' → s' ⊆ s'' →
      g s' s'' * g s s' = g s s'') (hd) :
    ∃ (ρ : FundamentalGroup X x₀ →* GL (Fin r) ℝ)
      (P : Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
      (e : T.twistedChainComplex ρ γ ≅ chainComplex (faces T) g hd), (∀ s, IsUnit (P s)) ∧
        ∀ (q : ℕ) (x : Face (faces T) q × Fin r → ℝ),
          e.hom.f q ((chainComplexIso T ρ γ).hom.f q x) = (frameChange (faces T) P q)ᵀ *ᵥ x := by
  obtain ⟨ρ, P, hP, h⟩ := exists_representation T γ hu hg
  let e := frameIso hP h hd (coboundary_mul_coboundary_twistRepresentation T ρ γ)
  exact ⟨ρ, P, (chainComplexIso T ρ γ).symm ≪≫ e, hP, fun q x => congrArg (e.hom.f q)
    (CategoryTheory.ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (chainComplexIso T ρ γ).hom_inv_id q) x)⟩

end Published2.Links.Gauge
