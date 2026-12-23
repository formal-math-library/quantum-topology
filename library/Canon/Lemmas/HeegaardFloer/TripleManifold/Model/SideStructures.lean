/-
The almost complex structures of the four-manifold of a triple for different fields of the
handlebodies.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Structures

/-!
# Comparing the almost complex structures of a triple

Vector fields of the three handlebodies of a Heegaard triple without zeros give an almost complex
structure of the four-manifold.  At a point of a handlebody it depends only on the vector there, and
deep in the handlebodies this vector is a positive normal of the complex tangencies.

## Main result

* `FloerAnalysis.TripleManifold.IsGluing.exists_side_structures`: the almost complex structures.
-/

open Set Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3 FloerTheory.NegativeDefinite.SpinC

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {V : Fin 3 → Type}
  [∀ i, TopologicalSpace (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  {k : ∀ i, S × ℝ → V i} [∀ i, IsManifold (𝓡 3) ∞ (V i)] {φ φ' : SideFields V}
  {T η : ℂ → ℂ} {ρ : ℂ → unitInterval} {τ : ℂ → ℝ}
  {X : Type} [TopologicalSpace X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- At a point of a handlebody the field of the four-manifold depends only on the vector there. -/
theorem IsFieldOf.congr_of_side_eq (h : IsGluing k j f) (hki : ∀ i, Injective (k i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hP : IsPlanarFrame T η ρ τ) (hφ : IsSideFamily k fun _ => φ) (hφ' : IsSideFamily k fun _ => φ')
    {w w' : ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (hw : IsFieldOf k j f (φ.planar k η ρ τ) (fun i y => (0, φ.side i y.1 y.2)) w)
    (hw' : IsFieldOf k j f (φ'.planar k η ρ τ) (fun i y => (0, φ'.side i y.1 y.2)) w')
    {i : Fin 3} {r : unitInterval} (hr : i = 0 ∨ i = 1 ∧ r = 1 ∨ i = 2 ∧ r = 0) {y : V i}
    (hy : y ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ) (he : φ.side i r y = φ'.side i r y) :
    w (j i (r, y)) = w' (j i (r, y)) := by
  by_cases hyk : y ∈ range (k i)
  · obtain ⟨⟨p, t⟩, rfl⟩ := hyk
    have ht : t ≤ 0 := (mem_compl_image_Ioi_iff (hki i) _ _).1 hy
    obtain ⟨Z, A, h1, h2⟩ := hφ.mfderiv_side hk hP 0 p (i := i) (r := r) (.inr ⟨ht, hr⟩)
    obtain ⟨Z', A', h1', h2'⟩ := hφ'.mfderiv_side hk hP 0 p (i := i) (r := r) (.inr ⟨ht, hr⟩)
    have h3 : j i (r, k i (p, t)) = f (toPlane i (r, p, t)) := h.apply_end i (r, p, t)
    have h4 := toPlane_mem_offCorners i (r, p, t)
    have h5 : (Z, cornerSign i * A) = (Z', cornerSign i * A') :=
      (isInvertible_mfderiv_end (hk i) (p, t)).injective (h2.trans (he.trans h2'.symm))
    obtain rfl : Z = Z' := congrArg Prod.fst h5
    obtain rfl : A = A' := mul_left_cancel₀ (cornerSign_ne_zero i) (congrArg Prod.snd h5)
    rw [h3, hw.apply_planar _ h4, hw'.apply_planar _ h4, h1, h1']
  · have hy' : y ∈ deepPart (k i) := fun h => hyk (image_subset_range _ _ h)
    rw [hw.apply_deep i (r, y) hy', hw'.apply_deep i (r, y) hy', he]

variable [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- Deep in a handlebody its field is a positive normal of the complex tangencies. -/
theorem IsFieldOf.isPositiveNormalAt_deep {v v' : ∀ x : X, TangentSpace (𝓡∂ 4) x}
    {α α' : ∀ q : ℂ × S, TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q}
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hv : IsFieldOf k j f α (fun i y => (cornerSign i • (1 : TangentSpace (𝓡∂ 1) y.1), 0)) v)
    (hv' : IsFieldOf k j f α' (fun i y => (0, φ.side i y.1 y.2)) v')
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : ∀ x, (∀ y, J x (J x y) = -y) ∧ InducesOrientationAt oX x (J x))
    (hJv : ∀ x, J x (v x) = v' x) {i : Fin 3} {r : unitInterval}
    {o : Manifold.Orientation (𝓡 3) (V i)} {y : V i}
    (hn : ∀ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y →
        ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (j i (r, y))),
          B 0 = cornerSign i • mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) (r, y)
            ((1 : TangentSpace (𝓡∂ 1) r), (0 : TangentSpace (𝓡 3) y)) ∧
          (∀ i' : Fin 3, B i'.succ = mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j i (r, y)) y (b i')) ∧
          (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
            oX.toFun (j i (r, y)))
    (hy : y ∈ deepPart (k i)) :
    IsPositiveNormalAt o (fun y => j i (r, y)) J y (φ.side i r y) := by
  refine isPositiveNormalAt_of_plane (α := 1) (β := 0) (γ := 0) (δ := 1) (hJ _).1 (hJ _).2 hn
    (hJv _) ?_ ?_ (by norm_num)
  · rw [one_smul, zero_smul, add_zero, hv.apply_deep i (r, y) hy]
    exact (map_smul _ _ _).symm.trans
      (congrArg _ (Prod.ext rfl (smul_zero (cornerSign i) : _ • (0 : TangentSpace (𝓡 3) y) = 0)))
  · rw [zero_smul, one_smul, zero_add]
    refine Eq.trans ?_ (hv'.apply_deep i (r, y) hy).symm
    exact (mfderiv_comp_apply (I' := (𝓡∂ 1).prod (𝓡 3)) y
      ((hj i).contMDiff.mdifferentiable (by simp) (r, y))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) _).trans
        (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (r, y) =>
          mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) (r, y) (L (φ.side i r y)))
            mfderiv_prod_right)

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space X] [CompactSpace X]
  [CompactSpace S] [∀ i, T2Space (V i)] {d : ℕ} {g : Fin 3 → Fin d → Circle → S}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)}

/-- **The almost complex structures of a triple.**  At a point of the first handlebody, or of an end
of the second and the third one, the structure depends only on the vector there.  Deep in the second
and the third handlebody this vector is a positive normal of the complex tangencies. -/
theorem IsGluing.exists_side_structures (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hjo : ∀ i, ((Manifold.Orientation.icc 0 1).prod (oV i)).Preserves oX (j i))
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i)) :
    ∃ P : {φ : SideFields V // IsSideFamily k fun _ => φ} → AlmostComplexPair oX,
      ∀ φ, (P φ).punctures = ∅ ∧
        (∀ φ' i r, (i = 0 ∨ i = 1 ∧ r = 1 ∨ i = 2 ∧ r = 0) → ∀ y ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ,
          φ.1.side i r y = φ'.1.side i r y → (P φ).J (j i (r, y)) = (P φ').J (j i (r, y))) ∧
        (∀ y ∈ deepPart (k 1),
          IsPositiveNormalAt (-oV 1) (fun y => j 1 (1, y)) (P φ).J y (φ.1.snd y)) ∧
        ∀ y ∈ deepPart (k 2),
          IsPositiveNormalAt (-oV 2) (fun y => j 2 (0, y)) (P φ).J y (φ.1.trd y) := by
  obtain ⟨T, η, ρ, τ, hP⟩ := exists_isPlanarFrame
  have hki (i) := (hV i).injective
  have hk (i) := (hV i).isLocalDiffeomorph
  have hkc (i) : IsOpen (deepPart (k i)) := ((hV i).isClosed_image_Ici _).isOpen_compl
  obtain ⟨v, hv⟩ := h.exists_isFieldOf_transverse hki (fun i => (hj i).contMDiff)
    (fun i => (hk i).contMDiff) hP
  choose v' hv' using fun φ : {φ : SideFields V // IsSideFamily k fun _ => φ} =>
    h.exists_isFieldOf_side hki (fun i => (hj i).contMDiff) hk hP φ.2 0
  obtain ⟨m⟩ : Nonempty (Metric4 X) := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
  let F (φ : {φ : SideFields V // IsSideFamily k fun _ => φ}) : IndependentFields X :=
    { points := ∅
      isInterior := by simp
      fst := v
      snd := v' φ
      continuousOn_fst := (IsFieldOf.continuous_transverse h (fun i => (hj i).contMDiff)
        (fun i => (hk i).contMDiff) (fun i => (hV i).isOpenEmbedding) hkc hP hv).continuousOn
      continuousOn_snd := ((IsFieldOf.continuous_side h hki (fun i => (hj i).contMDiff) hk hkc hP
        φ.2 fun _ => hv' φ).comp (f := fun x => ((0 : unitInterval), x)) (by fun_prop)).continuousOn
      independent := fun x _ =>
        IsFieldOf.linearIndependent (s := 0) h hki hj hk hP φ.2 hv (hv' φ) x }
  have hJ (φ) (x : X) :
      (∀ y, (pairOfFields oX m (F φ)).J x ((pairOfFields oX m (F φ)).J x y) = -y) ∧
      InducesOrientationAt oX x ((pairOfFields oX m (F φ)).J x) :=
    (pairOfFields oX m (F φ)).isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x (by
      simp [pairOfFields, F])
  have hJv (φ) (x : X) : (pairOfFields oX m (F φ)).J x (v x) = v' φ x :=
    pairOfFields_J_fst (F := F φ) (by simp [F])
  refine ⟨fun φ => pairOfFields oX m (F φ), fun φ => ⟨rfl, fun φ' i r hr y hy he => ?_,
    fun y hy => ?_, fun y hy => ?_⟩⟩
  · rw [pairOfFields_J (by simp [F]), pairOfFields_J (by simp [F])]
    exact congrArg (fieldsStructure oX m _ (v _))
      (IsFieldOf.congr_of_side_eq h hki hk hP φ.2 φ'.2 (hv' φ) (hv' φ') hr hy he)
  · refine IsFieldOf.isPositiveNormalAt_deep (i := 1) (r := 1) hj hv (hv' φ) (hJ φ) (hJv φ)
      (fun b hb => ?_) hy
    obtain ⟨B, hB, hB'⟩ := Manifold.Orientation.exists_basis_icc_neg (hjo 1 (1, y))
      ((hj 1).contMDiff.mdifferentiable (by simp) (1, y)) hb
    exact ⟨B, hB.trans (neg_one_smul ℝ _).symm, hB'⟩
  · refine IsFieldOf.isPositiveNormalAt_deep (i := 2) (r := 0) hj hv (hv' φ) (hJ φ) (hJv φ)
      (fun b hb => ?_) hy
    obtain ⟨B, hB, hB'⟩ := Manifold.Orientation.exists_basis_icc_neg (hjo 2 (0, y))
      ((hj 2).contMDiff.mdifferentiable (by simp) (0, y)) hb
    exact ⟨B, hB.trans (neg_one_smul ℝ _).symm, hB'⟩

end FloerAnalysis.TripleManifold
