/-
The map between two slices which contain the same place.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.OrientedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.OverManifold
import Canon.Lemmas.FurtherProofs.Orbifold.LocalInverse
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host

/-!
# The map between two hosts

Two manifolds which contain the place of the changes of a crossing are mapped to each other near
this place.

## Main results

* `FurtherProofs.SingularCube.IsHost.isLocalDiffeomorph_tongue`: the coordinates of the tongue.
* `FurtherProofs.SingularCube.IsHost.exists_isPositive`: the map of the manifolds, which keeps the
  orientation.
* `FurtherProofs.SingularCube.IsHost.exists_orbifoldMap`: the map of the orbifolds, where the
  links are the same.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [SigmaCompactSpace Y']
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace (𝓡 3) X'] {T' : MetricFrame (𝓡 3) X' 3}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {S' : InstantonKnot.MetricFrame (𝓡 3) Y' 3}
  {C : ConeStructure (𝓡 3) Y} {C' : ConeStructure (𝓡 3) Y'} {q : X ≃ₜ Y} {q' : X' ≃ₜ Y'}
  {ε m : ℝ} {Ψ : Circle × ℂ → Y} {Ψ' : Circle × ℂ → Y'}

/-- The place is oriented. -/
theorem IsHost.exists_preserves_tonguePoint (h : IsHost F S C q ε m Ψ) :
    ∃ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      (Orientation.euclidean 3).Preserves o (tonguePoint 1) := by
  obtain ⟨o, -, ho⟩ := h.exists_orientation
  have h1 (x : Circle × ℂ) : Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ x) :=
    ((h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact ⟨o.comap Ψ (h.isLocalDiffeomorph.contMDiff.of_le (by simp)) h1, fun p =>
    (Orientation.preserves_comap o Ψ _ h1 _).of_comp_left (ho p)
      (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (contMDiff_tonguePoint.mdifferentiable (by simp) p)⟩

/-- The coordinates of the tongue. -/
theorem IsHost.isLocalDiffeomorph_tonguePoint (hε : ε ≠ 0) (h : IsHost F S C q ε m Ψ) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (tonguePoint ε) := by
  obtain ⟨o, ho⟩ := h.exists_preserves_tonguePoint
  let r := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 3))
    (Units.mk0 ε hε)).toDiffeomorph
  rw [show tonguePoint ε = tonguePoint 1 ∘ r from funext fun p => (tonguePoint_smul ε p).symm]
  exact fun p => (r.isLocalDiffeomorph p).comp _ _ (ho.isLocalDiffeomorph contMDiff_tonguePoint _)

theorem IsHost.isLocalDiffeomorph_tongue (hε : ε ≠ 0) (h : IsHost F S C q ε m Ψ) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ fun p => Ψ (tonguePoint ε p) :=
  fun p => (h.isLocalDiffeomorph_tonguePoint hε p).comp _ _ (h.isLocalDiffeomorph _)

/-- The coordinates of the place keep the orientation. -/
theorem IsHost.exists_preserves (h : IsHost F S C q ε m Ψ)
    {o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    (ho : (Orientation.euclidean 3).Preserves o (tonguePoint 1)) :
    ∃ o' : Manifold.Orientation (𝓡 3) Y, S.IsOriented o' ∧ o.Preserves o' Ψ := by
  obtain ⟨o', hS, ho'⟩ := h.exists_orientation
  have h1 := (ho 0).of_comp_right (ho' 0) (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
    (contMDiff_tonguePoint.mdifferentiable (by simp) 0)
  exact ⟨o', hS, fun x => h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun x _ => h.isLocalDiffeomorph x) (mem_univ _) (mem_univ x)⟩

/-- **The map between two hosts** keeps the orientation. -/
theorem IsHost.exists_isPositive (h : IsHost F S C q ε m Ψ) (h' : IsHost F' S' C' q' ε m Ψ') :
    ∃ ψ : OpenPartialHomeomorph Y Y', ψ.source = range Ψ ∧ (∀ x, ψ (Ψ x) = Ψ' x) ∧
      S.IsPositive S' ψ := by
  let φ := (h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    h.injective).toOpenPartialHomeomorph
  let φ' := (h'.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    h'.injective).toOpenPartialHomeomorph
  have hψ (x) : (φ.symm.trans φ') (Ψ x) = Ψ' x := congrArg Ψ' (φ.left_inv (mem_univ x))
  have hs : (φ.symm.trans φ').source = range Ψ := by
    simp [φ, φ']
  obtain ⟨o, ho⟩ := h.exists_preserves_tonguePoint
  obtain ⟨o₁, hS, h1⟩ := h.exists_preserves ho
  obtain ⟨o₂, hS', h2⟩ := h'.exists_preserves ho
  have hφ : ContMDiffOn (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ => h.isLocalDiffeomorph x
  have hφ' : ContMDiffOn (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ φ'.symm φ'.target :=
    contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ => h'.isLocalDiffeomorph x
  have h3 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (φ.symm.trans φ') (φ.symm.trans φ').source :=
    h'.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (hφ.mono inter_subset_left)
  refine ⟨φ.symm.trans φ', hs, hψ, hS.isPositive hS' h3
    (h.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (hφ'.mono inter_subset_left)) fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hs.le hy
  refine (h1 x).of_comp_right ((h2 x).congr_of_eventuallyEq (.of_forall fun x => (hψ x).symm))
    ((h3.contMDiffAt ((φ.symm.trans φ').open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    (h.isLocalDiffeomorph.mdifferentiable (by simp) x)

/-- **The map between two hosts** lifts to the orbifolds where the links are the same. -/
theorem IsHost.exists_orbifoldMap (h : IsHost F S C q ε m Ψ) (h' : IsHost F' S' C' q' ε m Ψ') :
    ∃ e : OpenPartialHomeomorph X X', T.IsPositive T' e ∧ (∀ x ∈ e.source, q x ∈ range Ψ) ∧
      (∀ x, e (q.symm (Ψ x)) = q'.symm (Ψ' x)) ∧
      (∀ x, OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) e (q.symm (Ψ x)) →
        q.symm (Ψ x) ∈ e.source) ∧
      ∀ x k l, Ψ x ∈ C.source k → Ψ' x ∈ C'.source l →
        IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (C.equation k ∘ Ψ) (C'.equation l ∘ Ψ') x →
          q.symm (Ψ x) ∈ e.source := by
  obtain ⟨ψ, hs, hψ, hS⟩ := h.exists_isPositive h'
  let e₀ : OpenPartialHomeomorph X X' :=
    q.toOpenPartialHomeomorph.trans (ψ.trans q'.symm.toOpenPartialHomeomorph)
  have hD : IsOpen {x | OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) e₀ x} :=
    isOpen_iff_mem_nhds.2 fun x hx => hx.eventually
  have hes (x : Circle × ℂ) : q.symm (Ψ x) ∈ e₀.source := by
    refine ⟨mem_univ _, ?_, mem_univ _⟩
    show q (q.symm (Ψ x)) ∈ ψ.source
    rw [q.apply_symm_apply, hs]
    exact mem_range_self x
  refine ⟨e₀.restrOpen _ hD, ?_, fun x hx => hs ▸ hx.1.2.1, fun x => ?_, fun x hx => ⟨hes x, hx⟩,
    fun x k l hk hl hx => ⟨hes x, ?_⟩⟩
  · exact MetricFrame.isPositive_of_map
      ((ConeStructure.contMDiff_comp_proj h.isLocalDiffeomorphAt).mdifferentiable (by simp))
      ((ConeStructure.contMDiff_comp_proj h'.isLocalDiffeomorphAt).mdifferentiable (by simp))
      (fun y => h.det_pos) (fun y => h'.det_pos) hS (fun x hx => ⟨hx.1.2.1,
        (q'.apply_symm_apply _).symm⟩) fun x hx => hx.2
  · show q'.symm (ψ (q (q.symm (Ψ x)))) = _
    rw [q.apply_symm_apply, hψ]
  · have hy : Ψ x ∈ ψ.source := hs ▸ mem_range_self x
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (Ψ x) :=
      ⟨⟨ψ.toPartialEquiv, ψ.open_source, ψ.open_target, hS.contMDiffOn, hS.contMDiffOn_symm⟩, hy,
        fun _ _ => rfl⟩
    have h2 : IsConformalAt (𝓡 3) (C'.equation l ∘ ψ) (C.equation k) (Ψ x) :=
      .of_comp (hx.symm.congr (.of_forall fun y => congrArg (C'.equation l) (hψ y)) .rfl)
        (h.isLocalDiffeomorph x)
    have h3 := ConeManifold.isLocalDiffeomorphAt h1 hk (hψ x ▸ hl) h2
    have h4 := OrbifoldSpace.IsLocalDiffeomorphAt.symm (q := show X' ≃ₜ ConeManifold C' from q')
      (h'.isLocalDiffeomorphAt (q'.symm (Ψ' x)))
    have h5 : (show X' ≃ₜ ConeManifold C' from q') (q'.symm (Ψ' x)) = ψ (Ψ x) :=
      (q'.apply_symm_apply _).trans (hψ x).symm
    have h6 := h3.comp (h5 ▸ h4)
    exact (h.isLocalDiffeomorphAt _).comp ((q.apply_symm_apply (Ψ x)).symm ▸ h6)

end FurtherProofs.SingularCube
