/-
A standard stabilising diagram as a stabilisation of the diagram of genus zero.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.SphereFilling
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingSmooth
import Canon.Trisection.Moves

/-!
# Stabilising the diagram of genus zero

The connected sum of the diagram of genus zero and a standard stabilising diagram is the latter,
as the sphere without a disc fills the hole of the other summand.

## Main results

* `HandleCalculus.DiagramModels.isStabilisation_sphereDiagram`.
* `HandleCalculus.DiagramModels.exists_isOpen_disjoint_stabilisingCurve`: room for the disc.
-/

open Set Metric Function Surface Trisection
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus.DiagramModels

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A disc chart in a given open part of a surface. -/
theorem exists_planeChart (S : Manifold.OrientedManifold.{0} (𝓡 2)) {U : Set S.carrier}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ d : ℂ → S.carrier, Topology.IsOpenEmbedding d ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d ∧ range d ⊆ U := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i, hi, hinj, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hi.contMDiff.continuous) 0 hx₀
  set L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (i ∘ φ ∘ L) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 2) S.carrier
      (IsLocalDiffeomorphAt.comp (𝓡 2) _ (L.toDiffeomorph.isLocalDiffeomorph x)
        ((Manifold.partialDiffeomorphUnivBall 0 hr).isLocalDiffeomorphAt _ _ _
          (by simp [Manifold.partialDiffeomorphUnivBall]))) (hi _)
  refine ⟨_, hd.isLocalHomeomorph.isOpenEmbedding_of_injective fun x y h =>
    L.injective (φ.injOn (by simp [φ]) (by simp [φ]) (hinj h)), hd, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine hball ?_
  have := φ.map_source (x := L x) (by simp [φ])
  rwa [OpenPartialHomeomorph.univBall_target 0 hr] at this

/-- A standard stabilising diagram with room for a disc off its curves is a stabilisation of the
diagram of genus zero. -/
theorem isStabilisation_sphereDiagram {T₀ : Diagram} (h : IsStandardStabilising T₀)
    {U : Set T₀.surface.carrier} (hU : IsOpen U) (hne : U.Nonempty)
    (hdisj : ∀ c, Disjoint U (T₀.system c)) :
    IsStabilisation SphereDiagram.diagram T₀ := by
  obtain ⟨d, hd, hd', hrange⟩ := exists_planeChart T₀.surface hU hne
  obtain ⟨e, e₀, f, he, he', he₀, he₀', hball, hf, hor, hinj, hcov, hglue, hov⟩ :=
    exists_sphere_filling T₀.surface hd hd'
  have hempty : ∀ c, SphereDiagram.diagram.system c = ∅ := fun c =>
    iUnion_eq_empty.2 fun i => i.elim0
  refine ⟨T₀, e, e₀, f, id, h, he, he', he₀, he₀', fun c => ?_, fun c => ?_, hf,
    fun x => (Diffeomorph.refl (𝓡 2) T₀.surface.carrier ∞).isLocalDiffeomorph x.1, hor,
    fun x _ => Manifold.Orientation.preservesAt_id _ x, hinj, injective_id.injOn, ?_, hglue,
    fun x hx y hy hxy => ?_, fun c => ?_⟩
  · exact hempty c ▸ disjoint_empty _
  · rw [hball]
    exact ((hdisj c).mono_left hrange).mono_left (image_subset_range _ _)
  · rw [image_id, eq_univ_iff_forall]
    exact fun y => or_iff_not_imp_right.2 fun hy => hcov (not_not.1 hy)
  · obtain ⟨z, h1, h2, h3, h4⟩ := hov x hx (hxy ▸ hy)
    exact ⟨z, h1, h2, h3, h4.trans hxy⟩
  · refine (image_id _).symm.trans (union_eq_self_of_subset_left ?_).symm
    rintro _ ⟨x, hx, -⟩
    exact ((hempty c).subset hx).elim

/-- There is room for a disc on the standard surface off the stabilising curves. -/
theorem exists_isOpen_disjoint_stabilisingCurve :
    ∃ U : Set (standard 3), IsOpen U ∧ U.Nonempty ∧
      ∀ c b, Disjoint U (range (stabilisingCurve c b)) := by
  have hc : ∀ i, Continuous fun q : standard 3 => (q : E3) i := fun i => by fun_prop
  refine ⟨{q | (q : E3) 1 < 0} ∩ {q | 0 < (q : E3) 2},
    (isOpen_lt (hc 1) continuous_const).inter (isOpen_lt continuous_const (hc 2)),
    ?_, fun c b => disjoint_left.2 ?_⟩
  · set P := (1 - (0 : ℝ) ^ 2 - (-(1 / 2 : ℝ)) ^ 2) * ∏ j : Fin 3,
      (((0 : ℝ) - holeCentre 3 j) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 - holeRadius 3 ^ 2) with hP
    have hP0 : 0 < P := mul_pos (by norm_num) (Finset.prod_pos fun j _ => by
      have := sq_nonneg ((0 : ℝ) - holeCentre 3 j)
      norm_num [holeRadius]
      linarith)
    refine ⟨⟨!₂[0, -(1 / 2), √P], ?_⟩, by norm_num, by simp [hP0]⟩
    rw [mem_standard_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact (Real.sq_sqrt hP0.le).trans hP
  · rintro _ hq ⟨u, rfl⟩
    obtain ⟨h1, h2⟩ := hq
    rcases stabilisingCurve_cases c b with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h1 h2
    · simp [holeLoop, holeParam] at h2
    all_goals
      simp [chordLoop, chordParam] at h1
      linarith [(chordY_mem b (-1) u).1, (chordY_mem b 1 u).1, chordLow_pos (-1), chordLow_pos 1]

end HandleCalculus.DiagramModels

end
