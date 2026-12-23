import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Lemmas.Links2.Proofs.Knot.CircleTubes

/-!
# Seifert-framed solid tori and zero-framed tubes

`Canon.IsSeifertFramed τ` is said of an embedded solid torus `τ : S¹ × D² → X`: its longitude
`z ↦ τ (z, 1)` is null-homologous in the complement of the core.  `Knot.Tube.IsZeroFramed T` is
said of a smooth tubular neighbourhood `T` of a link in a 3-manifold.  The two agree: a tube is
zero-framed exactly when each of its closed solid tori is Seifert framed, and every solid torus
that is the closed unit tube of a smooth embedding of `S¹ × ℂ` in a Hausdorff 3-manifold is such a
solid torus of a tube of a knot.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.SeifertFramed

/-- Loops with the same points in the complements of equal sets have trivial homology class
together. -/
theorem abelianization_compl_eq_one_congr {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : A = B) {x : ↥Aᶜ} {y : ↥Bᶜ} (γ : Path x x) (δ : Path y y) (hγ : ∀ s, (γ s : X) = δ s) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = 1 := by
  subst h
  exact Knot.abelianization_fromPath_eq_one_congr γ δ fun s => Subtype.ext (hγ s)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

section Tube

variable [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The closed solid torus of the `i`-th component of a tube is a tube. -/
theorem isTube_closedUnitTube (T : Knot.Tube L) (i : Fin n) :
    Canon.IsTube (Canon.closedUnitTube (T.circleTube i)) :=
  ⟨T.circleTube i, T.isOpenEmbedding_circleTube i, fun _ => rfl⟩

/-- The `i`-th closed solid torus of a tube is Seifert framed exactly when the parallel of that
component is null-homologous in the complement of the component. -/
theorem isSeifertFramed_iff_parallelHomology (T : Knot.Tube L) (i : Fin n) :
    Canon.IsSeifertFramed (Canon.closedUnitTube (T.circleTube i)) ↔ T.parallelHomology i = 1 := by
  have key : ∀ hτ : Canon.IsTube (Canon.closedUnitTube (T.circleTube i)),
      Canon.IsNullHomologousCurve hτ.longitudeLoop ↔ T.parallelHomology i = 1 := fun hτ =>
    abelianization_compl_eq_one_congr (T.range_circleTube_core i)
      (Canon.circlePath.map hτ.longitudeLoop.continuous) (T.parallelLoop i)
      fun s => T.circleTube_exp i _ _
  exact ⟨fun ⟨hτ, h⟩ => (key hτ).1 h,
    fun h => ⟨isTube_closedUnitTube T i, (key _).2 h⟩⟩

/-- The official `Knot.Tube.IsZeroFramed` agrees with the `Canon.IsSeifertFramed` of the proofs,
for every tube of a link in a 3-manifold: the tube is zero-framed exactly when all its closed solid
tori are Seifert framed. -/
theorem isZeroFramed_iff_isSeifertFramed (T : Knot.Tube L) :
    T.IsZeroFramed ↔ ∀ i, Canon.IsSeifertFramed (Canon.closedUnitTube (T.circleTube i)) :=
  forall_congr' fun i => (isSeifertFramed_iff_parallelHomology T i).symm

end Tube

/-- The `Canon.IsSeifertFramed` of the proofs agrees with the official `Knot.Tube.IsZeroFramed`, for
every solid torus `τ` in a Hausdorff 3-manifold that is the closed unit tube of a smooth embedding
`f` of `S¹ × ℂ`: there is a tube of a knot with closed solid torus `τ`, and `τ` is Seifert framed
exactly when that tube is zero-framed. -/
theorem isSeifertFramed_iff_isZeroFramed [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {f : Circle × ℂ → M} (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hi : Function.Injective f) {τ : Canon.SolidTorus → M} (hτ : τ = Canon.closedUnitTube f) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K),
      τ = Canon.closedUnitTube (T.circleTube 0) ∧ (Canon.IsSeifertFramed τ ↔ T.IsZeroFramed) := by
  have hF : CircleTubes.IsSmoothTubeFamily (fun _ : Fin 1 => f) :=
    ⟨fun _ => hf, fun _ => hi, fun h => absurd (Subsingleton.elim _ _) h⟩
  have h : τ = Canon.closedUnitTube (hF.tube.circleTube 0) := by rw [hF.circleTube_tube, hτ]
  refine ⟨hF.coreLink, hF.tube, h, ?_⟩
  rw [isZeroFramed_iff_isSeifertFramed, Fin.forall_fin_one, h]

end Published2.Links.SeifertFramed
