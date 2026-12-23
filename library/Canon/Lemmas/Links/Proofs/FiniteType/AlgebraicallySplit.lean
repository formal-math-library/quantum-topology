import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer

/-!
# Algebraically split links

The two notions of algebraically split link agree.  A link is given by periodic curves for
`Manifold3.IsAlgebraicallySplit` and by solid tori about its components for
`Canon.IsAlgebraicallySplit`; both ask that every component be null-homologous in the complement
of every other one.  The first notion also asks that the ambient manifold be an integral homology
sphere, which the second one leaves to its users.

## Main results

* `Published.Links.AlgebraicallySplit.isAlgebraicallySplit_iff`: the two notions agree.
* `Published.Links.AlgebraicallySplit.exists_link`: every framed link is met.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published.Links.AlgebraicallySplit

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {τ : Fin n → Circle × ℂ → M}

/-- The condition on the pairs of components is the same for the two notions. -/
theorem isAlgebraicallySplit_iff_linkingHomology (L : Knot.Link (𝓡 3) M n)
    (hτ : ∀ i t, τ i (Circle.exp t, 0) = L i t) :
    Canon.IsAlgebraicallySplit τ ↔
      ∀ (i j : Fin n) (h : i ≠ j), Manifold3.linkingHomology L h = 1 := by
  have hcore : ∀ i, Canon.coreCircle (τ i) = range (L i) := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨t, (hτ i t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨Circle.exp t, hτ i t⟩
  have hc : ∀ i, Continuous fun z : Circle => τ i (z, 0) := fun i =>
    (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective).continuous_iff.2
        ((L.contMDiff i).continuous.congr fun t => (hτ i t).symm)
  constructor
  · intro hs i j h
    obtain ⟨γ, hγ, hn⟩ := hs j i h.symm
    let ι : C(↥(Canon.coreCircle (τ i))ᶜ, ↥(range (L i))ᶜ) :=
      ⟨fun x => ⟨x, hcore i ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
    exact (Knot.abelianization_fromPath_eq_one_congr
      (Canon.circlePath.map (ι.comp γ).continuous) (Manifold3.componentLoop L h) fun s =>
        Subtype.ext ((hγ _).trans (hτ j _))).1 (hn.comp ι)
  · intro hL i j h
    have hne : ∀ z, τ i (z, 0) ∈ (range (L j))ᶜ := fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hτ i t]
      exact Manifold3.apply_notMem_range_of_ne L h.symm t
    let γ : C(Circle, ↥(range (L j))ᶜ) := ⟨fun z => ⟨_, hne z⟩, (hc i).subtype_mk _⟩
    let ι : C(↥(range (L j))ᶜ, ↥(Canon.coreCircle (τ j))ᶜ) :=
      ⟨fun x => ⟨x, (hcore j).symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hn : Canon.IsNullHomologousCurve γ :=
      (Knot.abelianization_fromPath_eq_one_congr
        (Canon.circlePath.map γ.continuous) (Manifold3.componentLoop L h.symm) fun s =>
          Subtype.ext (hτ i _)).2 (hL j i h.symm)
    exact ⟨ι.comp γ, fun z => rfl, hn.comp ι⟩

/-- **The two notions of algebraically split link agree**: for a link `L` and maps `τ` of solid
tori whose cores are the components of `L`, the link satisfies `Manifold3.IsAlgebraicallySplit`
exactly when its ambient manifold is an integral homology sphere and `τ` satisfies
`Canon.IsAlgebraicallySplit`. -/
theorem isAlgebraicallySplit_iff (L : Knot.Link (𝓡 3) M n)
    (hτ : ∀ i t, τ i (Circle.exp t, 0) = L i t) :
    Manifold3.IsAlgebraicallySplit L ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧ Canon.IsAlgebraicallySplit τ :=
  and_congr_right fun _ => (isAlgebraicallySplit_iff_linkingHomology L hτ).symm

/-- Every framed link is met by the comparison: its cores are the components of a link. -/
theorem exists_link [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Canon.ManifoldOrientation (𝓡 3) M}
    (h : Canon.IsFramedLinkTubes o τ) :
    ∃ L : Knot.Link (𝓡 3) M n, (∀ i t, τ i (Circle.exp t, 0) = L i t) ∧
      (Manifold3.IsAlgebraicallySplit L ↔
        Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧ Canon.IsAlgebraicallySplit τ) := by
  obtain ⟨L, T, -, -, rfl⟩ := h.exists_tube (o := Manifold.Orientation.ofOther o)
  have hτ : ∀ i t, T.circleTube i (Circle.exp t, 0) = L i t := fun i t =>
    (T.circleTube_exp i t 0).trans (T.core i t)
  exact ⟨L, hτ, isAlgebraicallySplit_iff L hτ⟩

end Published.Links.AlgebraicallySplit
