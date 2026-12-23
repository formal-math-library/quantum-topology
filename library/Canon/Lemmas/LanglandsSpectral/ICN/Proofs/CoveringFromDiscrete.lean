import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LiftedPoints

/-!
# A chart that covers the discrete points covers all points

In a Postnikov local prestack with connected deformations along split extensions, a point over a
smooth algebra through which every discrete point factors after an étale covering is one through
which every point does: the covering of `π₀` lifts to an étale covering of the animated algebra,
and over it the map from the chart lifts.

## Main results

* `LanglandsSpectral.exists_invertible_semifreeEdge`: semifree models of animated algebras.
* `LanglandsSpectral.exists_etaleCovering_edge_of_discretePoints`: the covering.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat CommDGAlgCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet (leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An animated algebra is that of a resolved semifree connective dg algebra. -/
theorem exists_invertible_semifreeEdge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃ (S : CommDGAlgCat.{u} k) (_ : ∀ i < 0, S.obj.deg i = ⊥) (_ : IsSemifree S)
      (j : SSet.Edge A (resolvedPoint S)), InfinityCat.IsInvertibleEdge j := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, ε, hε, -⟩ := animatedAlgebras.exists_edge_toAnimated hT
  obtain ⟨R, hR⟩ : ∃ R, G.app _ A = algebraVertex R :=
    ⟨_, CoherentNerve.eq_vertexOf_obj (G.app _ A)⟩
  have hS : ∀ i < 0, R.1.obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_isSemifree_of_neg R.2 i hi a ha
  have hp := InfinityCat.IsInvertibleEdge.map
    (IsHomologyBijective.isInvertibleEdge (X := resolvedAlgebra R.1) (Y := R)
      (f := resolutionProj R.1) (isHomologyBijective_resolutionProj hS)) (toAnimated k)
  let e₂ : SSet.Edge (resolvedPoint R.1) ((toAnimated k).app _ (algebraVertex R)) :=
    (edgeOfHom (resolvedAlgebra R.1) R
    (homOfMap (X := resolvedAlgebra R.1) (Y := R) (resolutionProj R.1))).map (toAnimated k)
  obtain ⟨e₁, h₁⟩ : ∃ e : SSet.Edge ((toAnimated k).app _ (algebraVertex R)) A,
      InfinityCat.IsInvertibleEdge e := by
    rw [← hR]
    exact ⟨ε A, hε A⟩
  have : IsIso (edgeClass e₁) := (isInvertibleEdge_iff_isIso_class e₁).1 h₁
  have : IsIso (edgeClass e₂) := (isInvertibleEdge_iff_isIso_class e₂).1 hp
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq (inv (edgeClass e₁) ≫ inv (edgeClass e₂))
  refine ⟨R.1, hS, R.2, j, (isInvertibleEdge_iff_isIso_class j).2 ?_⟩
  rw [hj]
  exact inferInstanceAs (IsIso (inv (edgeClass e₁) ≫ inv (edgeClass e₂)))

end

variable {k : Type u} [Field k] [CharZero k] {W : DerivedGeometry.Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A chart covering the discrete points covers all points**: if every point over a discrete
algebra receives an edge from the chart after an étale covering, so does every point. -/
theorem exists_etaleCovering_edge_of_discretePoints (hl : IsPostnikovLocal W.obj)
    (h : ∀ n : ℕ, InjectiveOnShift W.obj (n + 1 : ℕ)) (x : DiscretePoint W.proj)
    [Algebra.Smooth k x.R]
    (hdisc : ∀ z : DiscretePoint W.proj, ∃ (y : W.points _⦋0⦌) (c : SSet.Edge z.pt y),
      W.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y))
    (y : W.points _⦋0⦌) :
    ∃ (y' : W.points _⦋0⦌) (c : SSet.Edge y y'),
      W.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y') := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations W.proj := W.property
  have : SSet.Quasicategory W.points := quasicategory_of_leftFibrations W.property
  let π := animatedAlgebras.piZero k
  -- the discrete point under the given one and its covering
  obtain ⟨z, hz, e₁, he₁⟩ := exists_edge_discretePoint hW y
    (𝟙 (pointRing π W.proj y))
  have hi₁ : IsIso (pointMap π W.proj e₁) := IsIso.of_isIso_fac_right he₁
  obtain ⟨y₂, c₂, hc₂, ⟨d⟩⟩ := hdisc ⟨z, _, hz⟩
  obtain ⟨g, ⟨tg⟩⟩ := InfinityCat.exists_compStruct e₁ c₂
  have hg := AffineOpenPoints.pointMap_comp π W.proj tg
  have hφe : (pointMap π W.proj g).hom.toRingHom.Etale := by
    rw [← hg]
    exact RingHom.Etale.respectsIso.2 _
      (CommAlgCat.algEquivOfIso (asIso (pointMap π W.proj e₁))).toRingEquiv
      ((animatedAlgebras.homEquiv_map_piZero_iff RingHom.Etale.respectsIso
        (c₂.map W.proj)).2 hc₂.1.2)
  have hφf : (pointMap π W.proj g).hom.toRingHom.FaithfullyFlat := by
    rw [← hg]
    exact RingHom.FaithfullyFlat.respectsIso.2 _
      (CommAlgCat.algEquivOfIso (asIso (pointMap π W.proj e₁))).toRingEquiv
      ((animatedAlgebras.homEquiv_map_piZero_iff RingHom.FaithfullyFlat.respectsIso
        (c₂.map W.proj)).2 hc₂.2.2)
  -- the covering of the animated algebra, over a semifree one
  obtain ⟨B, e, i, hee, hec, hei⟩ :=
    animatedAlgebras.exists_etale_edge hT (W.proj.app _ y) (pointMap π W.proj g) hφe
  obtain ⟨r, hr, ⟨tr⟩⟩ := hec.exists_comp_eq (g.map W.proj) i.hom hei
  have hef : animatedAlgebras.IsFaithfullyFlat e.edge := by
    refine ⟨hee.1, (animatedAlgebras.homEquiv_map_piZero_iff
      RingHom.FaithfullyFlat.respectsIso e).1 ?_⟩
    rw [(Iso.eq_comp_inv i).2 hei]
    exact RingHom.FaithfullyFlat.respectsIso.1 _
      (CommAlgCat.algEquivOfIso i.symm).toRingEquiv hφf
  obtain ⟨S, hS, hsS, j, hj⟩ := exists_invertible_semifreeEdge hT B
  obtain ⟨e', ⟨te⟩⟩ := InfinityCat.exists_compStruct e j
  have : IsIso (edgeClass j) := (isInvertibleEdge_iff_isIso_class j).1 hj
  obtain ⟨r', hr'⟩ := TwoCells.exists_homMk_eq (inv (edgeClass j) ≫ edgeClass r)
  obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff e' r' (g.map W.proj)).2 (by
    refine ((congrArg₂ (· ≫ ·) ((TwoCells.nonempty_compStruct_iff e j e').1 ⟨te⟩).symm
      hr')).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (edgeClass e ≫ ·)
      (IsIso.hom_inv_id_assoc (edgeClass j) (edgeClass r))).trans ?_)
    exact (TwoCells.nonempty_compStruct_iff e r (g.map W.proj)).1 ⟨tr⟩)
  obtain ⟨tj⟩ := (TwoCells.nonempty_compStruct_iff j r' r).2
    ((congrArg (edgeClass j ≫ ·) hr').trans (IsIso.hom_inv_id_assoc _ _))
  have hir : IsIso (edgeMap π r') := by
    have hij : IsIso (edgeMap π j) :=
      (isInvertibleEdge_iff_isIso_homEquiv _).1 (hj.map (𝟙 _ ≫ π))
    have hrr : IsIso (edgeMap π r) := by
      rw [show edgeMap π r = i.hom from hr]
      exact Iso.isIso_hom i
    exact IsIso.of_isIso_fac_left (edgeMap_comp π tj)
  -- the lifted covering of the point
  obtain ⟨y', c', hy', hc'⟩ := hW.exists_edge_lift y e'
  have hcov : W.proj.app _ c'.edge ∈ etaleCoverings k := by
    rw [hc']
    exact ⟨(hee).comp te (animatedAlgebras.isEtale_of_isInvertibleEdge j hj),
      hef.comp te (animatedAlgebras.isFaithfullyFlat_of_isInvertibleEdge j hj)⟩
  refine ⟨y', c', hcov, ?_⟩
  obtain ⟨f, hf, -⟩ := hW.exists_comparison c' g (b := r'.ofEq hy'.symm rfl)
    (SSet.Edge.CompStruct.mk t'.simplex (t'.d₂.trans hc'.symm) t'.d₀ t'.d₁)
  have hif : IsIso (pointMap π W.proj f) := by
    have h := isIso_edgeMap_ofEq r' hy'.symm rfl hir
    rw [show pointMap π W.proj f = edgeMap π (r'.ofEq hy'.symm rfl) from
      congrArg nerve.homEquiv (SSet.Edge.ext (congrArg (π.app _) hf))]
    exact h
  -- the discrete point under it receives an edge from the chart
  obtain ⟨z₂, hz₂, e₂, he₂⟩ := exists_edge_discretePoint hW y₂
    (𝟙 (pointRing π W.proj y₂))
  have hi₂ : IsIso (pointMap π W.proj e₂) := IsIso.of_isIso_fac_right he₂
  obtain ⟨ε, ⟨tε⟩⟩ := InfinityCat.exists_compStruct f e₂
  obtain ⟨d', -⟩ := TwoCells.exists_homMk_eq (edgeClass d ≫ edgeClass e₂)
  refine nonempty_edge_of_edge_discretePoint hl h x hS hsS hy' ⟨z₂, _, hz₂⟩ ε ?_ d'
  rw [← AffineOpenPoints.pointMap_comp π W.proj tε]
  infer_instance

end LanglandsSpectral

end
