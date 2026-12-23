/-
Cobordisms of the construction with one network are diffeomorphic.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereNetwork
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Fillings with one network

A decorated cobordism from the empty surface to one without marked points is determined by its
manifold with the parametrised end, its figure and its weight: the collars do not matter.  So two
connecting manifolds of a world sheet from which one figure is read are diffeomorphic.

## Main results

* `FurtherTheory.FRSCorrelator.isDiffeomorphic_of_outEnd`: the collars do not matter.
* `FurtherTheory.FRSCorrelator.isDiffeomorphic_of_readFigure`: one figure, one cobordism.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function DGGPR BordismB Manifold
open DefectTQFT.FRS
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

section Collar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : DecoratedSurface C} {M M' : DecoratedCobordism DecoratedSurface.empty T}

/-- Without marked points the figure stays away from the outgoing end. -/
theorem exists_collar_free (hT : T.marks = ∅) (M : DecoratedCobordism DecoratedSurface.empty T) :
    ∃ ε > (0 : ℝ), ∀ q, halfLineCoord q.1 < ε →
      (∀ z ∈ M.graph.figure.1, z.1 ≠ M.toBordismB.outCollar q) ∧
        ∀ w ∈ M.graph.figure.2, ∀ s, w.1 s ≠ M.toBordismB.outCollar q := by
  obtain ⟨ε, hε, -, h1, h2⟩ := M.graph.exists_isStraightBelow_outCollar
  refine ⟨ε, hε, fun q hq => ⟨fun z hz e => ?_, fun w hw s e => ?_⟩⟩
  · have hm : z ∈ {z ∈ M.graph.figure.1 |
        z.1 ∈ M.toBordismB.outCollar '' {q | halfLineCoord q.1 < ε}} := ⟨hz, q, hq, e.symm⟩
    rw [h1, hT] at hm
    simp [ribbonsOver] at hm
  · exact Set.disjoint_left.1 (h2 w hw) ⟨s, e⟩ ⟨q, hq, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A map that fixes a neighbourhood of a figure keeps it. -/
theorem map_figure_eq_self {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {Φ : X → X} {F : BordismFigure C X} {K : Set X}
    (hK : IsClosed K) (hΦ : ∀ x ∉ K, Φ x = x) (h1 : ∀ z ∈ F.1, z.1 ∉ K)
    (h2 : ∀ w ∈ F.2, ∀ s, w.1 s ∉ K) : F.map Φ = F := by
  refine Prod.ext ?_ ?_
  · conv_rhs => rw [← image_id' F.1]
    exact image_congr fun z hz => BordismFigure.map_point_eq_self z
      (eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds (h1 z hz)) hΦ)
  · conv_rhs => rw [← image_id' F.2]
    exact image_congr fun w hw => Prod.ext (funext fun s => hΦ _ (h2 w hw s)) rfl

/-- **The collars do not matter**: an orientation-preserving diffeomorphism that respects the
parametrised end and carries figure to figure makes the cobordisms diffeomorphic. -/
theorem isDiffeomorphic_of_outEnd (hT : T.marks = ∅)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hout : ∀ x, ψ (M.toBordismB.outEnd x) = M'.toBordismB.outEnd x)
    (hfig : M.graph.figure.map ψ = M'.graph.figure) (hw : M.weight = M'.weight) :
    M.IsDiffeomorphic M' := by
  obtain ⟨ε, hε, hS⟩ := exists_collar_free hT M'
  have hδ : 0 < ε / 2 := half_pos hε
  set c' := M'.toBordismB.outCollar
  have hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c' :=
    M'.toBordismB.isLocalDiffeomorph_outCollar
  have hnear : ∀ p : EuclideanHalfSpace 1 × T.surface.carrier, halfLineCoord p.1 < ε / 2 / 4 →
      shrunkCollar c' (ε / 2) p = c' p := fun p hp => shrunkCollar_of_lt hδ hp
  obtain ⟨Φ, δ, hδ', hΦ, hfix, hor⟩ := exists_diffeomorph_comp_collar_eq
    (c := ψ ∘ M.toBordismB.outCollar) (c' := shrunkCollar c' (ε / 2))
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) M'.toBordismB.carrier
      (M.toBordismB.isLocalDiffeomorph_outCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp M.toBordismB.injective_outCollar)
    (isLocalDiffeomorph_shrunkCollar hc' hδ)
    (injective_shrunkCollar M'.toBordismB.injective_outCollar hδ) (fun x => by
      rw [hnear _ (by
        show halfLineCoord (halfLineMk 0) < _
        rw [halfLineCoord_mk_of_nonneg le_rfl]
        positivity)]
      exact hout x)
  -- the figure is not moved
  have hΦfig : M'.graph.figure.map Φ = M'.graph.figure := by
    have hK : IsClosed (c' '' {q | halfLineCoord q.1 ≤ ε / 2}) := by
      have h1 : IsCompact {q : EuclideanHalfSpace 1 × T.surface.carrier |
          halfLineCoord q.1 ≤ ε / 2} := by
        have := (isCompact_halfLineCoord_le (ε / 2)).prod
          (isCompact_univ (X := T.surface.carrier))
        simpa [prod_univ] using this
      exact (h1.image hc'.contMDiff.continuous).isClosed
    refine map_figure_eq_self hK (fun x hx => hfix x ?_) ?_ ?_
    · rintro ⟨p, rfl⟩
      obtain ⟨q, hq, hqp⟩ := shrunkCollar_mem_image c' hδ p
      exact hx ⟨q, (show halfLineCoord q.1 < ε / 2 from hq).le, hqp⟩
    · rintro z hz ⟨q, hq, hqz⟩
      exact (hS q (lt_of_le_of_lt hq (half_lt_self hε))).1 z hz hqz.symm
    · rintro w hw' s ⟨q, hq, hqz⟩
      exact (hS q (lt_of_le_of_lt hq (half_lt_self hε))).2 w hw' s hqz.symm
  refine ⟨ψ.trans Φ, ⟨hψ.diffeomorph_trans (hor _ _ (Manifold.Orientation.neg_preserves_iff.2
    (Manifold.Orientation.Preserves.shrunkCollar hc' M'.toBordismB.reverses_outCollar hδ))),
    ⟨1, one_pos, fun p => isEmptyElim (α := (DecoratedSurface.empty (C := C)).surface.carrier) p.2⟩,
    ⟨min δ (ε / 2 / 4), lt_min hδ' (by positivity), fun p hp => ?_⟩⟩, ?_, hw⟩
  · exact (hΦ p (lt_of_lt_of_le hp (min_le_left _ _))).trans
      (hnear p (lt_of_lt_of_le hp (min_le_right _ _)))
  · rw [Diffeomorph.coe_trans, ← BordismFigure.map_map_of_mem ψ Φ _
      (fun z _ => ψ.mdifferentiable (by simp) _) (fun z _ => Φ.mdifferentiable (by simp) _),
      hfig, hΦfig]

end Collar

section Read

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

omit [RightRigidCategory C] in
/-- The figure read from the image under a diffeomorphism. -/
theorem readFigure_map {W W' : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W'] {e' : W' → X.carrier × ℝ} {ψ : W → W'}
    (he' : MDifferentiable (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e')
    (hψ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ) (F : BordismFigure C W) :
    readFigure e' (F.map ψ) = readFigure (e' ∘ ψ) F := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    exact image_congr fun z _ => by
      rw [mfderiv_comp z.1 (he' _) (hψ _)]
      rfl
  · show _ '' (_ '' F.2) = _ '' F.2
    rw [image_image]
    rfl

omit [RightRigidCategory C] in
/-- An immersion which is injective reads different figures differently. -/
theorem readFigure_injective {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] {e : W → X.carrier × ℝ} (he : Injective e)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e x)) :
    Function.Injective (readFigure (C := C) e) := by
  intro F G h
  refine Prod.ext (image_injective.2 ?_ (congrArg Prod.fst h))
    (image_injective.2 ?_ (congrArg Prod.snd h))
  · rintro ⟨x, v, w, c⟩ ⟨y, v', w', c'⟩ heq
    obtain rfl := he (congrArg Sigma.fst heq)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    have e1 : v = v' := hd x h1
    have e2 : w = w' := hd x h2
    have e3 : c = c' := h3
    rw [e1, e2, e3]
  · rintro ⟨f, c⟩ ⟨g, c'⟩ heq
    have e2 : c = c' := congrArg Prod.snd heq
    exact Prod.ext (he.comp_left (congrArg Prod.fst heq)) e2

omit [RightRigidCategory C] in
/-- The embedding of a connecting manifold is an immersion. -/
theorem injective_mfderiv_of_isConnectingManifold
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e) (z : W.carrier) :
    Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z) := by
  obtain ⟨A, hA, -⟩ := he.preserves z
  exact (funext hA : ⇑A = _) ▸ A.injective

/-- **One figure, one cobordism**: connecting manifolds of a world sheet without insertions from
which one figure is read are diffeomorphic. -/
theorem isDiffeomorphic_of_readFigure (hD : D.surface.marks = ∅)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface}
    {e : M.toBordismB.carrier → X.carrier × ℝ} {e' : M'.toBordismB.carrier → X.carrier × ℝ}
    (he : D.IsConnectingManifold M.toBordismB e) (he' : D.IsConnectingManifold M'.toBordismB e')
    (hF : readFigure e M.graph.figure = readFigure e' M'.graph.figure)
    (hw : M.weight = M'.weight) : M.IsDiffeomorphic M' := by
  obtain ⟨ψ, hψ⟩ := Manifold.exists_diffeomorph_comp_eq he.contMDiff he.injective
    (injective_mfderiv_of_isConnectingManifold he) he'.contMDiff he'.injective
    (injective_mfderiv_of_isConnectingManifold he')
    (Diffeomorph.refl ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ) ∞)
    (by rw [Diffeomorph.coe_refl, image_id, he.range_eq, he'.range_eq])
  have hs : e' ∘ ψ = e := funext hψ
  have hd' : MDifferentiable (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e' :=
    he'.contMDiff.mdifferentiable (by simp)
  have hdψ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ := ψ.mdifferentiable (by simp)
  refine isDiffeomorphic_of_outEnd hD ψ (fun z => ?_) (fun s => he'.injective ?_) ?_ hw
  · have hp : M.toBordismB.orientation.PreservesAt (X.orientation.prod realLine) (e' ∘ ψ) z := by
      simpa only [hs] using he.preserves z
    exact Manifold.Orientation.PreservesAt.of_comp_left (he'.preserves _) hp (hd' _) (hdψ z)
  · exact (hψ _).trans ((he.outEnd s).trans (he'.outEnd s).symm)
  · refine readFigure_injective he'.injective (injective_mfderiv_of_isConnectingManifold he') ?_
    rw [readFigure_map hd' hdψ, hs, hF]

end Read

end FurtherTheory.FRSCorrelator

end
