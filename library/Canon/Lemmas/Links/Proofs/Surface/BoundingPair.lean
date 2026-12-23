/-
Bounding pairs of curves and of bands.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairSign
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.CurveSmoothingDisjoint
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.Checks.SurfaceCurves.Proofs.ParallelCurves
import Canon.Lemmas.CircleFibration.FibreType
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Links2.Proofs.Surface.SurfaceType
import Canon.Lemmas.Links2.Proofs.Surface.TwoHoledDisc
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Manifold3.Fibration.Proofs.BoundarySurface
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PairPoints
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandImage
import Canon.Surface.BoundingPair

/-!
# Bounding pairs of curves and of bands

`Surface.IsBoundingPair` is a condition on two curves: they separate the surface together and not
alone, and are not isotopic.  `Canon.IsBoundingPair` is a condition on two bands, with an
orientation, a set of marked points and a genus `h`: their cores do not separate, are homologous
away from the marked points and bound a subsurface of genus `h`, on the left of the first band and
on the right of the second.  On closed connected surfaces the two agree, up to parallel curves,
which the second notion admits.

## Main results

* `Published.Links.BoundingPair.isBoundingPair_iff`: smooth curves, with marked points.
* `Published.Links.BoundingPair.isBoundingPair_iff_exists_homeomorph`: all curves, up to isotopy.
* `Published.Links.BoundingPair.isBoundingPair_core_iff`,
  `Published.Links.BoundingPair.isotopic_core_iff`: the cores of a given pair of bands.
-/

open Set Function Topology FundamentalGroup Surface
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.BoundingPair

open Canon (IsAnnularBand IsOrientationPreserving PreservesOrientationAt)
open Canon.Skein.Torus (planeManifoldOrientation)
open Canon.Band (core)

/-- The class in first homology of an element of the fundamental group. -/
private def cycleHom {X : Type} [TopologicalSpace X] (x : X) :
    FundamentalGroup X x →* Multiplicative (Canon.singularHomology 1 X) :=
  (AddMonoidHom.toMultiplicativeRight (Canon.hurewiczHom x)).comp Abelianization.of

/-- An element of the fundamental group that represents a closed curve has its class. -/
private theorem cycleHom_apply {X : Type} [TopologicalSpace X] {x : X}
    {y : FundamentalGroup X x} {γ : C(Circle, X)} (h : RepresentsLoop y γ) :
    cycleHom x y = Multiplicative.ofAdd (Canon.loopCycleClass (circleLoop γ)) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
  refine congrArg Multiplicative.ofAdd (Canon.loopCycleClass_eq_of_conj
    ⟨q, congrArg Canon.abelianizedClass (Eq.trans (congrArg fromPath ?_) hq)⟩)
  exact Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.transAssoc _ _ _⟩

/-- In a compact surface with two boundary circles their classes are equal or opposite. -/
theorem loopCycleClass_eq_or_eq_neg {R : Type} [TopologicalSpace R] {k : ℕ}
    (hR : IsOfType R k 2 0) {γ₀ γ₁ : C(Circle, R)} (h₀ : Injective γ₀) (h₁ : Injective γ₁)
    (hb₀ : ∀ z, ¬ IsPlanarAt (γ₀ z)) (hb₁ : ∀ z, ¬ IsPlanarAt (γ₁ z))
    (hd : Disjoint (range γ₀) (range γ₁)) :
    Canon.loopCycleClass (circleLoop γ₀) = Canon.loopCycleClass (circleLoop γ₁) ∨
      Canon.loopCycleClass (circleLoop γ₀) = -Canon.loopCycleClass (circleLoop γ₁) := by
  obtain ⟨ψ, ε, y, hψ, hy, hψy⟩ :=
    StableMappingClass.exists_mulEquiv_two_circles hR γ₀ γ₁ h₀ h₁ hb₀ hb₁ hd
  let Θ := (cycleHom (γ₀ 1)).comp ψ.symm.toMonoidHom
  have hΘ : Θ (FreeGroup.map Sum.inl (surfaceRelator k)) = 1 := by
    simp only [surfaceRelator, map_list_prod, List.map_ofFn, comp_def, map_mul, map_inv]
    exact List.prod_eq_one fun x hx => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      simp only [mul_inv_cancel_comm, mul_inv_cancel]
  have e₁ : Θ (FreeGroup.of (Sum.inr 0)) =
      Multiplicative.ofAdd (Canon.loopCycleClass (circleLoop γ₁)) := by
    rw [← cycleHom_apply hy, ← one_mul (Θ _), ← hΘ, ← map_mul, ← hψy]
    exact congrArg _ (ψ.symm_apply_apply y)
  have e₀ : Θ (FreeGroup.of (Sum.inr 0)) ^ (ε : ℤ) =
      Multiplicative.ofAdd (Canon.loopCycleClass (circleLoop γ₀)) := by
    rw [← map_zpow, ← hψ]
    exact congrArg _ (ψ.symm_apply_apply (circleClass γ₀))
  rw [e₁] at e₀
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl (Multiplicative.ofAdd.injective ((zpow_one _).symm.trans e₀)).symm
  · exact Or.inr (Multiplicative.ofAdd.injective ((zpow_neg_one _).symm.trans e₀)).symm

variable {S : Canon.ClosedOrientedManifold 2} {a b e : ℝ × ℝ → S.carrier}

/-- A smooth curve in an open set is the core of a positive band there. -/
private theorem exists_positive_band (c : Canon.SimpleClosedCurve (𝓡 2) S.carrier)
    {U : Set S.carrier} (hU : IsOpen U) (h : c.range ⊆ U) :
    ∃ e : ℝ × ℝ → S.carrier, IsAnnularBand (𝓡 2) e ∧
      IsOrientationPreserving planeManifoldOrientation S.orientation e ∧
      core e = c.range ∧ range e ⊆ U := by
  obtain ⟨e, he, hc, heU⟩ := c.exists_band_subset S.orientation hU h
  have hcore : core e = c.range := congrArg range (funext hc)
  have hp : ∀ o' : Canon.ManifoldOrientation (𝓡 2) S.carrier,
      PreservesOrientationAt planeManifoldOrientation o' e 0 →
      IsOrientationPreserving planeManifoldOrientation o' e := fun o' h0 q =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (he.contMDiff.of_le (by simp)) y) (fun y _ => he.bijective_mfderiv y)
      (mem_univ 0) h0 (mem_univ q)
  rcases Canon.preservesOrientationAt_or_neg (o := planeManifoldOrientation) (o' := S.orientation)
    (f := e) (x := 0) (he.bijective_mfderiv _) with h0 | h0
  · exact ⟨e, he, hp _ h0, hcore, heU⟩
  · refine ⟨_, Canon.Band.isAnnularBand_exchange_sides he,
      he.isOrientationPreserving_exchange_sides (hp _ h0), ?_,
      (range_comp_subset_range _ e).trans heU⟩
    rw [← hcore]
    simp [core]

/-- The points of a band on its core. -/
private theorem mem_core_iff (he : IsAnnularBand (𝓡 2) e) (q : ℝ × ℝ) : e q ∈ core e ↔ q.2 = 0 :=
  ⟨fun ⟨t, ht⟩ => (he.injective_mod (t, 0) q ht).1.symm, fun hq => ⟨q.1, by rw [← hq]⟩⟩

/-- The core of a band is in the closure of its upper half. -/
private theorem core_subset_closure (he : IsAnnularBand (𝓡 2) e) :
    core e ⊆ closure (e '' (univ ×ˢ Ioi 0)) := by
  rintro _ ⟨t, rfl⟩
  refine image_closure_subset_closure_image he.contMDiff.continuous ⟨(t, 0), ?_, rfl⟩
  rw [closure_prod_eq, closure_univ, closure_Ioi]
  exact ⟨mem_univ _, self_mem_Ici⟩

/-- A half of a band off a set of which it is a part lies in one component. -/
private theorem upper_subset_or_disjoint (he : IsAnnularBand (𝓡 2) e) {V : Set S.carrier}
    (hV : e '' (univ ×ˢ Ioi 0) ⊆ V) (x : S.carrier) :
    e '' (univ ×ˢ Ioi 0) ⊆ connectedComponentIn V x ∨
      Disjoint (e '' (univ ×ˢ Ioi 0)) (connectedComponentIn V x) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨y, hy, hyx⟩ := not_disjoint_iff.1 h
  rw [connectedComponentIn_eq hyx]
  exact ((isPreconnected_univ.prod isPreconnected_Ioi).image e
    he.contMDiff.continuous.continuousOn).subset_connectedComponentIn hy hV

/-- When the core of a band separates only together with a disjoint set, its two halves are on
different sides. -/
private theorem not_subset_and_subset (he : IsAnnularBand (𝓡 2) e) {K U U' : Set S.carrier}
    (hK : IsPreconnected Kᶜ) (hKe : Disjoint (range e) K) (hU : IsOpen U) (hU' : IsOpen U')
    (hd : Disjoint U U') (hUU : U ∪ U' = (core e ∪ K)ᶜ) (hne : U'.Nonempty)
    (h₁ : e '' (univ ×ˢ Ioi 0) ⊆ U) (h₂ : (fun q => e (-q)) '' (univ ×ˢ Ioi 0) ⊆ U) : False := by
  have hsub : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∈ U := fun q hq => by
    rcases hq.lt_or_gt with h | h
    · exact h₂ ⟨-q, ⟨mem_univ _, neg_pos.2 h⟩, by simp⟩
    · exact h₁ ⟨q, ⟨mem_univ _, h⟩, rfl⟩
  obtain ⟨y, hy⟩ := hne
  have hyV : y ∈ (core e ∪ K)ᶜ := hUU ▸ Or.inr hy
  obtain ⟨x, -, hx, hx'⟩ := hK (U ∪ range e) U' (hU.union he.isOpen_range) hU'
    (fun x hx => by
      by_cases hxe : x ∈ range e
      · exact Or.inl (Or.inr hxe)
      · exact (hUU.symm.subset (fun h => h.elim (fun ⟨t, ht⟩ => hxe ⟨_, ht⟩) hx)).imp_left Or.inl)
    ⟨e (0, 0), disjoint_left.1 hKe (mem_range_self _), Or.inr (mem_range_self _)⟩
    ⟨y, fun h => hyV (Or.inr h), hy⟩
  rcases hx with hx | ⟨q, rfl⟩
  · exact disjoint_left.1 hd hx hx'
  · have hq : e q ∉ core e := fun h => (hUU ▸ Or.inr hx' : e q ∈ (core e ∪ K)ᶜ) (Or.inl h)
    exact disjoint_left.1 hd (hsub q fun h => hq ((mem_core_iff he q).2 h)) hx'

/-- A band half of which lies in an open set, and half outside, meets the set and its core on one
side. -/
private theorem mem_union_core_iff (he : IsAnnularBand (𝓡 2) e) {K U : Set S.carrier}
    (hKe : Disjoint (range e) K) (h₁ : e '' (univ ×ˢ Ioi 0) ⊆ U)
    (h₂ : Disjoint ((fun q => e (-q)) '' (univ ×ˢ Ioi 0)) U) (q : ℝ × ℝ) :
    e q ∈ U ∪ (core e ∪ K) ↔ 0 ≤ q.2 := by
  constructor
  · rintro (h | h | h)
    · exact not_lt.1 fun hq =>
        disjoint_left.1 h₂ ⟨-q, ⟨mem_univ _, neg_pos.2 hq⟩, by simp⟩ h
    · exact ((mem_core_iff he q).1 h).ge
    · exact absurd h (disjoint_left.1 hKe (mem_range_self q))
  · intro h
    rcases h.eq_or_lt with h | h
    · exact Or.inr (Or.inl ((mem_core_iff he q).2 h.symm))
    · exact Or.inl (h₁ ⟨q, ⟨mem_univ _, h⟩, rfl⟩)

/-- Turning a positive band half round gives a positive band. -/
private theorem positive_comp_neg (he : IsAnnularBand (𝓡 2) e)
    (hp : IsOrientationPreserving planeManifoldOrientation S.orientation e) :
    IsOrientationPreserving planeManifoldOrientation S.orientation fun q => e (-q) :=
  hp.comp Canon.isOrientationPreserving_neg (he.contMDiff.mdifferentiable (by simp))
    (contDiff_neg.contMDiff.mdifferentiable (n := ∞) (by simp))

/-- Turning a band half round keeps its core. -/
private theorem core_comp_neg (e : ℝ × ℝ → S.carrier) : core (fun q => e (-q)) = core e := by
  ext y
  constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨-x, by simp⟩

/-- Turning a band half round keeps its range. -/
private theorem range_comp_neg (e : ℝ × ℝ → S.carrier) : range (fun q => e (-q)) = range e :=
  (Equiv.neg (ℝ × ℝ)).surjective.range_comp e

/-- Two disjoint cores that separate the surface together, and not alone, bound a region on one
side of each. -/
private theorem exists_region (ha : IsAnnularBand (𝓡 2) a) (hb : IsAnnularBand (𝓡 2) b)
    (hd : Disjoint (range a) (range b)) (hna : IsPreconnected (core a)ᶜ)
    (hnb : IsPreconnected (core b)ᶜ) (hab : ¬ IsPreconnected (core a ∪ core b)ᶜ) :
    ∃ R : Set S.carrier, IsClosed R ∧ IsConnected R ∧
      (∀ x ∈ R, x ∈ interior R ∨ x ∈ core a ∪ core b) ∧
      (∀ q, a q ∈ R ↔ 0 ≤ q.2) ∧ ((∀ q, b q ∈ R ↔ q.2 ≤ 0) ∨ ∀ q, b q ∈ R ↔ 0 ≤ q.2) := by
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hcl : ∀ {e : ℝ × ℝ → S.carrier}, IsAnnularBand (𝓡 2) e → IsClosed (core e) := fun he =>
    (he.parallel 0).isCompact_range.isClosed
  have hab' : Disjoint (range a) (core b) := hd.mono_right (range_comp_subset_range _ b)
  have hba' : Disjoint (range b) (core a) := hd.symm.mono_right (range_comp_subset_range _ a)
  set V := (core a ∪ core b)ᶜ with hVdef
  have hV : IsOpen V := ((hcl ha).union (hcl hb)).isOpen_compl
  set U := connectedComponentIn V (a (0, 1)) with hUdef
  have hU : IsOpen U := hV.connectedComponentIn
  have hUV : U ⊆ V := connectedComponentIn_subset _ _
  have hU' : IsOpen (V \ U) := isOpen_iff_mem_nhds.2 fun x hx =>
    Filter.mem_of_superset (hV.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1))
      fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hyU => hx.2 <| by
        rw [hUdef, connectedComponentIn_eq hyU, ← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn hx.1⟩
  have hne : (V \ U).Nonempty := sdiff_nonempty.2 fun h =>
    hab (hUV.antisymm h ▸ isPreconnected_connectedComponentIn)
  -- the halves of the bands
  have hVa : ∀ q : ℝ × ℝ, q.2 ≠ 0 → a q ∈ V := fun q hq h =>
    h.elim (fun h => hq ((mem_core_iff ha q).1 h)) (disjoint_left.1 hab' (mem_range_self q))
  have hVb : ∀ q : ℝ × ℝ, q.2 ≠ 0 → b q ∈ V := fun q hq h =>
    h.elim (disjoint_left.1 hba' (mem_range_self q)) fun h => hq ((mem_core_iff hb q).1 h)
  have hup : ∀ {e : ℝ × ℝ → S.carrier}, (∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∈ V) →
      e '' (univ ×ˢ Ioi 0) ⊆ V := fun h => by
    rintro _ ⟨q, hq, rfl⟩
    exact h q (ne_of_gt hq.2)
  have hdown : ∀ {e : ℝ × ℝ → S.carrier}, (∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∈ V) →
      (fun q => e (-q)) '' (univ ×ˢ Ioi 0) ⊆ V := fun h => by
    rintro _ ⟨q, hq, rfl⟩
    exact h (-q) (neg_ne_zero.2 (ne_of_gt hq.2))
  have ha₁ : a '' (univ ×ˢ Ioi 0) ⊆ U := (upper_subset_or_disjoint ha (hup hVa) _).resolve_right
    fun h => disjoint_left.1 h ⟨(0, 1), ⟨mem_univ _, mem_Ioi.2 one_pos⟩, rfl⟩
      (mem_connectedComponentIn (hVa _ one_ne_zero))
  have ha₂ : Disjoint ((fun q => a (-q)) '' (univ ×ˢ Ioi 0)) U :=
    (upper_subset_or_disjoint ha.comp_neg (hdown hVa) _).resolve_left fun h =>
      not_subset_and_subset ha hnb hab' hU hU' disjoint_sdiff_right (union_sdiff_cancel hUV) hne
        ha₁ h
  have hUne : U.Nonempty := ⟨_, mem_connectedComponentIn (hVa (0, 1) one_ne_zero)⟩
  have hVc : V = (core b ∪ core a)ᶜ := by rw [hVdef, union_comm]
  have hbs : (b '' (univ ×ˢ Ioi 0) ⊆ U ∧ Disjoint ((fun q => b (-q)) '' (univ ×ˢ Ioi 0)) U) ∨
      ((fun q => b (-q)) '' (univ ×ˢ Ioi 0) ⊆ U ∧ Disjoint (b '' (univ ×ˢ Ioi 0)) U) := by
    rcases upper_subset_or_disjoint hb (hup hVb) (a (0, 1)) with h₁ | h₁ <;>
      rcases upper_subset_or_disjoint hb.comp_neg (hdown hVb) (a (0, 1)) with h₂ | h₂
    · exact (not_subset_and_subset hb hna hba' hU hU' disjoint_sdiff_right
        ((union_sdiff_cancel hUV).trans hVc) hne h₁ h₂).elim
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₂, h₁⟩
    · exact (not_subset_and_subset hb hna hba' hU' hU disjoint_sdiff_left
        ((sdiff_union_of_subset hUV).trans hVc) hUne (subset_sdiff.2 ⟨hup hVb, h₁⟩)
        (subset_sdiff.2 ⟨hdown hVb, h₂⟩)).elim
  refine ⟨U ∪ (core a ∪ core b), ?_, ?_, fun x hx => hx.imp_left fun h =>
    interior_maximal subset_union_left hU h, mem_union_core_iff ha hab' ha₁ ha₂, ?_⟩
  · rw [← isOpen_compl_iff, compl_union, ← hVdef, inter_comm]
    exact hU'
  · refine IsConnected.subset_closure ⟨hUne, isPreconnected_connectedComponentIn⟩
      subset_union_left (union_subset subset_closure (union_subset
        ((core_subset_closure ha).trans (closure_mono ha₁)) ?_))
    rcases hbs with h | h
    · exact (core_subset_closure hb).trans (closure_mono h.1)
    · exact core_comp_neg b ▸ (core_subset_closure hb.comp_neg).trans (closure_mono h.1)
  · rw [union_comm (core a)]
    refine hbs.symm.imp (fun h q => ?_) fun h => mem_union_core_iff hb hba' h.1 h.2
    have := mem_union_core_iff hb.comp_neg (by rwa [range_comp_neg]) h.1 (by simpa using h.2) (-q)
    rw [core_comp_neg] at this
    simpa using this

/-- A band as an open product of the circle with the line. -/
private theorem exists_collar (he : IsAnnularBand (𝓡 2) e) :
    ∃ κ : Circle × ℝ → S.carrier, IsOpenEmbedding κ ∧
      (∀ x s, κ (Circle.exp (2 * Real.pi * x), s) = e (x, s)) ∧ ∀ p, ∃ x, κ p = e (x, p.2) := by
  obtain ⟨κ, hκ, h⟩ := he.exists_isOpenEmbedding_circle
  refine ⟨κ, hκ, h, fun p => ?_⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
  refine ⟨θ / (2 * Real.pi), ?_⟩
  rw [← h, mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]

/-- Loops with the same points have one class. -/
private theorem loopCycleClass_congr {X : Type} [TopologicalSpace X] {x y : X} {p : Path x x}
    {q : Path y y} (h : ∀ t, p t = q t) : Canon.loopCycleClass p = Canon.loopCycleClass q := by
  obtain rfl : x = y := p.source.symm.trans ((h 0).trans q.source)
  rw [Path.ext (funext h)]

/-- A core on one side of which lies the outside of a closed set is in the frontier. -/
private theorem core_subset_frontier (he : IsAnnularBand (𝓡 2) e) {R : Set S.carrier}
    (hR : ∀ q, e q ∈ R ↔ q.2 ≤ 0) : core e ⊆ frontier R := by
  rw [frontier_eq_closure_inter_closure]
  refine subset_inter (fun x ⟨t, ht⟩ => subset_closure (ht ▸ (hR _).2 le_rfl))
    ((core_subset_closure he).trans (closure_mono ?_))
  rintro _ ⟨q, hq, rfl⟩ h
  exact absurd ((hR q).1 h) (not_le.2 hq.2)

/-- Two disjoint cores as a family of closed connected sets. -/
private theorem core_pair (ha : IsAnnularBand (𝓡 2) a) (hb : IsAnnularBand (𝓡 2) b)
    (hd : Disjoint (range a) (range b)) :
    (∀ i, IsConnected (![core a, core b] i)) ∧ (∀ i, IsClosed (![core a, core b] i)) ∧
      Pairwise (Disjoint on ![core a, core b]) ∧ ⋃ i, ![core a, core b] i = core a ∪ core b := by
  refine ⟨Fin.forall_fin_two.2 ⟨isConnected_range (ha.parallel 0).contMDiff_toFun.continuous,
    isConnected_range (hb.parallel 0).contMDiff_toFun.continuous⟩, Fin.forall_fin_two.2
    ⟨(ha.parallel 0).isCompact_range.isClosed, (hb.parallel 0).isCompact_range.isClosed⟩,
    fun i j hij => ?_, ?_⟩
  · have h := hd.mono (range_comp_subset_range (fun x : ℝ => (x, (0 : ℝ))) a)
      (range_comp_subset_range (fun x : ℝ => (x, (0 : ℝ))) b)
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, h.symm, absurd rfl hij]
  · ext x
    simp [Fin.exists_fin_two]

/-- **A region makes two bands a bounding pair.**  Disjoint positive bands with non-separating
cores, which are the border of a connected region on the left of the first and on the right of the
second, form a bounding pair away from any set off the bands and the region. -/
theorem exists_isPairSide {P R : Set S.carrier} (ha : IsAnnularBand (𝓡 2) a)
    (hb : IsAnnularBand (𝓡 2) b)
    (hap : IsOrientationPreserving planeManifoldOrientation S.orientation a)
    (hbp : IsOrientationPreserving planeManifoldOrientation S.orientation b)
    (hd : Disjoint (range a) (range b)) (hPa : Disjoint (range a) P) (hPb : Disjoint (range b) P)
    (hna : IsPreconnected (core a)ᶜ) (hnb : IsPreconnected (core b)ᶜ) (hR : IsClosed R)
    (hRc : IsConnected R) (hRP : Disjoint R P)
    (hor : ∀ x ∈ R, x ∈ interior R ∨ x ∈ core a ∪ core b) (hRa : ∀ q, a q ∈ R ↔ 0 ≤ q.2)
    (hRb : ∀ q, b q ∈ R ↔ q.2 ≤ 0) :
    ∃ h, Canon.IsPairSide h a b R ∧ Canon.IsBoundingPair S.orientation P h a b := by
  obtain ⟨κa, hκa, hκa', hκa''⟩ := exists_collar ha
  obtain ⟨κb, hκb, hκb', hκb''⟩ := exists_collar hb.comp_neg
  have hκ : ∀ i, IsOpenEmbedding (![κa, κb] i) := Fin.forall_fin_two.2 ⟨hκa, hκb⟩
  have hdκ : Disjoint (range κa) (range κb) := hd.mono
    (show range κa ⊆ range a from range_subset_iff.2 fun p => let ⟨_, hx⟩ := hκa'' p; ⟨_, hx.symm⟩)
    (show range κb ⊆ range b from range_subset_iff.2 fun p => let ⟨_, hx⟩ := hκb'' p; ⟨_, hx.symm⟩)
  have hcore : ∀ y, (∃ i z, ![κa, κb] i (z, 0) = y) ↔ y ∈ core a ∪ core b := fun y => by
    rw [Fin.exists_fin_two, ← core_comp_neg b]
    refine or_congr ⟨fun ⟨z, hz⟩ => ?_, fun ⟨x, hx⟩ => ⟨_, (hκa' x 0).trans hx⟩⟩
      ⟨fun ⟨z, hz⟩ => ?_, fun ⟨x, hx⟩ => ⟨_, (hκb' x 0).trans hx⟩⟩
    · exact (hκa'' (z, 0)).imp fun x hx => hx.symm.trans hz
    · exact (hκb'' (z, 0)).imp fun x hx => hx.symm.trans hz
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨k, n, hkn, hnp⟩ := BordismPresentation.Markings.exists_isOfType_of_collars
    Canon.hasPlaneCharts_of_chartedSpace_euclidean
    (Canon.isOrientableManifold_of_manifoldOrientation S.orientation) (κ := ![κa, κb])
    (Q := R) hκ (by
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hdκ, hdκ.symm, absurd rfl hij]) hR.isCompact hRc (by
      refine Fin.forall_fin_two.2 ⟨fun p => ?_, fun p => ?_⟩
      · obtain ⟨x, hx⟩ := hκa'' p
        exact (iff_of_eq (congrArg (· ∈ R) hx)).trans (hRa _)
      · obtain ⟨x, hx⟩ := hκb'' p
        exact (iff_of_eq (congrArg (· ∈ R) hx)).trans ((hRb _).trans (by simp)))
      fun y hy => (hor y hy).imp_right (hcore y).2
  -- the boundary
  have hbd : Subtype.val '' Canon.manifoldBoundary 2 R = core a ∪ core b := by
    ext y
    rw [← hcore]
    refine ⟨fun ⟨x, hx, h⟩ => h ▸ (hnp x).1 hx, fun h => ?_⟩
    have hy : y ∈ R := by
      rcases (hcore y).1 h with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [(hRa _).2 le_rfl, (hRb _).2 le_rfl]
    exact ⟨⟨y, hy⟩, (hnp _).2 h, rfl⟩
  have ht := Published2.Links.Surface.isSurfaceOfType_iff_isOfType.2 hkn
  have hn : n = 2 := by
    obtain ⟨τ⟩ := ht.boundaryComponents
    obtain ⟨h1, h2, h3, h4⟩ := core_pair ha hb hd
    have h := (FinitePieces.card_connectedComponents_congr
      ((IsEmbedding.subtypeVal.homeomorphImage (Canon.manifoldBoundary 2 R)).trans
        (Homeomorph.setCongr (hbd.trans h4.symm)))).trans
      (FinitePieces.card_connectedComponents h1 h2 h3)
    simpa [Nat.card_congr τ] using h
  subst hn
  have hW : Canon.IsPairSide k a b R := ⟨ht, hbd, hRa, hRb⟩
  refine ⟨k, hW, ha, hb, hap, hbp, hd, hPa, hPb, hna, hnb, ?_, R, ht, hbd, hRa, hRb⟩
  -- the classes of the cores
  obtain ⟨κc, hκc, hκc', hκc''⟩ := exists_collar hb
  have hmem₀ : ∀ z, κa (z, 0) ∈ R := fun z => (hκa'' (z, 0)).elim fun _ hx => hx ▸ (hRa _).2 le_rfl
  have hmem₁ : ∀ z, κc (z, 0) ∈ R := fun z => (hκc'' (z, 0)).elim fun _ hx => hx ▸ (hRb _).2 le_rfl
  let γ₀ : C(Circle, R) := ⟨fun z => ⟨κa (z, 0), hmem₀ z⟩,
    (hκa.continuous.comp (by fun_prop)).subtype_mk hmem₀⟩
  let γ₁ : C(Circle, R) := ⟨fun z => ⟨κc (z, 0), hmem₁ z⟩,
    (hκc.continuous.comp (by fun_prop)).subtype_mk hmem₁⟩
  have hnp₀ : ∀ z, ¬ IsPlanarAt (γ₀ z) := fun z => (hnp _).2 ((hcore _).2 (by
    obtain ⟨x, hx⟩ := hκa'' (z, 0)
    exact Or.inl ⟨x, hx.symm⟩))
  have hnp₁ : ∀ z, ¬ IsPlanarAt (γ₁ z) := fun z => (hnp _).2 ((hcore _).2 (by
    obtain ⟨x, hx⟩ := hκc'' (z, 0)
    exact Or.inr ⟨x, hx.symm⟩))
  have h := loopCycleClass_eq_or_eq_neg hkn (γ₀ := γ₀) (γ₁ := γ₁)
    (fun z w h => congrArg Prod.fst (hκa.injective (congrArg Subtype.val h)))
    (fun z w h => congrArg Prod.fst (hκc.injective (congrArg Subtype.val h))) hnp₀ hnp₁
    (disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      obtain ⟨x, hx⟩ := hκa'' (z, 0)
      obtain ⟨y, hy⟩ := hκc'' (w, 0)
      exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, hy.symm.trans ((congrArg Subtype.val hw).trans hx)⟩))
  let j : C(R, ↥Pᶜ) := ⟨fun x => ⟨x, disjoint_left.1 hRP x.2⟩, by fun_prop⟩
  have hj₀ : Canon.singularHomologyMap 1 j (Canon.loopCycleClass (circleLoop γ₀)) =
      Canon.loopCycleClass (Canon.Band.coreLoop ha hPa) := by
    rw [Canon.singularHomologyMap_loopCycleClass]
    exact loopCycleClass_congr fun t => Subtype.ext (hκa' t 0)
  have hj₁ : Canon.singularHomologyMap 1 j (Canon.loopCycleClass (circleLoop γ₁)) =
      Canon.loopCycleClass (Canon.Band.coreLoop hb hPb) := by
    rw [Canon.singularHomologyMap_loopCycleClass]
    exact loopCycleClass_congr fun t => Subtype.ext (hκc' t 0)
  have hfr : frontier R = core a ∪ core b := by
    refine Subset.antisymm (fun x hx => (hor x (hR.frontier_subset hx)).resolve_left hx.2)
      (union_subset ?_ (core_subset_frontier hb hRb))
    rw [← core_comp_neg]
    exact core_subset_frontier ha.comp_neg fun q => (hRa _).trans (by simp)
  have hne := Canon.loopCycleClass_coreLoop_ne_neg ha hb hap hbp hd hPa hPb hna hnb hR hfr hRa hRb
  show Canon.loopCycleClass _ = Canon.loopCycleClass _
  rw [← hj₀, ← hj₁] at hne ⊢
  exact (h.resolve_right fun h => hne (by rw [h, map_neg])) ▸ rfl

/-- A core is a simple closed curve. -/
private theorem isSimpleClosedCurve_core (he : IsAnnularBand (𝓡 2) e) :
    IsSimpleClosedCurve (core e) := by
  obtain ⟨κ, hκ, h, h'⟩ := exists_collar he
  refine ⟨fun z => κ (z, 0), hκ.isEmbedding.comp (isEmbedding_prodMkLeft 0), ?_⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact (h' (z, 0)).imp fun x hx => hx.symm
  · rintro ⟨x, rfl⟩
    exact ⟨_, h x 0⟩

/-- A core that does not separate is not contractible. -/
private theorem not_isContractibleCurve_core (he : IsAnnularBand (𝓡 2) e)
    (hc : IsConnected (core e)ᶜ) : ¬ IsContractibleCurve (core e) := fun h =>
  Canon.IsCutSystem.not_boundsDisc S.orientation (x := fun _ : Fin 1 => he.parallel 0)
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, by rw [iUnion_const]; exact hc⟩ 0
    (h.boundsDisk_of_hasPlaneCharts Canon.hasPlaneCharts_of_chartedSpace_euclidean)

/-- Two cores that bound a surface of genus zero cobound an annulus. -/
private theorem coboundAnnulus_of_isPairSide {W : Set S.carrier} (ha : IsAnnularBand (𝓡 2) a)
    (hb : IsAnnularBand (𝓡 2) b) (hd : Disjoint (range a) (range b))
    (hW : Canon.IsPairSide 0 a b W) : CoboundAnnulus (core a) (core b) := by
  obtain ⟨Φ⟩ := hW.isSurfaceOfType.nonempty_homeomorph_annulus
  let f : Circle × unitInterval → S.carrier := Subtype.val ∘ Φ
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp Φ.isEmbedding
  have hlev : ∀ t, IsConnected (f '' {p | p.2 = t}) ∧ IsClosed (f '' {p | p.2 = t}) := fun t => by
    have h : {p : Circle × unitInterval | p.2 = t} = range fun z : Circle => (z, t) := by
      ext p
      exact ⟨fun h => ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨z, hz⟩ => hz ▸ rfl⟩
    rw [h, ← range_comp]
    have hc : Continuous (f ∘ fun z : Circle => (z, t)) := hf.continuous.comp (by fun_prop)
    exact ⟨isConnected_range hc, (isCompact_range hc).isClosed⟩
  have hd01 : Disjoint (f '' {p | p.2 = 0}) (f '' {p | p.2 = 1}) :=
    (disjoint_image_iff hf.injective).2 (disjoint_left.2 fun p (h : p.2 = 0) (h' : p.2 = 1) =>
      zero_ne_one (h.symm.trans h'))
  obtain ⟨h1, h2, h3, h4⟩ := core_pair ha hb hd
  obtain ⟨σ, hσ⟩ := FinitePieces.exists_equiv (C := ![f '' {p | p.2 = 0}, f '' {p | p.2 = 1}])
    (Fin.forall_fin_two.2 ⟨(hlev 0).1, (hlev 1).1⟩) (Fin.forall_fin_two.2 ⟨(hlev 0).2, (hlev 1).2⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hd01, hd01.symm, absurd rfl hij]) h1 h2 h3 (by
      rw [h4, ← hW.boundary_eq, ← Canon.image_manifoldBoundary Φ, ← image_comp]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_two]
      change x ∈ f '' _ ∨ x ∈ f '' _ ↔ x ∈ f '' _
      rw [← mem_union, ← image_union]
      refine iff_of_eq (congrArg (x ∈ f '' ·) ?_)
      ext p
      rw [Canon.Annulus.mem_boundary_iff]
      exact or_congr Subtype.ext_iff Subtype.ext_iff)
  have h0 := hσ 0
  have h1 := hσ 1
  have hne : σ 0 ≠ σ 1 := σ.injective.ne zero_ne_one
  generalize σ 0 = i at h0 hne
  generalize σ 1 = j at h1 hne
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact ⟨f, hf, h0, h1⟩
  · exact CoboundAnnulus.symm ⟨f, hf, h0, h1⟩
  · exact absurd rfl hne

/-- A side of two cores that holds an annulus between them has genus zero. -/
private theorem eq_zero_of_annulus {h : ℕ} {W : Set S.carrier} (hW : Canon.IsPairSide h a b W)
    (ha : IsAnnularBand (𝓡 2) a) (hd : Disjoint (range a) (range b))
    {f : Circle × unitInterval → S.carrier} (hf : IsEmbedding f) (h0 : f '' {p | p.2 = 0} = core a)
    (h1 : f '' {p | p.2 = 1} = core b) (hfW : ∃ x ∈ f '' (univ ×ˢ Ioo 0 1), x ∈ W) : h = 0 := by
  let u : Circle × ℝ → S.carrier := f ∘ Prod.map id unitInterval.sigmoid
  have hur : range u = f '' (univ ×ˢ Ioo 0 1) := by
    rw [range_comp, range_prodMap, range_id, unitInterval.range_sigmoid]
  have hu : IsOpenEmbedding u := .of_continuous_injective_isOpenMap
    (hf.continuous.comp (continuous_id.prodMap unitInterval.continuous_sigmoid))
    (hf.injective.comp (injective_id.prodMap unitInterval.sigmoid_injective))
    (Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id injective_id
      isOfType_circle_prod_real.isPlanarAt
      (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩)
      (hf.continuous.comp (continuous_id.prodMap unitInterval.continuous_sigmoid))
      (hf.injective.comp (injective_id.prodMap unitInterval.sigmoid_injective)))
  have hmem : ∀ p, f p ∈ Canon.coreCompl ![a, b] ↔ p.2 ∈ Ioo 0 1 := fun p => by
    rw [Canon.mem_coreCompl_pair, ← h0, ← h1, hf.injective.mem_set_image,
      hf.injective.mem_set_image]
    exact and_congr unitInterval.pos_iff_ne_zero.symm unitInterval.lt_one_iff_ne_one.symm
  have heq : W ∩ Canon.coreCompl ![a, b] = range u := by
    obtain ⟨_, ⟨p, hp, rfl⟩, hpW⟩ := hfW
    have hW' : f p ∈ W ∩ Canon.coreCompl ![a, b] := ⟨hpW, (hmem p).2 hp.2⟩
    refine Subset.antisymm ?_ ?_
    · refine (hW.isConnected_inter hd ha).isPreconnected.subset_left_of_subset_union hu.isOpen_range
        (isCompact_range hf.continuous).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (range_comp_subset_range _ f)) (fun x hx => ?_)
        ⟨f p, hW', hur.symm.subset ⟨p, hp, rfl⟩⟩
      by_cases hxf : x ∈ range f
      · obtain ⟨q, rfl⟩ := hxf
        exact Or.inl (hur.symm.subset ⟨q, ⟨mem_univ _, (hmem q).1 hx.2⟩, rfl⟩)
      · exact Or.inr hxf
    · have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      refine (isPreconnected_range hu.continuous).subset_left_of_subset_union hW.isOpen_inter
        hW.isClosed.isOpen_compl (disjoint_compl_right.mono_left inter_subset_left) (fun x hx => ?_)
        ⟨f p, hur.symm.subset ⟨p, hp, rfl⟩, hW'⟩
      obtain ⟨q, hq, rfl⟩ := hur.subset hx
      by_cases hqW : f q ∈ W
      · exact Or.inl ⟨hqW, (hmem q).2 hq.2⟩
      · exact Or.inr hqW
  have hχ := (Canon.hasEulerChar_circle.prod_contractible (Y := ℝ)).of_homeomorph
    (hu.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr heq.symm))
  have := hχ.unique hW.hasEulerChar_inter
  simp only [Canon.surfaceEulerChar] at this
  omega

/-- **The other side of a bounding pair.**  The bands of a bounding pair of genus `h` on a closed
surface of genus `g`, turned half round, form a bounding pair of genus `g - 1 - h` away from any
set on the first side. -/
private theorem exists_other_side [ConnectedSpace S.carrier] {g h : ℕ} {P Q W : Set S.carrier}
    (hS : Canon.IsSurfaceOfType g 0 S.carrier) (hab : Canon.IsBoundingPair S.orientation P h a b)
    (hW : Canon.IsPairSide h a b W) (hQa : Disjoint (range a) Q) (hQb : Disjoint (range b) Q)
    (hQ : Q ⊆ W) :
    ∃ h', h + h' + 1 = g ∧ Canon.IsPairSide h' (fun q => a (-q)) (fun q => b (-q))
      (Wᶜ ∪ (core a ∪ core b)) ∧
      Canon.IsBoundingPair S.orientation Q h' (fun q => a (-q)) (fun q => b (-q)) := by
  have ha := hab.isBand_left
  have hb := hab.isBand_right
  have hd := hab.disjoint
  set R := Wᶜ ∪ (core a ∪ core b) with hRdef
  have hRc : Rᶜ = W ∩ Canon.coreCompl ![a, b] := by
    ext x
    simp [hRdef, Canon.mem_coreCompl_pair]
  have hRa : ∀ q, a (-q) ∈ R ↔ 0 ≤ q.2 := fun q => by
    have h1 : a (-q) ∉ core b := fun ⟨t, ht⟩ => disjoint_left.1 hd (mem_range_self _) ⟨_, ht⟩
    rw [hRdef, mem_union, mem_union, mem_compl_iff, hW.mem_left, mem_core_iff ha, or_iff_left h1,
      Prod.snd_neg, neg_nonneg, not_le, neg_eq_zero, eq_comm (a := q.2), ← le_iff_lt_or_eq]
  have hRb : ∀ q, b (-q) ∈ R ↔ q.2 ≤ 0 := fun q => by
    have h1 : b (-q) ∉ core a := fun ⟨t, ht⟩ => disjoint_left.1 hd ⟨_, ht⟩ (mem_range_self _)
    rw [hRdef, mem_union, mem_union, mem_compl_iff, hW.mem_right, mem_core_iff hb, or_iff_right h1,
      Prod.snd_neg, neg_nonpos, not_le, neg_eq_zero, ← le_iff_lt_or_eq]
  obtain ⟨h', hR, hQ'⟩ := exists_isPairSide (P := Q) (R := R) ha.comp_neg hb.comp_neg
    (positive_comp_neg ha hab.isPositive_left) (positive_comp_neg hb hab.isPositive_right)
    (by rwa [range_comp_neg, range_comp_neg]) (by rwa [range_comp_neg]) (by rwa [range_comp_neg])
    (by rw [core_comp_neg]; exact hab.nonseparating_left)
    (by rw [core_comp_neg]; exact hab.nonseparating_right)
    (isOpen_compl_iff.1 (hRc ▸ hW.isOpen_inter)) (by
      refine (hab.isConnected_compl_side hW).subset_closure subset_union_left
        (union_subset subset_closure (union_subset ?_ ?_))
      · rw [← core_comp_neg]
        exact (core_subset_frontier ha.comp_neg fun q => (hW.mem_left _).trans (by simp)).trans
          (frontier_compl W ▸ frontier_subset_closure)
      · exact (core_subset_frontier hb hW.mem_right).trans
          (frontier_compl W ▸ frontier_subset_closure)) (disjoint_union_left.2
      ⟨disjoint_left.2 fun x hx hxQ => hx (hQ hxQ), disjoint_union_left.2
        ⟨hQa.mono_left (range_comp_subset_range _ a), hQb.mono_left (range_comp_subset_range _ b)⟩⟩)
    (fun x hx => by
      rw [core_comp_neg, core_comp_neg]
      exact hx.imp_left fun h => interior_maximal subset_union_left hW.isClosed.isOpen_compl h)
    hRa hRb
  refine ⟨h', ?_, hR, hQ'⟩
  -- the Euler characteristics
  have hbW : ∀ x : W, x ∈ Canon.manifoldBoundary 2 W ↔ (x : S.carrier) ∈ core a ∪ core b := by
    simp only [← hW.boundary_eq, Subtype.val_injective.mem_set_image, implies_true]
  have hbR : ∀ x : R, x ∈ Canon.manifoldBoundary 2 R ↔ (x : S.carrier) ∈ core a ∪ core b := by
    simp only [← core_comp_neg a, ← core_comp_neg b, ← hR.boundary_eq,
      Subtype.val_injective.mem_set_image, implies_true]
  have hsub : core a ∪ core b ⊆ W := hW.boundary_eq ▸ Subtype.coe_image_subset _ _
  have hχ := Canon.HasEulerChar.union_sets (D := ∅) hW.isClosed hR.isClosed isClosed_empty
    (disjoint_empty _) hW.isSurfaceOfType.orientable.1 hR.isSurfaceOfType.orientable.1
    (fun x hx => (hbW x).2 (hx.resolve_left (not_not.2 x.2)))
    (fun x hx => Or.inl (Or.inr ((hbW x).1 hx)))
    (Set.ext fun x => (hbR x).trans ⟨fun h => hsub h, fun h => x.2.resolve_left (not_not.2 h)⟩)
    (hW.isSurfaceOfType.hasEulerChar two_pos) (hR.isSurfaceOfType.hasEulerChar two_pos)
  obtain ⟨g', b', ht, hχ', -⟩ := hS.orientable.exists_type_eulerChar
  obtain ⟨rfl, rfl⟩ := ht.unique hS
  have huniv : W ∪ R = univ := eq_univ_of_forall fun x => (em (x ∈ W)).imp_right Or.inl
  have := (hχ.of_homeomorph ((Homeomorph.setCongr huniv).trans
    (Homeomorph.Set.univ S.carrier))).unique hχ'
  simp only [Canon.surfaceEulerChar] at this
  omega

/-- The cores of two bands cobound an annulus when one of the two sides has genus zero. -/
private theorem coboundAnnulus_iff {h h' : ℕ} {W : Set S.carrier} (ha : IsAnnularBand (𝓡 2) a)
    (hb : IsAnnularBand (𝓡 2) b) (hd : Disjoint (range a) (range b)) (hW : Canon.IsPairSide h a b W)
    (hR : Canon.IsPairSide h' (fun q => a (-q)) (fun q => b (-q)) (Wᶜ ∪ (core a ∪ core b))) :
    CoboundAnnulus (core a) (core b) ↔ h = 0 ∨ h' = 0 := by
  have hd' : Disjoint (range fun q => a (-q)) (range fun q => b (-q)) := by
    rwa [range_comp_neg, range_comp_neg]
  constructor
  · rintro ⟨f, hf, h0, h1⟩
    have hp : f (1, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ f '' (univ ×ˢ Ioo 0 1) :=
      ⟨_, ⟨mem_univ _, Subtype.mk_lt_mk.2 one_half_pos, Subtype.mk_lt_mk.2 one_half_lt_one⟩, rfl⟩
    by_cases hfW : f (1, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ W
    · exact Or.inl (eq_zero_of_annulus hW ha hd hf h0 h1 ⟨_, hp, hfW⟩)
    · exact Or.inr (eq_zero_of_annulus hR ha.comp_neg hd' hf (h0.trans (core_comp_neg a).symm)
        (h1.trans (core_comp_neg b).symm) ⟨_, hp, Or.inl hfW⟩)
  · rintro (rfl | rfl)
    · exact coboundAnnulus_of_isPairSide ha hb hd hW
    · have := coboundAnnulus_of_isPairSide ha.comp_neg hb.comp_neg hd' hR
      rwa [core_comp_neg, core_comp_neg] at this

/-- A side of a bounding pair off the cores and the outside are the two components. -/
private theorem card_connectedComponents_compl [ConnectedSpace S.carrier] {h : ℕ}
    {P W : Set S.carrier} (hab : Canon.IsBoundingPair S.orientation P h a b)
    (hW : Canon.IsPairSide h a b W) :
    Nat.card (ConnectedComponents ↥(core a ∪ core b)ᶜ) = 2 := by
  have hV : Canon.coreCompl ![a, b] = (core a ∪ core b)ᶜ := by
    ext x
    simp [Canon.mem_coreCompl_pair]
  have hsub := hV ▸ hW.compl_subset_coreCompl
  have hconn : ∀ {T : Set S.carrier}, IsConnected (T ∩ (core a ∪ core b)ᶜ) →
      IsConnected (Subtype.val ⁻¹' T : Set ↥(core a ∪ core b)ᶜ) := fun {T} hT => by
    have h := Subtype.image_preimage_coe (core a ∪ core b)ᶜ T
    rw [inter_comm, ← h] at hT
    exact ⟨hT.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 hT.isPreconnected⟩
  refine card_connectedComponents_eq_of_iUnion_eq_univ
    (C := ![Subtype.val ⁻¹' W, Subtype.val ⁻¹' Wᶜ]) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (fun i j hij => ?_) ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · have := hW.isOpen_inter.preimage (f := (Subtype.val : ↥(core a ∪ core b)ᶜ → S.carrier))
      continuous_subtype_val
    rw [hV, preimage_inter, Subtype.coe_preimage_self, inter_univ] at this
    exact this
  · exact hW.isClosed.isOpen_compl.preimage continuous_subtype_val
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, disjoint_compl_right.preimage _, disjoint_compl_left.preimage _,
      absurd rfl hij]
  · refine eq_univ_of_forall fun x => mem_iUnion.2 (Fin.exists_fin_two.2 (em ((x : S.carrier) ∈ W)))
  · exact hconn (hV ▸ hW.isConnected_inter hab.disjoint hab.isBand_left)
  · exact hconn ((inter_eq_left.2 hsub).symm ▸ hab.isConnected_compl_side hW)

/-- On a closed connected surface of genus `g` the cores of bands that form a
`Canon.IsBoundingPair` of genus `h` are isotopic exactly when `h` or `g - 1 - h`, the genus of the
other side, is zero. -/
theorem isotopic_core_iff [ConnectedSpace S.carrier] {g h : ℕ} {P : Set S.carrier}
    (hS : Canon.IsSurfaceOfType g 0 S.carrier) (hab : Canon.IsBoundingPair S.orientation P h a b) :
    IsotopicWithCompactSupport (core a) (core b) ↔ h = 0 ∨ h + 1 = g := by
  obtain ⟨W, hW⟩ := hab.exists_isPairSide
  obtain ⟨h', hg, hR, -⟩ := exists_other_side hS hab hW (disjoint_empty _) (disjoint_empty _)
    (empty_subset W)
  have hd : Disjoint (core a) (core b) :=
    hab.disjoint.mono (range_comp_subset_range _ a) (range_comp_subset_range _ b)
  rw [IsotopicWithCompactSupport.iff_ambientIsotopic,
    Checks.ambientIsotopic_iff_coboundAnnulus (Manifold.Orientation.ofOther S.orientation)
      (isSimpleClosedCurve_core hab.isBand_left) (isSimpleClosedCurve_core hab.isBand_right) hd
      (not_isContractibleCurve_core hab.isBand_left
        ⟨⟨b (0, 0), fun h => disjoint_left.1 hd h ⟨0, rfl⟩⟩, hab.nonseparating_left⟩),
    coboundAnnulus_iff hab.isBand_left hab.isBand_right hab.disjoint hW hR]
  omega

/-- **The cores of a bounding pair of bands.**  On a closed connected surface of genus `g` the
cores of bands that form a `Canon.IsBoundingPair` of genus `h` form a `Surface.IsBoundingPair`
exactly when `h` and `g - 1 - h`, the genera of the two sides, are positive. -/
theorem isBoundingPair_core_iff [ConnectedSpace S.carrier] {g h : ℕ} {P : Set S.carrier}
    (hS : Canon.IsSurfaceOfType g 0 S.carrier) (hab : Canon.IsBoundingPair S.orientation P h a b) :
    IsBoundingPair (core a) (core b) ↔ 0 < h ∧ h + 1 < g := by
  obtain ⟨W, hW⟩ := hab.exists_isPairSide
  obtain ⟨h', hg, -⟩ := exists_other_side hS hab hW (disjoint_empty _) (disjoint_empty _)
    (empty_subset W)
  have hd : Disjoint (core a) (core b) :=
    hab.disjoint.mono (range_comp_subset_range _ a) (range_comp_subset_range _ b)
  have hiso := isotopic_core_iff hS hab
  refine ⟨fun h => ?_, fun h => ⟨isSimpleClosedCurve_core hab.isBand_left,
    isSimpleClosedCurve_core hab.isBand_right, hd,
    ⟨⟨b (0, 0), fun h => disjoint_left.1 hd h ⟨0, rfl⟩⟩, hab.nonseparating_left⟩,
    ⟨⟨a (0, 0), fun h => disjoint_left.1 hd ⟨0, rfl⟩ h⟩, hab.nonseparating_right⟩,
    card_connectedComponents_compl hab hW, ?_⟩⟩
  · have := h.2.2.2.2.2.2
    rw [hiso] at this
    omega
  · rw [hiso]
    omega

/-- **Bounding pairs.**  Let `c` and `d` be smooth simple closed curves of a closed connected
oriented surface of genus `g`, off a closed set `P` of marked points.  They are the cores of bands
that form a `Canon.IsBoundingPair` away from `P`, with both sides of positive genus, exactly when
they form a `Surface.IsBoundingPair` and all points of `P` lie on one side of them. -/
theorem isBoundingPair_iff [ConnectedSpace S.carrier] {g : ℕ}
    (hS : Canon.IsSurfaceOfType g 0 S.carrier) {P : Set S.carrier} (hP : IsClosed P)
    {c d : Canon.SimpleClosedCurve (𝓡 2) S.carrier} (hc : Disjoint c.range P)
    (hd : Disjoint d.range P) :
    (∃ h a b, 0 < h ∧ h + 1 < g ∧ Canon.IsBoundingPair S.orientation P h a b ∧
      core a = c.range ∧ core b = d.range) ↔
    IsBoundingPair c.range d.range ∧ ∃ T ⊆ (c.range ∪ d.range)ᶜ, IsPreconnected T ∧ P ⊆ T := by
  constructor
  · rintro ⟨h, a, b, h0, hg, hab, ha, hb⟩
    refine ⟨ha ▸ hb ▸ (isBoundingPair_core_iff hS hab).2 ⟨h0, hg⟩, ?_⟩
    obtain ⟨W, hW⟩ := hab.exists_isPairSide
    have hV : Canon.coreCompl ![a, b] = (c.range ∪ d.range)ᶜ := by
      ext x
      simp [Canon.mem_coreCompl_pair, ha, hb]
    rcases hab.points_mem_side hW with hPW | hPW
    · exact ⟨W ∩ Canon.coreCompl ![a, b], hV ▸ inter_subset_right,
        (hW.isConnected_inter hab.disjoint hab.isBand_left).isPreconnected,
        subset_inter hPW (hV ▸ (disjoint_union_left.2 ⟨hc, hd⟩).subset_compl_left)⟩
    · exact ⟨Wᶜ, hV ▸ hW.compl_subset_coreCompl, (hab.isConnected_compl_side hW).isPreconnected,
        hPW.subset_compl_right⟩
  · rintro ⟨hcd, T, hTV, hT, hPT⟩
    obtain ⟨-, -, hdis, hcc, hdc, hcard, -⟩ := id hcd
    obtain ⟨U, V, hU, hV, hcU, hdV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact c.isCompact_range d.isCompact_range hdis
    obtain ⟨a, ha, hap, hac, haU⟩ := exists_positive_band c (hU.inter hP.isOpen_compl)
      (subset_inter hcU hc.subset_compl_right)
    obtain ⟨b, hb, hbp, hbd, hbV⟩ := exists_positive_band d (hV.inter hP.isOpen_compl)
      (subset_inter hdV hd.subset_compl_right)
    have hab : Disjoint (range a) (range b) :=
      hUV.mono (haU.trans inter_subset_left) (hbV.trans inter_subset_left)
    rw [← hac, ← hbd] at hcd hcard hTV
    rw [← hac] at hcc ⊢
    rw [← hbd] at hdc ⊢
    obtain ⟨R, hR, hRc, hor, hRa, hRb⟩ := exists_region ha hb hab hcc.isPreconnected
      hdc.isPreconnected fun h => by
        have := isPreconnected_iff_preconnectedSpace.1 h
        have : Nat.card (ConnectedComponents ↥(core a ∪ core b)ᶜ) ≤ 1 :=
          Finite.card_le_one_iff_subsingleton.2 inferInstance
        omega
    obtain ⟨b', hb', hbp', hbr, hbc, hRb'⟩ : ∃ b' : ℝ × ℝ → S.carrier, IsAnnularBand (𝓡 2) b' ∧
        IsOrientationPreserving planeManifoldOrientation S.orientation b' ∧
        range b' = range b ∧ core b' = core b ∧ ∀ q, b' q ∈ R ↔ q.2 ≤ 0 :=
      hRb.elim (fun h => ⟨b, hb, hbp, rfl, rfl, h⟩) fun h => ⟨fun q => b (-q), hb.comp_neg,
        positive_comp_neg hb hbp, range_comp_neg b, core_comp_neg b,
        fun q => (h (-q)).trans (by simp)⟩
    rw [← hbr] at hab hbV
    rw [← hbc] at hcd hTV hdc hor ⊢
    have hPa : Disjoint (range a) P := disjoint_left.2 fun x hx => (haU hx).2
    have hPb : Disjoint (range b') P := disjoint_left.2 fun x hx => (hbV hx).2
    rcases hT.subset_or_subset isOpen_interior hR.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun x hx => by
        by_cases hxR : x ∈ R
        exacts [Or.inl ((hor x hxR).resolve_right (hTV hx)), Or.inr hxR]) with hTR | hTR
    · obtain ⟨h, hW, h₀⟩ := exists_isPairSide ha hb' hap hbp' hab (disjoint_empty _)
        (disjoint_empty _) hcc.isPreconnected hdc.isPreconnected hR hRc (disjoint_empty _) hor hRa
        hRb'
      obtain ⟨h', -, -, h₁⟩ := exists_other_side hS h₀ hW hPa hPb
        (hPT.trans (hTR.trans interior_subset))
      obtain ⟨h2, h3⟩ := (isBoundingPair_core_iff hS h₁).1 (by rwa [core_comp_neg, core_comp_neg])
      exact ⟨h', _, _, h2, h3, h₁, core_comp_neg a, core_comp_neg b'⟩
    · obtain ⟨h, -, h₁⟩ := exists_isPairSide ha hb' hap hbp' hab hPa hPb hcc.isPreconnected
        hdc.isPreconnected hR hRc (disjoint_left.2 fun x hx hxP => hTR (hPT hxP) hx) hor hRa hRb'
      obtain ⟨h2, h3⟩ := (isBoundingPair_core_iff hS h₁).1 hcd
      exact ⟨h, a, b', h2, h3, h₁, rfl, rfl⟩

/-- A homeomorphism carries bounding pairs to bounding pairs. -/
private theorem isBoundingPair_image {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X) {A B : Set X}
    (h : IsBoundingPair A B) : IsBoundingPair (e '' A) (e '' B) := by
  obtain ⟨hA, hB, hd, hAc, hBc, hcard, hiso⟩ := h
  have hc : ∀ {C : Set X}, IsConnected Cᶜ → IsConnected (e '' C)ᶜ := fun h => by
    rw [← image_compl_eq e.bijective]
    exact h.image e e.continuous.continuousOn
  refine ⟨hA.image e.isEmbedding, hB.image e.isEmbedding, (disjoint_image_iff e.injective).2 hd,
    hc hAc, hc hBc, ?_, fun h => hiso ?_⟩
  · rw [← image_union, ← image_compl_eq e.bijective]
    exact (FinitePieces.card_connectedComponents_congr (e.image _).symm).trans hcard
  · simpa [image_image] using h.image e.symm

/-- **Bounding pairs of topological curves.**  Two subsets `A` and `B` of a closed connected
oriented surface of genus `g` form a `Surface.IsBoundingPair` exactly when a homeomorphism that
moves every set by an isotopy carries them to the cores of bands that form a
`Canon.IsBoundingPair`, without marked points, with both sides of positive genus. -/
theorem isBoundingPair_iff_exists_homeomorph [ConnectedSpace S.carrier] {g : ℕ}
    (hS : Canon.IsSurfaceOfType g 0 S.carrier) {A B : Set S.carrier} :
    IsBoundingPair A B ↔ ∃ F : S.carrier ≃ₜ S.carrier,
      (∀ K, IsotopicWithCompactSupport K (F '' K)) ∧ ∃ h a b, 0 < h ∧ h + 1 < g ∧
        Canon.IsBoundingPair S.orientation ∅ h a b ∧ core a = F '' A ∧ core b = F '' B := by
  constructor
  · intro hAB
    obtain ⟨F, x, hF, hx⟩ := exists_homeomorph_forall_image_eq_range (a := ![A, B])
      (Fin.forall_fin_two.2 ⟨hAB.1, hAB.2.1⟩) fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, hAB.2.2.1, hAB.2.2.1.symm, absurd rfl hij]
    have h0 : F '' A = (x 0).range := hx 0
    have h1 : F '' B = (x 1).range := hx 1
    refine ⟨F, hF, ?_⟩
    rw [h0, h1]
    exact (isBoundingPair_iff hS isClosed_empty (disjoint_empty _) (disjoint_empty _)).2
      ⟨h0 ▸ h1 ▸ isBoundingPair_image F hAB, ∅, empty_subset _, isPreconnected_empty, subset_rfl⟩
  · rintro ⟨F, -, h, a, b, h0, h1, hab, ha, hb⟩
    have := isBoundingPair_image F.symm ((isBoundingPair_core_iff hS hab).2 ⟨h0, h1⟩)
    rwa [ha, hb, ← image_comp, ← image_comp, F.symm_comp_self, image_id, image_id] at this

end Published.Links.BoundingPair
