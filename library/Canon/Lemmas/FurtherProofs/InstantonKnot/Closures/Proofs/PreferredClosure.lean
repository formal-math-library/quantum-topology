/-
The preferred closure of a knot is unique.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.Genus
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.OneAnnulus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AdaptedCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AnnulusLog
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.AuxiliarySurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Crossings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotExteriors
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SmoothModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TorusIsotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official

/-!
# The preferred closure of a knot

A preferred closure of a knot differs from the closure of a Seifert map by a regluing along a torus.
The gluing map keeps the meridian and the class of the capped Seifert surface, so it is isotopic to
the identity, and the two closed manifolds are diffeomorphic.

## Main results

* `InstantonKnot.exists_isReglued_annulusClosure`: the regluing.
* `InstantonKnot.exists_isotopy_id_of_isPreferredClosure`: the isotopy.
-/

open Set Topology Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

section Exterior

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {j : M → Z}

/-- The boundary of the exterior of a knot is a torus, so it is path-connected. -/
theorem isPathConnected_boundary_of_isKnotExterior (h : γ.IsKnotExterior K j oZ) :
    IsPathConnected ((𝓡∂ 3).boundary M) := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hT : IsTubeExterior γ T j oZ := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [h1.isInducing.isPathConnected_iff]
  have h8 : j '' (𝓡∂ 3).boundary M = range (torusMap T) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hT.mem_boundary_iff x).1 hx
    · rintro ⟨q, rfl⟩
      obtain ⟨x, hx⟩ := h4.superset
        (T.isClosed_exterior.frontier_subset ((exists_torusMap_eq_iff T _).1 ⟨q, rfl⟩))
      exact ⟨x, (hT.mem_boundary_iff x).2 ⟨q, hx.symm⟩, hx⟩
  rw [h8]
  exact isPathConnected_range (contMDiff_torusMap T).continuous

/-- The boundary of the exterior of a knot is connected, so it meets the annuli. -/
theorem meets_annuli_of_isKnotExterior (h : γ.IsKnotExterior K j oZ) :
    ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty := by
  intro x hx
  have hB := (isPathConnected_boundary_of_isKnotExterior h).isConnected.isPreconnected
  obtain ⟨-, -, -, -, -, hn, -⟩ := h
  let i : Fin γ.numAnnuli := ⟨0, hn ▸ Nat.two_pos⟩
  exact ⟨γ.collar i (1, 0), hB.subset_connectedComponentIn hx subset_rfl
    (γ.collar_subset i (mem_range_self _)), mem_iUnion.2 ⟨i, (1, 0), by simp, rfl⟩⟩

end Exterior

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}
  {T : Knot.Tube K} {F : Set Z} {δ : ℝ} {θ : Z → ℂ} {η : Closed T → ℂ}

/-- The map `η` of the closure by an annulus to the circle is a collapse of the angle on the
thickened annulus. -/
structure IsStraight (T : Knot.Tube K) (δ : ℝ) (η : Closed T → ℂ) : Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  continuous : Continuous η
  norm_eq_one : ∀ y, ‖η y‖ = 1
  apply_inclT : ∀ q, η (inclT q) = collapse δ q.2.1

/-- The extension of a Seifert map is straight on the thickened annulus. -/
theorem IsSeifertMap.isStraight (h : IsSeifertMap T F δ θ oZ) :
    IsStraight T δ (cappedDual T δ θ) where
  pos := h.pos
  le_one := h.le_one
  continuous := h.contMDiff_cappedDual.continuous
  norm_eq_one := h.norm_cappedDual
  apply_inclT q := by
    rw [inclT, h.cappedDual_inr]
    exact congrArg (fun z : Circle => collapse δ z) (torusCoord_zero _ _ _)

variable [CompactSpace Z] {G : KnotClosure K oZ} (hT : T.PreservesOrientation oZ)
  {oY : Manifold.Orientation (𝓡 3) (Closed T)}
  (hY : (oZ.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
  {μ : G.M ≃ₜ Shell T} {e : Fin G.sutures.numAnnuli ≃ Fin (meridianSutures T oZ hT).numAnnuli}

include hY in
/-- A closure of a knot by an annulus differs from the standard one by a regluing, and off the
surfaces the capped Seifert surfaces correspond if they do so on the exterior. -/
theorem exists_isReglued_annulusClosure (h : IsStraight T δ η) (hG : G.closure.genusT = 0)
    (hμ : IsSuturedDiffeo G.sutures (meridianSutures T oZ hT) μ e) {ζ : G.Y → ℂ}
    (hζ : Continuous ζ) (hζ1 : ∀ y, ‖ζ y‖ = 1)
    (hc : SameClassOn univ (ζ ∘ G.closure.inclM) (η ∘ inclM ∘ μ)) {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [CompactSpace S] [ConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) {u : S × ℝ → G.Y}
    (hu : IsOpenEmbedding u) (hd : IsDual G.closure.dual u) :
    ∃ (v : S × ℝ → Closed T) (φ : S ≃ₜ S) (Ψ : G.Y ≃ Closed T),
      IsReglued u v φ Ψ ∧ oS.HomeomorphPreserves oS φ ∧ IsDual (annulusClosure hT hY).dual v ∧
        (∀ x ∉ G.sutures.rMinus, Ψ (G.closure.inclM x) = inclM (μ x)) ∧
          SameClassOn (range fun p => u (p, 0))ᶜ ζ (η ∘ Ψ) := by
  have hb := meets_annuli_of_isKnotExterior G.isKnotExterior
  have hb' := meets_annuli_of_isKnotExterior (isKnotExterior_meridianSutures hT)
  -- the logarithm on the exterior
  obtain ⟨a, ha, haθ⟩ := hc
  rw [continuousOn_univ] at ha
  -- the logarithm on the thickened annulus
  obtain ⟨τ₀, hτ₀⟩ := exists_homeomorph_auxiliary_of_equiv hb hb' e G.closure
    (annulusClosure hT hY) hG
  obtain ⟨τ, b, hτ, hbc, hab, hbθ⟩ := exists_auxiliary_log h.pos h.le_one G.closure e (τ₀ := τ₀)
    hτ₀ hζ hζ1 ha fun i z t ht => by
      refine Eq.trans ?_ (haθ (G.sutures.collar i (z, t)) trivial)
      show _ = η (inclM (μ _))
      rw [hμ.apply_collar i z t (abs_le.2 ht)]
      refine Eq.trans ?_ (congrArg η ((annulusClosure hT hY).glue (e i) z ⟨t, ht⟩))
      exact (h.apply_inclT (⟨t, ht⟩, annulusEdge (e i) z)).symm
  -- the comparison
  obtain ⟨i⟩ : Nonempty (Fin G.sutures.numAnnuli) := ⟨e.symm (0 : Fin 2)⟩
  obtain ⟨v, φ, Ψ, h1, h2, h3, h4, h5⟩ := exists_oriented_isReglued_closure hb i
    hμ.isSuturedHomeomorph G.closure (annulusClosure hT hY) (τ := τ) hτ oS hu hd
  refine ⟨v, φ, Ψ, h1, h2, h3, h4, ?_⟩
  rw [show (range fun p => u (p, 0)) = G.closure.surface from
    Set.ext fun y => (hd.eq_one_iff y).symm.trans (G.closure.dual_eq_one y)]
  refine sameClassOn_compl_surface (GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hb) G.closure
    ha hbc hab (fun x hx => ?_) fun q hq => ?_
  · exact (congrArg η (h4 x hx)).trans (haθ x trivial)
  · exact (congrArg η (h5 q hq)).trans ((h.apply_inclT (q.1, τ q.2)).trans (hbθ q))

/-- The gluing map between a preferred closure and the standard one is isotopic to the identity. -/
theorem exists_isotopy_id_of_isPreferredClosure (h : IsStraight T δ η) (hG : IsPreferredClosure G)
    (hμ : IsSuturedDiffeo G.sutures (meridianSutures T oZ hT) μ e) {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S] (s : Surface.ClosedOriented S 1)
    {u : S × ℝ → G.Y} {v : S × ℝ → Closed T} {φ : S ≃ₜ S} {Ψ : G.Y ≃ Closed T}
    (hre : IsReglued u v φ Ψ) (hφ : s.orientation.HomeomorphPreserves s.orientation φ)
    (hd : IsDual G.closure.dual u)
    (hΨ : ∀ x ∉ G.sutures.rMinus, Ψ (G.closure.inclM x) = inclM (μ x))
    (hc : SameClassOn (range fun p => u (p, 0))ᶜ G.cappedDual (η ∘ Ψ)) :
    ∃ H : C(unitInterval × S, S), (∀ p, H (0, p) = φ p) ∧ (∀ p, H (1, p) = p) ∧
      ∀ t, Function.Bijective fun p => H (t, p) := by
  have htori := GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli
    (meets_annuli_of_isKnotExterior G.isKnotExterior)
  obtain ⟨i⟩ : Nonempty (Fin G.sutures.numAnnuli) := ⟨e.symm (0 : Fin 2)⟩
  have hu := hre.isOpenEmbedding_source
  have hv := hre.isOpenEmbedding_target
  -- the two edges as loops of the surface
  let J : S ≃ₜ G.closure.surface :=
    ((hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph).trans <| Homeomorph.setCongr <|
      Set.ext fun y => (hd.eq_one_iff y).symm.trans (G.closure.dual_eq_one y)
  have hmem (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (z : Circle) :
      G.closure.inclM (G.sutures.collar i (z, σ)) ∈ G.closure.surface := by
    rcases hσ with rfl | rfl
    · exact .inl ⟨_, (G.sutures.mem_rPlus_iff i _).2 le_rfl, rfl⟩
    · exact G.closure.top_eq_bottom.superset
        (.inl ⟨_, (G.sutures.mem_rMinus_iff i _).2 le_rfl, rfl⟩)
  let E (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : C(Circle, G.closure.surface) :=
    ⟨fun z => ⟨_, hmem σ hσ z⟩, (G.closure.inclM.continuous.comp
      ((G.sutures.collar i).contMDiff.continuous.comp (by fun_prop))).subtype_mk _⟩
  let p : C(Circle, S) := (J.symm : C(G.closure.surface, S)).comp (E 1 (.inl rfl))
  let q : C(Circle, S) := (J.symm : C(G.closure.surface, S)).comp (E (-1) (.inr rfl))
  have hp (z : Circle) : u (p z, 0) = G.closure.inclM (G.sutures.collar i (z, 1)) :=
    congrArg Subtype.val (J.apply_symm_apply (E 1 (.inl rfl) z))
  have hq (z : Circle) : u (q z, 0) = G.closure.inclM (G.sutures.collar i (z, -1)) :=
    congrArg Subtype.val (J.apply_symm_apply (E (-1) (.inr rfl) z))
  have hpq : p.Homotopic q := (ContinuousMap.Homotopic.refl _).comp
    (PreferredClosure.loopsHomotopicIn_iff_homotopic.1 (hG.2.1 i))
  -- the gluing map takes one edge to the other
  have hμi (z : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      μ (G.sutures.collar i (z, σ)) = (meridianSutures T oZ hT).collar (e i) (z, σ) :=
    hμ.apply_collar i z σ (by rcases hσ with rfl | rfl <;> simp)
  have hvp (z : Circle) : v (p z, 0) = inclM ((meridianSutures T oZ hT).collar (e i) (z, 1)) := by
    rw [← hre.apply_of_nonpos _ _ le_rfl, hp, hΨ, hμi z 1 (.inl rfl)]
    rw [G.sutures.mem_rMinus_iff]
    norm_num
  have hφq (z : Circle) : φ (q z) = p z := by
    have h1 : v (φ (q z), 0) = v (p z, 0) := by
      refine (hre.apply_of_mem_rMinus htori i G.closure hd (continuous_inclM.comp μ.continuous) hΨ
        ((G.sutures.mem_rMinus_iff i _).2 le_rfl) (hq z)).trans ?_
      rw [hvp, comp_apply, hμi z (-1) (.inr rfl)]
      exact (inclM_collar_meridianSutures (e i) z).symm
    exact (Prod.mk.inj (hv.injective h1)).1
  have hφp : (φ : C(S, S)).comp q = p := ContinuousMap.ext hφq
  -- the class of the capped Seifert surface on the surface of the closure
  obtain ⟨T₁, _, -, -, -, ⟨hs₁, hn₁, -, -⟩, -⟩ := hG.2.2.1
  have hmid := hre.sameClassOn_middle hs₁.continuous hn₁ h.continuous h.norm_eq_one hc
  let c : C(S, Circle) := ⟨fun p => ⟨η (v (p, 0)), mem_sphere_zero_iff_norm.2 (h.norm_eq_one _)⟩,
    (h.continuous.comp (hv.continuous.comp
      (by fun_prop : Continuous fun p : S => (p, (0 : ℝ))))).subtype_mk _⟩
  have hcφ (γ : C(Circle, S)) : Circle.degree (c.comp ((φ : C(S, S)).comp γ)) =
      Circle.degree (c.comp γ) :=
    (sameClassOn_circle_iff.1 (hmid.comp γ.continuous.continuousOn (mapsTo_univ _ _))).symm
  refine exists_isotopy_id_of_torus s hφ (q := q) (fun f => ?_) hcφ ?_
  · rw [hφp]
    exact Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp hpq)
  · have ht : Continuous (turnPoint (e i)) := continuous_fst.comp (annulusEdge (e i)).continuous
    let t : Circle ≃ₜ Circle := ⟨⟨turnPoint (e i), turnPoint (e i), turnPoint_turnPoint (e i),
      turnPoint_turnPoint (e i)⟩, ht, ht⟩
    obtain ⟨l, hl, hlδ⟩ := exists_log_collapse h.pos h.le_one
    have h1 : Circle.degree (t : C(Circle, Circle)) = Circle.degree (c.comp p) :=
      sameClassOn_circle_iff.1 ⟨l ∘ t, (hl.comp t.continuous).continuousOn, fun z _ => by
        refine Eq.trans ?_ (hlδ (turnPoint (e i) z))
        show η (v (p z, 0)) = _
        rw [hvp]
        exact (congrArg η (inclT_edge (e i) z ⟨1, by norm_num⟩)).symm.trans
          (h.apply_inclT (_, annulusEdge (e i) z))⟩
    rw [← hcφ, hφp, ← h1, Int.isUnit_iff]
    exact Circle.degree_homeomorph t

include hY in
/-- **The preferred closure of a knot is unique.**  If the comparison `μ` of the exterior with that
of a tube keeps the class of the capped Seifert surface, then the closed manifold is that of the
standard closure.  The diffeomorphism keeps the surface of the closure, and on a given compact part
of the exterior it is the inverse of `μ`. -/
theorem exists_diffeomorph_of_isSuturedDiffeo [ConnectedSpace G.Y] (h : IsStraight T δ η)
    (hG : IsPreferredClosure G) (hμ : IsSuturedDiffeo G.sutures (meridianSutures T oZ hT) μ e)
    (hc : SameClassOn univ (G.cappedDual ∘ G.closure.inclM) (η ∘ inclM ∘ μ)) {P : Set (Shell T)}
    (hP : IsCompact P) (hPi : P ⊆ (𝓡∂ 3).interior (Shell T)) (hne : P.Nonempty) :
    ∃ f : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Y, oY.Preserves G.orientation f ∧
      SameClassOn univ (surfaceDual T) (G.closure.dual ∘ f) ∧
        ∀ x ∈ P, f (inclM x) = G.closure.inclM (μ.symm x) := by
  have hb := meets_annuli_of_isKnotExterior G.isKnotExterior
  -- a collar off the given part of the exterior
  have hint (x : Shell T) (hx : (𝓡∂ 3).IsInteriorPoint x) :
      (𝓡∂ 3).IsInteriorPoint (μ.symm x) := by
    by_contra h1
    have h2 : μ (μ.symm x) ∈ (𝓡∂ 3).boundary (Shell T) := by
      rw [← Brouwer.image_boundary_of_homeomorph (𝓡∂ 3) (𝓡∂ 3) μ]
      exact mem_image_of_mem _ (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).2 h1)
    rw [μ.apply_symm_apply] at h2
    exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 h2 hx
  have hbd (x : G.M) (hx : (𝓡∂ 3).IsInteriorPoint x) {A : Set G.M}
      (hA : A ⊆ (𝓡∂ 3).boundary G.M) : x ∉ A := fun h1 =>
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hA h1) hx
  have hR := G.sutures.boundary_eq.superset
  have hRp : G.sutures.rPlus ⊆ (𝓡∂ 3).boundary G.M := fun x hx => hR (.inl (.inl (.inl hx)))
  have hRm : G.sutures.rMinus ⊆ (𝓡∂ 3).boundary G.M := fun x hx => hR (.inl (.inl (.inr hx)))
  have hsurf (x : G.M) (hx : (𝓡∂ 3).IsInteriorPoint x) :
      G.closure.dual (G.closure.inclM x) ≠ 1 := fun h1 => by
    rcases (G.closure.dual_eq_one _).1 h1 with ⟨y, hy, e1⟩ | ⟨⟨t, w⟩, ht, e1⟩
    · exact hbd x hx hRp (G.closure.injOn_inclM_plus (disjoint_left.1
        G.sutures.disjoint_rPlus_rMinus hy) (hbd x hx hRm) e1 ▸ hy)
    · obtain ⟨i, z, -, rfl⟩ := G.closure.meet_plus x (hbd x hx hRm) t
        (by rw [show (t : ℝ) = 1 from ht]; norm_num) w e1.symm
      exact hbd _ hx (G.sutures.collar_subset i) (mem_range_self _)
  obtain ⟨S, _, _, _, _, _, _, oS, u, -, -, hu, hd, -, -, hdisj⟩ := exists_adaptedCollar
    G.orientation ⟨G.closure.contMDiff_dual, G.closure.norm_dual⟩ G.closure.dual_regular
    (by
      rw [show {y | G.closure.dual y = 1} = G.closure.surface from Set.ext G.closure.dual_eq_one]
      exact G.closure.isConnected_surface hb) (w := ∅)
    ⟨0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp, fun k => k.elim0⟩
    (K := G.closure.inclM '' (μ.symm '' P))
    ((hP.image μ.symm.continuous).image G.closure.inclM.continuous).isClosed (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hsurf _ (hint x (hPi hx)))
  obtain ⟨g, hg⟩ := PropertyP.exists_isOfType oS
  obtain rfl : g = 1 := by
    have h1 := G.closure.genus_eq_of_isDual hg hu hd
    rw [PreferredClosure.genus_eq_one hG] at h1
    exact_mod_cast h1
  obtain ⟨_, _, -, -, -, ⟨hs, hn, -, -⟩, -⟩ := hG.2.2.1
  obtain ⟨v, φ, Ψ, hre, hφ, hdv, hΨ, hc⟩ := exists_isReglued_annulusClosure hT hY h hG.1 hμ
    hs.continuous hn hc oS hu hd
  obtain ⟨H, H0, H1, HB⟩ := exists_isotopy_id_of_isPreferredClosure hT h hG hμ ⟨oS, hg⟩ hre hφ hd hΨ
    hc
  have hcl : IsClosed (u '' (univ ×ˢ Icc 0 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed
  obtain ⟨Φ, hΦ, hΦ', hΦΨ⟩ := hre.exists_homeomorph (IsReglued.refl hu) hcl H0 H1 HB
  replace hΦ' : ∀ p t, ∃ q, Φ (v (p, t)) = u (q, t) := fun p t => by
    obtain ⟨p, rfl⟩ := φ.surjective p
    exact ⟨_, hΦ' p t⟩
  -- on the exterior, off the collar, the homeomorphism is the given one
  let ν : Shell T ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ G.M := ⟨μ.symm.toEquiv, hμ.contMDiff_symm, hμ.contMDiff⟩
  let C := annulusClosure hT hY
  let W : Set (Shell T) := (𝓡∂ 3).interior (Shell T) ∩
    {x | G.closure.inclM (μ.symm x) ∉ u '' (univ ×ˢ Icc 0 1)}
  have hW : IsOpen W := ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).inter
    (hcl.isOpen_compl.preimage (G.closure.inclM.continuous.comp μ.symm.continuous))
  have hPW : P ⊆ W := fun x hx => ⟨hPi hx, fun h1 => disjoint_left.1 hdisj
    (image_subset_range _ _ h1) ⟨_, mem_image_of_mem _ hx, rfl⟩⟩
  have hΦW : ∀ x ∈ W, Φ (C.inclM x) = G.closure.inclM (ν x) := by
    intro x hx
    have h1 : Ψ (G.closure.inclM (μ.symm x)) = C.inclM x := by
      rw [hΨ _ (hbd _ (hint x hx.1) hRm), μ.apply_symm_apply]
      rfl
    rw [← h1]
    exact hΦΨ _ fun h2 => hx.2 (image_mono (prod_mono_right Ioo_subset_Icc_self) h2)
  have hloc : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ (C.inclM x) :=
    fun x hx => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (isLocalDiffeomorphAt_inclM _ hx.1)
      ((ν.isLocalDiffeomorph x).comp _ _ (isLocalDiffeomorphAt_inclM G.closure (hint x hx.1)))
      (eventually_of_mem (hW.mem_nhds hx) hΦW)
  have hor : ∀ x ∈ W, oY.PreservesAt G.orientation Φ (C.inclM x) := by
    intro x hx
    have h1 : (shellOrientation T oZ).Preserves G.orientationM ν :=
      Manifold.Orientation.Preserves.diffeomorph_symm (f := ν.symm) hμ.preserves
    have h2 := Manifold.Orientation.PreservesAt.comp
      (preservesAt_inclM G.closure (notMem_corners (hint x hx.1))) (h1 x)
      ((isLocalDiffeomorphAt_inclM G.closure (hint x hx.1)).mdifferentiableAt (by simp))
      (ν.mdifferentiable (by simp) x)
    exact .of_comp_right (preservesAt_inclM _ (notMem_corners hx.1))
      (h2.congr_of_eventuallyEq (eventually_of_mem (hW.mem_nhds hx) fun y hy => (hΦW y hy).symm))
      ((hloc x hx).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_inclM _ hx.1).mdifferentiableAt (by simp))
  have : ConnectedSpace (Closed T) := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  obtain ⟨f, hf, hfP, hfΦ⟩ := exists_diffeomorph_of_homeomorph Φ
    (isOpen_image_inclM C hW inter_subset_left)
    ((hne.mono hPW).image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hloc x hx).contMDiffAt.contMDiffWithinAt) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hor x hx) (hP.image C.inclM.continuous).isClosed (image_mono hPW)
  refine ⟨f, hf, ?_, fun x hx => (hfP (mem_image_of_mem _ hx)).trans (hΦW x (hPW hx))⟩
  · obtain ⟨ε, hε, hsign⟩ := hd.exists_band hu
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε :=
      continuous_abs.continuousAt.eventually_lt_const (by simpa using hε)
    have hdΦ : IsDual (G.closure.dual ∘ Φ) v := by
      refine ⟨hd.continuous.comp Φ.continuous, fun _ => hd.norm_eq_one _, fun z => ?_, fun p => ?_,
        fun p => ?_⟩
      · refine (hd.eq_one_iff _).trans ⟨?_, ?_⟩
        · rintro ⟨p, hp⟩
          exact ⟨p, Φ.injective ((hΦ p 0 le_rfl).trans hp)⟩
        · rintro ⟨p, rfl⟩
          exact ⟨p, (hΦ p 0 le_rfl).symm⟩
      · filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with t ht ht0
        obtain ⟨q, hq⟩ := hΦ' p t
        show 0 < (G.closure.dual (Φ (v (p, t)))).im
        rw [hq]
        exact (hsign q t ht).2.2 ht0
      · filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with t ht ht0
        obtain ⟨q, hq⟩ := hΦ' p t
        show (G.closure.dual (Φ (v (p, t)))).im < 0
        rw [hq]
        exact (hsign q t ht).1.2 ht0
    exact (hdv.sameClassOn hre.isOpenEmbedding_target hdΦ).trans
      (SameClassOn.of_homotopic hfΦ.symm hd.continuous hd.norm_eq_one)

end FurtherProofs.InstantonKnot
