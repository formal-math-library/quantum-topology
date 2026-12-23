/-
Diagrams of links whose surface contains bands on the tori of the components.
-/
import Canon.Lemmas.FloerAnalysis.LINK.DiagramOf
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkDiagramExists
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.TorusPiece

/-!
# Diagrams with bands on the tori of the components

Every link in the three-sphere with at least one component has an admissible diagram whose surface
contains, for every component, a neighbourhood of a meridian and a parallel in the torus about that
component, with the two basepoints of the component on the parallel.

## Main results

* `FurtherNotions.KnotFloer.exists_linkPointed_isTorusPiece`.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.KnotFloer

open FloerAnalysis FloerAnalysis.Diag

/-- A number whose cosine is large is small up to whole turns. -/
theorem exists_int_abs_lt {ε x : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (h : Real.cos ε < Real.cos x) :
    ∃ (y : ℝ) (k : ℤ), |y| < ε ∧ x = y + k * (2 * π) := by
  obtain ⟨y, k, hy, rfl⟩ := Link.exists_eq_add_int_mul 0 x
  rw [zero_add, Real.cos_add_int_mul_two_pi] at h
  exact ⟨y, k, (cos_lt_cos_iff_abs h0 h1 hy).1 h, by rw [zero_add]⟩

section Lift

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [Nonempty X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {C : X × ℝ → M}

/-- An immersion of an open set of the plane into the middle of a product neighbourhood is a local
diffeomorphism to the surface. -/
theorem exists_lift_on (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    {τ : ℝ × ℝ → M} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ τ)
    (hτi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) τ p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : ∀ p ∈ U, τ p ∈ range (level C)) :
    ∃ G : ℝ × ℝ → X, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ G U ∧
      (∀ p ∈ U, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) G p)) ∧ ∀ p ∈ U, level C (G p) = τ p := by
  obtain ⟨G₀, hG₀, hl⟩ := Surgery.exists_contMDiff_lift hC hinj
    (γ := fun p : (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ)) => τ p)
    (hτ.comp contMDiff_subtype_val) (by rintro _ ⟨p, rfl⟩; exact hsub p p.2)
  set G : ℝ × ℝ → X := Function.extend Subtype.val G₀ fun _ => Classical.arbitrary X
  have hG : ∀ p : (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ)), G p = G₀ p :=
    Subtype.val_injective.extend_apply _ _
  have hGl : ∀ p ∈ U, level C (G p) = τ p := fun p hp => (congrArg _ (hG ⟨p, hp⟩)).trans (hl _)
  have hGs : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ G p := fun p hp =>
    (contMDiffAt_subtype_iff (U := ⟨U, hU⟩) (x := ⟨p, hp⟩)).1
      ((hG₀ ⟨p, hp⟩).congr_of_eventuallyEq (.of_forall hG))
  refine ⟨G, fun p hp => (hGs p hp).contMDiffWithinAt, fun p hp => ?_, hGl⟩
  have hτG : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) τ p = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (level C ∘ G) p :=
    (Filter.EventuallyEq.mfderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hp) hGl)).symm
  have hi := hτi p
  rw [hτG, mfderiv_comp p ((Surgery.contMDiff_level hC).mdifferentiable (by simp) _)
    ((hGs p hp).mdifferentiableAt (by simp))] at hi
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) G p
  have hD : Injective D := Injective.of_comp hi
  exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp)).1 hD⟩

end Lift

/-- The torus about a component of a link, read in two angles, is an immersion. -/
theorem contMDiff_torus {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (i : Fin n) (a θ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
        (fun p : ℝ × ℝ => T i (a + p.1, (Circle.exp (θ + p.2) : ℂ))) ∧
      ∀ p : ℝ × ℝ, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
        (fun p : ℝ × ℝ => T i (a + p.1, (Circle.exp (θ + p.2) : ℂ))) p) := by
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm
  have he : (fun p : ℝ × ℝ => T i (a + p.1, (Circle.exp (θ + p.2) : ℂ))) =
    Link.torusMap T i a θ ∘ e := rfl
  have hT := Link.contMDiff_torusMap T i a θ
  rw [he]
  refine ⟨hT.comp e.contDiff.contMDiff, fun p => ?_⟩
  rw [mfderiv_comp p (hT.mdifferentiable (by simp) _) e.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, e.fderiv]
  exact (Link.injective_mfderiv_torusMap T i a θ _).comp e.injective

/-- **Every link in the three-sphere has an admissible diagram with bands on its tori.** -/
theorem exists_linkPointed_isTorusPiece {l : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (hl : 1 ≤ l) :
    ∃ (P : Link.LinkPointed l) (ε : ℝ) (G : Fin l → ℝ × ℝ → P.D.Surface),
      P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id ∧ P.D.IsAdmissible ∧ 0 < ε ∧ ε < 1 ∧
      (∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c)) ∧
      Pairwise fun c c' => Disjoint (G c '' cross ε) (G c' '' cross ε) := by
  obtain ⟨g, H₁, H₂, X, tX, cX, mX, oX, C, α, β, w, L', T, a, θ, ε, hsys, hdiag, hmem, hadm, hε,
    hε1, hw, hband, hmer, hβ⟩ := Link.exists_tubeDiagram L hl
  have : CompactSpace X := hsys.isOfType.compactSpace
  have : T2Space X := hsys.isOfType.t2Space
  have : ConnectedSpace X := hsys.isOfType.connectedSpace
  obtain ⟨S, tS, cS, rS, hT, hne, hcpt, hconn, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure hsys.isOfType oX (finite_empty (α := X))
  have hc := hsys.isComplexHeegaardDiagram hoS hΦ
  have hd : 0 < g + l - 1 := (hmer ⟨0, hl⟩).choose.pos
  -- the tori
  set τ : Fin l → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun i p =>
    T i (a i + p.1, (Circle.exp (θ i + p.2) : ℂ))
  have hτ : ∀ {i p j q}, τ i p = τ j q ↔
      i = j ∧ Circle.exp p.1 = Circle.exp q.1 ∧ Circle.exp p.2 = Circle.exp q.2 := by
    intro i p j q
    constructor
    · intro h
      obtain ⟨rfl, hv, k, hk⟩ := T.injective h
      refine ⟨rfl, Circle.exp_eq_exp.2 ⟨k, by linarith⟩, ?_⟩
      rw [Circle.coe_inj, Circle.exp_add, Circle.exp_add] at hv
      exact mul_left_cancel hv
    · rintro ⟨rfl, h1, h2⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
      show T i (a i + p.1, _) = T i (a i + q.1, _)
      rw [hk, ← add_assoc, T.apply_add_int_mul, Circle.exp_add, Circle.exp_add, h2]
  have hε2 : 0 < 2 * ε := by positivity
  have hsub : ∀ i, ∀ p ∈ cross (2 * ε), τ i p ∈ range (level C) := by
    intro i p hp
    rcases hp with hp | hp
    · obtain ⟨y, k, hy, hk⟩ := exists_int_abs_lt hε2 hε1 hp
      show T i (a i + p.1, _) ∈ _
      rw [hk, ← add_assoc, T.apply_add_int_mul]
      exact hband i _ _ (Or.inl (by rw [add_sub_cancel_left]; exact hy.le))
    · obtain ⟨y, k, hy, hk⟩ := exists_int_abs_lt hε2 hε1 hp
      show T i (_, (Circle.exp (θ i + p.2) : ℂ)) ∈ _
      rw [hk, ← add_assoc, Circle.exp_eq_exp.2 ⟨k, rfl⟩]
      exact hband i _ _ (Or.inr hy.le)
  choose G hG hGd hGl using fun i => exists_lift_on hsys.isLocalDiffeomorph hsys.injective
    (contMDiff_torus T i (a i) (θ i)).1 (contMDiff_torus T i (a i) (θ i)).2 (isOpen_cross (2 * ε))
    (hsub i)
  have hlev : ∀ {x y}, level C x = level C y ↔ x = y := hsys.isEmbedding_level.injective.eq_iff
  have hι : ∀ x, level (IsSmoothDiagram.pullCollar Φ C) (Φ.symm x) = level C x := fun x =>
    congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply x)
  have hab : ∀ k u, level (IsSmoothDiagram.pullCollar Φ C) ((Φ.symm ∘ α k) u) = (level C ∘ α k) u ∧
      level (IsSmoothDiagram.pullCollar Φ C) ((Φ.symm ∘ β k) u) = (level C ∘ β k) u := fun k u =>
    ⟨hι _, hι _⟩
  have hw' : ∀ i, level (IsSmoothDiagram.pullCollar Φ C) ((Φ.symm ∘ w) i) = (level C ∘ w) i :=
    fun i => hι _
  have hx : ∀ x : ℝ, (x, (0 : ℝ)) ∈ cross (2 * ε) := fun x =>
    mem_cross_of_snd hε2 hε1 (by rwa [abs_zero])
  have hy : ∀ x : ℝ, ((0 : ℝ), x) ∈ cross (2 * ε) := fun x =>
    mem_cross_of_fst hε2 hε1 (by rwa [abs_zero])
  have hΦi : ∀ {x y}, Φ.symm x = Φ.symm y ↔ level C x = level C y :=
    Φ.symm.injective.eq_iff.trans hlev.symm
  have hGτ : ∀ {i p j q}, p ∈ cross (2 * ε) → q ∈ cross (2 * ε) → (Φ.symm (G i p) = Φ.symm (G j q) ↔
      i = j ∧ Circle.exp p.1 = Circle.exp q.1 ∧ Circle.exp p.2 = Circle.exp q.2) :=
    fun {i p j q} hp hq => by rw [hΦi, hGl i p hp, hGl j q hq]; exact hτ
  refine ⟨.ofComplex hc hd hab hw' fun i => Φ.symm (G i (2 * ε / 2, 0)), 2 * ε,
    fun i p => Φ.symm (G i p),
    Link.LinkPointed.isDiagramOfLink_ofComplex hc hd hab hw' (fun i => (hι _).trans ?_) hdiag hmem,
    (PointedDiagram.isAdmissible_ofComplex_iff hc hd hab hw').2 hadm, hε2, hε1,
    fun i => ⟨Φ.symm.contMDiff.comp_contMDiffOn (hG i), fun p hp => ?_,
      fun p hp q hq => (hGτ hp hq).trans (and_iff_right rfl), ?_, fun k => ?_, ?_, rfl⟩,
    fun i j hij => ?_⟩
  · rw [hGl i _ (hx _), mul_div_cancel_left₀ _ two_ne_zero, add_zero]
  · have h := mfderiv_comp p (Φ.symm.contMDiff.mdifferentiable (by simp) _)
      (((hG i).contMDiffAt ((isOpen_cross _).mem_nhds hp)).mdifferentiableAt (by simp))
    exact h ▸ (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (G i p)).bijective.comp (hGd i p hp)
  · obtain ⟨k, hk, hk'⟩ := hmer i
    refine ⟨k, ?_, fun k' h => disjoint_left.2 ?_⟩
    · refine subset_antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := hk ▸ mem_range_self u
        obtain ⟨t, rfl⟩ := Circle.exp_surjective v
        refine ⟨t - θ i, hΦi.2 ?_⟩
        rw [hGl i _ (hy _), add_zero, add_sub_cancel]
        exact hv
      · rintro _ ⟨t, rfl⟩
        obtain ⟨u, hu⟩ := hk.symm ▸ mem_range_self (Circle.exp (θ i + t))
        refine ⟨u, hΦi.2 ?_⟩
        rw [hGl i _ (hy _), add_zero]
        exact hu
    · rintro _ ⟨u, rfl⟩ ⟨p, hp, h'⟩
      exact disjoint_left.1 (hk' k' h) ⟨u, (hΦi.1 h').symm.trans (hGl i p hp)⟩
        ⟨_, ⟨mem_univ _, by simp⟩, rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨p, hp, h'⟩
    exact hβ i _ _ (by rw [add_sub_cancel_left]; exact (abs_lt.2 hp.1).le) (abs_lt.2 hp.2).le
      (mem_iUnion.2 ⟨k, u, (hΦi.1 h').symm.trans
        (hGl i p (mem_cross_of_fst hε2 hε1 (abs_lt.2 hp.1)))⟩)
  · refine hΦi.2 ?_
    rw [hGl i _ (hx _), hw, mul_div_cancel_left₀ _ two_ne_zero, add_zero, sub_eq_add_neg]
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact hij ((hGτ hq hp).1 h).1.symm

end FurtherNotions.KnotFloer
