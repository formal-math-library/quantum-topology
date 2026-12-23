/-
The exterior of a knot in a crosswise gluing of its closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CollarExchange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Insertion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CrossGluingCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.HandledTorusCut

/-!
# Closures of knots with handles

The closure of the exterior of a knot by an annulus and the product of a torus with handles and the
circle are cut along a torus each and glued crosswise.  The new manifold is a closure of the
exterior by the torus with handles without an annulus.

## Main results

* `InstantonKnot.IsCrossGluing.elim_symm_eq`: functions that are constant along the collars.
* `InstantonKnot.exists_isInsertion`: what the new manifold is made of.
-/

open scoped Manifold ContDiff
open Set Topology Function Real
open Manifold (FlatTorus)
open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- Functions that agree on the collars and are constant along them are so on the gluing. -/
theorem IsCrossGluing.elim_symm_eq {S Y₁ Y₂ Z A : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace Y₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) 1 Y₁] [TopologicalSpace Y₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) 1 Y₂] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) 1 Z]
    {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
    {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
    {Ψ : Y₁ ⊕ Y₂ ≃ Z} (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) {τ₁ : Y₁ → A} {τ₂ : Y₂ → A}
    {k : S → A} (h₁ : ∀ p, τ₁ (u₁ p) = k p.1) (h₂ : ∀ p, τ₂ (u₂ p) = k p.1) (p : S × ℝ) :
    Sum.elim τ₁ τ₂ (Ψ.symm (v₁ p)) = k p.1 ∧ Sum.elim τ₁ τ₂ (Ψ.symm (v₂ p)) = k p.1 := by
  obtain ⟨p, t⟩ := p
  rcases le_or_gt t 0 with ht | ht
  · have e1 : Ψ (.inl (u₁ (p, t))) = v₁ (p, t) := X.isReglued.apply_of_nonpos (.inl p) t ht
    have e2 : Ψ (.inr (u₂ (p, t))) = v₂ (p, t) := X.isReglued.apply_of_nonpos (.inr p) t ht
    rw [← e1, ← e2, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
    exact ⟨h₁ _, h₂ _⟩
  · have e1 : Ψ (.inr (u₂ (p, t))) = v₁ (p, t) := X.isReglued.apply_of_pos (.inr p) t ht
    have e2 : Ψ (.inl (u₁ (p, t))) = v₂ (p, t) := X.isReglued.apply_of_pos (.inl p) t ht
    rw [← e1, ← e2, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
    exact ⟨h₂ _, h₁ _⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {F P : Type} {g : ℕ} {N : Set (Circle × Circle)} {J : Circle × Circle → F} {Q : F × Circle → P}

theorem arctan_sideSign_mul_thickness (k : Fin 2) :
    arctan (sideSign k * thickness) = sideSign k * (2 * π / 5) := by
  fin_cases k <;> simp [sideSign, arctan_thickness, arctan_neg]

/-- The ends of the thick collar of the torus over a circle. -/
theorem handleCollar_thickness (k : Fin 2) (x : FlatTorus 2) :
    handleCollar J Q (x, sideSign k * thickness) =
      Q (J (FlatTorus.piCircle x 0, Circle.exp (sideSign k * (π / 10))),
        FlatTorus.piCircle x 1) := by
  rw [handleCollar, torusBand, arctan_sideSign_mul_thickness, zero_add,
    show 1 / 4 * (sideSign k * (2 * π / 5)) = sideSign k * (π / 10) by ring]

/-- The ends of the thick collar of the torus over the middle circle. -/
theorem inclM_collar_eq (k : Fin 2) (z : Circle) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {x : FlatTorus 2}
    (h0 : FlatTorus.piCircle x 0 = turnPoint k z)
    (h1 : FlatTorus.piCircle x 1 = Circle.exp (π * t)) :
    inclM (collar (T := T) k (z, t)) = middleCollar T (x, -(sideSign k * thickness)) := by
  rw [← inclT_edge k z ⟨t, ht⟩, inclT, middleCollar]
  refine congrArg (gluing T).inr (Subtype.ext ?_)
  change torusPoint _ _ _ = torusPoint _ _ _
  rw [torusBand, h0, h1, arctan_neg, arctan_sideSign_mul_thickness]
  refine congrArg (fun a => torusPoint _ a _) (congrArg Circle.exp ?_)
  fin_cases k <;> simp [sideSign, sideLevel] <;> ring

variable [CompactSpace M] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
  {oM : Manifold.Orientation (𝓡 3) M} {oY : Manifold.Orientation (𝓡 3) (Closed T)}
  {oP : Manifold.Orientation (𝓡 3) P} {oZ : Manifold.Orientation (𝓡 3) Z}
  {v₁ v₂ : FlatTorus 2 × ℝ → Z} {Ψ : Closed T ⊕ P ≃ Z}

/-- **The exterior of a knot and the product of the circle with a surface make up the crosswise
gluing** of a closure with the product of a torus with handles and the circle. -/
theorem exists_isInsertion (hT : T.PreservesOrientation oM)
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    (hJ : IsHandledTorus g N J) (hQ : Bijective Q)
    (hQ' : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q)
    (X : IsCrossGluing oY oP oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ) {η : P → ℂ}
    (hη : IsCircleMap η) (hη' : ∀ y b, η (Q (y, b)) = -b) :
    ∃ G : Circle × ↥(handleBand J)ᶜ → Z,
      IsInsertion (annulusClosure hT hY) oZ (range fun p => middleCollar T (p, 0))ᶜ
        (fun y => Ψ (.inl y)) (handleEdge hJ) G (Sum.elim (surfaceDual T) η ∘ Ψ.symm) ∧
      ∀ {τ₁ : Closed T → ℂ} {τ₂ : P → ℂ} {k : FlatTorus 2 → ℂ},
        (∀ p, τ₁ (middleCollar T p) = k p.1) → (∀ p, τ₂ (handleCollar J Q p) = k p.1) → ∀ b y,
          Sum.elim τ₁ τ₂ (Ψ.symm (G (b, y))) = τ₂ (Q (y, b)) := by
  have := hJ.isOfType.t2Space
  obtain ⟨δ, hδ, hδ', hcover, hmeet⟩ := exists_homeomorph_exchange_collars X.isReglued thickness_pos
  have hcol : ∀ {τ₁ : Closed T → ℂ} {τ₂ : P → ℂ} {k : FlatTorus 2 → ℂ},
      (∀ p, τ₁ (middleCollar T p) = k p.1) → (∀ p, τ₂ (handleCollar J Q p) = k p.1) → ∀ z,
        Sum.elim τ₁ τ₂ (Ψ.symm (δ.symm z)) = Sum.elim τ₁ τ₂ (Ψ.symm z) := by
    intro τ₁ τ₂ k h1 h2 z
    obtain ⟨z, rfl⟩ := δ.surjective z
    rw [δ.symm_apply_apply]
    rcases hδ z with e | ⟨p, t, t', rfl, e⟩ | ⟨p, t, t', rfl, e⟩
    · rw [e]
    · rw [e, (X.elim_symm_eq h1 h2 _).1, (X.elim_symm_eq h1 h2 _).1]
    · rw [e, (X.elim_symm_eq h1 h2 _).2, (X.elim_symm_eq h1 h2 _).2]
  refine ⟨fun q => δ.symm (Ψ (.inr (Q (q.2, q.1)))), ?_, fun h1 h2 b y => ?_⟩
  · have hJE : ∀ {y : F} (b : Circle), y ∉ handleBand J →
        Q (y, b) ∉ handleCollar J Q '' (univ ×ˢ Ioo (-thickness) thickness) :=
      fun b hy => (apply_mem_image_handleCollar hQ.injective _ b).not.2 hy
    have hends : ∀ (k : Fin 2) x, δ (Ψ (.inl (middleCollar T (x, -(sideSign k * thickness))))) =
        Ψ (.inr (handleCollar J Q (x, sideSign k * thickness))) := fun k x => by
      fin_cases k
      · simpa [sideSign] using (hδ' x).1
      · simpa [sideSign] using (hδ' x).2
    have hη2 : ∀ p, η (handleCollar J Q p) = -(FlatTorus.piCircle p.1 1 : ℂ) := fun p => hη' _ _
    have hcirc := X.isCircleMap ⟨contMDiff_surfaceDual T, norm_surfaceDual T⟩ hη fun p =>
      .of_forall fun x => (surfaceDual_middleCollar x).trans (hη2 x).symm
    have hreg : ∀ y, η y = 1 → Manifold.angularForm (𝓡 3) η y ≠ 0 := fun y _ => by
      obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective y
      have h1 : ∀ z, z = Q (y, b) → Manifold.angularForm (𝓡 3) η z ≠ 0 →
          Manifold.angularForm (𝓡 3) η (Q (y, b)) ≠ 0 := by rintro _ rfl; exact id
      refine h1 (Q (y, b * Circle.exp 0)) (by simp) (angularForm_ne_zero_of_curve (c := -b)
        (γ := fun s => Q (y, b * Circle.exp s)) (by rw [norm_neg, Circle.norm_coe]) ?_
        (hη.contMDiff.mdifferentiableAt (by simp)) (.of_forall fun s => by simp [hη']))
      exact (hQ'.contMDiff.comp (contMDiff_const.prodMk (contMDiff_const.mul
        contMDiff_circleExp))).mdifferentiableAt (by simp)
    have hplus := image_inclM_eq (T := T) (.inl rfl)
      (fun _ _ _ hw => mem_rPlus_iff_top (hT := hT) hw) fun _ h => h.1
    have hminus := image_inclM_eq (T := T) (.inr rfl)
      (fun _ _ _ hw => mem_rMinus_iff_bottom (hT := hT) hw) fun _ h => h.1
    have h0 : (0 : ℝ) ∈ Ioo (-thickness) thickness := ⟨neg_neg_of_pos thickness_pos, thickness_pos⟩
    exact
      { image_rPlus := hplus.trans hminus.symm
        mem_of_dual := fun x hx => by
          obtain ⟨y, hy, e⟩ := (surfaceDual_eq_one_iff T _).1 hx
          have e' : (gluing T).inr y = inclM x := e
          exact hplus.ge ⟨y, ⟨hy, (inr_mem_range_inclM_iff y).1 ⟨x, e'.symm⟩⟩, e'⟩
        range_subset := fun y hy => by
          rintro ⟨p, rfl⟩
          exact (mem_range_inclM_iff _).1 hy ⟨_, ⟨mem_univ _, h0⟩, rfl⟩
        isOpen := (isCompact_range ((isLocalDiffeomorph_middleCollar T).contMDiff.continuous.comp
          (by fun_prop))).isClosed.isOpen_compl
        injOn := fun x _ y _ e => Sum.inl_injective (Ψ.injective e)
        isLocalDiffeomorphAt := X.isLocalDiffeomorphAt_inl
        preservesAt := X.preservesAt_inl
        isEmbedding_edge := fun k => ((handleEdge hJ k).continuous.isClosedEmbedding
          fun z w e => ((handleEdge_eq_iff hJ).1 e).2).isEmbedding
        disjoint_edge := fun j k hjk => disjoint_left.2 <| by
          rintro _ ⟨z, rfl⟩ ⟨w, e⟩
          exact hjk ((handleEdge_eq_iff hJ).1 e).1.symm
        boundary_eq := boundary_eq_iUnion_handleEdge hJ
        continuous := δ.symm.continuous.comp <| continuous_iff_continuousAt.2 fun q => by
          have h1 : Q (q.2, q.1) ∉ range fun p => handleCollar J Q (p, 0) := by
            rintro ⟨p, hp⟩
            exact hJE q.1 q.2.2 ⟨(p, 0), ⟨mem_univ _, h0⟩, hp⟩
          exact (X.isLocalDiffeomorphAt_inr _ h1).contMDiffAt.continuousAt.comp
            (f := fun q : Circle × ↥(handleBand J)ᶜ => Q (q.2, q.1))
            (hQ'.contMDiff.continuous.comp (by fun_prop)).continuousAt
        injective := fun q q' e => by
          have e1 := hQ.injective (Sum.inr_injective (Ψ.injective (δ.symm.injective e)))
          exact Prod.ext (congrArg Prod.snd e1) (Subtype.ext (congrArg Prod.fst e1))
        apply_edge := fun k z t ht => by
          let x : FlatTorus 2 := FlatTorus.piCircle.symm ![turnPoint k z, Circle.exp (π * t)]
          have hx : FlatTorus.piCircle x = ![turnPoint k z, Circle.exp (π * t)] :=
            FlatTorus.piCircle.apply_symm_apply _
          have h1 := handleCollar_thickness (J := J) (Q := Q) k x
          rw [hx] at h1
          refine (δ.symm_apply_eq).2 ?_
          refine Eq.trans ?_ (congrArg (fun y => δ (Ψ (.inl y))) (inclM_collar_eq (T := T) k z ht
            (congrFun hx 0) (congrFun hx 1))).symm
          exact (congrArg (fun y => Ψ (.inr y)) h1).symm.trans (hends k x).symm
        cover := eq_univ_of_forall fun z => by
          rcases hcover (δ z) with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
          · exact .inl ⟨y, (mem_range_inclM_iff y).2 hy, δ.injective e⟩
          · obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective y
            exact .inr ⟨(b, ⟨y, (apply_mem_image_handleCollar hQ.injective y b).not.1 hy⟩),
              (congrArg δ.symm e).trans (δ.symm_apply_apply z)⟩
        meet := fun x b y e => by
          obtain ⟨p, hp⟩ := hmeet _ ((mem_range_inclM_iff _).1 ⟨x, rfl⟩) _ (hJE b y.2)
            ((congrArg δ e).trans (δ.apply_symm_apply _))
          obtain ⟨k, hk⟩ : ∃ k, Q (y, b) = handleCollar J Q (p, sideSign k * thickness) := by
            rcases hp with hp | hp
            exacts [⟨0, by simpa [sideSign] using hp⟩, ⟨1, by simpa [sideSign] using hp⟩]
          rw [handleCollar_thickness] at hk
          rw [boundary_eq_iUnion_handleEdge hJ, mem_iUnion]
          refine ⟨k, turnPoint k (FlatTorus.piCircle p 0), Subtype.ext ?_⟩
          rw [coe_handleEdge, turnPoint_turnPoint]
          exact (congrArg Prod.fst (hQ.injective hk)).symm
        isCircleMap := hcirc.1
        regular := hcirc.2 (fun y => surfaceDual_regular T) hreg
        dual_apply := fun y _ => congrArg (Sum.elim (surfaceDual T) η) (Ψ.symm_apply_apply _)
        dual_product := fun b y => by
          refine (hcol (k := fun x => -(FlatTorus.piCircle x 1 : ℂ)) surfaceDual_middleCollar hη2
            _).trans ?_
          rw [Ψ.symm_apply_apply, Sum.elim_inr, hη'] }
  · rw [hcol h1 h2, Ψ.symm_apply_apply, Sum.elim_inr]

end FurtherProofs.InstantonKnot
