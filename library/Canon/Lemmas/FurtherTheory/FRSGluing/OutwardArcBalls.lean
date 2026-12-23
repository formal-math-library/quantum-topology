/-
Balls with outward arcs exist.
-/
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.FurtherTheory.FRSGluing.ArcReading
import Canon.Lemmas.FurtherTheory.FRSGluing.OutwardArc
import Canon.Lemmas.FurtherTheory.FRSGluing.TwicePieces
import Canon.Lemmas.FurtherTheory.TwoPoint.SphereBalls

/-!
# Existence of balls with outward arcs

For every finite family of colours and coupons there is a disjoint union of round balls with one arc
each, directed outwards.

## Main definitions

* `FurtherTheory.FRSGluing.outwardBall M e`: one ball.
* `FurtherTheory.FRSGluing.unionFilling B B'`: two fillings side by side.

## Main results

* `FurtherTheory.FRSGluing.exists_isOutwardArcBalls`: the balls exist.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set
open DefectTQFT DefectTQFT.FRS DefectTQFT.ArcBall
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint toE3_spacePoint sqLength_spacePoint ofSpace_spacePoint)
open FurtherTheory.TwoPoint (spaceTurn det_spaceTurn spaceTurn_toE3)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

/-- The quarter turn of the sphere that carries the third axis to the first. -/
def backTurn : S2 → S2 :=
  Manifold.sphereEquiv spaceTurn.symm

/-- The turned point in space. -/
theorem val_backTurn (u : S2) :
    ((backTurn u).1 : EuclideanSpace ℝ (Fin 3)) = spaceTurn.symm u.1 := rfl

/-- The turn is undone by the rotation of space that reads the arc ball. -/
theorem rotation_spacePoint_backTurn (u : S2) :
    ArcBall.rotation (spacePoint (backTurn u)) = spacePoint u := by
  refine toE3_injective ?_
  rw [← spaceTurn_toE3, toE3_spacePoint, toE3_spacePoint]
  exact spaceTurn.apply_symm_apply _

/-- The turn is smooth. -/
theorem contMDiff_backTurn : ContMDiff (𝓡 2) (𝓡 2) ∞ backTurn :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  (Manifold.contMDiff_sphereEquiv (n := 2) spaceTurn.symm).of_le le_top

/-- The turn preserves orientation. -/
theorem preserves_backTurn : (ClosedOrientedManifold.sphere 2).orientation.Preserves
    (ClosedOrientedManifold.sphere 2).orientation backTurn := by
  refine (Manifold.preserves_sphereEquiv_iff 2 spaceTurn.symm).2 ?_
  have h := LinearEquiv.det_symm_mul_det spaceTurn.toLinearEquiv
  rw [det_spaceTurn, mul_one] at h
  exact h.symm ▸ one_pos

/-- The turn is injective. -/
theorem backTurn_injective : Function.Injective backTurn :=
  (Manifold.sphereEquiv spaceTurn.symm).injective

/-- The turn is onto. -/
theorem backTurn_surjective : Function.Surjective backTurn :=
  (Manifold.sphereEquiv spaceTurn.symm).surjective

/-- The poles are turned to the ends of the arc. -/
theorem backTurn_pole (b : Bool) : backTurn (ofSpace (pole b)) = endPoint (if b then 0 else 1) := by
  refine Subtype.ext ((val_backTurn _).trans ?_)
  rw [LinearIsometryEquiv.symm_apply_eq,
    val_ofSpace_of_sqLength (by cases b <;> simp [sqLength, pole]), coe_endPoint]
  have h : EuclideanSpace.single (0 : Fin 3) (ribbonSign (if b then 0 else 1)) =
      toE3 (ribbonSign (if b then 0 else 1), 0, 0) := by
    ext i
    fin_cases i <;> simp [toE3_apply]
  refine Eq.trans ?_ (congrArg spaceTurn h).symm
  rw [spaceTurn_toE3]
  cases b <;> simp [ArcBall.rotation_apply, pole, ribbonSign]

variable {C : Type u}

/-- The vector of the marked point is the image of `(0, 1, 0)`. -/
theorem mfderiv_backTurn_pole (c : Fin 2 → C) (b : Bool) :
    ((outwardMark c (if b then 0 else 1)).vec : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (backTurn ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  have key : ∀ p q : S2, p = q → ∀ (u : TangentSpace (𝓡 2) p) (v : TangentSpace (𝓡 2) q),
      CGP.spaceVector p u = CGP.spaceVector q v → (u : EuclideanSpace ℝ (Fin 2)) = v := by
    rintro p _ rfl u v h
    exact CGP.spaceVector_injective p h
  have hp : 0 < sqLength (pole b) := by cases b <;> simp [sqLength, pole]
  have ho : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (pole b) :=
    (contMDiffAt_ofSpace hp).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (backTurn ∘ ofSpace) (pole b) :=
    (contMDiff_backTurn.mdifferentiable (by simp) _).comp _ ho
  refine key _ _ (backTurn_pole b).symm _ _ ((CGP.spaceVector_sphereTangent _ _
    (CGP.inner_single_one (endPoint_one _))).trans (Eq.trans ?_
      (CGP.UnitBall.Model.spaceVector_mfderiv hd _).symm))
  have h1 := CGP.UnitBall.Model.spaceVector_mfderiv ho ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  rw [spaceVector_mfderiv_ofSpace hp] at h1
  have hs : DifferentiableAt ℝ (fun q => ((ofSpace q).1 : EuclideanSpace ℝ (Fin 3))) (pole b) :=
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    (((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)).comp _ ho).differentiableAt
  refine Eq.trans ?_ (congrArg (fun L => L ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    ((spaceTurn.symm.toContinuousLinearEquiv.hasFDerivAt.comp (pole b) hs.hasFDerivAt).fderiv)).symm
  refine Eq.trans ?_ (congrArg spaceTurn.symm h1)
  rw [eq_comm, LinearIsometryEquiv.symm_apply_eq]
  have h : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = toE3 (0, 1, 0) := by
    ext i
    fin_cases i <;> simp [toE3_apply]
  rw [h, spaceTurn_toE3]
  cases b <;> simp [ArcBall.rotation_apply, pole, sqLength]

/-- The sphere with two positive points is one round sphere. -/
theorem isSpheres_outwardSphere (U U' : C) :
    IsSpheres (H := outwardSphere ![U', U]) (ι := Unit) (fun _ => backTurn) (fun _ => U)
      fun _ => U' where
  oriented _ u := ⟨contMDiff_backTurn u, preserves_backTurn u⟩
  injective _ _ _ _ h := ⟨rfl, backTurn_injective h⟩
  surjective y := ⟨(), backTurn_surjective y⟩
  marks _ b := ⟨outwardMark _ (if b then 0 else 1), mem_range_self _, (backTurn_pole b).symm, rfl,
    by cases b <;> rfl, 1, one_pos, (mfderiv_backTurn_pole _ b).trans (one_smul _ _).symm⟩
  marks_only := by
    rintro _ ⟨r, rfl⟩
    refine ⟨(), decide (r = 0), Eq.trans ?_ (backTurn_pole _).symm⟩
    show endPoint r = _
    congr 1
    fin_cases r <;> rfl

section

variable {H H' : DecoratedSurface C} {ι ι' : Type} {sphere : ι → S2 → H.surface.carrier}
  {sphere' : ι' → S2 → H'.surface.carrier} {U V : ι ⊕ ι' → C}

/-- Two families of round spheres side by side. -/
theorem IsSpheres.sum (h : IsSpheres sphere (fun i => U (.inl i)) fun i => V (.inl i))
    (h' : IsSpheres sphere' (fun i => U (.inr i)) fun i => V (.inr i)) :
    IsSpheres (H := H.sum H') (Sum.elim (fun i u => Sum.inl (sphere i u))
      fun i u => Sum.inr (sphere' i u)) U V where
  oriented := by
    rintro (i | i) u
    · exact ⟨ContMDiff.inl.contMDiffAt.comp u (h.oriented i u).1,
        (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2 (h.oriented i u).2⟩
    · exact ⟨ContMDiff.inr.contMDiffAt.comp u (h'.oriented i u).1,
        (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2 (h'.oriented i u).2⟩
  injective := by
    rintro (i | i) (j | j) u v e
    · obtain ⟨rfl, rfl⟩ := h.injective i j u v (Sum.inl_injective e)
      exact ⟨rfl, rfl⟩
    · exact (Sum.inl_ne_inr e).elim
    · exact (Sum.inr_ne_inl e).elim
    · obtain ⟨rfl, rfl⟩ := h'.injective i j u v (Sum.inr_injective e)
      exact ⟨rfl, rfl⟩
  surjective := by
    rintro (y | y)
    · obtain ⟨i, u, rfl⟩ := h.surjective y
      exact ⟨Sum.inl i, u, rfl⟩
    · obtain ⟨i, u, rfl⟩ := h'.surjective y
      exact ⟨Sum.inr i, u, rfl⟩
  marks := by
    rintro (i | i) b
    · obtain ⟨m, hm, hp, hs, hc, c, h0, hv⟩ := h.marks i b
      exact ⟨m.inl, Or.inl ⟨m, hm, rfl⟩, congrArg Sum.inl hp, hs, hc, c, h0,
        hv.trans (congrArg (c • ·) (DFunLike.congr_fun (Manifold.mfderiv_inl_comp
          (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M' := H'.surface.carrier)
          (sphere i ∘ ofSpace) (pole b)) _).symm)⟩
    · obtain ⟨m, hm, hp, hs, hc, c, h0, hv⟩ := h'.marks i b
      exact ⟨m.inr, Or.inr ⟨m, hm, rfl⟩, congrArg Sum.inr hp, hs, hc, c, h0,
        hv.trans (congrArg (c • ·) (DFunLike.congr_fun (Manifold.mfderiv_inr_comp
          (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := H.surface.carrier)
          (sphere' i ∘ ofSpace) (pole b)) _).symm)⟩
  marks_only := by
    rintro _ (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · obtain ⟨i, b, e⟩ := h.marks_only m hm
      exact ⟨Sum.inl i, b, congrArg Sum.inl e⟩
    · obtain ⟨i, b, e⟩ := h'.marks_only m hm
      exact ⟨Sum.inr i, b, congrArg Sum.inr e⟩

/-- The coordinates of two families of balls. -/
def sumReading {X X' : Type} (Ψ : X → ι × (ℝ × ℝ × ℝ)) (Ψ' : X' → ι' × (ℝ × ℝ × ℝ)) :
    X ⊕ X' → (ι ⊕ ι') × (ℝ × ℝ × ℝ) :=
  Sum.elim (fun x => (Sum.inl (Ψ x).1, (Ψ x).2)) fun x => (Sum.inr (Ψ' x).1, (Ψ' x).2)

/-- The balls of the first family. -/
theorem sumReading_fst_eq_inl {X X' : Type} {Ψ : X → ι × (ℝ × ℝ × ℝ)}
    {Ψ' : X' → ι' × (ℝ × ℝ × ℝ)} (i : ι) :
    {z | (sumReading Ψ Ψ' z).1 = Sum.inl i} = Sum.inl '' {x | (Ψ x).1 = i} := by
  ext (x | x) <;> simp [sumReading]

/-- The balls of the second family. -/
theorem sumReading_fst_eq_inr {X X' : Type} {Ψ : X → ι × (ℝ × ℝ × ℝ)}
    {Ψ' : X' → ι' × (ℝ × ℝ × ℝ)} (i : ι') :
    {z | (sumReading Ψ Ψ' z).1 = Sum.inr i} = Sum.inr '' {x | (Ψ' x).1 = i} := by
  ext (x | x) <;> simp [sumReading]

end

/-- Round spheres with other names. -/
theorem IsSpheres.congr {H : DecoratedSurface C} {α β : Type} (e : α ≃ β) {U V : β → C}
    {sphere : α → S2 → H.surface.carrier}
    (h : IsSpheres sphere (fun i => U (e i)) fun i => V (e i)) :
    IsSpheres (fun i => sphere (e.symm i)) U V where
  oriented i u := h.oriented _ u
  injective i j u v hs := by
    obtain ⟨h1, h2⟩ := h.injective _ _ _ _ hs
    exact ⟨e.symm.injective h1, h2⟩
  surjective y := by
    obtain ⟨i, u, rfl⟩ := h.surjective y
    exact ⟨e i, u, by simp⟩
  marks i b := by
    have := h.marks (e.symm i) b
    rwa [e.apply_symm_apply] at this
  marks_only m hm := by
    obtain ⟨i, b, hi⟩ := h.marks_only m hm
    exact ⟨e i, b, by simpa using hi⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ball with one arc directed outwards. -/
def outwardBall (M : CGP.UnitBall.Model) {U U' : C} (e : U'ᘁ ⟶ U) :
    DecoratedCobordism DecoratedSurface.empty (outwardSphere ![U', U]) :=
  ⟨M.W, outwardInBall M ![U', U] e, 0⟩

/-- The ball with one arc directed outwards is read by its points of space. -/
theorem isArcReading_outwardBall (M : CGP.UnitBall.Model) {U U' : C} (e : U'ᘁ ⟶ U) :
    IsArcReading (ι := Unit) (H := outwardSphere ![U', U]) (fun _ => backTurn) (fun _ => U)
      (fun _ => U') (fun _ => e) (outwardBall M e) (fun x => ((), ballPoint M x)) (1 / 16) where
  isOpen _ := by simp
  injective x y h := ballPoint_injective M (congrArg Prod.snd h)
  range_eq := by
    have hb := range_arcPoint M
    ext ⟨i, p⟩
    refine Iff.trans ⟨?_, ?_⟩ (Set.ext_iff.1 hb (0, p))
    · rintro ⟨x, hx⟩
      exact ⟨x, Prod.ext rfl (congrArg Prod.snd hx :)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Prod.ext rfl (congrArg Prod.snd hx :)⟩
  contMDiff := contMDiff_ballPoint M
  preserves := preserves_ballPoint M
  outEnd _ u := Prod.ext rfl ((congrArg ArcBall.rotation (M.ι_outEnd _)).trans
    (rotation_spacePoint_backTurn u))
  figure_fst := by
    refine (ribbons_outwardInBall M (fun b => if b then U' else U) e).trans (Set.ext fun z => ?_)
    constructor
    · rintro ⟨b, r, hr, a, ha, d, hd, x, hp, h⟩
      exact ⟨(), b, r, hr, a, ha, d, hd, x, Prod.ext rfl hp, h⟩
    · rintro ⟨_, b, r, hr, a, ha, d, hd, x, hp, h⟩
      exact ⟨b, r, hr, a, ha, d, hd, x, congrArg Prod.snd hp, h⟩
  width := by norm_num
  figure_snd := by
    refine (coupon_outwardInBall M ![U', U] e).trans (Set.ext fun z => ?_)
    constructor
    · rintro ⟨hz, ρ, hρ, h⟩
      exact ⟨(), hz, ρ, fun q => Prod.ext rfl (hρ q), h⟩
    · rintro ⟨_, hz, ρ, hρ, h⟩
      exact ⟨hz, ρ, fun q => congrArg Prod.snd (hρ q), h⟩

section

variable {H H' : DecoratedSurface C} {ι ι' : Type} {sphere : ι → S2 → H.surface.carrier}
  {sphere' : ι' → S2 → H'.surface.carrier} {U V : ι ⊕ ι' → C}

/-- Two fillings side by side. -/
def unionFilling (B : DecoratedCobordism DecoratedSurface.empty H)
    (B' : DecoratedCobordism DecoratedSurface.empty H') :
    DecoratedCobordism DecoratedSurface.empty (H.sum H') :=
  (⟨B.toBordismB.sum B'.toBordismB, B.graph.juxtapose B'.graph (δ := 1 / 8) ⟨by norm_num, le_rfl⟩,
    B.weight + B'.weight⟩ : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty)
      (H.sum H')).relabelIn (SurfaceIso.emptySum DecoratedSurface.empty).symm

variable {coupon : ∀ i, (V i)ᘁ ⟶ U i}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {B' : DecoratedCobordism DecoratedSurface.empty H'}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {Ψ' : B'.toBordismB.carrier → ι' × (ℝ × ℝ × ℝ)}
  {δ : ℝ}

/-- Two families of balls side by side. -/
theorem IsArcReading.sum (h : IsArcReading sphere (fun i => U (.inl i)) (fun i => V (.inl i))
      (fun i => coupon (.inl i)) B Ψ δ)
    (h' : IsArcReading sphere' (fun i => U (.inr i)) (fun i => V (.inr i))
      (fun i => coupon (.inr i)) B' Ψ' δ) :
    IsArcReading (H := H.sum H') (Sum.elim (fun i u => Sum.inl (sphere i u))
      fun i u => Sum.inr (sphere' i u)) U V coupon (unionFilling B B') (sumReading Ψ Ψ') δ where
  isOpen := by
    rintro (i | i)
    · exact (congrArg IsOpen (sumReading_fst_eq_inl i)).mpr (isOpenMap_inl _ (h.isOpen i))
    · exact (congrArg IsOpen (sumReading_fst_eq_inr i)).mpr (isOpenMap_inr _ (h'.isOpen i))
  injective := by
    rintro (x | x) (y | y) e <;> simp only [sumReading, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
    · exact congrArg Sum.inl (h.injective (Prod.ext e.1 e.2))
    · exact congrArg Sum.inr (h'.injective (Prod.ext e.1 e.2))
  range_eq := by
    ext ⟨i, p⟩
    constructor
    · rintro ⟨x | x, e⟩
      · exact ⟨trivial, (congrArg Prod.snd e :) ▸ (h.range_eq.subset (mem_range_self x)).2⟩
      · exact ⟨trivial, (congrArg Prod.snd e :) ▸ (h'.range_eq.subset (mem_range_self x)).2⟩
    · rintro ⟨-, hp⟩
      rcases i with i | i
      · obtain ⟨x, hx⟩ := h.range_eq.superset (show (i, p) ∈ univ ×ˢ roundBall from ⟨trivial, hp⟩)
        exact ⟨Sum.inl x, by simp [sumReading, hx]⟩
      · obtain ⟨x, hx⟩ := h'.range_eq.superset (show (i, p) ∈ univ ×ˢ roundBall from ⟨trivial, hp⟩)
        exact ⟨Sum.inr x, by simp [sumReading, hx]⟩
  contMDiff := by
    refine (h.contMDiff.sumElim h'.contMDiff).congr ?_
    rintro (x | x) <;> rfl
  preserves := by
    exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨h.preserves, h'.preserves⟩
  outEnd := by
    rintro (i | i) u
    · have e := h.outEnd i u
      exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst e)) (congrArg Prod.snd e :)
    · have e := h'.outEnd i u
      exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  figure_fst := by
    have hl : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x),
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (sumReading Ψ Ψ' z).2) (Sum.inl x) v =
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (Ψ z).2) x v := fun x v =>
      (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡∂ (2 + 1)) (I₂ := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (fun z => (sumReading Ψ Ψ' z).2) x) v).symm
    have hr' : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x),
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (sumReading Ψ Ψ' z).2) (Sum.inr x) v =
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (Ψ' z).2) x v := fun x v =>
      (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡∂ (2 + 1)) (I₂ := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (fun z => (sumReading Ψ Ψ' z).2) x) v).symm
    have il : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inl : B.toBordismB.carrier → B.toBordismB.carrier ⊕ B'.toBordismB.carrier) x v = v :=
      fun x v => by
        have e := Manifold.mfderiv_inl_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
          (M := B.toBordismB.carrier) (M' := B'.toBordismB.carrier) id x
        rw [mfderiv_id] at e
        exact DFunLike.congr_fun e v
    have ir : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inr : B'.toBordismB.carrier → B.toBordismB.carrier ⊕ B'.toBordismB.carrier) x v = v :=
      fun x v => by
        have e := Manifold.mfderiv_inr_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
          (M := B.toBordismB.carrier) (M' := B'.toBordismB.carrier) id x
        rw [mfderiv_id] at e
        exact DFunLike.congr_fun e v
    refine (CobordismGraph.figure_juxtapose_fst (δ := 1 / 8) (hδ := ⟨by norm_num, le_rfl⟩)
      B.graph B'.graph).trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro (⟨⟨x, τ, n, X⟩, hz, rfl⟩ | ⟨⟨x, τ, n, X⟩, hz, rfl⟩)
      · rw [h.figure_fst] at hz
        obtain ⟨i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hn⟩ := hz
        refine ⟨Sum.inl i, b, r, hr, a, ha, d, hd, c, Prod.ext (congrArg Sum.inl
          (congrArg Prod.fst hp)) (congrArg Prod.snd hp :), hX, ?_, ?_⟩
        · exact (congrArg _ (il x τ)).trans ((hl x τ).trans hτ)
        · exact (congrArg _ (il x n)).trans ((hl x n).trans hn)
      · rw [h'.figure_fst] at hz
        obtain ⟨i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hn⟩ := hz
        refine ⟨Sum.inr i, b, r, hr, a, ha, d, hd, c, Prod.ext (congrArg Sum.inr
          (congrArg Prod.fst hp)) (congrArg Prod.snd hp :), hX, ?_, ?_⟩
        · exact (congrArg _ (ir x τ)).trans ((hr' x τ).trans hτ)
        · exact (congrArg _ (ir x n)).trans ((hr' x n).trans hn)
    · obtain ⟨x | x, τ, n, X⟩ := z
      · rintro ⟨i | i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hn⟩
        · refine Or.inl ⟨⟨x, τ, n, X⟩, ?_, figurePoint_ext rfl (il x τ) (il x n) X⟩
          rw [h.figure_fst]
          exact ⟨i, b, r, hr, a, ha, d, hd, c, Prod.ext (Sum.inl_injective (congrArg Prod.fst hp))
            (congrArg Prod.snd hp :), hX, (hl x τ).symm.trans hτ, (hl x n).symm.trans hn⟩
        · exact (Sum.inl_ne_inr (congrArg Prod.fst hp)).elim
      · rintro ⟨i | i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hn⟩
        · exact (Sum.inr_ne_inl (congrArg Prod.fst hp)).elim
        · refine Or.inr ⟨⟨x, τ, n, X⟩, ?_, figurePoint_ext rfl (ir x τ) (ir x n) X⟩
          rw [h'.figure_fst]
          exact ⟨i, b, r, hr, a, ha, d, hd, c, Prod.ext (Sum.inr_injective (congrArg Prod.fst hp))
            (congrArg Prod.snd hp :), hX, (hr' x τ).symm.trans hτ, (hr' x n).symm.trans hn⟩
  width := h.width
  figure_snd := by
    refine (CobordismGraph.figure_juxtapose_snd (δ := 1 / 8) (hδ := ⟨by norm_num, le_rfl⟩)
      B.graph B'.graph).trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [h.figure_snd] at hw
        obtain ⟨i, hi, ρ, hρ, e⟩ := hw
        exact ⟨Sum.inl i, hi, ρ, fun q => Prod.ext (congrArg Sum.inl (congrArg Prod.fst (hρ q)))
          (congrArg Prod.snd (hρ q) :), e⟩
      · rw [h'.figure_snd] at hw
        obtain ⟨i, hi, ρ, hρ, e⟩ := hw
        exact ⟨Sum.inr i, hi, ρ, fun q => Prod.ext (congrArg Sum.inr (congrArg Prod.fst (hρ q)))
          (congrArg Prod.snd (hρ q) :), e⟩
    · obtain ⟨w, X⟩ := z
      rintro ⟨i | i, hi, ρ, hρ, e⟩
      · have hw : ∀ q, ∃ x, Sum.inl x = w q := fun q => by
          have hq := congrArg Prod.fst (hρ q)
          obtain ⟨x, -, hx⟩ := (sumReading_fst_eq_inl (Ψ := Ψ) (Ψ' := Ψ') i).subset hq
          exact ⟨x, hx⟩
        choose w' hw' using hw
        obtain rfl : Sum.inl ∘ w' = w := funext hw'
        refine Or.inl ⟨(w', X), ?_, rfl⟩
        rw [h.figure_snd]
        exact ⟨i, hi, ρ, fun q => Prod.ext (Sum.inl_injective (congrArg Prod.fst (hρ q)))
          (congrArg Prod.snd (hρ q) :), e⟩
      · have hw : ∀ q, ∃ x, Sum.inr x = w q := fun q => by
          have hq := congrArg Prod.fst (hρ q)
          obtain ⟨x, -, hx⟩ := (sumReading_fst_eq_inr (Ψ := Ψ) (Ψ' := Ψ') i).subset hq
          exact ⟨x, hx⟩
        choose w' hw' using hw
        obtain rfl : Sum.inr ∘ w' = w := funext hw'
        refine Or.inr ⟨(w', X), ?_, rfl⟩
        rw [h'.figure_snd]
        exact ⟨i, hi, ρ, fun q => Prod.ext (Sum.inr_injective (congrArg Prod.fst (hρ q)))
          (congrArg Prod.snd (hρ q) :), e⟩

end

/-- Balls with other names. -/
theorem IsArcReading.congr {H : DecoratedSurface C} {α β : Type} (e : α ≃ β) {U V : β → C}
    {coupon : ∀ i, (V i)ᘁ ⟶ U i} {sphere : α → S2 → H.surface.carrier}
    {B : DecoratedCobordism DecoratedSurface.empty H}
    {Ψ : B.toBordismB.carrier → α × (ℝ × ℝ × ℝ)} {δ : ℝ}
    (h : IsArcReading sphere (fun i => U (e i)) (fun i => V (e i)) (fun i => coupon (e i)) B Ψ δ) :
    IsArcReading (fun i => sphere (e.symm i)) U V coupon B (fun x => (e (Ψ x).1, (Ψ x).2)) δ where
  isOpen i := by
    obtain ⟨i, rfl⟩ := e.surjective i
    simpa using h.isOpen i
  injective x y hxy := h.injective (Prod.ext (e.injective (congrArg Prod.fst hxy))
    (congrArg Prod.snd hxy :))
  range_eq := by
    ext ⟨i, p⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    refine Iff.trans ⟨?_, ?_⟩ (Set.ext_iff.1 h.range_eq (i, p))
    · rintro ⟨x, hx⟩
      exact ⟨x, Prod.ext (e.injective (congrArg Prod.fst hx)) (congrArg Prod.snd hx :)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Prod.ext (congrArg e (congrArg Prod.fst hx)) (congrArg Prod.snd hx :)⟩
  contMDiff := h.contMDiff
  preserves := h.preserves
  outEnd i u := by
    have := h.outEnd (e.symm i) u
    rw [this, e.apply_symm_apply]
  figure_fst := by
    refine h.figure_fst.trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨i, b, r, hr, a, ha, d, hd, c, hp, h⟩
      exact ⟨e i, b, r, hr, a, ha, d, hd, c, Prod.ext (congrArg e (congrArg Prod.fst hp))
        (congrArg Prod.snd hp :), h⟩
    · rintro ⟨i, b, r, hr, a, ha, d, hd, c, hp, h⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      exact ⟨i, b, r, hr, a, ha, d, hd, c, Prod.ext (e.injective (congrArg Prod.fst hp))
        (congrArg Prod.snd hp :), h⟩
  width := h.width
  figure_snd := by
    refine h.figure_snd.trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨i, hi, ρ, hρ, h⟩
      exact ⟨e i, hi, ρ, fun q => Prod.ext (congrArg e (congrArg Prod.fst (hρ q)))
        (congrArg Prod.snd (hρ q) :), h⟩
    · rintro ⟨i, hi, ρ, hρ, h⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      exact ⟨i, hi, ρ, fun q => Prod.ext (e.injective (congrArg Prod.fst (hρ q)))
        (congrArg Prod.snd (hρ q) :), h⟩

/-- **Balls with outward arcs exist**, for every finite family of colours and coupons. -/
theorem exists_isOutwardArcBalls {ι : Type} [Finite ι] (U U' : ι → C)
    (coupon : ∀ i, (U' i)ᘁ ⟶ U i) :
    ∃ (H : DecoratedSurface C) (sphere : ι → S2 → H.surface.carrier)
      (B : DecoratedCobordism DecoratedSurface.empty H),
      IsSpheres sphere U U' ∧ IsOutwardArcBalls sphere U U' coupon B := by
  suffices h : ∃ (H : DecoratedSurface C) (sphere : ι → S2 → H.surface.carrier)
      (B : DecoratedCobordism DecoratedSurface.empty H) (Ψ : _), IsSpheres sphere U U' ∧
        B.weight = 0 ∧ IsArcReading sphere U U' coupon B Ψ (1 / 16) by
    obtain ⟨H, sphere, B, Ψ, h, h0, hΨ⟩ := h
    exact ⟨H, sphere, B, h, isOutwardArcBalls_iff.2 ⟨h0, Ψ, _, hΨ⟩⟩
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨H, sphere, B, Ψ, h, h0, hΨ⟩ := ih (fun i => U (e i)) (fun i => U' (e i))
      fun i => coupon (e i)
    exact ⟨H, _, B, _, h.congr e, h0, hΨ.congr e⟩
  | h_empty =>
    refine ⟨DecoratedSurface.empty, fun i => i.elim,
      DecoratedCobordism.ofIsEmpty DecoratedSurface.empty DecoratedSurface.empty 0,
      fun x => isEmptyElim x, ?_, rfl, ?_⟩
    · exact ⟨fun i => i.elim, fun i => i.elim, fun y => isEmptyElim y, fun i => i.elim,
        fun m hm => isEmptyElim m.pt⟩
    · exact
        { isOpen := fun i => i.elim
          injective := fun x => isEmptyElim x
          range_eq := Set.ext fun p => p.1.elim
          contMDiff := fun x => isEmptyElim x
          preserves := fun x => isEmptyElim x
          outEnd := fun i => i.elim
          figure_fst := Set.ext fun z => isEmptyElim z.1
          width := by norm_num
          figure_snd := Set.ext fun w => isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩) }
  | @h_option α _ ih =>
    let e : α ⊕ Unit ≃ Option α := (Equiv.optionEquivSumPUnit α).symm
    obtain ⟨H, sphere, B, Ψ, h, h0, hΨ⟩ := ih (fun i => U (some i)) (fun i => U' (some i))
      fun i => coupon (some i)
    have h1 := IsSpheres.sum (U := fun i => U (e i)) (V := fun i => U' (e i)) h
      (isSpheres_outwardSphere (U none) (U' none))
    have h2 := IsArcReading.sum (U := fun i => U (e i)) (V := fun i => U' (e i))
      (coupon := fun i => coupon (e i)) hΨ (isArcReading_outwardBall M (coupon none))
    exact ⟨_, _, unionFilling B (outwardBall M (coupon none)), _, h1.congr e,
      (congrArg (· + (0 : ℤ)) h0).trans (add_zero 0), h2.congr e⟩

end FurtherTheory.FRSGluing

end
