import Canon.Lemmas.HQFT.Cover.Lifts
import Mathlib.Topology.Homotopy.Lifting

/-!
# The homomorphism of an X-cobordism on lifts is invariant under homotopy

For a covering map `p : E → X`, a homotopy `F` from `f₀` to `f₁` relative to a set `S` lifts,
starting at a lift `G` of `f₀`, to a homotopy in `E` whose end is a lift of `f₁` that agrees
with `G` on `S`. The reversed homotopy lifts to the reversed lift, so the lifts of `f₀` and the
lifts of `f₁` correspond bijectively. For an X-cobordism `W` and a homotopy of its characteristic
map relative to the boundary, this bijection keeps the restrictions of a lift to the two bases,
which lie in the boundary. Hence the homomorphism `coverTau` of `W` is the same before and after
the homotopy.

## Main definitions

* `HQFT.Model.Lifts.homotopyEquiv hp F`: the bijection between the lifts of `f₀` and the lifts of
  `f₁` through a covering map given by a homotopy `F` from `f₀` to `f₁`.

## Main statements

* `HQFT.Model.Lifts.homotopyEnd_apply_of_mem`: the end of the lifted homotopy agrees with its
  start on the set on which the homotopy is constant.
* `HQFT.Model.coverTau_homotopy`: `coverTau` is unchanged by a homotopy of the characteristic map
  relative to the boundary.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
  {p : C(E, X)}

namespace Lifts

variable {Z : Type} [TopologicalSpace Z] {f₀ f₁ : C(Z, X)} {S : Set Z}

/-- The lift through the covering map `p` of a homotopy `F` from `f₀` to `f₁` that starts at the
lift `G` of `f₀`. -/
def homotopyLift (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S) (G : Lifts p f₀) :
    C(I × Z, E) :=
  hp.liftHomotopy F G.1 fun a => (F.apply_zero a).trans (G.2 a).symm

/-- The lift of a homotopy that starts at the lift `G` is `G` at time `0`. -/
theorem homotopyLift_apply_zero (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S)
    (G : Lifts p f₀) (z : Z) : homotopyLift hp F G (0, z) = G.1 z :=
  hp.liftHomotopy_zero _ _ _ z

/-- The lift of a homotopy `F` lies over `F`. -/
theorem map_homotopyLift (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S) (G : Lifts p f₀)
    (tz : I × Z) : p (homotopyLift hp F G tz) = F tz :=
  congrFun (hp.liftHomotopy_lifts _ _ _) tz

/-- The lift of a homotopy relative to `S` is constant at the points of `S`. -/
theorem homotopyLift_apply_of_mem (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S)
    (G : Lifts p f₀) (t : I) {z : Z} (hz : z ∈ S) : homotopyLift hp F G (t, z) = G.1 z := by
  have hc : Continuous fun s : I => homotopyLift hp F G (s, z) :=
    (homotopyLift hp F G).continuous.comp (Continuous.prodMk_left z)
  have h := hp.const_of_comp hc (fun s s' => by
    rw [map_homotopyLift, map_homotopyLift, F.eq_fst s hz, F.eq_fst s' hz]) t 0
  exact h.trans (homotopyLift_apply_zero hp F G z)

/-- The lift of `f₁` at which the lift of a homotopy `F` from `f₀` to `f₁` that starts at the
lift `G` of `f₀` ends. -/
def homotopyEnd (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S) (G : Lifts p f₀) :
    Lifts p f₁ :=
  ⟨(homotopyLift hp F G).comp ((ContinuousMap.const Z (1 : I)).prodMk (ContinuousMap.id Z)),
    fun z => (map_homotopyLift hp F G (1, z)).trans (F.apply_one z)⟩

/-- The end of the lift of a homotopy is its value at time `1`. -/
theorem homotopyEnd_apply (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S) (G : Lifts p f₀)
    (z : Z) : (homotopyEnd hp F G).1 z = homotopyLift hp F G (1, z) :=
  rfl

/-- The end of the lift of a homotopy relative to `S` agrees with its start on `S`. -/
theorem homotopyEnd_apply_of_mem (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S)
    (G : Lifts p f₀) {z : Z} (hz : z ∈ S) : (homotopyEnd hp F G).1 z = G.1 z :=
  homotopyLift_apply_of_mem hp F G 1 hz

/-- The lift of the reversed homotopy that starts at the end of the lift of a homotopy is the
reversed lift. -/
theorem homotopyLift_symm (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S) (G : Lifts p f₀)
    (t : I) (z : Z) :
    homotopyLift hp F.symm (homotopyEnd hp F G) (t, z) = homotopyLift hp F G (σ t, z) := by
  have key : (homotopyLift hp F G).comp
      (ContinuousMap.prodMap ⟨σ, unitInterval.continuous_symm⟩ (ContinuousMap.id Z)) =
        homotopyLift hp F.symm (homotopyEnd hp F G) :=
    (hp.eq_liftHomotopy_iff' _ _).2 ⟨funext fun tz => map_homotopyLift hp F G (σ tz.1, tz.2),
      fun a => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, ContinuousMap.coe_mk,
          Prod.map_apply, ContinuousMap.id_apply, unitInterval.symm_zero, homotopyEnd_apply]⟩
  exact (DFunLike.congr_fun key (t, z)).symm

/-- Lifting a homotopy and then the reversed homotopy gives back the lift at the start. -/
theorem homotopyEnd_symm (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S) (G : Lifts p f₀) :
    homotopyEnd hp F.symm (homotopyEnd hp F G) = G :=
  Lifts.ext fun z => by
    rw [homotopyEnd_apply, homotopyLift_symm, unitInterval.symm_one, homotopyLift_apply_zero]

/-- The bijection between the lifts of `f₀` and the lifts of `f₁` through a covering map given
by a homotopy `F` from `f₀` to `f₁`: a lift of `f₀` goes to the end of the lift of `F` that
starts at it. -/
def homotopyEquiv (hp : IsCoveringMap p) (F : f₀.HomotopyRel f₁ S) :
    Lifts p f₀ ≃ Lifts p f₁ where
  toFun := homotopyEnd hp F
  invFun := homotopyEnd hp F.symm
  left_inv := homotopyEnd_symm hp F
  right_inv G := by
    have h := homotopyEnd_symm hp F.symm G
    rwa [ContinuousMap.HomotopyRel.symm_symm] at h

end Lifts

/-- The homomorphism `coverTau` of an X-cobordism is unchanged when the characteristic map is
deformed by a homotopy relative to the boundary, for a covering map `p`. -/
theorem coverTau_homotopy (hp : IsCoveringMap p) (K : Type w) [CommRing K]
    (W : XCobordism.{0} X x n) (g : C(W.W, X))
    (h₀ : ∀ b ∈ W.base₀.basepoints, g (W.incl₀ b) = x)
    (h₁ : ∀ b ∈ W.base₁.basepoints, g (W.incl₁ b) = x)
    (hrel : W.charMap.HomotopicRel g ((𝓡∂ (n + 1)).boundary W.W))
    (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
    (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁)
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m) :
    coverTau p K (XCobordism.mk W.toCobordism g h₀ h₁) ∘ₗ (coverAct p K e₀).toLinearMap =
      (coverAct p K e₁).toLinearMap ∘ₗ coverTau p K W := by
  obtain ⟨F⟩ := hrel
  have hres₀ : ∀ G : Lifts p W.charMap,
      Lifts.res₀ (W := XCobordism.mk W.toCobordism g h₀ h₁) (Lifts.homotopyEquiv hp F G) =
        liftsCongr p e₀ G.res₀ := fun G => Lifts.ext fun m => by
    have hm : W.incl₀ m ∈ (𝓡∂ (n + 1)).boundary W.W := by
      rw [← W.range_union]
      exact Or.inl ⟨m, rfl⟩
    exact (Lifts.homotopyEnd_apply_of_mem hp F G hm).trans
      ((congrArg (liftsCongr p e₀ G.res₀).1 (he₀ m)).symm.trans
        (liftsCongr_apply e₀ G.res₀ m)).symm
  have hres₁ : ∀ G : Lifts p W.charMap,
      Lifts.res₁ (W := XCobordism.mk W.toCobordism g h₀ h₁) (Lifts.homotopyEquiv hp F G) =
        liftsCongr p e₁ G.res₁ := fun G => Lifts.ext fun m => by
    have hm : W.incl₁ m ∈ (𝓡∂ (n + 1)).boundary W.W := by
      rw [← W.range_union]
      exact Or.inr ⟨m, rfl⟩
    exact (Lifts.homotopyEnd_apply_of_mem hp F G hm).trans
      ((congrArg (liftsCongr p e₁ G.res₁).1 (he₁ m)).symm.trans
        (liftsCongr_apply e₁ G.res₁ m)).symm
  refine Finsupp.lhom_ext fun a r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    coverAct_single, coverTau_single, coverTau_single, map_smul]
  congr 1
  let ψ : {G : Lifts p W.charMap // G.res₀ = a} ≃
      {G : Lifts p (XCobordism.mk W.toCobordism g h₀ h₁).charMap //
        G.res₀ = liftsCongr p e₀ a} :=
    (Lifts.homotopyEquiv hp F).subtypeEquiv fun G => by
      rw [hres₀, (liftsCongr p e₀).apply_eq_iff_eq]
  rw [coverTauVec, coverTauVec, ← finsum_comp_equiv ψ]
  refine Eq.trans (finsum_congr fun G => ?_) ((coverAct p K e₁).toAddEquiv.map_finsum _).symm
  exact (congrArg (Finsupp.single · (1 : K)) (hres₁ G.1)).trans (coverAct_single e₁ _ _).symm

end HQFT.Model
