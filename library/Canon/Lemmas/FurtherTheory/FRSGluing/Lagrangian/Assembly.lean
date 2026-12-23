/-
The Lagrangian subspace of a surface that is cut twice.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Vertical
import Canon.Lemmas.FurtherTheory.FRSGluing.TwicePieces

/-!
# The Lagrangian subspace of a surface that is cut twice

A surface that is cut along circles and then along the rims of the lower hemispheres is the cut
surface and some round spheres.  If the classes of the cut surface that agree off the circles with a
class of the Lagrangian subspace of the old surface lie in its own Lagrangian subspace, this is the
one that is carried back through the two cobordisms.

## Main results

* `FurtherTheory.FRSGluing.IsSpheres.eq_zero`: the spheres have no first cohomology.
* `FurtherTheory.FRSGluing.IsTwicePieces.lagrangian_eq`.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

/-- **Round spheres have no first cohomology.** -/
theorem IsSpheres.eq_zero {C : Type u} {H : DecoratedSurface C} {ι : Type}
    {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C} (hs : IsSpheres sphere U U')
    (c : singularCohomologyB ℝ H.surface.carrier ℝ 1) : c = 0 := by
  have hd : ∀ i u, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (sphere i) u := fun i u =>
    CutPieces.isLocalDiffeomorphAt_of_isOrientedAt (M := ClosedOrientedManifold.sphere 2)
      (N := H.surface) (Filter.Eventually.of_forall fun v => hs.oriented i v)
  have hc : ∀ i, Continuous (sphere i) := fun i =>
    continuous_iff_continuousAt.2 fun u => (hd i u).contMDiffAt.continuousAt
  have hN : Nonempty S2 := ⟨ofSpace (pole true)⟩
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℝ _ ℝ _ fun x γ => ?_
  obtain ⟨i, u, rfl⟩ := hs.surjective x
  obtain ⟨Q, hQs, hQt, hQe, -⟩ := DefectTQFT.exists_openPartialHomeomorph_of_injOn
    (f := sphere i) isOpen_univ (fun v _ => hd i v) fun v _ w _ e => (hs.injective i i v w e).2
  have hclopen : IsClopen Q.target :=
    ⟨by rw [hQt]; exact (isCompact_univ.image (hc i)).isClosed, Q.open_target⟩
  have hγ : ∀ t, γ t ∈ Q.target := fun t =>
    (isPreconnected_range γ.continuous).subset_isClopen hclopen
      ⟨sphere i u, ⟨0, γ.source⟩, hQt ▸ ⟨u, mem_univ u, rfl⟩⟩ ⟨t, rfl⟩
  have h1 : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
    subsingleton_singularCohomology_one_sphere (R := ℝ) (A := ℝ) (n := 2) le_rfl
  refine evalLoop_eq_zero_of_lift ⟨sphere i, hc i⟩ (Subsingleton.elim _ _) γ
    ⟨fun t => Q.symm (γ t), Q.continuousOn_symm.comp_continuous γ.continuous hγ⟩
    (congrArg Q.symm (γ.target.trans γ.source.symm)) fun t => ?_
  exact (congrFun hQe _).symm.trans (Q.right_inv (hγ t))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H S' : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {K : CutPieces (M := E.surface) f ε S.surface} {sphere : ι → S2 → H.surface.carrier}
  {U U' : ι → C} {K₁ : CutPieces (M := E.surface) f ε S'.surface}
  {K₂ : CutPieces (M := S'.surface) (fun i u => K₁.cap i false (halfTurn u)) ε (S.sum H).surface}

/-- **The Lagrangian subspace of a surface that is cut twice.** -/
theorem IsTwicePieces.lagrangian_eq (h : IsTwicePieces K sphere K₁ K₂) (hs : IsSpheres sphere U U')
    {N₁ : DecoratedCobordism S' E} {proj₁ : _} (h₁ : K₁.IsCobordism N₁ proj₁)
    {N₂ : DecoratedCobordism (S.sum H) S'} {proj₂ : _}
    (h₂ : CutPieces.IsCobordism (E := S') K₂ N₂ proj₂)
    (hL : S'.lagrangian = N₁.toBordismB.pullLagrangian E.lagrangian)
    (hK : ∀ y ∈ E.lagrangian, ∀ x, singularCohomologyB.map ℝ ℝ 1 K.restMap x =
      singularCohomologyB.map ℝ ℝ 1 (offCircles f) y → x ∈ S.lagrangian) :
    (S.sum H).lagrangian = N₂.toBordismB.pullLagrangian S'.lagrangian := by
  let f₂ : ι → S2 → S'.surface.carrier := fun i u => K₁.cap i false (halfTurn u)
  let inl : C(S.surface.carrier, (S.sum H).surface.carrier) := ⟨Sum.inl, continuous_inl⟩
  let g : C(↥(equators f)ᶜ, ↥(equators f₂)ᶜ) := ⟨fun s => ⟨K₁.restMap s, fun hm => by
    obtain ⟨i, u, hu, e⟩ := mem_equators_iff.1 hm
    exact K₁.rest_ne_cap s.2 (b := false) (by simp [hu]) e.symm⟩, by fun_prop⟩
  have e1 : inl.comp K.restMap = K₂.restMap.comp g :=
    ContinuousMap.ext fun s => (h.rest s s.2).symm
  have e2 : (offCircles f₂).comp g = K₁.restMap := rfl
  have hle : N₂.toBordismB.pullLagrangian S'.lagrangian ≤ (S.sum H).lagrangian := by
    rintro _ ⟨w₂, hw₂, rfl⟩
    obtain ⟨w₁, hw₁, e⟩ := hL.le hw₂
    have hH : ∀ c, c ∈ H.lagrangian := fun c => hs.eq_zero c ▸ zero_mem _
    refine ⟨hK _ hw₁ _ ?_, hH _⟩
    have h3 := congrArg (singularCohomologyB.map ℝ ℝ 1 g) (h₂.map_inEnd w₂)
    rw [← e, ← LinearMap.comp_apply, ← LinearMap.comp_apply (singularCohomologyB.map ℝ ℝ 1 g),
      ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp, e2, h₁.map_inEnd, ← e1,
      singularCohomologyB.map_comp] at h3
    exact h3
  obtain ⟨β, hβ, hβL⟩ := (S.sum H).isLagrangian
  obtain ⟨β', hβ', hβL'⟩ := S'.isLagrangian
  exact le_antisymm
    ((N₂.toBordismB.isLagrangianB_pullLagrangian hβ hβ' hβL').2 _ hle hβL.1) hle

end FurtherTheory.FRSGluing
