import Canon.Lemmas.GarsideBaxter.CATZero.Product
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Transport

/-!
# The part of a fan inside a subspace

The members of a set of subspaces inside a subspace `U` form a set of subspaces of `U`. Its fan
inherits the midpoint inequality along linear maps and along sums of two independent
subspaces.

* `GarsideBaxter.Orthoscheme.below`: the members inside a subspace.
* `GarsideBaxter.Orthoscheme.isMidpointCN_below`: inheritance along an injective linear map.
* `GarsideBaxter.Orthoscheme.isMidpointCN_sup`, `GarsideBaxter.Orthoscheme.isMidpointCN_below_sup`:
  sums of two parts.
-/

open Module GarsideBaxter.CATZero

namespace GarsideBaxter.Orthoscheme

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The members of `P` inside `U`, as subspaces of `U`. -/
def below (P : Set (Submodule K V)) (U : Submodule K V) : Set (Submodule K U) :=
  {A | A.map U.subtype ∈ P}

variable {P : Set (Submodule K V)} {U U₁ U₂ : Submodule K V}

/-- The members of `P` inside `U`, as subspaces of the whole space. -/
theorem image_map_below : Submodule.map U.subtype '' below P U = {A ∈ P | A ≤ U} := by
  refine Set.ext fun A => ⟨?_, fun ⟨hA, hle⟩ => ?_⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨hB, U.map_subtype_le B⟩
  · refine ⟨A.comap U.subtype, ?_, ?_⟩
    · change (A.comap U.subtype).map U.subtype ∈ P
      rwa [Submodule.map_comap_subtype, inf_eq_right.2 hle]
    · rw [Submodule.map_comap_subtype, inf_eq_right.2 hle]

/-- Sums of members inside two subspaces are images of their products. -/
theorem image_map_coprod :
    Submodule.map (U₁.subtype.coprod U₂.subtype) ''
        Set.image2 (fun A B => A.prod B) (below P U₁) (below P U₂) =
      Set.image2 (· ⊔ ·) {A ∈ P | A ≤ U₁} {B ∈ P | B ≤ U₂} := by
  rw [← image_map_below, ← image_map_below, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right]
  simp only [LinearMap.map_coprod_prod]

variable [Finite V]

/-- **Inheritance along a linear map.** An injective map onto `U` that carries `Q` onto the members
of `P` inside `U` carries the midpoint inequality of the fans. -/
theorem isMidpointCN_below [Finite W] {Q : Set (Submodule K W)} {f : W →ₗ[K] V}
    (hf : Function.Injective f) (hU : LinearMap.range f = U)
    (hQ : Submodule.map f '' Q = {A ∈ P | A ≤ U}) (h : IsMidpointCN (Fan Q)) :
    IsMidpointCN (Fan (below P U)) := by
  subst hU
  refine h.of_isometryEquiv
    (Fan.mapIsometry (LinearEquiv.ofInjective f hf) (Q := below P (LinearMap.range f))
      fun A => ?_)
  change Submodule.map (LinearMap.range f).subtype _ ∈ P ↔ A ∈ Q
  rw [← Submodule.map_comp, show (LinearMap.range f).subtype ∘ₗ
    ((LinearEquiv.ofInjective f hf : W ≃ₗ[K] LinearMap.range f) : W →ₗ[K] LinearMap.range f) = f
    from rfl]
  refine ⟨fun hA => ?_, fun hA => ((Set.ext_iff.1 hQ _).1 ⟨A, hA, rfl⟩).1⟩
  obtain ⟨B, hB, hBA⟩ := (Set.ext_iff.1 hQ _).2 ⟨hA, LinearMap.map_le_range⟩
  exact Submodule.map_injective_of_injective hf hBA ▸ hB

/-- **Two complementary parts.** The fan of the sums of members inside two complementary
subspaces. -/
theorem isMidpointCN_sup (hc : IsCompl U₁ U₂) (h₁ : IsMidpointCN (Fan (below P U₁)))
    (h₂ : IsMidpointCN (Fan (below P U₂))) :
    IsMidpointCN (Fan (Set.image2 (· ⊔ ·) {A ∈ P | A ≤ U₁} {B ∈ P | B ≤ U₂})) := by
  have e : Set.image2 (fun A B => A.map U₁.subtype ⊔ B.map U₂.subtype) (below P U₁) (below P U₂) =
      Set.image2 (· ⊔ ·) {A ∈ P | A ≤ U₁} {B ∈ P | B ≤ U₂} := by
    rw [← image_map_below, ← image_map_below, Set.image2_image_left, Set.image2_image_right]
  refine e ▸ CATZero.isMidpointCN_prod
    (π := fun u => (Fan.sumIsometry hc (below P U₁) (below P U₂) u).fst)
    (π' := fun u => (Fan.sumIsometry hc (below P U₁) (below P U₂) u).snd) (fun u v => ?_) h₁ h₂
  rw [← (Fan.sumIsometry hc (below P U₁) (below P U₂)).dist_eq u v, Fan.dist_prodLp,
    Real.sq_sqrt (by positivity)]

/-- **Two independent parts.** The members inside a sum of two independent subspaces, when they
are the sums of members inside the two. -/
theorem isMidpointCN_below_sup (hd : Disjoint U₁ U₂) (hU : U₁ ⊔ U₂ = U)
    (hP : {A ∈ P | A ≤ U} = Set.image2 (· ⊔ ·) {A ∈ P | A ≤ U₁} {B ∈ P | B ≤ U₂})
    (h₁ : IsMidpointCN (Fan (below P U₁))) (h₂ : IsMidpointCN (Fan (below P U₂))) :
    IsMidpointCN (Fan (below P U)) := by
  refine isMidpointCN_below (f := U₁.subtype.coprod U₂.subtype) ?_ ?_
    (image_map_coprod.trans hP.symm)
    (CATZero.isMidpointCN_prod Fan.dist_sq_fst_snd h₁ h₂)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ (by simpa using hd)]
    simp
  · rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype, hU]

end GarsideBaxter.Orthoscheme
