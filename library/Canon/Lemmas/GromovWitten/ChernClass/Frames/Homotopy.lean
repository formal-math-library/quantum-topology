/-
The classes of a vector bundle do not depend on the linear forms.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Completion
import Canon.Lemmas.GromovWitten.ChernClass.Frames.FrameMap
import Canon.Lemmas.GromovWitten.VirtualClass.BundleTopology

/-!
# The classes do not depend on the linear forms

Two unordered families of linear forms on the fibres of a complex vector bundle over an orbifold are
joined by a path.  So the classes that they pull back from the tautological bundles are equal.

## Main results

* `GromovWitten.exists_isFibrewiseLinear_cylinder`: the path.
* `GromovWitten.IsFrameMap.pullback_frameChern_eq`,
  `GromovWitten.IsFrameMap.relativeMap_frameDisc_eq`: the classes are equal.
* `GromovWitten.pullback_frameChern_along`, `GromovWitten.relativeMap_frameDisc_along`: the same for
  families over a space and over a subspace.
-/

open Set Function Topology AlgebraicTopology ProjectiveCompletion ModuliIntersectionData

noncomputable section

namespace GromovWitten

variable {V B κ κ' : Type} [TopologicalSpace V] [TopologicalSpace B] [MulAction ℂ V] {r : ℕ}
  {ι : Type} {U : ι → Type} [∀ i, TopologicalSpace (U i)] {p : C(V, B)} {φ : ∀ i, C(U i, B)}
  {ψ : ∀ i, C(U i × (Fin r → ℂ), V)}

/-- Linear maps put together. -/
def joinForms (s t : ℂ) (A : (Fin r → ℂ) →ₗ[ℂ] (κ → ℂ)) (A' : (Fin r → ℂ) →ₗ[ℂ] (κ' → ℂ)) :
    (Fin r → ℂ) →ₗ[ℂ] (κ ⊕ κ' → ℂ) :=
  LinearMap.pi (Sum.elim (fun k => s • LinearMap.proj k ∘ₗ A) fun k => t • LinearMap.proj k ∘ₗ A')

theorem joinForms_apply (s t : ℂ) (A : (Fin r → ℂ) →ₗ[ℂ] (κ → ℂ)) (A' : (Fin r → ℂ) →ₗ[ℂ] (κ' → ℂ))
    (y) : joinForms s t A A' y = Sum.elim (s • A y) (t • A' y) :=
  funext fun k => by cases k <;> rfl

/-- **Two unordered families of linear forms** are joined by a path. -/
theorem exists_isFibrewiseLinear_cylinder (h : IsOrbibundleAtlas p φ ψ)
    (hp : ∀ (a : ℂ) x, p (a • x) = p x) {f : C(V, Unordered κ)} {f' : C(V, Unordered κ')}
    (hf : IsFibrewiseLinear ψ f) (hf' : IsFibrewiseLinear ψ f') :
    ∃ g : C(Pullback hp (.snd : C(unitInterval × B, B)), Unordered (κ ⊕ κ')),
      IsFibrewiseLinear (h.pullbackMap hp .snd) g ∧
        (∀ x a, f x = .mk a → g (Pullback.slice hp 0 x) = .mk (Sum.elim a 0)) ∧
          ∀ x a, f' x = .mk a → g (Pullback.slice hp 1 x) = .mk (Sum.elim 0 a) := by
  let c : C(Pullback hp (.snd : C(unitInterval × B, B)), ℂ) :=
    ⟨fun q => ((q.1.1.1 : ℝ) : ℂ), by fun_prop⟩
  let g := Unordered.join.comp
    ⟨fun q : Pullback hp (.snd : C(unitInterval × B, B)) => ((1 - c q, c q), f q.1.2, f' q.1.2), by
      fun_prop⟩
  have hg (t : unitInterval) {x a b} (ha : f x = .mk a) (hb : f' x = .mk b) :
      g (Pullback.slice hp t x) = .mk (Sum.elim ((1 - (t : ℂ)) • a) ((t : ℂ) • b)) := by
    rw [← Unordered.join_mk, ← ha, ← hb]
    rfl
  refine ⟨g, fun i u => ?_, fun x a ha => ?_, fun x a ha => ?_⟩
  · obtain ⟨A, hA, hfA⟩ := hf i u.1.2
    obtain ⟨A', hA', hfA'⟩ := hf' i u.1.2
    let t : ℂ := ((u.1.1.1 : ℝ) : ℂ)
    refine ⟨joinForms (1 - t) t A A', (injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
    · rw [joinForms_apply] at hy
      obtain ht | ht := eq_or_ne t 0
      · refine (injective_iff_map_eq_zero _).1 hA y (funext fun k => ?_)
        have h1 : (1 - t) * A y k = 0 := congrFun hy (.inl k)
        rwa [ht, sub_zero, one_mul] at h1
      · refine (injective_iff_map_eq_zero _).1 hA' y (funext fun k => ?_)
        have h1 := congrFun hy (.inr k)
        exact (mul_eq_zero.1 h1).resolve_left ht
    · rw [joinForms_apply, ← Unordered.join_mk, ← hfA, ← hfA']
      rfl
  · obtain ⟨b, hb⟩ := Unordered.isOpenQuotientMap_mk.surjective (f' x)
    simpa using hg 0 ha hb.symm
  · obtain ⟨b, hb⟩ := Unordered.isOpenQuotientMap_mk.surjective (f x)
    simpa using hg 1 hb.symm ha

/-- A vector at a time in a chart of the product with an interval. -/
theorem exists_slice_eq (h : IsOrbibundleAtlas p φ ψ) (hp : ∀ (a : ℂ) x, p (a • x) = p x)
    (t : unitInterval) (i : ι) (u : U i) : ∃ i' u', ∀ y,
      Pullback.slice hp t (ψ i (u, y)) = h.pullbackMap hp .snd i' (u', y) :=
  ⟨i, ⟨((t, φ i u), u), rfl⟩, fun y => Subtype.ext
    (Prod.ext (Prod.ext rfl ((h.isOrbibundleChart i).2.2.2.1 u y)) rfl)⟩

namespace IsFrameMap

variable [Fintype κ] [Fintype κ'] [T2Space B] {f : C(V, Unordered κ)} {f' : C(V, Unordered κ')}

/-- **The Chern classes** that are pulled back from the tautological bundles do not depend on the
linear forms. -/
theorem pullback_frameChern_eq {F : C(V, (frameBundle (permRep κ) r).Total)}
    {F₀ : C(B, FrameSpace (permRep κ) r Empty)} {F' : C(V, (frameBundle (permRep κ') r).Total)}
    {F₀' : C(B, FrameSpace (permRep κ') r Empty)} (h : IsOrbibundleAtlas p φ ψ)
    (hf : IsFibrewiseLinear ψ f) (hf' : IsFibrewiseLinear ψ f') (hF : IsFrameMap p ψ f F F₀)
    (hF' : IsFrameMap p ψ f' F' F₀') (j : ℕ) :
    ComplexCohomology.pullback F₀ (frameChern (permRep κ) r j) =
      ComplexCohomology.pullback F₀' (frameChern (permRep κ') r j) := by
  have hp := (isComplexOrbibundle_iff_exists_atlas.2 ⟨ι, U, _, φ, ψ, h⟩).proj_smul
  obtain ⟨g, hg, h0, h1⟩ := exists_isFibrewiseLinear_cylinder h hp hf hf'
  obtain ⟨G, G₀, hG⟩ := (h.pullback hp .snd).exists_isFrameMap hg
  rw [← hF.pullback_frameChern hG h hf (inlEmbedding κ κ') h0 (exists_slice_eq h hp 0)
    (Pullback.isBundleMap_slice hp 0), ← hF'.pullback_frameChern hG h hf' (inrEmbedding κ κ') h1
      (exists_slice_eq h hp 1) (Pullback.isBundleMap_slice hp 1)]
  exact DFunLike.congr_fun (singularCohomologyRingMap_eq_of_homotopic ℂ
    ⟨{ toContinuousMap := .id _, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩) _

end IsFrameMap

/-- **The class at infinity** that is pulled back from the tautological bundles does not depend on
the linear forms. -/
theorem IsFrameMap.relativeMap_frameDisc_eq [Fintype κ] [Fintype κ'] [T2Space B]
    {ψ : ∀ i, C(U i × (Fin (r + 1) → ℂ), V)} {f : C(V, Unordered κ)} {f' : C(V, Unordered κ')}
    {F : C(V, (frameBundle (permRep κ) (r + 1)).Total)}
    {F₀ : C(B, FrameSpace (permRep κ) (r + 1) Empty)}
    {F' : C(V, (frameBundle (permRep κ') (r + 1)).Total)}
    {F₀' : C(B, FrameSpace (permRep κ') (r + 1) Empty)} (h : IsOrbibundleAtlas p φ ψ)
    (hf : IsFibrewiseLinear ψ f) (hf' : IsFibrewiseLinear ψ f') (hF : IsFrameMap p ψ f F F₀)
    (hF' : IsFrameMap p ψ f' F' F₀') :
    hF.toIsBundleMap.relativeMap (frameDisc (permRep κ) r) =
      hF'.toIsBundleMap.relativeMap (frameDisc (permRep κ') r) := by
  have hp := isComplexOrbibundle_iff_exists_atlas.2 ⟨ι, U, _, φ, ψ, h⟩
  have := hp.continuousSMul
  obtain ⟨g, hg, h0, h1⟩ := exists_isFibrewiseLinear_cylinder h hp.proj_smul hf hf'
  obtain ⟨G, G₀, hG⟩ := (h.pullback hp.proj_smul .snd).exists_isFrameMap hg
  rw [← hF.relativeMap_frameDisc hG h hf (inlEmbedding κ κ') h0 (exists_slice_eq h hp.proj_smul 0)
    (Pullback.isBundleMap_slice hp.proj_smul 0), ← hF'.relativeMap_frameDisc hG h hf'
      (inrEmbedding κ κ') h1 (exists_slice_eq h hp.proj_smul 1)
      (Pullback.isBundleMap_slice hp.proj_smul 1)]
  exact LinearMap.congr_fun (Pullback.relativeMap_slice_eq hp.proj_smul) _

/-- A representation in itself. -/
def RepEmbedding.refl {W Γ : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Γ]
    (ρ : Γ →* (W ≃L[ℂ] W)) : RepEmbedding ρ ρ where
  map := .id ℂ W
  injective := injective_id
  exists_eq γ := ⟨γ, fun _ => rfl⟩

section Restrict

variable (hp : ∀ (a : ℂ) x, p (a • x) = p x) {B' B'' : Type} [TopologicalSpace B']
  [TopologicalSpace B''] {e' : C(B', B)} {e'' : C(B'', B)} {k : C(B', B'')} (hk : e''.comp k = e')
  (h : IsOrbibundleAtlas p φ ψ) {f' : C(Pullback hp e', Unordered κ)}
  {f'' : C(Pullback hp e'', Unordered κ')}

include hk

/-- The charts of two pull-backs. -/
theorem exists_along_eq (i : ι) (u : Pullback.Chart (φ i) e') : ∃ i' u', ∀ y,
    Pullback.along hp hk (h.pullbackMap hp e' i (u, y)) = h.pullbackMap hp e'' i' (u', y) :=
  ⟨i, ⟨(k u.1.1, u.1.2), (DFunLike.congr_fun hk u.1.1).trans u.2⟩, fun _ => rfl⟩

/-- The restriction of unordered linear forms. -/
theorem isFibrewiseLinear_along (hf : IsFibrewiseLinear (h.pullbackMap hp e'') f'') :
    IsFibrewiseLinear (h.pullbackMap hp e') (f''.comp (Pullback.along hp hk)) := fun i u => by
  obtain ⟨i', u', hu⟩ := exists_along_eq hp hk h i u
  exact (hf i' u').imp fun A hA => ⟨hA.1, fun y => (congrArg f'' (hu y)).trans (hA.2 y)⟩

variable [Fintype κ] [Fintype κ'] [T2Space B']

/-- The Chern classes that are pulled back over a space and over a subspace. -/
theorem pullback_frameChern_along {F' : C(Pullback hp e', (frameBundle (permRep κ) r).Total)}
    {F₀' : C(B', FrameSpace (permRep κ) r Empty)}
    {F'' : C(Pullback hp e'', (frameBundle (permRep κ') r).Total)}
    {F₀'' : C(B'', FrameSpace (permRep κ') r Empty)}
    (hf' : IsFibrewiseLinear (h.pullbackMap hp e') f')
    (hf'' : IsFibrewiseLinear (h.pullbackMap hp e'') f'')
    (hF' : IsFrameMap (Pullback.proj hp e') (h.pullbackMap hp e') f' F' F₀')
    (hF'' : IsFrameMap (Pullback.proj hp e'') (h.pullbackMap hp e'') f'' F'' F₀'') (j : ℕ) :
    ComplexCohomology.pullback k (ComplexCohomology.pullback F₀'' (frameChern (permRep κ') r j)) =
      ComplexCohomology.pullback F₀' (frameChern (permRep κ) r j) := by
  have hg := isFibrewiseLinear_along hp hk h hf''
  obtain ⟨G, G₀, hG⟩ := (h.pullback hp e').exists_isFrameMap hg
  rw [hG.pullback_frameChern hF'' (h.pullback hp e') hg (.refl _) (fun _ _ ha => ha)
    (exists_along_eq hp hk h) (Pullback.isBundleMap_along hp hk)]
  exact IsFrameMap.pullback_frameChern_eq (h.pullback hp e') hg hf' hG hF' j

omit h in
/-- The classes at infinity that are pulled back over a space and over a subspace. -/
theorem relativeMap_frameDisc_along {ψ : ∀ i, C(U i × (Fin (r + 1) → ℂ), V)}
    (h : IsOrbibundleAtlas p φ ψ) {F' : C(Pullback hp e', (frameBundle (permRep κ) (r + 1)).Total)}
    {F₀' : C(B', FrameSpace (permRep κ) (r + 1) Empty)}
    {F'' : C(Pullback hp e'', (frameBundle (permRep κ') (r + 1)).Total)}
    {F₀'' : C(B'', FrameSpace (permRep κ') (r + 1) Empty)}
    (hf' : IsFibrewiseLinear (h.pullbackMap hp e') f')
    (hf'' : IsFibrewiseLinear (h.pullbackMap hp e'') f'')
    (hF' : IsFrameMap (Pullback.proj hp e') (h.pullbackMap hp e') f' F' F₀')
    (hF'' : IsFrameMap (Pullback.proj hp e'') (h.pullbackMap hp e'') f'' F'' F₀'') :
    (Pullback.isBundleMap_along hp hk).relativeMap
        (hF''.toIsBundleMap.relativeMap (frameDisc (permRep κ') r)) =
      hF'.toIsBundleMap.relativeMap (frameDisc (permRep κ) r) := by
  have hg := isFibrewiseLinear_along hp hk h hf''
  obtain ⟨G, G₀, hG⟩ := (h.pullback hp e').exists_isFrameMap hg
  rw [hG.relativeMap_frameDisc hF'' (h.pullback hp e') hg (.refl _) (fun _ _ ha => ha)
    (exists_along_eq hp hk h) (Pullback.isBundleMap_along hp hk)]
  exact IsFrameMap.relativeMap_frameDisc_eq (h.pullback hp e') hg hf' hG hF'

end Restrict

end GromovWitten
