/-
Maps of complex vector bundles over orbifolds.
-/
import Canon.Lemmas.GromovWitten.ChernClass.DiscClass

/-!
# Maps of complex vector bundles over orbifolds

A map of complex vector bundles over orbifolds that is injective on the fibres maps the projective
completions, their classes relative to the finite part, and the relation of Grothendieck.

## Main definitions

* `GromovWitten.IsBundleMap`: maps of vector bundles that are injective on the fibres.
* `GromovWitten.IsBundleMap.relativeMap`: the map of the relative classes.
* `GromovWitten.relationValue`: the value of the relation of Grothendieck.

## Main results

* `GromovWitten.IsBundleMap.pullback_relationValue`: the relation is natural.
-/

open Set Function Topology AlgebraicTopology ProjectiveCompletion ModuliIntersectionData

noncomputable section

namespace GromovWitten

variable {V W B A : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace B]
  [TopologicalSpace A] [MulAction ℂ V] [MulAction ℂ W]

/-- **A map of complex vector bundles** over orbifolds that is injective on the fibres. -/
structure IsBundleMap (p : C(V, B)) (q : C(W, A)) (F : C(V, W)) (f : C(B, A)) : Prop where
  map_smul : ∀ (a : ℂ) x, F (a • x) = a • F x
  zero_smul_eq : ∀ x, (0 : ℂ) • F x = F x → (0 : ℂ) • x = x
  proj_eq : ∀ x, q (F x) = f (p x)

namespace IsBundleMap

variable {p : C(V, B)} {q : C(W, A)} {F : C(V, W)} {f : C(B, A)}

/-- The map of the projective completions. -/
def completionMap (h : IsBundleMap p q F f) : C(ProjectiveCompletion V, ProjectiveCompletion W) :=
  GromovWitten.completionMap F h.map_smul h.zero_smul_eq

theorem mapsTo_finitePart (h : IsBundleMap p q F f) :
    MapsTo h.completionMap (finitePart V) (finitePart W) :=
  mapsTo_completionMap F _ _

theorem preimage_finitePart (h : IsBundleMap p q F f) :
    h.completionMap ⁻¹' finitePart W = finitePart V :=
  Set.ext fun x => Quot.inductionOn x fun y => CompletionCone.toCompletion_mem_finitePart_iff.trans
    (CompletionCone.toCompletion_mem_finitePart_iff (q := y)).symm

section

variable {V' V'' B' B'' : Type} [TopologicalSpace V'] [TopologicalSpace V''] [TopologicalSpace B']
  [TopologicalSpace B''] [MulAction ℂ V'] [MulAction ℂ V''] {p' : C(V', B')} {p'' : C(V'', B'')}
  {F : C(V, V')} {f : C(B, B')} {G : C(V', V'')} {g : C(B', B'')}

theorem comp (hG : IsBundleMap p' p'' G g) (hF : IsBundleMap p p' F f) :
    IsBundleMap p p'' (G.comp F) (g.comp f) where
  map_smul a x := (congrArg G (hF.map_smul a x)).trans (hG.map_smul a _)
  zero_smul_eq x h := hF.zero_smul_eq x (hG.zero_smul_eq _ h)
  proj_eq x := (hG.proj_eq _).trans (congrArg g (hF.proj_eq x))

/-- The map of the classes relative to the finite part. -/
def relativeMap (hF : IsBundleMap p p' F f) : relativeCohomology ℂ _ ℂ (finitePart V') 2 →ₗ[ℂ]
    relativeCohomology ℂ _ ℂ (finitePart V) 2 :=
  relativeCohomology.map ℂ ℂ 2 hF.completionMap hF.mapsTo_finitePart

/-- The maps of relative classes are functorial. -/
theorem relativeMap_relativeMap {H : C(V, V'')} {k : C(B, B'')} (hG : IsBundleMap p' p'' G g)
    (hF : IsBundleMap p p' F f) (hH : IsBundleMap p p'' H k) (h : ∀ x, H x = G (F x)) (z) :
    hF.relativeMap (hG.relativeMap z) = hH.relativeMap z := by
  have e : hH.completionMap = hG.completionMap.comp hF.completionMap :=
    ContinuousMap.ext fun q => Quot.inductionOn q fun q =>
      congrArg (Quot.mk _) (Subtype.ext (Prod.ext (h _) rfl))
  have h' : MapsTo (hG.completionMap.comp hF.completionMap) (finitePart V) (finitePart V'') :=
    e ▸ hH.mapsTo_finitePart
  refine (relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ z h').trans ?_
  simp only [relativeMap, e]

end

end IsBundleMap

variable {p : C(V, B)} {q : C(W, A)} {F : C(V, W)} {f : C(B, A)} {r : ℕ}

/-- A class on the disc of a vector and on that of its image. -/
theorem IsBundleMap.map_infinityDisc (hF : IsBundleMap p q F f) (x : NonzeroVector V)
    (z : relativeCohomology ℂ _ ℂ (finitePart W) 2) :
    relativeCohomology.map ℂ ℂ 2 (infinityDisc x) (mapsTo_infinityDisc x) (hF.relativeMap z) =
      relativeCohomology.map ℂ ℂ 2 (infinityDisc ⟨F x.1, mt (hF.zero_smul_eq x.1) x.2⟩)
        (mapsTo_infinityDisc _) z := by
  have hx : MapsTo (hF.completionMap.comp (infinityDisc x)) ({0}ᶜ : Set ℂ) (finitePart W) :=
    hF.mapsTo_finitePart.comp (mapsTo_infinityDisc x)
  exact relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ hx

/-- The value of the Grothendieck relation of classes on the projective completion. -/
def relationValue (π : C(ProjectiveCompletion V, B))
    (z : relativeCohomology ℂ _ ℂ (finitePart V) 2) (r : ℕ) (c : ℕ → ComplexCohomology B) :
    ComplexCohomology (ProjectiveCompletion V) :=
  ∑ j ∈ Finset.range (r + 1), ComplexCohomology.pullback π (c j) *
    ComplexCohomology.of 2 (relativeCohomology.forget ℂ _ ℂ _ 2 z) ^ (r + 1 - j)

/-- The relation is natural. -/
theorem IsBundleMap.pullback_relationValue (hF : IsBundleMap p q F f)
    {π : C(ProjectiveCompletion V, B)} {ϖ : C(ProjectiveCompletion W, A)}
    (hπ : ∀ x t h, π (.mk x t h) = p x) (hϖ : ∀ x t h, ϖ (.mk x t h) = q x)
    (z : relativeCohomology ℂ _ ℂ (finitePart W) 2) (c : ℕ → ComplexCohomology A) :
    ComplexCohomology.pullback hF.completionMap (relationValue ϖ z r c) =
      relationValue π (hF.relativeMap z) r fun j => ComplexCohomology.pullback f (c j) := by
  have h1 : ϖ.comp hF.completionMap = f.comp π := ContinuousMap.ext fun x =>
    Quot.inductionOn x fun x => (hϖ _ _ _).trans ((hF.proj_eq _).trans (congrArg f (hπ _ _ _).symm))
  have h2 (a : ComplexCohomology A) : ComplexCohomology.pullback hF.completionMap
      (ComplexCohomology.pullback ϖ a) = ComplexCohomology.pullback π
        (ComplexCohomology.pullback f a) :=
    (singularCohomologyRingMap_map ..).trans ((congrArg (fun g => ComplexCohomology.pullback g a)
      h1).trans (singularCohomologyRingMap_map ..).symm)
  have h3 : ComplexCohomology.pullback hF.completionMap (ComplexCohomology.of 2
      (relativeCohomology.forget ℂ _ ℂ _ 2 z)) = ComplexCohomology.of 2
        (relativeCohomology.forget ℂ _ ℂ _ 2 (hF.relativeMap z)) :=
    (singularCohomologyRingMap_of ..).trans (congrArg _ (relativeCohomology.forget_map ..).symm)
  simp only [relationValue, map_sum, map_mul, map_pow, h2, h3]

/-- The Chern classes satisfy the relation. -/
theorem relationValue_eq_zero {c : ℕ → ComplexCohomology A} (hc : IsChernClasses q r c)
    {z : relativeCohomology ℂ _ ℂ (finitePart W) 2} (hz : ∀ z', IsDiscClass z' → z' = z)
    {ϖ : C(ProjectiveCompletion W, A)} (hϖ : ∀ x t h, ϖ (.mk x t h) = q x) :
    relationValue ϖ z r c = 0 := by
  obtain ⟨-, -, -, -, π, ζ, hπ, hζ, h⟩ := hc
  obtain ⟨z', hz', rfl⟩ := isInfinityClass_iff.1 hζ
  obtain rfl := hz z' hz'
  obtain rfl : π = ϖ := ContinuousMap.ext fun x => Quot.inductionOn x fun _ =>
    (hπ _ _ _).trans (hϖ _ _ _).symm
  exact h

end GromovWitten
