/-
Descent along a square of augmented semi-simplicial spaces.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Kernel
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentedCochains
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Squares of augmented semi-simplicial spaces

Let `C' → Y'` and `C → Y` be levelwise embeddings of augmented semi-simplicial spaces, and let
`Y' → Y` restrict to `C' → C` and be bijective on the relative cohomology of each level.  If the
cochains of `C`, `Y'` and `C'` are exact in low degrees, so are those of `Y`.

## Main definitions

* `FurtherNotions.WeightFiltration.augmentedCochainsMap`: the pull-back of the cochains of the levels.

## Main results

* `FurtherNotions.WeightFiltration.isExactBelow_augmentedCochains`
-/

open AlgebraicTopology Set Topology

namespace FurtherNotions.WeightFiltration

noncomputable section

universe u v w

section Embedding

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k : Type w} [CommRing k]
  {A : Type v} [AddCommGroup A] [Module k A] {f : C(X, Y)}

/-- The cochains that an embedding pulls back to zero are those relative to its range. -/
theorem ker_singularCochainMap (hf : IsEmbedding f) (n : ℕ) :
    LinearMap.ker (singularCochainMap k A n f) = relativeCochains k Y A (range f) n := by
  let e : C(X, range f) := ⟨hf.toHomeomorph, hf.toHomeomorph.continuous⟩
  let e' : C(range f, X) := ⟨hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous⟩
  have he : ((ContinuousMap.id Y).restrict (range f)).comp e = f := rfl
  have he' : f.comp e' = (ContinuousMap.id Y).restrict (range f) := ContinuousMap.ext fun y =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)
  ext φ
  rw [relativeCochains, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    rw [← he', singularCochainMap_comp, LinearMap.comp_apply, h, map_zero]
  · intro h
    rw [← he, singularCochainMap_comp, LinearMap.comp_apply, h, map_zero]

/-- The pull-back of cochains along an injective map is surjective. -/
theorem singularCochainMap_surjective (hf : Function.Injective f) (n : ℕ) :
    Function.Surjective (singularCochainMap k A n f) :=
  LinearMap.funLeft_surjective_of_injective _ _ _ (singularSimplexMap_injective n hf)

end Embedding

variable {Y Y' C C' : ℕ → Type u} [∀ p, TopologicalSpace (Y p)] [∀ p, TopologicalSpace (Y' p)]
  [∀ p, TopologicalSpace (C p)] [∀ p, TopologicalSpace (C' p)]
  {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)} {d' : ∀ p, Fin (p + 1) → C(Y' (p + 1), Y' p)}
  {e : ∀ p, Fin (p + 1) → C(C (p + 1), C p)} {e' : ∀ p, Fin (p + 1) → C(C' (p + 1), C' p)}
  (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
  (hd' : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    d' p i (d' (p + 1) j.succ x) = d' p j (d' (p + 1) i.castSucc x))
  (he : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    e p i (e (p + 1) j.succ x) = e p j (e (p + 1) i.castSucc x))
  (he' : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    e' p i (e' (p + 1) j.succ x) = e' p j (e' (p + 1) i.castSucc x))
  {k : Type w} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]

variable (k A) in
/-- The **pull-back of the cochains of the levels** along a map of augmented spaces. -/
def augmentedCochainsMap (f : ∀ p, C(Y' p, Y p))
    (hf : ∀ p i x, f p (d' p i x) = d p i (f (p + 1) x)) :
    DoubleComplex.Hom (augmentedCochains hd k A) (augmentedCochains hd' k A) where
  f p q := singularCochainMap k A q (f p)
  f_d p q x := singularCochainMap_singularCoboundary k A q (f p) x
  f_δ p q x := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp, show (f p).comp (d' p i) = (d p i).comp (f (p + 1)) from
        ContinuousMap.ext (hf p i)]

variable {f : ∀ p, C(Y' p, Y p)} {g : ∀ p, C(C' p, C p)} {i : ∀ p, C(C p, Y p)}
  {i' : ∀ p, C(C' p, Y' p)} (hf : ∀ p j x, f p (d' p j x) = d p j (f (p + 1) x))
  (hg : ∀ p j x, g p (e' p j x) = e p j (g (p + 1) x))
  (hi : ∀ p j x, i p (e p j x) = d p j (i (p + 1) x))
  (hi' : ∀ p j x, i' p (e' p j x) = d' p j (i' (p + 1) x))

include hf hg hi hi' in
/-- **Descent along a square.**  Let `f : Y' → Y` be a map of augmented spaces that restricts to
`g : C' → C` and is bijective on the relative cohomology of each level.  If the cochains of `C`,
`Y'` and `C'` are exact below `N`, so are those of `Y`. -/
theorem isExactBelow_augmentedCochains (hie : ∀ p, IsEmbedding (i p))
    (hie' : ∀ p, IsEmbedding (i' p)) (hfi : ∀ p x, f p (i' p x) = i p (g p x))
    (hm : ∀ p, MapsTo (f p) (range (i' p)) (range (i p)))
    (hbij : ∀ p n, Function.Bijective (relativeCohomology.map k A n (f p) (hm p))) {N : ℕ}
    (hC : (augmentedCochains he k A).IsExactBelow N)
    (hY' : (augmentedCochains hd' k A).IsExactBelow N)
    (hC' : (augmentedCochains he' k A).IsExactBelow N) :
    (augmentedCochains hd k A).IsExactBelow N := by
  refine DoubleComplex.Hom.isExactBelow_of_square (φ := augmentedCochainsMap hd he k A i hi)
    (φ' := augmentedCochainsMap hd' he' k A i' hi')
    (fun p => singularCochainMap_surjective (hie p).injective)
    (fun p => singularCochainMap_surjective (hie' p).injective)
    (a := augmentedCochainsMap hd hd' k A f hf) (b := augmentedCochainsMap he he' k A g hg)
    (fun p q x => ?_) (fun p => ?_) hC hY' hC'
  · change singularCochainMap k A q (i' p) (singularCochainMap k A q (f p) x) =
      singularCochainMap k A q (g p) (singularCochainMap k A q (i p) x)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp, show (f p).comp (i' p) = (i p).comp (g p) from
        ContinuousMap.ext (hfi p)]
  · have hk q : LinearMap.ker (singularCochainMap k A q (i p)) =
      relativeCochains k (Y p) A (range (i p)) q := ker_singularCochainMap (hie p) q
    have hk' q : LinearMap.ker (singularCochainMap k A q (i' p)) =
      relativeCochains k (Y' p) A (range (i' p)) q := ker_singularCochainMap (hie' p) q
    constructor
    · intro q x hx hx'
      have hx1 : x.1 ∈ relativeCocycles k (Y p) A (range (i p)) q :=
        ⟨hk q ▸ x.2, congrArg Subtype.val hx⟩
      have h0 := (relativeCohomology.mk_eq_zero_iff ⟨x.1, hx1⟩).1 ((hbij p q).1 (by
        rw [map_zero]
        refine (relativeCohomology.mk_eq_zero_iff _).2 ?_
        rcases q with _ | q
        · exact congrArg Subtype.val hx'
        · obtain ⟨y, hy⟩ := hx'
          exact ⟨y.1, hk' q ▸ y.2, congrArg Subtype.val hy⟩))
      rcases q with _ | q
      · exact Subtype.ext h0
      · obtain ⟨y, hy, hyx⟩ := h0
        exact ⟨⟨y, (hk q).symm ▸ hy⟩, Subtype.ext hyx⟩
    · intro q y hy
      have hy1 : y.1 ∈ relativeCocycles k (Y' p) A (range (i' p)) q :=
        ⟨hk' q ▸ y.2, congrArg Subtype.val hy⟩
      obtain ⟨c, hc⟩ := (hbij p q).2 (Submodule.Quotient.mk ⟨y.1, hy1⟩)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have h0 := (relativeCohomology.mk_eq_mk_iff _ _).1 hc.symm
      refine ⟨⟨x.1, (hk q).symm ▸ x.2.1⟩, Subtype.ext x.2.2, ?_⟩
      rcases q with _ | q
      · exact Subtype.ext h0
      · obtain ⟨z, hz, hzx⟩ := h0
        exact ⟨⟨z, (hk' q).symm ▸ hz⟩, Subtype.ext hzx⟩

end

end FurtherNotions.WeightFiltration
