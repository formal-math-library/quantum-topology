import Canon.FurtherTheory.StolzTeichner.CSManifold

/-!
# Values of functions under restriction and pullback
-/

open TopologicalSpace

universe u

namespace FurtherTheory.CSManifold

variable {M N : CSManifold.{u}}

theorem HasValue.restrict {U V : Opens M.space} (h : V ≤ U) {a : M.functions U} {x : M.space}
    {c : ℂ} (ha : M.HasValue a x c) (hx : x ∈ V) : M.HasValue (M.restrict h a) x c := fun d hd => by
  obtain ⟨W, hW, hxW, hu⟩ := ha d hd
  refine ⟨W ⊓ V, inf_le_right, ⟨hxW, hx⟩, ?_⟩
  have := hu.map (M.restrict (inf_le_left : W ⊓ V ≤ W)).toAlgHom
  rwa [map_sub, AlgHom.commutes, M.restrict_restrict, ← M.restrict_restrict inf_le_right h] at this

theorem HasValue.pullback (f : Hom M N) {U : Opens N.space} {a : N.functions U} {x : M.space}
    {c : ℂ} (ha : N.HasValue a (f x) c) : M.HasValue (f.pullback U a) x c := fun d hd => by
  obtain ⟨W, hW, hxW, hu⟩ := ha d hd
  refine ⟨Opens.comap f.toContinuousMap W, OrderHomClass.mono (Opens.comap f.toContinuousMap) hW,
    hxW, ?_⟩
  have := hu.map (f.pullback W).toAlgHom
  rwa [map_sub, AlgHom.commutes, f.pullback_restrict] at this

end FurtherTheory.CSManifold
