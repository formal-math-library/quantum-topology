/-
Pull-backs of complex vector bundles over orbifolds.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Linear
import Mathlib.Topology.LocalAtTarget

/-!
# Pull-backs of complex vector bundles over orbifolds

## Main definitions

* `GromovWitten.Pullback`: the pull-back of a vector bundle along a map.

## Main results

* `GromovWitten.IsOrbibundleAtlas.pullback`: the pull-back of an atlas.
-/

open Set Function Topology

noncomputable section

namespace GromovWitten

/-- The base change of an open map is open. -/
theorem isOpenMap_baseChange {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) (e : A → B) {a : X → B} {b : Y → B}
    (h : ∀ x, b (f x) = a x) :
    IsOpenMap fun q : {q : A × X // e q.1 = a q.2} =>
      (⟨(q.1.1, f q.1.2), q.2.trans (h _).symm⟩ : {q : A × Y // e q.1 = b q.2}) := by
  obtain rfl : (fun x => b (f x)) = a := funext h
  exact IsOpenMap.restrictPreimage (IsOpenMap.id.prodMap hf) {q : A × Y | e q.1 = b q.2}

variable {V B B' : Type} [TopologicalSpace V] [TopologicalSpace B] [TopologicalSpace B']
  [MulAction ℂ V] {p : C(V, B)} (hp : ∀ (a : ℂ) x, p (a • x) = p x) (e : C(B', B))

/-- The **pull-back** of a complex vector bundle along a map. -/
@[nolint unusedArguments]
def Pullback (_ : ∀ (a : ℂ) x, p (a • x) = p x) (e : C(B', B)) : Type :=
  {q : B' × V // e q.1 = p q.2}

namespace Pullback

instance : TopologicalSpace (Pullback hp e) :=
  inferInstanceAs (TopologicalSpace {q : B' × V // e q.1 = p q.2})

instance : MulAction ℂ (Pullback hp e) where
  smul a q := ⟨(q.1.1, a • q.1.2), q.2.trans (hp a _).symm⟩
  one_smul q := Subtype.ext (Prod.ext rfl (one_smul ℂ q.1.2))
  mul_smul a b q := Subtype.ext (Prod.ext rfl (mul_smul a b q.1.2))

/-- The projection of the pull-back. -/
def proj : C(Pullback hp e, B') :=
  ⟨fun q => q.1.1, continuous_subtype_val.fst⟩

/-- The map from the pull-back to the bundle. -/
def map : C(Pullback hp e, V) :=
  ⟨fun q => q.1.2, continuous_subtype_val.snd⟩

variable {U : Type} [TopologicalSpace U] {r : ℕ}

/-- The base of the pull-back of a chart. -/
abbrev Chart (φ : C(U, B)) (e : C(B', B)) : Type :=
  {q : B' × U // e q.1 = φ q.2}

/-- The base of the pull-back of a chart maps to the base. -/
def chartProj (φ : C(U, B)) : C(Chart φ e, B') :=
  ⟨fun q => q.1.1, continuous_subtype_val.fst⟩

/-- The pull-back of a chart of the total space. -/
def chartMap {φ : C(U, B)} {ψ : C(U × (Fin r → ℂ), V)} (h : ∀ u y, p (ψ (u, y)) = φ u) :
    C(Chart φ e × (Fin r → ℂ), Pullback hp e) :=
  ⟨fun q => ⟨(q.1.1.1, ψ (q.1.1.2, q.2)), q.1.2.trans (h _ _).symm⟩, by fun_prop⟩

/-- **The pull-back of a chart** is a chart. -/
theorem isOrbibundleChart {φ : C(U, B)} {ψ : C(U × (Fin r → ℂ), V)}
    (h : IsOrbibundleChart p φ ψ) :
    IsOrbibundleChart (proj hp e) (chartProj e φ) (chartMap hp e h.2.2.2.1) := by
  obtain ⟨hφ, hψ, hr, hpr, hs, G, _, _, _, _, ρ, hU, hV⟩ := id h
  let _ : MulAction G (Chart φ e) :=
    { smul g q := ⟨(q.1.1, g • q.1.2), q.2.trans ((hU _ _).2 ⟨g, rfl⟩)⟩
      one_smul q := Subtype.ext (Prod.ext rfl (one_smul G q.1.2))
      mul_smul g g' q := Subtype.ext (Prod.ext rfl (mul_smul g g' q.1.2)) }
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, fun a u y => Subtype.ext (Prod.ext rfl (hs a _ y)), G,
    inferInstance, inferInstance, inferInstance, ⟨fun g => ?_⟩, ρ, fun u v => ?_,
    fun u v y z => ?_⟩
  · let g : {q : B' × B // e q.1 = q.2} ≃ₜ B' :=
      { toFun q := q.1.1
        invFun b := ⟨(b, e b), rfl⟩
        left_inv q := Subtype.ext (Prod.ext rfl q.2)
        right_inv _ := rfl
        continuous_toFun := continuous_subtype_val.fst
        continuous_invFun := by fun_prop }
    exact g.isOpenMap.comp (isOpenMap_baseChange (b := id) hφ e fun _ => rfl)
  · let g : Chart φ e × (Fin r → ℂ) ≃ₜ {q : B' × U × (Fin r → ℂ) // e q.1 = φ q.2.1} :=
      { toFun q := ⟨(q.1.1.1, q.1.1.2, q.2), q.1.2⟩
        invFun q := (⟨(q.1.1, q.1.2.1), q.2⟩, q.1.2.2)
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (isOpenMap_baseChange (b := p) hψ e fun q => hpr q.1 q.2).comp g.isOpenMap
  · refine Subset.antisymm (range_subset_iff.2 fun q => ⟨q.1, rfl⟩) ?_
    rintro ⟨⟨b, x⟩, hx⟩ ⟨⟨⟨b', u⟩, hu⟩, h'⟩
    obtain rfl : b' = b := h'
    obtain ⟨⟨v, y⟩, rfl⟩ := hr.symm.subset (mem_range.2 ⟨u, hu.symm.trans hx⟩)
    exact ⟨(⟨(b', v), hx.trans (hpr v y)⟩, y), rfl⟩
  · exact (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.const_smul g)).subtype_mk _
  · refine ⟨fun h' => ?_, fun ⟨g, h'⟩ => congrArg (fun q => q.1.1) h'⟩
    have h1 : u.1.1 = v.1.1 := h'
    obtain ⟨g, hg⟩ := (hU u.1.2 v.1.2).1 (u.2.symm.trans ((congrArg e h1).trans v.2))
    exact ⟨g, Subtype.ext (Prod.ext h1 hg)⟩
  · refine Subtype.ext_iff.trans (Prod.ext_iff.trans ((and_congr_right fun _ => hV _ _ _ _).trans
      ⟨fun ⟨h1, g, h2, h3⟩ => ⟨g, Subtype.ext (Prod.ext h1 h2), h3⟩, fun ⟨g, h1, h2⟩ => ?_⟩))
    exact ⟨congrArg (fun q => q.1.1) h1, g, congrArg (fun q => q.1.2) h1, h2⟩

end Pullback

variable {r : ℕ} {ι : Type} {U : ι → Type} [∀ i, TopologicalSpace (U i)] {φ : ∀ i, C(U i, B)}
  {ψ : ∀ i, C(U i × (Fin r → ℂ), V)} (h : IsOrbibundleAtlas p φ ψ)

namespace IsOrbibundleAtlas

/-- The pull-backs of the charts of the total space. -/
abbrev pullbackMap (i : ι) : C(Pullback.Chart (φ i) e × (Fin r → ℂ), Pullback hp e) :=
  Pullback.chartMap hp e (h.isOrbibundleChart i).2.2.2.1

/-- **The pull-back of an atlas** is an atlas. -/
theorem pullback [T2Space B'] : IsOrbibundleAtlas (Pullback.proj hp e)
    (fun i => Pullback.chartProj e (φ i)) (h.pullbackMap hp e) where
  t2Space i := have := h.t2Space i; inferInstance
  isOrbibundleChart i := Pullback.isOrbibundleChart hp e (h.isOrbibundleChart i)
  exists_mem_range b := by
    obtain ⟨i, u, hu⟩ := h.exists_mem_range (e b)
    exact ⟨i, ⟨(b, u), hu.symm⟩, rfl⟩
  exists_linearEquiv i j u v huv := by
    have h1 : u.1.1 = v.1.1 := huv
    obtain ⟨A, hA⟩ := h.exists_linearEquiv i j u.1.2 v.1.2
      (u.2.symm.trans ((congrArg e h1).trans v.2))
    exact ⟨A, fun y => Subtype.ext (Prod.ext h1 (hA y))⟩

end IsOrbibundleAtlas

end GromovWitten
