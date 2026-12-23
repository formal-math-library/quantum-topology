import Canon.Lemmas.FurtherTheory.StolzTeichner.ChartPositions
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.OpenUnion

/-!
# Morphisms glued from open pieces

## Main results

* `FurtherTheory.CSManifold.Hom.existsUnique_of_cover`: morphisms on the open subsets of a cover
  that agree on the intersections come from exactly one morphism.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {M N T : CSManifold.{u}} {ι : Type*}

theorem Hom.onOpen_congr {f g : Hom T M} (h : f = g) {U : Opens M.space} (hf : ∀ t, f t ∈ U)
    (hg : ∀ t, g t ∈ U) (a : M.functions U) : f.onOpen U hf a = g.onOpen U hg a := by
  subst h
  rfl

/-- Let the images of the morphisms `a i` cover `M`.  Morphisms on the parts come from one morphism
if this holds for the functions that they pull back. -/
theorem existsUnique_hom_of_functions {A : ι → CSManifold.{u}} {a : ∀ i, Hom (A i) M}
    {f : ∀ i, Hom (A i) N} (ha : ∀ m, ∃ i t, a i t = m)
    (h : ∀ x : N.functions ⊤, ∃! s : M.functions ⊤, ∀ i, (a i).onGlobal s = (f i).onGlobal x) :
    ∃! s : Hom M N, ∀ i, s.comp (a i) = f i := by
  choose F hF hu using h
  let F' : ComplexSuperalgebra.Hom (N.functions ⊤) (M.functions ⊤) :=
    { toFun := F
      map_one' := (hu 1 1 fun i => by rw [map_one, map_one]).symm
      map_mul' := fun x y => (hu _ _ fun i => by
        rw [map_mul, map_mul, hF x i, hF y i]).symm
      map_zero' := (hu 0 0 fun i => by rw [map_zero, map_zero]).symm
      map_add' := fun x y => (hu _ _ fun i => by
        rw [map_add, map_add, hF x i, hF y i]).symm
      commutes' := fun r => (hu _ _ fun i => by rw [AlgHom.commutes, AlgHom.commutes]).symm
      map_parity := fun x => (hu _ _ fun i =>
        ((a i).onGlobal.map_parity _).trans ((congrArg ((A i).functions ⊤).parity (hF x i)).trans
          ((f i).onGlobal.map_parity x).symm)).symm }
  choose φ hφ using fun m => show ∃ n, ∀ x c, N.HasValue x n c → M.HasValue (F x) m c by
    obtain ⟨i, t, rfl⟩ := ha m
    exact ⟨f i t, fun x c hc => by rwa [← hasValue_onGlobal_iff, hF, hasValue_onGlobal_iff]⟩
  obtain ⟨s, -, hs⟩ := exists_onGlobal_eq F' φ fun x m c hc => hφ m x c hc
  refine ⟨s, fun i => Hom.ext_onGlobal fun x => ?_, fun t ht => Hom.ext_onGlobal fun x =>
    (hu x _ fun i => ?_).trans (hs x).symm⟩
  · rw [Hom.onGlobal_comp, hs]
    exact hF x i
  · rw [← Hom.onGlobal_comp, ht]

/-- Morphisms on the open subsets of a cover that agree on the intersections come from exactly one
morphism. -/
theorem Hom.existsUnique_of_cover {Q : ι → Opens T.space} (hQ : ∀ t, ∃ i, t ∈ Q i)
    (g : ∀ i, Hom (T.sub (Q i)) N) (hg : ∀ i j, (g i).comp (T.inclusion inf_le_left) =
      (g j).comp (T.inclusion (inf_le_right : Q i ⊓ Q j ≤ Q j))) :
    ∃! k : Hom T N, ∀ i, k.comp (T.incl (Q i)) = g i := by
  refine existsUnique_hom_of_functions (fun t => (hQ t).imp fun i hi => ⟨⟨t, hi⟩, rfl⟩) fun x => ?_
  choose c hc using fun i => (isIsoOnto_incl T (Q i)).bijective_onOpen.2 ((g i).onGlobal x)
  have key {i} {W : Opens T.space} (h : W ≤ Q i) : (T.incl W).onOpen W (fun t => t.2)
      (T.restrict h (c i)) = ((g i).comp (T.inclusion h)).onGlobal x := by
    refine (Hom.onOpen_restrict' h _ _).trans
      ((Hom.onOpen_congr (incl_comp_inclusion h).symm _ (fun t => h t.2) _).trans ?_)
    rw [Hom.onGlobal_comp, ← hc]
    exact (T.incl (Q i)).onOpen_comp _ _ _ _
  obtain ⟨s, hs, hu⟩ := existsUnique_glue (M := T) (U := ⊤) (fun i => le_top) (fun t _ => hQ t) c
    fun i j => (isIsoOnto_incl T (Q i ⊓ Q j)).bijective_onOpen.1
      ((key inf_le_left).trans ((congrArg (fun k => k.onGlobal x) (hg i j)).trans
        (key inf_le_right).symm))
  refine ⟨s, fun i => ?_, fun t ht => hu t fun i => (isIsoOnto_incl T (Q i)).bijective_onOpen.1 ?_⟩
  · rw [← hc, ← hs, Hom.onOpen_restrict]
  · exact ((T.incl (Q i)).onOpen_restrict _ _).trans ((ht i).trans (hc i).symm)

/-- Morphisms that agree on the open subsets of a cover are equal. -/
theorem Hom.ext_of_cover {Q : ι → Opens T.space} (hQ : ∀ t, ∃ i, t ∈ Q i) {k k' : Hom T N}
    (h : ∀ i, k.comp (T.incl (Q i)) = k'.comp (T.incl (Q i))) : k = k' :=
  (Hom.existsUnique_of_cover hQ (fun i => k.comp (T.incl (Q i))) fun i j => congrArg k.comp
    ((incl_comp_inclusion inf_le_left).trans
      (incl_comp_inclusion (inf_le_right : Q i ⊓ Q j ≤ Q j)).symm)).unique (fun _ => rfl)
      fun i => (h i).symm

end FurtherTheory.CSManifold

end
