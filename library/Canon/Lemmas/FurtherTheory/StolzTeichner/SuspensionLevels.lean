import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Maps to a suspension spectrum

A map of spectra from `R` to a suspension spectrum is an isomorphism when it is a homeomorphism of
the spaces of level zero and every point of a higher level of `R` is a suspension.

## Main results

* `FurtherTheory.isHomeomorph_toSuspensionSpectrum`
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval

namespace FurtherTheory

theorem isHomeomorph_of_isQuotientMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsQuotientMap f) (hi : Function.Injective f) : IsHomeomorph f :=
  ⟨hf.continuous, fun U hU => hf.isOpen_preimage.1 ((Set.preimage_image_eq U hi).symm ▸ hU), hi,
    hf.surjective⟩

variable {Z : Type u} [TopologicalSpace Z] {z₀ : Z}

/-- The space of level zero of the suspension spectrum of a space is the space. -/
theorem isHomeomorph_mk_zero (v : Fin 0 → I) :
    IsHomeomorph fun z : Z => (SmashSphere.mk v z : SmashSphere 0 Z z₀) := by
  obtain rfl : v = default := Subsingleton.elim _ _
  refine isHomeomorph_of_isQuotientMap (isQuotientMap_quotient_mk'.comp
    (Homeomorph.uniqueProd (Fin 0 → I) Z).symm.isQuotientMap) fun z z' h => ?_
  rcases SmashSphere.mk_eq_mk_iff.1 h with ⟨-, h⟩ | ⟨⟨i, -⟩ | h, ⟨i, -⟩ | h'⟩
  exacts [h, i.elim0, i.elim0, i.elim0, h.trans h'.symm]

/-- The structure maps of a suspension spectrum are quotient maps. -/
theorem isQuotientMap_structMap_suspensionSpectrum (n : ℕ) :
    Topology.IsQuotientMap ((suspensionSpectrum Z z₀).structMap n) := by
  let e : I × ((Fin n → I) × Z) ≃ₜ (Fin (n + 1) → I) × Z :=
    { toFun := fun p => (Fin.cons p.1 p.2.1, p.2.2)
      invFun := fun q => (q.1 0, fun i => q.1 i.succ, q.2)
      left_inv := fun _ => rfl
      right_inv := fun q => Prod.ext (Fin.cons_self_tail q.1) rfl
      continuous_toFun := (Continuous.finCons (A := fun _ => I) continuous_fst
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
      continuous_invFun := ((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
          continuous_snd) }
  have h : Continuous fun p : I × ((Fin n → I) × Z) =>
      (p.1, (SmashSphere.mk p.2.1 p.2.2 : SmashSphere n Z z₀)) :=
    continuous_fst.prodMk (continuous_quotient_mk'.comp continuous_snd)
  exact Topology.IsQuotientMap.of_comp h (map_continuous _)
    (isQuotientMap_quotient_mk'.comp e.isQuotientMap)

/-- The structure maps of a suspension spectrum identify only collapsed points. -/
theorem structMap_suspensionSpectrum_eq {n : ℕ} {t t' : I}
    {x x' : (suspensionSpectrum Z z₀).space n}
    (h : (suspensionSpectrum Z z₀).structMap n (t, x) =
      (suspensionSpectrum Z z₀).structMap n (t', x')) :
    (t = t' ∧ x = x') ∨ ((t = 0 ∨ t = 1 ∨ x = (suspensionSpectrum Z z₀).base n) ∧
      (t' = 0 ∨ t' = 1 ∨ x' = (suspensionSpectrum Z z₀).base n)) := by
  obtain ⟨u, z, rfl⟩ := SmashSphere.exists_mk_eq x
  obtain ⟨u', z', rfl⟩ := SmashSphere.exists_mk_eq x'
  have key {s : I} {v : Fin n → I} {y : Z} (hy : (Fin.cons s v : Fin (n + 1) → I) ∈
      Cube.boundary (Fin (n + 1)) ∨ y = z₀) :
      s = 0 ∨ s = 1 ∨ (SmashSphere.mk v y : SmashSphere n Z z₀) = SmashSphere.base n Z z₀ := by
    rcases hy with ⟨i, hi⟩ | hy
    · induction i using Fin.cases with
      | zero => exact hi.imp_right Or.inl
      | succ i => exact Or.inr (Or.inr (SmashSphere.mk_eq_base_iff.2 (Or.inl ⟨i, hi⟩)))
    · exact Or.inr (Or.inr (SmashSphere.mk_eq_base_iff.2 (Or.inr hy)))
  rcases SmashSphere.mk_eq_mk_iff.1 h with ⟨e, rfl⟩ | ⟨e, e'⟩
  · obtain ⟨rfl, rfl⟩ := Fin.cons_injective2 e
    exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨key e, key e'⟩

/-- A map to a suspension spectrum is a homeomorphism of every level when it is one of level zero
and all points of the higher levels of its source are suspensions. -/
theorem isHomeomorph_toSuspensionSpectrum {R : SequentialSpectrum.{u}}
    (φ : R ⟶ suspensionSpectrum Z z₀) (h₀ : IsHomeomorph (φ.app 0))
    (hR : ∀ n, Function.Surjective (R.structMap n)) (n : ℕ) : IsHomeomorph (φ.app n) := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have hq : Topology.IsQuotientMap (φ.app (n + 1)) := by
      refine Topology.IsQuotientMap.of_comp (f := R.structMap n) (map_continuous _)
        (map_continuous _) ?_
      have e : φ.app (n + 1) ∘ R.structMap n =
          (suspensionSpectrum Z z₀).structMap n ∘ Prod.map id (φ.app n) :=
        funext fun p => φ.app_structMap n p.1 p.2
      rw [e]
      exact (isQuotientMap_structMap_suspensionSpectrum n).comp
        ((Homeomorph.refl I).prodCongr ih.homeomorph).isQuotientMap
    have hb {s : I} {r : R.space n} (h : s = 0 ∨ s = 1 ∨
        φ.app n r = (suspensionSpectrum Z z₀).base n) : R.structMap n (s, r) = R.base (n + 1) := by
      rcases h with rfl | rfl | h
      · exact R.structMap_zero n r
      · exact R.structMap_one n r
      · rw [ih.injective (h.trans (φ.app_base n).symm)]
        exact R.structMap_base n s
    refine isHomeomorph_of_isQuotientMap hq fun a b e => ?_
    obtain ⟨⟨t, r⟩, rfl⟩ := hR n a
    obtain ⟨⟨t', r'⟩, rfl⟩ := hR n b
    rw [φ.app_structMap, φ.app_structMap] at e
    rcases structMap_suspensionSpectrum_eq e with ⟨rfl, h⟩ | ⟨h, h'⟩
    · rw [ih.injective h]
    · exact (hb h).trans (hb h').symm

/-- A map of spectra that is a homeomorphism of every level is an isomorphism. -/
theorem isIso_of_isHomeomorph {R S : SequentialSpectrum.{u}} (φ : R ⟶ S)
    (h : ∀ n, IsHomeomorph (φ.app n)) : IsIso φ := by
  let e n := (h n).homeomorph
  let ψ : S ⟶ R :=
    { app := fun n => ⟨(e n).symm, (e n).symm.continuous⟩
      app_base := fun n => (e n).symm_apply_eq.2 (φ.app_base n).symm
      app_structMap := fun n t x => (e (n + 1)).symm_apply_eq.2 (((φ.app_structMap n t _).trans
        (congrArg (fun y => S.structMap n (t, y)) ((e n).apply_symm_apply x))).symm) }
  exact ⟨ψ, hom_ext fun n x => (e n).symm_apply_apply x,
    hom_ext fun n x => (e n).apply_symm_apply x⟩

/-- Maps of spectra that agree in level zero are equal if all points of the higher levels of the
source are suspensions. -/
theorem hom_ext_zero {R S : SequentialSpectrum.{u}} {φ ψ : R ⟶ S}
    (hR : ∀ n, Function.Surjective (R.structMap n)) (h : ∀ x, φ.app 0 x = ψ.app 0 x) : φ = ψ := by
  refine hom_ext fun n => ?_
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    obtain ⟨⟨t, x⟩, rfl⟩ := hR n x
    rw [φ.app_structMap, ψ.app_structMap, ih]

end FurtherTheory
