/-
Lifting a product neighbourhood of a subset to a covering space.
-/
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting a bicollar to a covering space

Let `p : E → X` be a covering map and `S` a subset of `X` with a bicollar `c`.  The preimage of `S`
has exactly one bicollar that lies over `c`.

* `Published2.DualTree.liftMap`: the lift of `(y, t) ↦ c (p y, t)` that is the identity at level
  zero, with `Published2.DualTree.proj_liftMap` and `Published2.DualTree.liftMap_zero`.
* `Published2.DualTree.isOpenEmbedding_liftMap`: it is an open embedding.
* `Published2.DualTree.eq_liftMap`: it is unique.
* `Published2.DualTree.image_liftMap`: its image is the part of `E` over the bicollar.
-/

open Set Topology unitInterval

namespace Published2.DualTree

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {S : Set X}

/-- The homotopy `(s, (y, t)) ↦ c (p y, s t)` from the projection of the preimage of `S` to the
bicollar `c`, read in the covering space. -/
def liftHomotopyBase (hp : IsCoveringMap p)
    (c : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))) :
    C(I × ((p ⁻¹' S : Set E) × ℝ), X) where
  toFun q := c.toFun (S.restrictPreimage p q.2.1, q.1 * q.2.2)
  continuous_toFun := by
    have : Continuous (S.restrictPreimage p) := hp.continuous.restrictPreimage
    fun_prop

variable (hp : IsCoveringMap p)
  (c : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)))

/-- The homotopy starts at the projection. -/
theorem liftHomotopyBase_zero (a : (p ⁻¹' S : Set E) × ℝ) :
    liftHomotopyBase hp c (0, a) = p (a.1 : E) := by
  have := c.zero (S.restrictPreimage p a.1)
  simpa [liftHomotopyBase] using this

/-- The lift of the map `(y, t) ↦ c (p y, t)`, for `y` over `S`, that is the identity at the level
`t = 0`. -/
noncomputable def liftMap : C((p ⁻¹' S : Set E) × ℝ, E) :=
  (hp.liftHomotopy (liftHomotopyBase hp c) ⟨fun a => (a.1 : E), by fun_prop⟩
    (liftHomotopyBase_zero hp c)).comp ⟨fun a => (1, a), by fun_prop⟩

/-- The lift lies over the bicollar `c`. -/
theorem proj_liftMap (a : (p ⁻¹' S : Set E) × ℝ) :
    p (liftMap hp c a) = c.toFun (S.restrictPreimage p a.1, a.2) := by
  refine (congrFun (hp.liftHomotopy_lifts (liftHomotopyBase hp c) _
    (liftHomotopyBase_zero hp c)) (1, a)).trans ?_
  simp [liftHomotopyBase]

/-- The lift is the identity at the level zero. -/
theorem liftMap_zero (y : (p ⁻¹' S : Set E)) : liftMap hp c (y, 0) = y := by
  have h := (hp.eq_liftPath_iff' (Γ := ContinuousMap.const I (y : E))
    (γ := (liftHomotopyBase hp c).comp ((ContinuousMap.id I).prodMk (.const I (y, 0))))
    (liftHomotopyBase_zero hp c (y, 0))).2 ⟨?_, rfl⟩
  · exact (DFunLike.congr_fun h 1).symm
  · funext s
    have := c.zero (S.restrictPreimage p y)
    simpa [liftHomotopyBase] using this.symm

/-- A continuous map that lies over the bicollar `c` and is the identity at the level zero is the
lift. -/
theorem eq_liftMap {h : (p ⁻¹' S : Set E) × ℝ → E} (hc : Continuous h)
    (hh : ∀ a, p (h a) = c.toFun (S.restrictPreimage p a.1, a.2)) (h0 : ∀ y, h (y, 0) = y) :
    h = liftMap hp c := by
  have key := (hp.eq_liftHomotopy_iff (H := liftHomotopyBase hp c)
    (f := ⟨fun a => (a.1 : E), by fun_prop⟩) (liftHomotopyBase_zero hp c)
    (fun q => h (q.2.1, q.1 * q.2.2))).2 ⟨fun a => by fun_prop, funext fun q => hh _, fun a => by
      simpa using h0 a.1⟩
  funext a
  refine Eq.trans ?_ (congrFun key (1, a))
  simp

/-- The lift is injective. -/
theorem injective_liftMap : Function.Injective (liftMap hp c) := by
  rintro ⟨y, t⟩ ⟨z, u⟩ h
  have h1 := congrArg p h
  rw [proj_liftMap hp c, proj_liftMap hp c] at h1
  obtain ⟨h2, rfl⟩ := Prod.mk.inj (c.isOpenEmbedding.injective h1)
  have h3 := hp.eq_of_comp_eq (g₁ := fun v : ℝ => liftMap hp c (y, v))
    (g₂ := fun v : ℝ => liftMap hp c (z, v)) (by fun_prop) (by fun_prop)
    (funext fun v => by simp only [Function.comp_apply, proj_liftMap, h2]) t h
  have h4 := congrFun h3 0
  simp only [liftMap_zero] at h4
  rw [Subtype.ext h4]

/-- The lift is an open embedding. -/
theorem isOpenEmbedding_liftMap : IsOpenEmbedding (liftMap hp c) := by
  have h1 : IsLocalHomeomorph (S.restrictPreimage p) :=
    (show IsCoveringMapOn p S from fun x _ => hp x).isCoveringMap_restrictPreimage.isLocalHomeomorph
  have h2 : IsLocalHomeomorph fun a : (p ⁻¹' S : Set E) × ℝ => (S.restrictPreimage p a.1, a.2) :=
    fun a => by
      obtain ⟨e, he, hpe⟩ := h1 a.1
      exact ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, mem_univ _⟩, by rw [hpe]; rfl⟩
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ (injective_liftMap hp c)
  refine IsLocalHomeomorph.of_comp (g := p) ?_ hp.isLocalHomeomorph (liftMap hp c).continuous
  have h3 : p ∘ liftMap hp c = c.toFun ∘ fun a => (S.restrictPreimage p a.1, a.2) :=
    funext (proj_liftMap hp c)
  rw [h3]
  exact c.isOpenEmbedding.isLocalHomeomorph.comp h2

/-- The lift maps onto the part of the covering space over the bicollar, level by level. -/
theorem image_liftMap (T : Set ℝ) :
    liftMap hp c '' (univ ×ˢ T) = p ⁻¹' (c.toFun '' (univ ×ˢ T)) := by
  ext z
  constructor
  · rintro ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(S.restrictPreimage p y, t), ⟨trivial, ht⟩, (proj_liftMap hp c (y, t)).symm⟩
  · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, hz⟩
    -- follow the fibre of the bicollar from `z` back to the level zero
    let γ : C(I, X) := ⟨fun s => c.toFun (x, (1 - s) * t), by fun_prop⟩
    have hγ : γ 0 = p z := by simpa [γ] using hz
    obtain ⟨Γ, hΓ, hΓ0⟩ := hp.exists_path_lifts γ z hγ
    have h1 : p (Γ 1) = x := by
      have := congrFun hΓ 1
      simpa [γ] using this.trans (show γ 1 = x by simpa [γ] using c.zero x)
    have hy : p (Γ 1) ∈ S := h1 ▸ x.2
    have h2 : S.restrictPreimage p ⟨Γ 1, hy⟩ = x := Subtype.ext h1
    have h3 := hp.eq_of_comp_eq (g₁ := fun s : I => liftMap hp c (⟨Γ 1, hy⟩, s * t))
      (g₂ := fun s : I => Γ (σ s)) (by fun_prop) (by fun_prop) (funext fun s => by
        have := congrFun hΓ (σ s)
        simp only [Function.comp_apply] at this ⊢
        rw [proj_liftMap hp c, h2, this]
        simp [γ]) 0 (by simp [liftMap_zero])
    have h4 := congrFun h3 1
    simp only [Icc.coe_one, one_mul, symm_one, hΓ0] at h4
    exact ⟨(⟨Γ 1, hy⟩, t), ⟨trivial, ht⟩, h4⟩

end Published2.DualTree
