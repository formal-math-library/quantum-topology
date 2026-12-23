/-
Bicollars of subsets of a space: zero levels of open embeddings, shrinking, transport.
-/
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Bicollars of subsets

A bicollar of a subset `T` of a space `X` is a bicollar of its inclusion
(`ContinuousMap.Bicollar`): an open embedding of `T × ℝ` into `X` that is the identity of `T` on
the zero level.

* `Published2.LocallyFlat.nonempty_bicollar_of_isOpenEmbedding`: the zero level of an open
  embedding of a product `A × ℝ` has a bicollar.
* `Published2.LocallyFlat.exists_bicollar_subset`: a bicollar can be made small near a point.
* `Published2.LocallyFlat.nonempty_bicollar_image`: transport along an open embedding.
-/

open Set Topology

namespace Published2.LocallyFlat

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset that is equal to a subset with a bicollar has a bicollar. -/
theorem nonempty_bicollar_of_eq {S T : Set X} (h : S = T)
    (c : Nonempty (ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)))) :
    Nonempty (ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X))) := by
  subst h
  exact c

/-- If `T` is the zero level of an open embedding of a product `A × ℝ`, then `T` has a
bicollar. -/
theorem nonempty_bicollar_of_isOpenEmbedding {A : Type*} [TopologicalSpace A] {φ : A × ℝ → X}
    (hφ : IsOpenEmbedding φ) {T : Set X} (hT : range (fun a => φ (a, 0)) = T) :
    Nonempty (ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X))) := by
  subst hT
  have he : IsEmbedding fun a => φ (a, 0) := hφ.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let e : A ≃ₜ range fun a => φ (a, 0) := he.toHomeomorph
  have hc : IsOpenEmbedding fun p : (range fun a => φ (a, 0)) × ℝ => φ (e.symm p.1, p.2) :=
    hφ.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  refine ⟨⟨⟨_, hc.continuous⟩, hc, fun y => ?_⟩⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

/-- Mathlib's homeomorphism of the line onto the interval `(-ε, ε)`, for a positive `ε`, is an
open embedding of the line in itself. -/
theorem isOpenEmbedding_univBall (ε : ℝ) :
    IsOpenEmbedding (OpenPartialHomeomorph.univBall (0 : ℝ) ε : ℝ → ℝ) :=
  (OpenPartialHomeomorph.univBall (0 : ℝ) ε).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source 0 ε)

/-- Near a point `x` of a subset `T` with a bicollar, a small part `T ∩ V` of `T` has a bicollar
whose image lies in a given neighbourhood `W` of `x` and meets `T` in the level zero alone. -/
theorem exists_bicollar_subset {T : Set X}
    (c : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X)))
    {x : X} (hx : x ∈ T) {W : Set X} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∃ c' : ContinuousMap.Bicollar
        (⟨Subtype.val, continuous_subtype_val⟩ : C((T ∩ V : Set X), X)),
        range c'.toFun ⊆ W ∧ ∀ p, c'.toFun p ∈ T → p.2 = 0 := by
  have hmem : c.toFun ⁻¹' W ∈ 𝓝 ((⟨x, hx⟩ : T), (0 : ℝ)) :=
    (hW.preimage c.toFun.continuous).mem_nhds (by
      change c.toFun (⟨x, hx⟩, 0) ∈ W
      rw [c.zero]
      exact hxW)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨O, hO, hOA⟩ := (mem_nhds_subtype T ⟨x, hx⟩ A).1 hA
  obtain ⟨V', hVO, hV', hxV'⟩ := mem_nhds_iff.1 hO
  refine ⟨V' ∩ W, hV'.inter hW, ⟨hxV', hxW⟩, inter_subset_right, ?_⟩
  let j : (T ∩ (V' ∩ W) : Set X) → T := inclusion inter_subset_left
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.inclusion inter_subset_left ?_
    rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact (hV'.inter hW).preimage continuous_subtype_val
  have hφ : IsOpenEmbedding fun p : (T ∩ (V' ∩ W) : Set X) × ℝ =>
      c.toFun (j p.1, OpenPartialHomeomorph.univBall (0 : ℝ) ε p.2) :=
    c.isOpenEmbedding.comp (hj.prodMap (isOpenEmbedding_univBall ε))
  refine ⟨⟨⟨_, hφ.continuous⟩, hφ, fun y => ?_⟩, ?_, fun p hp => ?_⟩
  · change c.toFun (j y, OpenPartialHomeomorph.univBall (0 : ℝ) ε 0) = y
    rw [OpenPartialHomeomorph.univBall_apply_zero, c.zero]
    rfl
  · rintro _ ⟨⟨y, t⟩, rfl⟩
    refine hAB (a := (j y, OpenPartialHomeomorph.univBall (0 : ℝ) ε t)) ⟨hOA (hVO y.2.2.1), hεB ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hε]
    exact (OpenPartialHomeomorph.univBall (0 : ℝ) ε).map_source (by simp)
  · have h1 := c.isOpenEmbedding.injective
      (a₁ := (j p.1, OpenPartialHomeomorph.univBall (0 : ℝ) ε p.2)) (a₂ := (⟨_, hp⟩, 0))
      (c.zero ⟨_, hp⟩).symm
    refine (isOpenEmbedding_univBall ε).injective ?_
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact congrArg Prod.snd h1

/-- An open embedding carries a subset with a bicollar to a subset with a bicollar. -/
theorem nonempty_bicollar_image {f : X → Y} (hf : IsOpenEmbedding f) {T : Set X}
    (c : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X))) :
    Nonempty (ContinuousMap.Bicollar
      (⟨Subtype.val, continuous_subtype_val⟩ : C((f '' T : Set Y), Y))) := by
  refine nonempty_bicollar_of_isOpenEmbedding (hf.comp c.isOpenEmbedding) ?_
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, congrArg f (c.zero a).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, congrArg f (c.zero ⟨x, hx⟩)⟩

end Published2.LocallyFlat
