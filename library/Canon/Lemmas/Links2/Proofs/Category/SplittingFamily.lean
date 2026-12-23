import Canon.Other.Proofs.Category.SplittingFamily
import Canon.TensorCat.SplittingFamily

/-!
# Two descriptions of a splitting family of simple objects

A family of objects of a linear category over a field splits the category in the sense of
Barrett and Westbury when its members are simple and pairwise non-isomorphic and composition
identifies every space of morphisms with the direct sum of the spaces that factor through the
members.  It is the same to ask that the members have only scalar endomorphisms and are orthogonal
to each other, and that every identity is a linear combination of maps that factor through members.

## Main result

* `isSplittingFamily_iff`: the two conditions, `Canon.IsSplittingFamily` and
  `CategoryTheory.IsSimpleSplittingFamily`, agree for every family of objects.
-/

open CategoryTheory
open scoped TensorProduct

namespace Published2.Links.SplittingFamily

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type*} {s : ι → C}

open Classical in
/-- The composition map on the summand of one member. -/
theorem compositionSum_lof (X Y : C) (i : ι) (p : X ⟶ s i) (q : s i ⟶ Y) :
    compositionSum k s X Y
      (DirectSum.lof k ι (fun j => (X ⟶ s j) ⊗[k] (s j ⟶ Y)) i (p ⊗ₜ q)) = p ≫ q := by
  simp [compositionSum]

/-- An identity in the span of the maps that factor through members is a finite sum of such
maps. -/
theorem exists_id_eq_sum (h : Canon.IsSplittingFamily k s) (X : C) :
    ∃ (n : ℕ) (a : Fin n → ι) (u : ∀ i, X ⟶ s (a i)) (v : ∀ i, s (a i) ⟶ X),
      𝟙 X = ∑ i, u i ≫ v i := by
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 (h.id_mem_span X)
  choose a u v huv using fun i => (g i).2
  exact ⟨n, a, fun i => c i • u i, v, by simp [Linear.smul_comp, huv, hg]⟩

open Classical in
/-- For a family with scalar endomorphisms and no maps between distinct members that splits every
identity, composition is a bijection from the direct sum over the members. -/
theorem bijective_compositionSum (h : Canon.IsSplittingFamily k s) (X Y : C) :
    Function.Bijective (compositionSum k s X Y) := by
  obtain ⟨n, a, u, v, huv⟩ := exists_id_eq_sum h X
  let Φ : (X ⟶ Y) →ₗ[k] DirectSum ι fun j => (X ⟶ s j) ⊗[k] (s j ⟶ Y) :=
    ∑ i, DirectSum.lof k ι (fun j => (X ⟶ s j) ⊗[k] (s j ⟶ Y)) (a i) ∘ₗ
      TensorProduct.mk k _ _ (u i) ∘ₗ Linear.leftComp k Y (v i)
  have hΦ (f : X ⟶ Y) : Φ f = ∑ i, DirectSum.lof k ι (fun j => (X ⟶ s j) ⊗[k] (s j ⟶ Y)) (a i)
      (u i ⊗ₜ (v i ≫ f)) := by simp [Φ]
  refine ⟨Function.LeftInverse.injective (g := Φ) fun t => ?_, fun f => ⟨Φ f, ?_⟩⟩
  · suffices Φ ∘ₗ compositionSum k s X Y = LinearMap.id from LinearMap.congr_fun this t
    refine DirectSum.linearMap_ext k fun j => TensorProduct.ext' fun p q => ?_
    have hp : p = ∑ i, u i ≫ v i ≫ p := by
      simpa [Preadditive.sum_comp] using congr($huv ≫ p)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, compositionSum_lof, hΦ]
    conv_rhs => rw [hp]
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ : ∃ b, b = a i := ⟨_, rfl⟩
    generalize u i = u', v i = v'
    revert u' v'
    rw [← hb]
    intro u' v'
    by_cases hj : b = j
    · subst hj
      obtain ⟨c, hc⟩ := h.exists_smul b (v' ≫ p)
      rw [← Category.assoc, hc]
      simp [Linear.smul_comp, TensorProduct.smul_tmul]
    · rw [← Category.assoc, h.eq_zero b j hj (v' ≫ p)]
      simp
  · rw [hΦ, map_sum]
    simp only [compositionSum_lof]
    simpa [Preadditive.sum_comp] using congr($huv.symm ≫ f)

/-- A family splits a linear category into simple objects in the sense of Barrett and Westbury
exactly when it is orthogonal, its members are non-zero with only scalar endomorphisms, and every
identity is a linear combination of maps that factor through a member. -/
theorem isSplittingFamily_iff :
    Canon.IsSplittingFamily k s ↔ IsSimpleSplittingFamily k s := by
  classical
  constructor
  · intro h
    refine ⟨fun i => ⟨fun c d hcd => ?_, fun f => ?_⟩, fun i => ⟨𝟙 _, 0, h.id_ne_zero i⟩,
      fun i j ⟨e⟩ => ?_, bijective_compositionSum h⟩
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hcd
      exact smul_left_injective k (h.id_ne_zero i) hcd
    · obtain ⟨c, hc⟩ := h.exists_smul i f
      exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc.symm⟩
    · by_contra hij
      exact h.id_ne_zero i (by rw [← e.hom_inv_id, h.eq_zero i j hij e.hom, Limits.zero_comp])
  · rintro ⟨hs, hn, -, hb⟩
    refine ⟨fun i j hij f => ?_, fun i f => ?_, fun i h0 => ?_, fun X => ?_⟩
    · have h := (hb (s i) (s j)).1 ((compositionSum_lof (k := k) _ _ i (𝟙 _) f).trans
        ((Category.id_comp f).trans ((Category.comp_id f).symm.trans
          (compositionSum_lof (k := k) _ _ j f (𝟙 _)).symm)))
      have h' := congr(compositionSum k s _ _ (DirectSum.lof k ι
        (fun l => (s i ⟶ s l) ⊗[k] (s l ⟶ s j)) i (DirectSum.component k ι _ i $h)))
      rw [DirectSum.component.lof_self, DirectSum.component.of, dif_neg (Ne.symm hij),
        compositionSum_lof, Category.id_comp] at h'
      simpa using h'
    · obtain ⟨c, hc⟩ := (hs i).2 f
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
    · have := hn i
      exact one_ne_zero (α := End (s i)) h0
    · obtain ⟨t, ht⟩ := (hb X X).2 (𝟙 X)
      rw [← ht]
      clear ht
      induction t using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simpa using add_mem hx hy
      | of i t =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simpa using add_mem hx hy
        | tmul p q => exact Submodule.subset_span ⟨i, p, q, (compositionSum_lof X X i p q).symm⟩

end Published2.Links.SplittingFamily
