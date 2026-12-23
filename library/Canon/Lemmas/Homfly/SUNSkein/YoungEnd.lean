/-
The endomorphisms of the object of a Young diagram in Blanchet's completed category.
-/
import Canon.Lemmas.Homfly.SUNSkein.YoungHom

/-!
# Endomorphisms of the object of a Young diagram

If the endomorphisms of a row of upward points are combinations of braids, then between two copies
of the Young idempotent `y_μ` each is a multiple of `y_μ`, and the purification changes nothing.

## Main results

* `Supplements.exists_braidSumEnd_eq`: combinations of images of braids as braids acting on a
  tensor power.
* `Supplements.youngMorphism_comp_comp_eq_zero`: a multiple of `y_μ` is negligible only if it is
  zero, unless `y_μ` itself is negligible.
-/

open CategoryTheory MonoidalCategory BraidRep Homfly Homfly.CouponSkeinCategory

universe w v v' u u'

noncomputable section

namespace Supplements

/-- An endomorphism of `F(X)^{⊗n}` that is a combination of images of braids of `X^{⊗n}` is the
action of a combination of braids. -/
theorem exists_braidSumEnd_eq {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [BraidedCategory D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Braided] (X : C) (n : ℕ)
    (f : tensorPow (F.obj X) n ⟶ tensorPow (F.obj X) n)
    (h : (tensorPowIso F X n).inv ≫ f ≫ (tensorPowIso F X n).hom ∈
      Submodule.span k (Set.range fun b => F.map (rep X n b).hom)) :
    ∃ a : MonoidAlgebra k (Braid.BraidGroup n), braidSumEnd k (F.obj X) n a = f := by
  let e := tensorPowIso F X n
  let L : (F.obj (tensorPow X n) ⟶ F.obj (tensorPow X n)) →ₗ[k]
      (tensorPow (F.obj X) n ⟶ tensorPow (F.obj X) n) :=
    (Linear.rightComp k _ e.inv).comp (Linear.leftComp k _ e.hom)
  have h' := Submodule.apply_mem_span_image_of_mem_span L h
  have hL : L (e.inv ≫ f ≫ e.hom) = f := by simp [L]
  rw [hL] at h'
  suffices hs : Submodule.span k (L '' Set.range fun b => F.map (rep X n b).hom) ≤
      LinearMap.range (braidSumEnd k (F.obj X) n).toLinearMap from hs h'
  rw [Submodule.span_le]
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  refine ⟨MonoidAlgebra.single b 1, ?_⟩
  refine (MonoidAlgebra.lift_single _ _ _).trans ((one_smul _ _).trans ?_)
  change (rep (F.obj X) n b).hom = _
  rw [← mapAutTensorPow_rep F, mapAutTensorPow_hom]
  simp [L, e]

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- **Nothing is lost on the endomorphisms.**  If the object of `μ` in `H^{N,K}` is not zero, then
only `0` is negligible among the multiples `y_μ f y_μ` of `y_μ`. -/
theorem youngMorphism_comp_comp_eq_zero {μ : YoungDiagram} (hμ : μ ∈ completionLabels s)
    (h : 𝟙 (SUNSkeinCategory.young (k := k) (N := N) x s μ) ≠ 0)
    {f : tensorPow (obj (k := k) (N := N) x s [false]) μ.cells.card ⟶
      tensorPow (obj x s [false]) μ.cells.card}
    (hc : ∃ c : k, youngMorphism x s (obj x s [false]) μ ≫ f ≫
      youngMorphism x s (obj x s [false]) μ = c • youngMorphism x s (obj x s [false]) μ)
    (hf : ∀ g, TensorCat.ribbonTrace (twist x s) (youngMorphism x s (obj x s [false]) μ ≫ f ≫
      youngMorphism x s (obj x s [false]) μ ≫ g) = 0) :
    youngMorphism x s (obj x s [false]) μ ≫ f ≫ youngMorphism x s (obj x s [false]) μ = 0 := by
  obtain ⟨c, hc⟩ := hc
  obtain rfl | hc0 := eq_or_ne c 0
  · rw [hc, zero_smul]
  obtain ⟨T, -, hT, hT1, -⟩ := exists_hom_young (k := k) (N := N) x s
  refine absurd ((hT1 ⟨μ, hμ⟩).symm.trans ((hT ⟨μ, hμ⟩ ⟨μ, hμ⟩ (𝟙 _)).2 fun g => ?_)) h
  have hy := youngMorphism_comp_self_of_mem x s (obj (k := k) (N := N) x s [false])
    (map_crossing x s) hμ
  have h1 : TensorCat.ribbonTrace (twist x s) ((youngMorphism x s (obj x s [false]) μ ≫ f ≫
      youngMorphism x s (obj x s [false]) μ) ≫ g) = 0 := by
    simpa only [Category.assoc] using hf g
  rw [hc, Linear.smul_comp, TensorCat.ribbonTrace_smul] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_left hc0
  rw [Category.id_comp, ← Category.assoc]
  exact (congrArg (fun y => TensorCat.ribbonTrace (twist x s) (y ≫ g)) hy).trans h2

end Supplements

end
