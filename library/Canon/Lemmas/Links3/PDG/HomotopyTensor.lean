import Canon.Lemmas.PDG.Morita.Derived
import Canon.Published3.PDG.TensorFunctor

/-!
# Homotopies and the tensor product of p-DG modules

The tensor product of a p-DG module and a p-complex respects homotopy in both factors.

## Main results

* `Published3.PDG.homotopic_tensorFunctor_obj_map`, `homotopic_tensorFunctor_map_app`
-/

open CategoryTheory TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- For homotopic `f` and `g` the morphisms `id ⊗ f` and `id ⊗ g` are homotopic. -/
theorem homotopic_tensorFunctor_obj_map (M : PDG.Mod A) {V W : PDG.Mod B} {f g : V ⟶ W}
    (h : PDG.homotopic B f g) :
    PDG.homotopic A ((tensorFunctor.obj M).map f) ((tensorFunctor.obj M).map g) :=
  M.homotopic_tensorFunctor h

/-- For homotopic `f` and `g` the morphisms `f ⊗ id` and `g ⊗ id` are homotopic. -/
theorem homotopic_tensorFunctor_map_app {M N : PDG.Mod A} {f g : M ⟶ N} (h : PDG.homotopic A f g)
    (V : PDG.Mod B) :
    PDG.homotopic A ((tensorFunctor.map f).app V) ((tensorFunctor.map g).app V) := by
  obtain ⟨h, hh, hh'⟩ := h
  let h₀ : M.carrier →ₗ[k] N.carrier := h.restrictScalars k
  have hS : PDG.Mod.Hom.base f - PDG.Mod.Hom.base g =
      ∑ i ∈ Finset.range p, (N.d ^ (p - 1 - i)).comp (h₀.comp (M.d ^ i)) :=
    LinearMap.ext fun m => (hh' m).trans (PDG.sum_homotopy_apply h₀ m).symm
  refine ⟨AlgebraTensorModule.map h LinearMap.id, fun n t ht => ?_, fun t => ?_⟩
  · refine Submodule.tensorGrading_induction
      (p := fun t => h₀.rTensor V.carrier t ∈
        Submodule.tensorGrading N.grading V.grading (n - ((p : ℤ) - 1) * δ))
      (by rw [map_zero]; exact zero_mem _) (fun i j hij v hv w hw => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun r x hx => by rw [map_smul]; exact Submodule.smul_mem _ r hx) ht
    rw [LinearMap.rTensor_tmul, ← hij,
      show i + j - ((p : ℤ) - 1) * δ = i - ((p : ℤ) - 1) * δ + j by ring]
    exact Submodule.tmul_mem_tensorGrading (hh i v hv) hw
  · have h1 : ((tensorFunctor.map f).app V).toLinearMap t -
        ((tensorFunctor.map g).app V).toLinearMap t =
        (PDG.Mod.Hom.base f - PDG.Mod.Hom.base g).rTensor V.carrier t := by
      rw [LinearMap.rTensor_sub]
      rfl
    refine h1.trans ?_
    rw [hS, PComplex.sum_homotopy_tensor_right M.d N.d V.d Fact.out (CharP.cast_eq_zero k p)]
    exact PDG.sum_homotopy_apply (M := tensor M V) (N := tensor N V) (h₀.rTensor V.carrier) t

end Published3.PDG
