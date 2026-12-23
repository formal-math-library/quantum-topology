/-
The complexification of a product of two groups.
-/
import Canon.Lemmas.FurtherProofs.CompactFactors.Products
import Canon.Published3.CompactGroup.RepresentativeAlgebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# The complexification of a product

The tensor product of the representative functions of two groups consists of the representative
functions of their product.

## Main results

* `FurtherProofs.CompactFactors.exists_isComplexification_prod`
-/

open HopfAlgebra TensorProduct WithConv

namespace FurtherProofs.CompactFactors

variable {G K A B : Type*} [Group G] [Group K] [CommRing A] [HopfAlgebra ℂ A] [CommRing B]
  [HopfAlgebra ℂ B]

/-- Points of two groups give points of the product. -/
theorem exists_monoidHom_prod (ι : G →* WithConv (A →ₐ[ℂ] ℂ)) (κ : K →* WithConv (B →ₐ[ℂ] ℂ)) :
    ∃ ν : G × K →* WithConv (A ⊗[ℂ] B →ₐ[ℂ] ℂ),
      ∀ x a b, (ν x).ofConv (a ⊗ₜ b) = (ι x.1).ofConv a * (κ x.2).ofConv b := by
  let i : A →ₐc[ℂ] A ⊗[ℂ] B := (Bialgebra.TensorProduct.map (.id ℂ A)
    (Bialgebra.unitBialgHom ℂ B)).comp (Bialgebra.TensorProduct.rid ℂ ℂ A).symm
  let j : B →ₐc[ℂ] A ⊗[ℂ] B := (Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom ℂ A)
    (.id ℂ B)).comp (Bialgebra.TensorProduct.lid ℂ B).symm
  let N (x : G × K) := Algebra.TensorProduct.productMap (ι x.1).ofConv (κ x.2).ofConv
  have hi (x) : (N x).comp (i : A →ₐ[ℂ] A ⊗[ℂ] B) = (ι x.1).ofConv := by
    ext a
    simp [i, N]
  have hj (x) : (N x).comp (j : B →ₐ[ℂ] A ⊗[ℂ] B) = (κ x.2).ofConv := by
    ext a
    simp [j, N]
  have hext {f f' : A ⊗[ℂ] B →ₐ[ℂ] ℂ} (h : f.comp (i : A →ₐ[ℂ] A ⊗[ℂ] B) = f'.comp i)
      (h' : f.comp (j : B →ₐ[ℂ] A ⊗[ℂ] B) = f'.comp j) : f = f' := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun b => ?_)
    · simpa [i] using DFunLike.congr_fun h a
    · simpa [j] using DFunLike.congr_fun h' b
  refine ⟨⟨⟨fun x => toConv (N x), ?_⟩, fun x y => ofConv_injective (hext ?_ ?_)⟩, fun x a b => ?_⟩
  · refine ofConv_injective (hext ((hi 1).trans ?_) ((hj 1).trans ?_))
    · rw [Prod.fst_one, map_one]
      exact (congrArg ofConv (map_one (pointComap (R := ℂ) i))).symm
    · rw [Prod.snd_one, map_one]
      exact (congrArg ofConv (map_one (pointComap (R := ℂ) j))).symm
  · refine (hi (x * y)).trans ?_
    rw [Prod.fst_mul, map_mul, AlgHom.convMul_comp_bialgHom_distrib]
    exact congrArg ofConv (congrArg₂ (· * ·) (ofConv_injective (hi x).symm)
      (ofConv_injective (hi y).symm))
  · refine (hj (x * y)).trans ?_
    rw [Prod.snd_mul, map_mul, AlgHom.convMul_comp_bialgHom_distrib]
    exact congrArg ofConv (congrArg₂ (· * ·) (ofConv_injective (hj x).symm)
      (ofConv_injective (hj y).symm))
  · exact Algebra.TensorProduct.productMap_apply_tmul _ _ a b

/-- If the functions that a function of two variables gives for fixed second variable span a space
of finite dimension, then the function is a sum of products of functions of one variable. -/
theorem exists_eq_sum_mul_of_span {S T : Type*} {f : S → T → ℂ}
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun t s => f s t))) :
    ∃ (n : ℕ) (u : Fin n → S → ℂ) (v : Fin n → T → ℂ),
      (∀ i, u i ∈ Submodule.span ℂ (Set.range fun t s => f s t)) ∧
        (∀ i, v i ∈ Submodule.span ℂ (Set.range f)) ∧ ∀ s t, f s t = ∑ i, u i s * v i t := by
  let W := Submodule.span ℂ (Set.range fun t s => f s t)
  let F (t : T) : W := ⟨fun s => f s t, Submodule.subset_span ⟨t, rfl⟩⟩
  let ev (s : S) : Module.Dual ℂ W := (LinearMap.proj s).comp W.subtype
  have hev : Submodule.span ℂ (Set.range ev) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range ev)),
      ← Submodule.dualAnnihilator_bot]
    refine congrArg _ ((Submodule.eq_bot_iff _).2 fun w hw => Subtype.ext (funext fun s => ?_))
    exact (Submodule.mem_dualCoannihilator _).1 hw (ev s) (Submodule.subset_span ⟨s, rfl⟩)
  let b := Module.finBasis ℂ W
  refine ⟨_, fun i => b i, fun i t => b.coord i (F t), fun i => (b i).2, fun i => ?_, fun s t => ?_⟩
  · let D : Module.Dual ℂ W →ₗ[ℂ] T → ℂ := LinearMap.pi fun t => Module.Dual.eval ℂ W (F t)
    have h := Submodule.mem_map_of_mem (f := D) (hev.ge (Submodule.mem_top (x := b.coord i)))
    rwa [Submodule.map_span, ← Set.range_comp] at h
  · have h := congrArg (ev s) (b.sum_repr (F t))
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl

variable [TopologicalSpace G] [TopologicalSpace K] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {κ : K →* WithConv (B →ₐ[ℂ] ℂ)}

/-- **The complexification of a product** is the product of the complexifications. -/
theorem exists_isComplexification_prod (hι : IsComplexification ι) (hκ : IsComplexification κ) :
    ∃ ν : G × K →* WithConv (A ⊗[ℂ] B →ₐ[ℂ] ℂ), IsComplexification ν ∧
      (∀ x a, (ν x).ofConv (a ⊗ₜ 1) = (ι x.1).ofConv a) ∧
        ∀ x b, (ν x).ofConv (1 ⊗ₜ b) = (κ x.2).ofConv b := by
  obtain ⟨ν, hν⟩ := exists_monoidHom_prod ι κ
  have hmul (z : A ⊗[ℂ] B) (x : G × K) : LinearMap.mul' ℂ ℂ (TensorProduct.map
      (ι x.1).ofConv.toLinearMap (κ x.2).ofConv.toLinearMap z) = (ν x).ofConv z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact (hν x a b).symm
    | add z w hz hw => simp only [map_add, hz, hw]
  refine ⟨ν, ⟨fun z z' h => ?_, Set.Subset.antisymm ?_ fun f hf => ?_⟩, fun x a => by simp [hν],
    fun x b => by simp [hν]⟩
  · exact TensorProduct.ext_of_forall_map (φ := fun g => (ι g).ofConv.toLinearMap)
      (ψ := fun g => (κ g).ofConv.toLinearMap) hι.injective hκ.injective fun g k =>
        (hmul z (g, k)).trans ((congrFun h (g, k)).trans (hmul z' (g, k)).symm)
  · rintro _ ⟨z, rfl⟩
    let R := Published3.representativeAlgebra (G × K)
    change IsRepresentativeFunction fun x => (ν x).ofConv z
    induction z using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact R.zero_mem
    | tmul a b =>
      simp only [hν]
      have ha := isRepresentativeFunction_comp (hι.range_eq.subset ⟨a, rfl⟩)
        (q := MonoidHom.fst G K) continuous_fst
      have hb := isRepresentativeFunction_comp (hκ.range_eq.subset ⟨b, rfl⟩)
        (q := MonoidHom.snd G K) continuous_snd
      exact R.mul_mem (x := ⟨_, ha.1⟩) (y := ⟨_, hb.1⟩) ha hb
    | add z w hz hw =>
      simp only [map_add]
      exact R.add_mem (x := ⟨_, hz.1⟩) (y := ⟨_, hw.1⟩) hz hw
  · have hV := Module.Finite.iff_fg.1 hf.2
    have hG (k : K) : IsRepresentativeFunction fun g => f (g, k) :=
      Published3.isRepresentativeFunction_of_forall_mem (hf.1.comp (by fun_prop))
        (hV.map (LinearMap.funLeft ℂ ℂ fun g => (g, k))) fun g =>
          ⟨_, Submodule.subset_span ⟨(g, 1), rfl⟩, funext fun x => by simp [LinearMap.funLeft]⟩
    have hK (g : G) : IsRepresentativeFunction fun k => f (g, k) :=
      Published3.isRepresentativeFunction_of_forall_mem (hf.1.comp (by fun_prop))
        (hV.map (LinearMap.funLeft ℂ ℂ fun k => (g, k))) fun k =>
          ⟨_, Submodule.subset_span ⟨(1, k), rfl⟩, funext fun x => by simp [LinearMap.funLeft]⟩
    let V := Submodule.span ℂ (Set.range fun (x : G × K) y => f (y * x))
    have := Module.Finite.iff_fg.2 (hV.map (LinearMap.funLeft ℂ ℂ fun g : G => (g, (1 : K))))
    have hle : Submodule.span ℂ (Set.range fun k g => f (g, k)) ≤
        V.map (LinearMap.funLeft ℂ ℂ fun g => (g, 1)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
        ⟨_, Submodule.subset_span ⟨(1, k), rfl⟩, funext fun g => by simp [LinearMap.funLeft]⟩)
    obtain ⟨n, u, v, hu, hv, h⟩ := exists_eq_sum_mul_of_span (Submodule.finiteDimensional_of_le hle)
    let eA : A →ₗ[ℂ] G → ℂ := LinearMap.pi fun g => (ι g).ofConv.toLinearMap
    let eB : B →ₗ[ℂ] K → ℂ := LinearMap.pi fun k => (κ k).ofConv.toLinearMap
    have ha (i) : u i ∈ LinearMap.range eA :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun k => hι.range_eq.superset (hG k)) (hu i)
    have hb (i) : v i ∈ LinearMap.range eB :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun g => hκ.range_eq.superset (hK g)) (hv i)
    choose a ha using ha
    choose b hb using hb
    refine ⟨∑ i, a i ⊗ₜ b i, funext fun x => ?_⟩
    simp only [map_sum, hν]
    refine Eq.trans ?_ (h x.1 x.2).symm
    exact Finset.sum_congr rfl fun i _ =>
      congrArg₂ (· * ·) (congrFun (ha i) x.1) (congrFun (hb i) x.2)

end FurtherProofs.CompactFactors
