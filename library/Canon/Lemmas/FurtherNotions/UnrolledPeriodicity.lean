import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.QuantumGroup.UnrolledHopfLink
import Canon.Lemmas.QuantumGroup.UnrolledPeriodic
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.RelativeModular.CentralRealization
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Translations and the weight for the unrolled quantum group of `sl(2)`

At `q = exp (π i / r)` the one-dimensional modules `ε^t` of weight `2 r t` have trivial double
braidings and twists. The simple modules of a degree outside `ℤ / 2ℤ` form `r` orbits under these
modules, and the constant `r⁻²` is a weight on them.

* `FurtherNotions.UnrolledSl2.hasDegree_tensorUnit`: the trivial module has degree `0`.
* `FurtherNotions.UnrolledSl2.isZero_of_tensor_iso`: the modules `ε^t` act freely on modules.
* `FurtherNotions.UnrolledSl2.braiding_braiding_oneDimModule_two_mul`,
  `FurtherNotions.UnrolledSl2.partialTracePlus_braiding_oneDimModule_two_mul`: the double braidings and
  the twists of the modules `ε^t`.
* `FurtherNotions.UnrolledSl2.isCentralRealization_oneDimModule`: the modules `ε^t` are a free
  realisation of the integers.
* `FurtherNotions.UnrolledSl2.finsum_finrank_hom`: a simple module `V_γ` occurs `r` times in the modules
  `V_α ⊗ V_β`, with `V_β` of the degree that is the difference of those of `V_γ` and `V_α`.
* `FurtherNotions.UnrolledSl2.exists_representatives`: the orbits, and the law of the weight.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open QuantumGroup QuantumGroup.UnrolledSl2 QuantumGroup.UnrolledSl2.WeightModuleB
open scoped TensorProduct

namespace FurtherNotions.UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- The trivial module has degree `0`. -/
theorem hasDegree_tensorUnit : hasDegree r 0 (𝟙_ (WeightModuleB r)) := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h : (𝟙_ (WeightModuleB r)).obj.ρ H v = 0 := by
    change Coalgebra.counit (R := ℂ) (H : QuantumGroup.UnrolledSl2 ℂ (rootQ r)) • v = 0
    rw [counit_H, zero_smul]
  rw [hv.apply_eq_smul] at h
  rw [(smul_eq_zero.1 h).resolve_right hv.2, QuotientAddGroup.mk_zero]

/-- The braiding of one-dimensional modules of weights `2 r s` and `2 r t` is the flip: the factor
is `q ^ (2 r s * 2 r t / 2) = exp (2 π i r s t)`. -/
theorem braiding_oneDimModule_two_mul (s t : ℤ) :
    (β_ (oneDimModule r (2 * s)) (oneDimModule r (2 * t))).hom.hom.1
        ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) =
      (Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ) := by
  obtain ⟨hH, hE, -⟩ := oneDimModule_actions (r := r) (2 * s)
  have h := braiding_apply_tmul_of_E_apply_eq_zero hH (oneDimModule_actions (r := r) (2 * t)).1 hE
  have hq : ((2 * s : ℤ) : ℂ) * r * (((2 * t : ℤ) : ℂ) * r) / 2 =
      ((2 * (s * t * r) : ℤ) : ℂ) * r := by
    push_cast
    ring
  rwa [hq, qPow_intCast_mul_cast_self (NeZero.ne r), (even_two_mul _).neg_one_zpow, one_smul] at h

/-- An endomorphism of a tensor product of one-dimensional modules that fixes the basis vector is
the identity. -/
theorem eq_id_of_apply_single {a b : ℤ}
    {f : oneDimModule r a ⊗ oneDimModule r b ⟶ oneDimModule r a ⊗ oneDimModule r b}
    (h : f.hom.1 ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) =
      (Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) : f = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (((Pi.basisFun ℂ (Fin 1)).tensorProduct
    (Pi.basisFun ℂ (Fin 1))).ext fun i => ?_))
  rw [Module.Basis.tensorProduct_apply, Subsingleton.elim i.1 0, Subsingleton.elim i.2 0,
    Pi.basisFun_apply]
  exact h

/-- A weight module that is isomorphic to its tensor product with a one-dimensional module of weight
`2 r t`, `t ≠ 0`, is zero. -/
theorem isZero_of_tensor_iso {t : ℤ} (ht : t ≠ 0) {W : WeightModuleB r}
    (h : Nonempty (oneDimModule r (2 * t) ⊗ W ≅ W)) : IsZero W := by
  obtain ⟨c, hc₀, hc⟩ := exists_sigmaModule_eq (r := r)
  rw [← hc] at h
  have h₀ : Module.finrank ℂ W.obj.V = 0 := by
    by_contra hW
    exact (isEmpty_sigmaModule_tensor_iso (hc₀ t ht) W hW).false h.some
  have : Subsingleton W.obj.V := Module.finrank_zero_iff.1 h₀
  exact (IsZero.iff_id_eq_zero W).2 (ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext
    (LinearMap.ext fun _ => Subsingleton.elim _ _)))

attribute [local instance] PivotalCategoryB.leftDualPairing in
/-- The partial trace of an identity over a one-dimensional module of weight `2 r t` is an identity,
because this module has dimension `1` and the category is spherical. -/
theorem partialTracePlus_id_oneDimModule_two_mul (V : WeightModuleB r) (t : ℤ) :
    TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso
      (𝟙 (V ⊗ oneDimModule r (2 * t))) = 𝟙 V := by
  have hs : IsSpherical (WeightModuleB r) := by
    rw [instPivotalCategory_eq_twistPivotal]
    exact TensorCat.isSpherical_twistPivotal isRibbon_twist
  have h : Pivotal.rightTrace (oneDimModule r (2 * t)) ((oneDimModule r (2 * t))ᘁ)
      (𝟙 (oneDimModule r (2 * t))) = 𝟙 (𝟙_ (WeightModuleB r)) := by
    rw [← PivotalCategoryB.rightTrace_eq, ← hs.leftTrace_eq_rightTrace]
    exact dim_oneDimModule_two_mul t
  rw [PivotalCategoryB.partialTracePlus_eq_ptrRight, PivotalCategoryB.ptrRight,
    Pivotal.rightPartialTrace_id, h, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id]

/-- The double braidings of one-dimensional modules of weights `2 r s` and `2 r t` are trivial. -/
theorem braiding_braiding_oneDimModule_two_mul (s t : ℤ) :
    (β_ (oneDimModule r (2 * s)) (oneDimModule r (2 * t))).hom ≫
      (β_ (oneDimModule r (2 * t)) (oneDimModule r (2 * s))).hom = 𝟙 _ :=
  eq_id_of_apply_single ((congrArg
    (β_ (oneDimModule r (2 * t)) (oneDimModule r (2 * s))).hom.hom.1
      (braiding_oneDimModule_two_mul s t)).trans (braiding_oneDimModule_two_mul t s))

/-- The twist of a one-dimensional module of weight `2 r t`, the partial trace of its braiding with
itself, is the identity. -/
theorem partialTracePlus_braiding_oneDimModule_two_mul (t : ℤ) :
    TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso
      (β_ (oneDimModule r (2 * t)) (oneDimModule r (2 * t))).hom = 𝟙 _ :=
  (congrArg (TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso)
    (eq_id_of_apply_single (braiding_oneDimModule_two_mul t t))).trans
      (partialTracePlus_id_oneDimModule_two_mul _ t)

/-- The one-dimensional modules of weight `2 r t`, with the half-braidings of the R-matrix, are the
values of a monoidal functor. -/
theorem nonempty_monoidal_center :
    Nonempty (Discrete.functor fun t : ℤ =>
      (Center.ofBraided (WeightModuleB r)).obj (oneDimModule r (2 * t))).Monoidal := by
  obtain ⟨h⟩ := nonempty_monoidal_oneDimModule_two_mul (r := r)
  exact ⟨.transport
    (F := Discrete.functor (fun t : ℤ => oneDimModule r (2 * t)) ⋙ Center.ofBraided _)
    (Discrete.natIso fun _ => Iso.refl _)⟩

/-- The one-dimensional modules of weight `2 r t`, with the half-braidings of the R-matrix, are a
free realisation of the integers. -/
theorem isCentralRealization_oneDimModule : RelativeModular.IsCentralRealization fun t : ℤ =>
    (Center.ofBraided (WeightModuleB r)).obj (oneDimModule r (2 * t)) where
  monoidal := nonempty_monoidal_center
  dim_eq := dim_oneDimModule_two_mul
  braiding_braiding s t := Center.ext _ _ (braiding_braiding_oneDimModule_two_mul s t)
  twist_eq := partialTracePlus_braiding_oneDimModule_two_mul
  isEmpty_iso _ ht _ hV := ⟨fun e => hV (isZero_of_tensor_iso ht ⟨e⟩)⟩

section Weight

variable {g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  (hg' : g' ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
include hg'

/-- In the modules `V_α ⊗ V_β`, with `β` such that `V_β` has the degree that is the difference of
those of `V_γ` and `V_α`, the module `V_γ` occurs `r` times. -/
theorem finsum_finrank_hom {α γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n)
    (h : ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (α + r - 1 : ℂ) + g') (a : ℂ) :
    ∑ᶠ β : {β : {β : ℂ // ∀ n : ℤ, β ≠ n} | hasDegree r g' (typicalModule r β)},
      a * (Module.finrank ℂ (typicalModule r γ ⟶ typicalModule r α ⊗ typicalModule r β) : ℂ) =
        a * r := by
  classical
  have hβ (k : Fin r) : ((γ - α - r + 1 + 2 * (k : ℕ) + r - 1 : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g' := by
    rw [← sub_eq_iff_eq_add'] at h
    rw [← h, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-(k : ℕ), by rw [zsmul_eq_mul]; push_cast; ring⟩
  have hβ' (k : Fin r) (n : ℤ) : γ - α - r + 1 + 2 * (k : ℕ) ≠ n := fun hn =>
    hg' ⟨n + r - 1, by rw [← hβ k, hn]; push_cast; rfl⟩
  let b (k : Fin r) : {β : {β : ℂ // ∀ n : ℤ, β ≠ n} | hasDegree r g' (typicalModule r β)} :=
    ⟨⟨_, hβ' k⟩, (hasDegree_typicalModule_iff _ _).2 (hβ k)⟩
  have key (β : {β : {β : ℂ // ∀ n : ℤ, β ≠ n} | hasDegree r g' (typicalModule r β)}) :
      (Module.finrank ℂ (typicalModule r γ ⟶ typicalModule r α ⊗ typicalModule r β) : ℂ) =
        ∑ k : Fin r, if β = b k then 1 else 0 := by
    have hαβ (n : ℤ) : α + β ≠ n := fun hn => by
      have h₁ := (hasDegree_typicalModule_iff _ _).1 β.2
      rw [← h₁, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
      obtain ⟨m, hm⟩ := h
      rw [zsmul_eq_mul] at hm
      exact hγ (n + r - 1 - 2 * m) (by push_cast; linear_combination hn + hm)
    rw [finrank_hom_typicalModule_tensor _ _ β.1.2 hαβ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : γ = α + β + r - 1 - 2 * (k : ℕ) ↔ β = b k := by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      constructor <;> intro h
      · exact (by linear_combination -h : (β : ℂ) = γ - α - r + 1 + 2 * (k : ℕ))
      · have h' : (β : ℂ) = γ - α - r + 1 + 2 * (k : ℕ) := h
        linear_combination -h'
    rw [finrank_typicalModule_hom fun n hn => hαβ (n - r + 1 + 2 * (k : ℕ)) (by
      push_cast; linear_combination hn)]
    simp only [hk, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [key, Finset.mul_sum]
  rw [finsum_sum_comm]
  · simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun k _ => finsum_eq_single _ (b k) fun β hβ => if_neg hβ]
    simp [mul_comm]
  · exact fun k _ => (Set.finite_singleton (b k)).subset fun β hβ => by
      by_contra h
      exact hβ (by simp [show β ≠ b k from h])

end Weight

/-- **The orbits and the weight**: `r` of the modules `V_α` represent the orbits of a degree outside
`ℤ / 2ℤ` under the one-dimensional modules of weight `2 r t`, and the constant `r⁻²` satisfies the
law of a weight. -/
theorem exists_representatives :
    ∃ s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → Finset {α : ℂ // ∀ n : ℤ, α ≠ n},
      ∀ g, g ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
        (∀ α ∈ s g, hasDegree r g (typicalModule r α)) ∧
        (∀ α : {α : ℂ // ∀ n : ℤ, α ≠ n}, hasDegree r g (typicalModule r α) →
          ∃! β, β ∈ s g ∧
            ∃ t : ℤ, Nonempty (typicalModule r α ≅ oneDimModule r (2 * t) ⊗ typicalModule r β)) ∧
        ∀ g', g' ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
          g + g' ∉ (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) →
            ∀ γ : {α : ℂ // ∀ n : ℤ, α ≠ n}, hasDegree r (g + g') (typicalModule r γ) →
              ((r : ℂ) ^ 2)⁻¹ = ∑ α ∈ s g, ∑ᶠ β : {β : {β : ℂ // ∀ n : ℤ, β ≠ n} |
                hasDegree r g' (typicalModule r β)}, ((r : ℂ) ^ 2)⁻¹ * ((r : ℂ) ^ 2)⁻¹ *
                  (Module.finrank ℂ (typicalModule r γ ⟶ typicalModule r α ⊗ typicalModule r β) :
                    ℂ) := by
  classical
  let f (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
      Fin r ↪ {α : ℂ // ∀ n : ℤ, α ≠ n} :=
    ⟨fun i => ⟨degreeParameter r g + 2 * (i : ℕ), degreeParameter_add_ne_intCast hg i⟩,
      fun i j h => Fin.ext (by simpa using congrArg Subtype.val h)⟩
  have hf (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (i : Fin r) :
      hasDegree r g (typicalModule r (f g hg i)) := by
    rw [hasDegree_typicalModule_iff]
    conv_rhs => rw [← mk_degreeParameter r g]
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-(i : ℕ), ?_⟩
    change _ = -(degreeParameter r g + 2 * (i : ℕ) + r - 1) + (degreeParameter r g + r - 1)
    rw [zsmul_eq_mul]
    push_cast
    ring
  refine ⟨fun g => if hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) :
    ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) then Finset.univ.map (f g hg) else ∅, fun g hg => ?_⟩
  beta_reduce
  rw [dif_pos hg]
  refine ⟨fun α hα => ?_, fun α hα => ?_, fun g' hg' _ γ hγ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hα
    exact hf g hg i
  · obtain ⟨i, hi, hi'⟩ := existsUnique_iso_oneDimModule_tensor_typicalModule (r := r)
      (((hasDegree_typicalModule_iff _ _).1 hα).trans (mk_degreeParameter r g).symm)
    refine ⟨f g hg i, ⟨Finset.mem_map_of_mem _ (Finset.mem_univ i), hi⟩, ?_⟩
    rintro β ⟨hβ, ht⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hβ
    rw [hi' j ht]
  · have h (α : {α : ℂ // ∀ n : ℤ, α ≠ n}) (hα : α ∈ Finset.univ.map (f g hg)) :=
      finsum_finrank_hom hg' γ.2 (α := α) (r := r) (by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hα
        rw [(hasDegree_typicalModule_iff _ _).1 hγ,
          (hasDegree_typicalModule_iff _ _).1 (hf g hg i)]) (((r : ℂ) ^ 2)⁻¹ * ((r : ℂ) ^ 2)⁻¹)
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_map, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    field_simp

end FurtherNotions.UnrolledSl2
