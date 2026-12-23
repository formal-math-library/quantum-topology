/-
Formal series modulo a power of the variable.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.RealisationQuotient
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.RealisationTensor
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesAlgebra

/-!
# Formal series modulo a power of the variable

The realisation of the category `FormalHom.SeriesModule k` by modules of formal series modulo `ħⁿ`
is strong: the module of a tensor product is the tensor product of the modules.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.truncRealisation`: the realisation by series modulo `ħⁿ`.

## Main results

* `FurtherTheorems.EtingofKazhdan.tensorMap_truncRealisation_bijective`: it is strong.
-/

universe u w

open CategoryTheory MonoidalCategory FormalHom
open scoped TensorProduct PowerSeries

namespace FurtherTheorems.EtingofKazhdan

/-- A module that is killed by a power of an element is complete for the powers of this element. -/
theorem isAdicComplete_of_pow_smul_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {x : R} {n : ℕ} (h : ∀ m : M, x ^ n • m = 0) : IsAdicComplete (Ideal.span {x}) M := by
  have h1 : (Ideal.span {x} ^ n • ⊤ : Submodule R M) = ⊥ := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.eq_bot_iff]
    rintro _ ⟨m, -, rfl⟩
    exact h m
  have h2 : ∀ {m : ℕ} {a b : M}, n ≤ m →
      a ≡ b [SMOD (Ideal.span {x} ^ m • ⊤ : Submodule R M)] → a = b := fun hm hab => by
    have h3 := SModEq.mono (Submodule.pow_smul_top_le _ _ hm) hab
    rwa [h1, SModEq.bot] at h3
  exact
    { haus' := fun a ha => h2 le_rfl (ha n)
      prec' := fun f hf => ⟨f n, fun m => by
        rcases le_total m n with hm | hm
        · exact hf hm
        · rw [h2 le_rfl (hf hm)]⟩ }

variable {k : Type u} [CommRing k]

/-- Bilinear maps from modules of formal series to a complete module come from linear maps from the
completed tensor product. -/
theorem exists_linearMap_tmulBilin {V W N : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup N] [Module k⟦X⟧ N]
    [IsAdicComplete (Ideal.span {(PowerSeries.X : k⟦X⟧)}) N]
    (b : Series V →ₗ[k⟦X⟧] Series W →ₗ[k⟦X⟧] N) :
    ∃ F : Series (V ⊗[k] W) →ₗ[k⟦X⟧] N, ∀ x y, F (Series.tmulBilin k V W x y) = b x y := by
  let e := LinearEquiv.ofBijective _ (Series.completedTensorLift_bijective k V W)
  refine ⟨Hadic.moduleCompletionLift k (TensorProduct.lift b) ∘ₗ e.symm.toLinearMap, fun x y => ?_⟩
  have h : e.symm (Series.tmulBilin k V W x y) = Hadic.toModuleCompletion k _ (x ⊗ₜ[k⟦X⟧] y) :=
    e.symm_apply_eq.2 (Series.completedTensorLift_tmul k x y).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h, Hadic.moduleCompletionLift_lift_tmul]

variable {V W : SeriesModule.{u, w} k}

/-- Bilinear maps from modules of formal series to a complete module come from linear maps from the
formal series of the tensor product. -/
theorem exists_linearMap_pair {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsAdicComplete (Ideal.span {(PowerSeries.X : k⟦X⟧)}) N]
    (b : (seriesRealisation k).obj V →ₗ[k⟦X⟧] (seriesRealisation k).obj W →ₗ[k⟦X⟧] N) :
    ∃ F : (seriesRealisation k).obj (V ⊗ W) →ₗ[k⟦X⟧] N,
      ∀ x y, F ((seriesRealisation k).pair x y) = b x y :=
  exists_linearMap_tmulBilin (V := V.carrier) (W := W.carrier) b

variable (k) in
/-- The ring of power series modulo `ħⁿ`. -/
abbrev TruncSeries (n : ℕ) : Type u :=
  k⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : k⟦X⟧) ^ n}

variable (k) in
/-- The realisation by formal series modulo `ħⁿ`. -/
noncomputable abbrev truncRealisation (n : ℕ) :
    Realisation (SeriesModule.{u, w} k) (TruncSeries k n) :=
  (seriesRealisation k).quotient (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ n})

variable (V) in
/-- The class of a formal series modulo `ħⁿ`. -/
noncomputable abbrev truncMk (n : ℕ) : (seriesRealisation k).obj V →ₛₗ[Ideal.Quotient.mk
    (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ n})] (truncRealisation k n).obj V :=
  (seriesRealisation k).quotientMk _ V

/-- The classes of constant series generate the series modulo `ħⁿ`. -/
theorem eq_top_of_constElt_mem {n : ℕ}
    {N : Submodule (TruncSeries k n) ((truncRealisation k n).obj V)}
    (hN : ∀ v, truncMk V n (constElt V v) ∈ N) : N = ⊤ := by
  have h : ∀ m s, ∃ t ∈ N, ∃ s', truncMk V n s = t +
      truncMk V n ((PowerSeries.X : k⟦X⟧) ^ m • s') := by
    intro m
    induction m with
    | zero => exact fun s => ⟨0, N.zero_mem, s, by simp⟩
    | succ m ih =>
      intro s
      obtain ⟨v, s', rfl⟩ := exists_eq_constElt_add_smul s
      obtain ⟨t, ht, s'', hs'⟩ := ih s'
      obtain ⟨r, hr⟩ : ∃ r, ∀ s, truncMk V n ((PowerSeries.X : k⟦X⟧) • s) = r • truncMk V n s :=
        ⟨_, map_smulₛₗ _ _⟩
      refine ⟨_, N.add_mem (hN v) (N.smul_mem r ht), s'', ?_⟩
      rw [pow_succ', mul_smul, hr, map_add, hr, hs', smul_add, add_assoc]
  refine (Submodule.eq_top_iff').2 fun z => ?_
  obtain ⟨s, rfl⟩ := Realisation.quotientMk_surjective _ _ z
  obtain ⟨t, ht, s', hs⟩ := h n s
  rwa [hs, (Realisation.quotientMk_eq_zero_iff _).2 ⟨s', rfl⟩, add_zero]

/-- Series modulo `ħⁿ` are combinations of tensor products of such series. -/
theorem tensorMap_truncRealisation_surjective (n : ℕ) :
    Function.Surjective ((truncRealisation k n).tensorMap V W) :=
  LinearMap.range_eq_top.1 <| eq_top_of_constElt_mem fun u => by
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero _).trans ((map_zero _).symm.trans
        (congrArg (truncMk (V ⊗ W) n) (map_zero (constElt (V ⊗ W))).symm))⟩
    | tmul v w => exact ⟨truncMk V n (constElt V v) ⊗ₜ truncMk W n (constElt W w), by
        rw [Realisation.tensorMap_tmul, Realisation.pair_quotientMk, pair_constElt]⟩
    | add a b ha hb =>
      obtain ⟨ta, ha⟩ := ha
      obtain ⟨tb, hb⟩ := hb
      exact ⟨ta + tb, (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans
        ((map_add _ _ _).symm.trans
          (congrArg (truncMk (V ⊗ W) n) (map_add (constElt (V ⊗ W)) a b).symm)))⟩

/-- The truncated series of a tensor product are the tensor product of the truncated series. -/
theorem tensorMap_truncRealisation_bijective (n : ℕ) :
    Function.Bijective ((truncRealisation k n).tensorMap V W) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, tensorMap_truncRealisation_surjective n⟩
  let _ : Module k⟦X⟧ ((truncRealisation k n).obj V ⊗[TruncSeries k n]
      (truncRealisation k n).obj W) :=
    Module.compHom _ (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ n}))
  have hX : ∀ m : (truncRealisation k n).obj V ⊗[TruncSeries k n] (truncRealisation k n).obj W,
      (PowerSeries.X : k⟦X⟧) ^ n • m = 0 := fun m =>
    (congrArg (· • m) (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))).trans
      (zero_smul (TruncSeries k n) m)
  have := isAdicComplete_of_pow_smul_eq_zero hX
  obtain ⟨F, hF⟩ := exists_linearMap_pair (LinearMap.mk₂ k⟦X⟧
    (fun x y => truncMk V n x ⊗ₜ[TruncSeries k n] truncMk W n y)
    (fun x x' y => by rw [map_add, TensorProduct.add_tmul])
    (fun r x y => by rw [map_smulₛₗ, ← TensorProduct.smul_tmul']; rfl)
    (fun x y y' => by rw [map_add, TensorProduct.tmul_add])
    (fun r x y => by rw [map_smulₛₗ, TensorProduct.tmul_smul]; rfl))
  obtain ⟨s, hs, rfl⟩ : ∃ s, truncMk (V ⊗ W) n s = (truncRealisation k n).tensorMap V W t ∧
      F s = t := by
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, map_zero F⟩
    | tmul x y =>
      obtain ⟨x, rfl⟩ := Realisation.quotientMk_surjective _ _ x
      obtain ⟨y, rfl⟩ := Realisation.quotientMk_surjective _ _ y
      exact ⟨_, by rw [Realisation.tensorMap_tmul, Realisation.pair_quotientMk], hF x y⟩
    | add a b ha hb =>
      obtain ⟨s, hs, hs'⟩ := ha
      obtain ⟨s', ht, ht'⟩ := hb
      exact ⟨s + s', by rw [map_add, map_add, hs, ht], by rw [map_add, hs', ht']⟩
  obtain ⟨s', rfl⟩ := (Realisation.quotientMk_eq_zero_iff _).1 (hs.trans ht)
  rw [map_smul, hX]

/-- The series modulo `ħⁿ` with values in the unit object are the multiples of the unit element. -/
theorem toSpanSingleton_truncRealisation_surjective (n : ℕ) : Function.Surjective
    (LinearMap.toSpanSingleton (TruncSeries k n)
      ((truncRealisation k n).obj (𝟙_ (SeriesModule.{u, w} k))) (truncRealisation k n).one) :=
  LinearMap.range_eq_top.1 <| eq_top_of_constElt_mem fun c => by
    have h1 : constElt (𝟙_ (SeriesModule.{u, w} k)) c =
        (PowerSeries.C c.down : k⟦X⟧) • (seriesRealisation k).one := by
      refine Eq.trans ?_ ((constElt (𝟙_ (SeriesModule.{u, w} k))).map_smulₛₗ c.down (ULift.up 1))
      exact congrArg _ (ULift.down_injective (mul_one _).symm)
    rw [h1, map_smulₛₗ]
    exact ⟨Ideal.Quotient.mk _ (PowerSeries.C c.down), rfl⟩

/-- Morphisms that agree modulo all powers of the variable are equal. -/
theorem hom_ext_truncRealisation {f g : V ⟶ W}
    (h : ∀ n x, (truncRealisation k n).map f x = (truncRealisation k n).map g x) : f = g := by
  have hW : IsHausdorff (Ideal.span {(PowerSeries.X : k⟦X⟧)}) ((seriesRealisation k).obj W) :=
    inferInstance
  refine series_map_injective fun v => sub_eq_zero.1 <| hW.haus _ fun n => ?_
  have h1 := h n (truncMk V n (constElt V v))
  rw [Realisation.map_quotientMk, Realisation.map_quotientMk, ← sub_eq_zero, ← map_sub] at h1
  obtain ⟨y, hy⟩ := (Realisation.quotientMk_eq_zero_iff _).1 h1
  rw [hy, SModEq.zero, Ideal.span_singleton_pow]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- The class of a power of a formal series. -/
theorem truncMk_pow [MonObj V] (n : ℕ) (x : (seriesRealisation k).obj V) (m : ℕ) :
    truncMk V n (x ^ m) = truncMk V n x ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    rfl

end FurtherTheorems.EtingofKazhdan
