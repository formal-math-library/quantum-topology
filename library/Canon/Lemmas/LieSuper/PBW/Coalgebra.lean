import Canon.Lemmas.LieSuper.Duflo.AdjointCoproduct
import Canon.Lemmas.LieSuper.Duflo.Kirillov
import Canon.Lemmas.LieSuper.Duflo.ExpCoder
import Canon.Lemmas.LieSuper.Duflo.ConvMulLeft

/-!
# The symmetrization map is an injective map of coalgebras

The symmetrization map `χ : S(g) → U(g)` of a Lie superalgebra `g` over a field of
characteristic zero commutes with the coproducts and the counits
(`LieSuper.PBW.comul_symmetrization`, `LieSuper.PBW.counit_symmetrization`).  If the canonical
map `g → U(g)` is injective then so is `χ` (`LieSuper.PBW.symmetrization_injective_of_ι`): an
element of its kernel of the least possible degree is primitive up to a constant, and the Euler
operator of `S(g)` shows that a primitive element has degree one.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

section Euler

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
  {s : LieSuperalgebraB k W} (hs : s.bracket = 0)

/-- The Euler operator `c ↦ ∑ pr₁(c') c''` of a symmetric algebra, where `pr₁` is the projection
onto the degree one, is a derivation that fixes the elements of degree one. -/
theorem coderOf_linearPart_ι_mul {j : ZMod 2} {y : W} (hy : y ∈ s.part j)
    (u : UniversalEnveloping s) :
    coderOf s (linearPart s hs) (ι s y * u) =
      ι s y * u + ι s y * coderOf s (linearPart s hs) u := by
  have h1 := convolve_ι_mul (ι s ∘ₗ linearPart s hs) LinearMap.id hy u
  have h2 := convolve_linearPart_comp_mulLeft hs (ι s) LinearMap.id y u
  have key : LinearMap.mul' k (UniversalEnveloping s) ∘ₗ
      TensorProduct.map ((ι s ∘ₗ linearPart s hs) ∘ₗ (parityHom s).toLinearMap ^ j.val)
        (LinearMap.id ∘ₗ LinearMap.mulLeft k (ι s y)) =
      LinearMap.mulLeft k (ι s y) ∘ₗ LinearMap.mul' k (UniversalEnveloping s) ∘ₗ
        TensorProduct.map (ι s ∘ₗ linearPart s hs) LinearMap.id := by
    apply tensor_ext_of_mem_part
    intro i l a b ha hb
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mulLeft_apply, LinearMap.id_apply]
    rw [parityHom_pow_of_mem ha, map_smul, map_smul, smul_mul_assoc, ← mul_assoc,
      ι_mul_ι_of_bracket_eq_zero hs (linearPart_mem_part hs ha) hy, smul_mul_assoc, smul_smul,
      mul_comm j.val i.val, neg_one_pow_mul_self, one_smul, mul_assoc]
  have h3 := LinearMap.congr_fun key (comul s u)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h3
  rw [coderOf_apply, coderOf_apply]
  rw [convolve_apply, convolve_apply, convolve_apply] at h1
  rw [convolve_apply] at h2
  rw [h1, h2, h3]
  rfl

/-- The Euler operator of a symmetric algebra multiplies the component of degree `d` by `d`. -/
theorem coderOf_linearPart_degreeComp (d : ℕ) (u : UniversalEnveloping s) :
    coderOf s (linearPart s hs) (degreeComp s hs d u) = d • degreeComp s hs d u := by
  induction u using induction_left_of_mem_part generalizing d with
  | one =>
    have h0 : coderOf s (linearPart s hs) 1 = 0 := by
      rw [coderOf_apply, comul_one, TensorProduct.map_tmul, LinearMap.comp_apply, linearPart_one,
        map_zero, LinearMap.mul'_apply, zero_mul]
    rw [degreeComp_one]
    split_ifs with h
    · rw [h0, h, zero_smul]
    · rw [map_zero, smul_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
  | smul r u hu => rw [map_smul, map_smul, hu, smul_comm]
  | ι_mul j x hx u hu =>
    cases d with
    | zero => rw [degreeComp_zero_ι_mul, map_zero, smul_zero]
    | succ m =>
      rw [degreeComp_succ_ι_mul, coderOf_linearPart_ι_mul hs hx, hu m, mul_smul_comm, succ_nsmul,
        add_comm]

/-- An element of a symmetric algebra whose reduced coproduct vanishes has no component of
degree two or more. -/
theorem degreeComp_eq_zero_of_reduced_comul [CharZero k] {b : UniversalEnveloping s}
    (hb : TensorProduct.map (LinearMap.id - degreeComp s hs 0) (LinearMap.id - degreeComp s hs 0)
      (comul s b) = 0) {d : ℕ} (hd : 2 ≤ d) : degreeComp s hs d b = 0 := by
  set f := ι s ∘ₗ linearPart s hs with hf
  have h1 : f ∘ₗ (LinearMap.id - degreeComp s hs 0) = f := by
    ext c
    simp only [hf, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    rw [linearPart_degreeComp, if_neg (by norm_num), map_zero, sub_zero]
  have h2 := congrArg (fun t => LinearMap.mul' k (UniversalEnveloping s)
    (TensorProduct.map f LinearMap.id t)) hb
  simp only [map_zero] at h2
  rw [← LinearMap.comp_apply (TensorProduct.map f LinearMap.id), ← TensorProduct.map_comp, h1,
    LinearMap.id_comp] at h2
  have h3 : TensorProduct.map f (LinearMap.id - degreeComp s hs 0) (comul s b) +
      TensorProduct.map f (degreeComp s hs 0) (comul s b) =
      TensorProduct.map f LinearMap.id (comul s b) := by
    rw [← LinearMap.add_apply, ← TensorProduct.map_add_right, sub_add_cancel]
  have h4 : LinearMap.mul' k _ (TensorProduct.map f (degreeComp s hs 0) (comul s b)) = f b := by
    have e : degreeComp s hs 0 =
        (1 : WithConv (UniversalEnveloping s →ₗ[k] UniversalEnveloping s)).ofConv := by
      ext c
      rw [degreeComp_zero, one_ofConv_apply]
    rw [e, ← mul_ofConv_apply s (WithConv.toConv f) 1, mul_one, WithConv.ofConv_toConv]
  have h5 : coderOf s (linearPart s hs) b = degreeComp s hs 1 b := by
    rw [coderOf_apply, ← h3, map_add, h2, zero_add, h4, degreeComp_one_eq]
    rfl
  have h6 := congrArg (degreeComp s hs d) h5
  rw [degreeComp_degreeComp, if_neg (by omega)] at h6
  have h7 := degreeComp_coderOf_comp_linearPart hs LinearMap.id d b
  rw [LinearMap.id_comp] at h7
  rw [h7, coderOf_linearPart_degreeComp, ← Nat.cast_smul_eq_nsmul k] at h6
  exact (smul_eq_zero.1 h6).resolve_left (Nat.cast_ne_zero.2 (by omega))

end Euler

end UniversalEnveloping

namespace PBW

open UniversalEnveloping Duflo

open scoped TensorProduct

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The symmetrization map commutes with the counits. -/
theorem counit_symmetrization (b : Sym g) :
    counit g (symmetrization g b) = counit (ab g) b := by
  have h := algHom_comp_cexp (s := ab g) (hs := ab_bracket g) (counit g)
    (WithConv.toConv (UniversalEnveloping.ι g ∘ₗ linearPart (ab g) (ab_bracket g)))
  have h0 : (counit g).toLinearMap ∘ₗ
      (WithConv.toConv (UniversalEnveloping.ι g ∘ₗ linearPart (ab g) (ab_bracket g))).ofConv =
      0 := by
    ext c
    simp [counit_ι]
  have h1 : cexp (ab g) (ab_bracket g) (0 : WithConv (Sym g →ₗ[k] k)) = 1 := by
    simp [cexp, GradedCompletion.exp_zero]
  rw [h0, WithConv.toConv_zero, h1] at h
  have h2 := LinearMap.congr_fun h b
  rw [symmetrization_eq_cexp]
  rw [LinearMap.comp_apply, one_ofConv_apply] at h2
  exact h2

/-- The symmetrization map commutes with the coproducts. -/
theorem comul_symmetrization (b : Sym g) :
    comul g (symmetrization g b) =
      TensorProduct.map (symmetrization g) (symmetrization g) (comul (ab g) b) := by
  set f : Sym g →ₗ[k] UniversalEnveloping g :=
    UniversalEnveloping.ι g ∘ₗ linearPart (ab g) (ab_bracket g) with hf
  set iL := GradedTensorProduct.includeLeft (part g) (part g) with hiL
  set iR := GradedTensorProduct.includeRight (part g) (part g) with hiR
  have hχ : symmetrization g = (cexp (ab g) (ab_bracket g) (WithConv.toConv f)).ofConv :=
    symmetrization_eq_cexp g
  have hf1 : f 1 = 0 := ι_linearPart_one
  -- the two copies of `f` commute in the convolution algebra
  have hc : Commute (WithConv.toConv (iL.toLinearMap ∘ₗ f))
      (WithConv.toConv (iR.toLinearMap ∘ₗ f)) := by
    apply WithConv.ofConv_injective
    ext c
    rw [mul_ofConv_apply, mul_ofConv_apply]
    exact map_comul_eq_of_swap
      (φ := LinearMap.mul' k _ ∘ₗ TensorProduct.map (iL.toLinearMap ∘ₗ f) (iR.toLinearMap ∘ₗ f))
      (ψ := LinearMap.mul' k _ ∘ₗ TensorProduct.map (iR.toLinearMap ∘ₗ f) (iL.toLinearMap ∘ₗ f))
      (fun i j a c ha hc => by
        have ha' : f a ∈ part g i := ι_mem_part (linearPart_mem_part (ab_bracket g) ha)
        have hc' : f c ∈ part g j := ι_mem_part (linearPart_mem_part (ab_bracket g) hc)
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
          AlgHom.toLinearMap_apply]
        rw [includeLeft_mul_includeRight, includeRight_mul_includeLeft (part g) (part g) ha' hc',
          smul_smul, mul_comm j.val i.val, neg_one_pow_mul_self, one_smul]) c
  -- the coproduct of `χ` as an exponential
  have h1 := algHom_comp_cexp (s := ab g) (hs := ab_bracket g) (comulAlgHom g) (WithConv.toConv f)
  have h2 : (comulAlgHom g).toLinearMap ∘ₗ (WithConv.toConv f).ofConv =
      iL.toLinearMap ∘ₗ f + iR.toLinearMap ∘ₗ f := by
    ext c
    simp only [LinearMap.comp_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, hf]
    exact comulAlgHom_ι _
  have h3 := algHom_comp_cexp (s := ab g) (hs := ab_bracket g) iL (WithConv.toConv f)
  have h4 := algHom_comp_cexp (s := ab g) (hs := ab_bracket g) iR (WithConv.toConv f)
  rw [h2, WithConv.toConv_add, cexp_add (by simp [hf1]) (by simp [hf1]) hc] at h1
  rw [WithConv.ofConv_toConv] at h3 h4
  rw [← hχ] at h1 h3 h4
  have h5 := LinearMap.congr_fun h1 b
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, mul_ofConv_apply, ← h3, ← h4] at h5
  rw [comul_apply, h5]
  generalize comul (ab g) b = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply]
    rw [includeLeft_mul_includeRight]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If the canonical map `g → U(g)` is injective, then so is the symmetrization map
`S(g) → U(g)`. -/
theorem symmetrization_injective_of_ι (hι : Function.Injective (UniversalEnveloping.ι g)) :
    Function.Injective (symmetrization g) := by
  set P := degreeComp (ab g) (ab_bracket g) with hP
  -- the elements of degree at most one
  have base : ∀ b : Sym g, (∀ m, 0 + 1 < m → P m b = 0) → symmetrization g b = 0 → b = 0 := by
    intro b hb hχ
    have h1 := sum_degreeComp (ab g) (ab_bracket g) b hb
    have h3 : counit (ab g) b = 0 := by rw [← counit_symmetrization, hχ, map_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_one, degreeComp_zero, degreeComp_one_eq, h3,
      map_zero, zero_add] at h1
    rw [← h1, symmetrization_ι] at hχ
    rw [← h1, hι (hχ.trans (map_zero _).symm), map_zero]
  have step : ∀ (n : ℕ) (b : Sym g), (∀ m, n + 1 < m → P m b = 0) → symmetrization g b = 0 →
      b = 0 := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      intro b hb hχ
      -- a linear left inverse of `χ` on the elements of degree at most `n + 1`
      let V : Submodule k (Sym g) :=
        { carrier := {a | ∀ m, n + 1 < m → P m a = 0}
          add_mem' := fun {a c} ha hc m hm => by rw [map_add, ha m hm, hc m hm, add_zero]
          zero_mem' := fun m _ => map_zero _
          smul_mem' := fun c a ha m hm => by rw [map_smul, ha m hm, smul_zero] }
      have hker : LinearMap.ker (symmetrization g ∘ₗ V.subtype) = ⊥ :=
        LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (ih v.1 v.2 hv)
      obtain ⟨r', hr'⟩ := LinearMap.exists_leftInverse_of_injective _ hker
      have hr : ∀ a : Sym g, (∀ m, n + 1 < m → P m a = 0) →
          (V.subtype ∘ₗ r') (symmetrization g a) = a := by
        intro a ha
        exact congrArg Subtype.val (LinearMap.congr_fun hr' ⟨a, ha⟩)
      set r : UniversalEnveloping g →ₗ[k] Sym g := V.subtype ∘ₗ r' with hr_def
      -- the projection of `U(g)` along the constants
      set E : UniversalEnveloping g →ₗ[k] UniversalEnveloping g :=
        LinearMap.id - Algebra.linearMap k _ ∘ₗ (counit g).toLinearMap with hE
      have hEχ : ∀ c, E (symmetrization g c) = symmetrization g (c - P 0 c) := by
        intro c
        simp only [hE, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
          AlgHom.toLinearMap_apply, Algebra.linearMap_apply]
        rw [counit_symmetrization, map_sub, hP, degreeComp_zero, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, map_smul, symmetrization_one]
      have hφ : ∀ d, d ≤ n + 1 →
          ((r ∘ₗ E) ∘ₗ symmetrization g) ∘ₗ P d = (LinearMap.id - P 0) ∘ₗ P d := by
        intro d hd
        ext c
        simp only [LinearMap.comp_apply]
        rw [hEχ]
        refine hr _ fun m hm => ?_
        rw [map_sub, degreeComp_degreeComp_of_lt _ m (by omega),
          degreeComp_degreeComp_of_lt _ m (by omega), sub_zero]
      have h00 : (LinearMap.id - P 0) ∘ₗ P 0 = 0 := by
        ext c
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.zero_apply]
        rw [hP, degreeComp_degreeComp, if_pos rfl, sub_self]
      -- the reduced coproduct of `b` vanishes
      have hred : TensorProduct.map (LinearMap.id - P 0) (LinearMap.id - P 0)
          (comul (ab g) b) = 0 := by
        have h1 : TensorProduct.map ((r ∘ₗ E) ∘ₗ symmetrization g)
            ((r ∘ₗ E) ∘ₗ symmetrization g) (comul (ab g) b) = 0 := by
          rw [TensorProduct.map_comp, LinearMap.comp_apply, ← comul_symmetrization, hχ, map_zero,
            map_zero]
        rw [← h1]
        refine map_comul_congr hb fun p hp => ?_
        by_cases h1 : p.1 ≤ n + 1
        · by_cases h2 : p.2 ≤ n + 1
          · rw [hφ p.1 h1, hφ p.2 h2]
          · have h3 : p.1 = 0 := by omega
            rw [h3, hφ 0 (by omega), h00, TensorProduct.map_zero_left,
              TensorProduct.map_zero_left]
        · have h3 : p.2 = 0 := by omega
          rw [h3, hφ 0 (by omega), h00, TensorProduct.map_zero_right,
            TensorProduct.map_zero_right]
      exact ih b (fun m hm => degreeComp_eq_zero_of_reduced_comul (ab_bracket g) hred
        (by omega)) hχ
  refine (injective_iff_map_eq_zero (symmetrization g)).2 fun b hb => ?_
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero (ab g) (ab_bracket g) b
  exact step N b (fun m hm => hN m (by omega)) hb

end PBW

end LieSuper
