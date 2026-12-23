/-
The Gauss decomposition of the points of a reductive group.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestFunctions
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.PointAction

/-!
# The Gauss decomposition

A point `p` of a connected reductive group at which the coefficients of lowest weight do not vanish
is a product `n b` of a point `n` that acts on the weight vectors by adding vectors of larger height
and of a point `b` that does not raise the heights.

## Main results

* `FurtherTheorems.PuncturedSurface.exists_gauss`: the inverse of `b`.
-/

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization ShortProofs.GoodLocus AffineGroup

namespace FurtherTheorems.PuncturedSurface

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- An operator that does not lower the heights. -/
theorem map_mem_above {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V} {h : Λ →+ ℤ} {m : ℤ} {β : Λ} (hβ : 0 ≤ h β)
    {T : Module.End ℂ V} (hT : ∀ y, ∀ u ∈ weightSpace G ℂ ρ y, T u ∈ weightSpace G ℂ ρ (y + β))
    {u : V} (hu : u ∈ above ρ h m) : T u ∈ above ρ h m :=
  (above_le fun y hy u hu => mem_above (by rw [map_add]; omega) (hT y u hu) :
    above ρ h m ≤ (above ρ h m).comap T) hu

/-- The heights of a product of functions. -/
theorem mul_mem_above {h : Λ →+ ℤ} {a b c : ℤ} (hc : c ≤ a + b + 1) {f g : ClassicalFunctions G}
    (hf : f ∈ above (translate G) h a) (hg : g ∈ above (translate G) h b) :
    f * g ∈ above (translate G) h c := by
  refine (above_le fun y hy f hf => ?_ : above (translate G) h a ≤
    (above (translate G) h c).comap (LinearMap.mulRight ℂ g)) hf
  refine (above_le fun z hz g hg => ?_ : above (translate G) h b ≤
    (above (translate G) h c).comap (LinearMap.mulLeft ℂ f)) hg
  exact mem_above (by rw [map_add]; omega) (mul_mem_weightSpace hf hg)

/-- The coefficients of the regular representation at a function of weight `x` have weight `x`. -/
theorem regularCoeff_mem_weightSpace (ψ : Module.Dual ℂ (ClassicalFunctions G)) {x : Λ}
    {f : ClassicalFunctions G} (hf : f ∈ weightSpace G ℂ (translate G) x) :
    regularCoeff ψ f ∈ weightSpace G ℂ (translate G) x :=
  mem_weightSpace.2 fun μ => by rw [translate_regularCoeff, mem_weightSpace.1 hf μ, map_smul]

/-- The coefficients at a function of height above `m` have height above `m`. -/
theorem regularCoeff_mem_above (ψ : Module.Dual ℂ (ClassicalFunctions G)) {h : Λ →+ ℤ} {m : ℤ}
    {f : ClassicalFunctions G} (hf : f ∈ above (translate G) h m) :
    regularCoeff ψ f ∈ above (translate G) h m :=
  map_mem_above (β := 0) (by rw [map_zero]) (fun y u hu => by
    rw [add_zero]
    exact regularCoeff_mem_weightSpace ψ hu) hf

variable {h : Λ →+ ℤ} (hh : ∀ i, 0 < h (G.root i)) {p : Points ℂ (ClassicalFunctions G) ℂ}
  (hp : ∀ x c, IsLowestCoefficient x c → p.hom c ≠ 0)

include hh hp in
/-- A point at which the coefficients of lowest weight do not vanish moves no function of height at
most `m` to one above `m`. -/
theorem eq_zero_of_act_mem_above {m : ℤ} {f : ClassicalFunctions G}
    (hf : f ∈ above (translate G) (-h) (-m - 1)) (hpf : act p f ∈ above (translate G) h m) :
    f = 0 := by
  obtain ⟨W, hfW, hW, hWs⟩ := (RightComodule.self ℂ (ClassicalFunctions G)).exists_finite_stable f
  have hfin : Module.Finite ℂ (W ⊓ above (translate G) (-h) (-m - 1) :
      Submodule ℂ (ClassicalFunctions G)) := Submodule.finiteDimensional_of_le inf_le_left
  have hst := (isStable_iff_forall_translate G W).1 hWs
  obtain ⟨n, w, x, θ, hw, hθw, hθ, hsum⟩ := exists_weightBasis (iSup_weightSpace_translate G)
    (W ⊓ above (translate G) (-h) (-m - 1)) fun μ u hu =>
      ⟨hst _ u hu.1, map_mem_above (β := 0) (by rw [map_zero]) (fun y u hu => by
        rw [add_zero, mem_weightSpace.1 hu μ]
        exact Submodule.smul_mem _ _ hu) hu.2⟩
  have hD : IsLowestCoefficient (∑ j, x j) (regularMinor θ w) := by
    refine isLowestCoefficient_iff.2 ⟨?_, regularMinor_mem_weightSpace θ fun j => (hw j).2,
      fun i => ?_, fun μ => ?_⟩
    · rw [← act_one (regularMinor θ w), functional_act_one, apply_regularMinor]
      refine Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) Matrix.det_one
      rw [Matrix.of_apply, Matrix.one_apply, ← hθw]
      exact congrArg (θ i) (act_one (w j))
    · refine translate_regularMinor_eq_zero (β := -G.root i) θ (fun j => (hw j).2) hθ
        (neg_ne_zero.2 fun h0 => ?_) (fun z u hu => ?_) fun j => hsum _
          ⟨hst _ _ (hw j).1.1, map_mem_above (β := -G.root i) ?_ (fun y u hu => ?_) (hw j).1.2⟩
      · exact (hh i).ne' (by rw [h0, map_zero])
      · rw [← sub_eq_add_neg]
        exact ι_f_mem_weightSpace _ i hu
      · rw [AddMonoidHom.neg_apply, map_neg, neg_neg]
        exact (hh i).le
      · rw [← sub_eq_add_neg]
        exact ι_f_mem_weightSpace _ i hu
    · rw [regularCoeff_regularMinor w fun i =>
        comp_h_eq_smul (iSup_weightSpace_translate G) (hθ i) μ, map_sum, Int.cast_sum]
  have hdet := hp _ _ hD
  rw [apply_regularMinor] at hdet
  have hx : ∀ i, h (x i) ≤ m := fun i => by
    by_contra! hlt
    have h0 := Submodule.disjoint_def.1 (isCompl_above (iSup_weightSpace_translate G) h m).disjoint
      (w i) (hw i).1.2 (mem_above hlt (hw i).2)
    have h1 := hθw i i
    rw [h0, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  have hθ0 : ∀ i, ∀ u ∈ above (translate G) h m, θ i u = 0 := fun i u hu =>
    (above_le fun y hy u hu =>
      hθ i y (fun h => by rw [h] at hy; exact absurd (hx i) hy.not_ge) u hu :
      above (translate G) h m ≤ LinearMap.ker (θ i)) hu
  have hv : Matrix.mulVec (Matrix.of fun i j => θ i (rightAct G p.hom.toLinearMap (w j)))
      (fun j => θ j f) = 0 := by
    ext i
    have := hθ0 i _ hpf
    rw [← hsum f ⟨hfW, hf⟩, map_sum, map_sum] at this
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  rw [← hsum f ⟨hfW, hf⟩, Finset.sum_eq_zero]
  exact fun j _ => by rw [congrFun h0 j, Pi.zero_apply, zero_smul]

include hh hp in
/-- Such a point carries the functions of height at most `m` onto all functions, up to functions of
height above `m`. -/
theorem exists_act_sub_mem (m : ℤ) (g : ClassicalFunctions G) :
    ∃ f ∈ above (translate G) (-h) (-m - 1), act p f - g ∈ above (translate G) h m := by
  obtain ⟨W, hgW, hW, hWs⟩ := (RightComodule.self ℂ (ClassicalFunctions G)).exists_finite_stable g
  have hc := isCompl_above (iSup_weightSpace_translate G) h m
  let P := (above (translate G) (-h) (-m - 1)).projection (above (translate G) h m) hc
  have hPW : ∀ u ∈ W, P u ∈ W := fun u hu => by
    refine ((le_iSup_inf_weightSpace _ (iSup_weightSpace_translate G) W fun μ u hu =>
      (isStable_iff_forall_translate G W).1 hWs _ u hu).trans (iSup_le fun y u hu => ?_) :
        W ≤ W.comap P) hu
    rw [Submodule.mem_comap]
    by_cases hy : m < h y
    · rw [(Submodule.projection_apply_eq_zero_iff hc).2 (mem_above hy hu.2)]
      exact zero_mem _
    · have hu' : u ∈ above (translate G) (-h) (-m - 1) :=
        mem_above (by rw [AddMonoidHom.neg_apply]; omega) hu.2
      have := Submodule.projection_apply_left hc ⟨u, hu'⟩
      rw [show P u = u from this]
      exact hu.1
  let N : Submodule ℂ (ClassicalFunctions G) := W ⊓ above (translate G) (-h) (-m - 1)
  have hfin : Module.Finite ℂ N := Submodule.finiteDimensional_of_le inf_le_left
  have hN : ∀ u ∈ W, P u ∈ N := fun u hu => ⟨hPW u hu, Submodule.projection_apply_mem hc u⟩
  have hpW : ∀ u ∈ W, act p u ∈ W := fun u hu => hWs.reynolds_mem p.hom.toLinearMap hu
  let T : Module.End ℂ N := (P ∘ₗ act p).restrict fun u hu => hN _ (hpW u hu.1)
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun u hu => Subtype.ext ?_
    refine eq_zero_of_act_mem_above hh hp u.2.2 ?_
    exact (Submodule.projection_apply_eq_zero_iff hc).1 (congrArg Subtype.val hu)
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.1 hT) ⟨P g, hN g hgW⟩
  have hf' : P (act p f) = P g := congrArg (fun u : N => (u : ClassicalFunctions G)) hf
  exact ⟨f, f.2.2, (Submodule.projection_apply_eq_zero_iff hc).1 (by
    rw [map_sub, sub_eq_zero, hf'])⟩

include hh hp in
/-- **The Gauss decomposition**: the inverse of the lower part of a point at which the coefficients
of lowest weight do not vanish. -/
theorem exists_gauss : ∃ b : Points ℂ (ClassicalFunctions G) ℂ,
    ∀ x, ∀ f ∈ weightSpace G ℂ (translate G) x, act b f ∈ above (translate G) (-h) (-h x - 1) ∧
      act p (act b f) - f ∈ above (translate G) h (h x) := by
  classical
  have huniq : ∀ {m : ℤ} {f f' g : ClassicalFunctions G},
      f ∈ above (translate G) (-h) (-m - 1) → f' ∈ above (translate G) (-h) (-m - 1) →
      act p f - g ∈ above (translate G) h m → act p f' - g ∈ above (translate G) h m → f = f' :=
    fun hf hf' h1 h2 => sub_eq_zero.1 (eq_zero_of_act_mem_above hh hp (sub_mem hf hf') (by
      rw [map_sub, ← sub_sub_sub_cancel_right _ _ _]
      exact sub_mem h1 h2))
  choose B hB hB' using exists_act_sub_mem hh hp
  let L : ℤ → ClassicalFunctions G →ₗ[ℂ] ClassicalFunctions G := fun m =>
    { toFun := B m
      map_add' f g := huniq (hB m _) (add_mem (hB m f) (hB m g)) (hB' m _) (by
        rw [map_add, add_sub_add_comm]
        exact add_mem (hB' m f) (hB' m g))
      map_smul' c f := huniq (hB m _) (Submodule.smul_mem _ c (hB m f)) (hB' m _) (by
        rw [map_smul, RingHom.id_apply, ← smul_sub]
        exact Submodule.smul_mem _ c (hB' m f)) }
  obtain ⟨t, ht⟩ := exists_linearMap_of_weights (iSup_weightSpace_translate G)
    fun x => evalAt G 1 ∘ₗ L (h x)
  replace ht : ∀ x, ∀ f ∈ weightSpace G ℂ (translate G) x, t f = functional G (B (h x) f) 1 := ht
  have hmem : ∀ f : ClassicalFunctions G, f ∈ ⨆ x, weightSpace G ℂ (translate G) x := fun f =>
    (iSup_weightSpace_translate G).symm ▸ Submodule.mem_top
  have hmulB : ∀ x, ∀ f ∈ weightSpace G ℂ (translate G) x, ∀ y,
      ∀ g ∈ weightSpace G ℂ (translate G) y, B (h (x + y)) (f * g) = B (h x) f * B (h y) g :=
    fun x f hf y g hg => by
      refine huniq (hB _ _) (mul_mem_above (by rw [map_add]; omega) (hB _ f) (hB _ g)) (hB' _ _) ?_
      rw [act_mul, show act p (B (h x) f) * act p (B (h y) g) - f * g =
        (act p (B (h x) f) - f) * (act p (B (h y) g) - g) + (act p (B (h x) f) - f) * g +
          f * (act p (B (h y) g) - g) by ring]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mul_mem_above (by rw [map_add]; omega) (hB' _ f) (hB' _ g)
      · exact mul_mem_above (b := h y - 1) (by rw [map_add]; omega) (hB' _ f)
          (mem_above (by omega) hg)
      · exact mul_mem_above (a := h x - 1) (by rw [map_add]; omega) (mem_above (by omega) hf)
          (hB' _ g)
  have hval : ∀ f g, functional G (f * g) 1 = functional G f 1 * functional G g 1 := fun f g => by
    rw [functional_mul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
  have hmul : ∀ f g, t (f * g) = t f * t g := by
    intro f g
    induction hmem f using Submodule.iSup_induction' with
    | mem x f hf =>
      induction hmem g using Submodule.iSup_induction' with
      | mem y g hg =>
        rw [ht _ _ hf, ht _ _ hg, ht _ _ (mul_mem_weightSpace hf hg), hmulB x f hf y g hg, hval]
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add u v _ _ hu hv => rw [mul_add, map_add, map_add, mul_add, hu, hv]
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add u v _ _ hu hv => rw [add_mul, map_add, map_add, add_mul, hu, hv]
  have hone : t 1 = 1 := by
    have h1 : functional G (1 : ClassicalFunctions G) 1 = 1 :=
      (Hopf.DualSubalgebra.val_one _).trans Bialgebra.counit_one
    have hB1 : B (h 0) (1 : ClassicalFunctions G) = 1 := by
      refine huniq (g := 1) (hB _ _) (mem_above (by rw [map_zero, map_zero]; omega)
        one_mem_weightSpace) (hB' _ _) ?_
      rw [act_map_one, sub_self]
      exact zero_mem _
    rw [ht 0 1 one_mem_weightSpace, hB1, h1]
  let b : Points ℂ (ClassicalFunctions G) ℂ := Points.of (AlgHom.ofLinearMap t hone hmul)
  have hb : ∀ x, ∀ f ∈ weightSpace G ℂ (translate G) x, act b f = B (h x) f := fun x f hf =>
    functional_injective G <| LinearMap.ext fun a => by
      have h1 : functional G (act b f) a = t (regularCoeff (evalAt G a) f) :=
        (apply_regularCoeff b.hom.toLinearMap (evalAt G a) f).symm
      have h2 : B (h x) (regularCoeff (evalAt G a) f) = regularCoeff (evalAt G a) (B (h x) f) :=
        huniq (hB _ _) (regularCoeff_mem_above _ (hB _ f)) (hB' _ _) (by
          rw [act_regularCoeff, ← map_sub]
          exact regularCoeff_mem_above _ (hB' _ f))
      rw [h1, ht x _ (regularCoeff_mem_weightSpace _ hf), h2, functional_regularCoeff, map_one,
        Module.End.one_apply, evalAt_apply]
  exact ⟨b, fun x f hf => by rw [hb x f hf]; exact ⟨hB _ f, hB' _ f⟩⟩

end FurtherTheorems.PuncturedSurface

end
