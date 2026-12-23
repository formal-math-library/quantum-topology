/-
The Euler class of the moving part of a real representation of the circle.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscObstructions
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Euler class of the moving part

Let `ρ` be a real representation of the circle.  The vectors of weight `±k` form a subspace, of even
dimension if `k ≠ 0`.  These subspaces are independent, and in exact sequences of representations
that they span their dimensions add up.  So `movingEuler` is multiplicative.

## Main results

* `GromovWitten.TorusKnotBrane.finrank_weightPart_of_exact`,
  `GromovWitten.TorusKnotBrane.movingEuler_of_exact`: exact sequences.
* `GromovWitten.TorusKnotBrane.movingEuler_prod`,
  `GromovWitten.TorusKnotBrane.movingEuler_piRepresentation`: sums.
* `GromovWitten.TorusKnotBrane.movingEuler_comp_pow`: the circle acts through its `N`-fold cover.
* `GromovWitten.TorusKnotBrane.movingEuler_of_characters`: the product of the weights.
-/

open Function Module Set

noncomputable section

namespace GromovWitten.TorusKnotBrane

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {τ : Representation ℝ Circle U} {ρ : Representation ℝ Circle V}
  {σ : Representation ℝ Circle W} {k : ℕ}

/-! ### The weight parts -/

theorem map_mem_weightPart {f : V →ₗ[ℝ] W} (hf : ∀ c v, f (ρ c v) = σ c (f v)) {v : V}
    (hv : v ∈ weightPart ρ k) : f v ∈ weightPart σ k := fun c => by
  rw [← hf, ← hf, ← map_add, hv c, map_smul]

theorem map_mem_weightPart_iff {f : V →ₗ[ℝ] W} (hf : ∀ c v, f (ρ c v) = σ c (f v))
    (hi : Injective f) {v : V} : f v ∈ weightPart σ k ↔ v ∈ weightPart ρ k :=
  ⟨fun h c => hi (by rw [map_add, hf, hf, h c, map_smul]), map_mem_weightPart hf⟩

theorem apply_mem_weightPart (c : Circle) {v : V} (hv : v ∈ weightPart ρ k) :
    ρ c v ∈ weightPart ρ k :=
  map_mem_weightPart (fun a v => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]) hv

theorem re_exp_pow (θ : ℝ) (k : ℕ) : ((Circle.exp θ : ℂ) ^ k).re = Real.cos (k * θ) := by
  rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The moving weights have even multiplicity: an element of the circle acts as `i`. -/
theorem even_finrank_weightPart (ρ : Representation ℝ Circle V) (hk : k ≠ 0) :
    Even (finrank ℝ (weightPart ρ k)) := by
  let c : Circle := Circle.exp (Real.pi / 2 / k)
  have hc : ((c : ℂ) ^ k).re = 0 := by
    rw [re_exp_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk), Real.cos_pi_div_two]
  let J : weightPart ρ k →ₗ[ℝ] weightPart ρ k :=
    (ρ c).restrict fun v hv => apply_mem_weightPart c hv
  have hJ : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun v => Subtype.ext <| by
    have h := congrArg (ρ c) (v.2 c)
    rw [hc, mul_zero, zero_smul, map_zero, map_add, Representation.self_inv_apply] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (neg_one_smul ℝ _).symm
  have h := congrArg LinearMap.det hJ
  rw [map_mul, LinearMap.det_smul, map_one, mul_one] at h
  by_contra h1
  rw [Nat.not_even_iff_odd] at h1
  rw [h1.neg_one_pow] at h
  nlinarith [mul_self_nonneg (LinearMap.det J)]

/-- The weight parts are independent: they lie in different eigenspaces of `ρ c + ρ c⁻¹`. -/
theorem iSupIndep_weightPart (ρ : Representation ℝ Circle V) : iSupIndep (weightPart ρ) := by
  let c : Circle := Circle.exp 1
  have hi : Injective fun k : ℕ => 2 * Real.cos k := fun j k h => by
    obtain ⟨n, hn⟩ := Real.cos_eq_cos_iff.1 (mul_left_cancel₀ two_ne_zero h)
    obtain rfl : n = 0 := by
      by_contra h0
      have h1 := irrational_pi.intCast_mul (m := 2 * n) (mul_ne_zero two_ne_zero h0)
      have h2 := h1.ne_int (k - j)
      have h3 := h1.ne_int (k + j)
      push_cast at h2 h3
      rcases hn with hn | hn
      · exact h2 (by linarith)
      · exact h3 (by linarith)
    rw [Int.cast_zero, mul_zero, zero_mul, zero_add, zero_sub] at hn
    rcases hn with hn | hn
    · exact_mod_cast hn.symm
    · have h1 : (k : ℝ) + j = 0 := by linarith
      norm_cast at h1
      omega
  refine ((Module.End.eigenspaces_iSupIndep (ρ c + ρ c⁻¹)).comp hi).mono fun k v hv => ?_
  refine Module.End.mem_eigenspace_iff.2 ((hv c).trans ?_)
  rw [re_exp_pow, mul_one]

/-- A vector that an equivariant map sends to one of weight `k` may be replaced by its part of
weight `k`. -/
theorem exists_mem_weightPart {f : V →ₗ[ℝ] W} (hf : ∀ c v, f (ρ c v) = σ c (f v))
    (hρ : ⨆ k, weightPart ρ k = ⊤) {v : V} (hv : f v ∈ weightPart σ k) :
    ∃ u ∈ weightPart ρ k, f u = f v := by
  have h := hρ.ge (Submodule.mem_top (x := v))
  rw [iSup_split_single _ k] at h
  obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 h
  have h1 : f u' ∈ ⨆ j ≠ k, weightPart σ j :=
    (iSup₂_le fun j hj v hv => Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem hj (map_mem_weightPart hf hv)) :
        (⨆ j ≠ k, weightPart ρ j) ≤ (⨆ j ≠ k, weightPart σ j).comap f) hu'
  have h2 := sub_mem hv (map_mem_weightPart hf hu)
  rw [map_add, add_sub_cancel_left] at h2
  exact ⟨u, hu, by rw [map_add, Submodule.disjoint_def.1 (iSupIndep_weightPart σ k) _ h2 h1,
    add_zero]⟩

/-- Equivalent representations have the same weights. -/
theorem finrank_weightPart_congr (L : V ≃ₗ[ℝ] W) (hL : ∀ c v, L (ρ c v) = σ c (L v)) (k : ℕ) :
    finrank ℝ (weightPart ρ k) = finrank ℝ (weightPart σ k) := by
  have h : (weightPart σ k).comap (L : V →ₗ[ℝ] W) = weightPart ρ k :=
    Submodule.ext fun v => map_mem_weightPart_iff (f := (L : V →ₗ[ℝ] W)) hL L.injective
  rw [← h]
  exact (L.ofSubmodule' _).finrank_eq

/-- If two equivariant maps between `V` and `W`, one in each direction, have each the kernel that is
the image of the other, then `V` and `W` have the same weights. -/
theorem finrank_weightPart_of_exact {d : V →ₗ[ℝ] W} {e : W →ₗ[ℝ] V}
    (hd : ∀ c v, d (ρ c v) = σ c (d v)) (he : ∀ c w, e (σ c w) = ρ c (e w)) (hde : Exact d e)
    (hed : Exact e d) (hρ : ⨆ k, weightPart ρ k = ⊤) (hσ : ⨆ k, weightPart σ k = ⊤) (k : ℕ) :
    finrank ℝ (weightPart ρ k) = finrank ℝ (weightPart σ k) := by
  let d' : weightPart ρ k →ₗ[ℝ] weightPart σ k := d.restrict fun v hv => map_mem_weightPart hd hv
  let e' : weightPart σ k →ₗ[ℝ] weightPart ρ k := e.restrict fun v hv => map_mem_weightPart he hv
  have h1 : LinearMap.ker d' = LinearMap.range e' := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      obtain ⟨w, hw⟩ := (hed v).1 (congrArg Subtype.val hv)
      obtain ⟨u, hu, h⟩ := exists_mem_weightPart he hσ (hw ▸ v.2)
      exact ⟨⟨u, hu⟩, Subtype.ext (h.trans hw)⟩
    · rintro ⟨w, rfl⟩
      exact Subtype.ext ((hed _).2 ⟨w, rfl⟩)
  have h2 : LinearMap.ker e' = LinearMap.range d' := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      obtain ⟨w, hw⟩ := (hde v).1 (congrArg Subtype.val hv)
      obtain ⟨u, hu, h⟩ := exists_mem_weightPart hd hρ (hw ▸ v.2)
      exact ⟨⟨u, hu⟩, Subtype.ext (h.trans hw)⟩
    · rintro ⟨w, rfl⟩
      exact Subtype.ext ((hde _).2 ⟨w, rfl⟩)
  obtain ⟨a⟩ := quotient_prod_linearEquiv (LinearMap.ker d')
  obtain ⟨b⟩ := quotient_prod_linearEquiv (LinearMap.ker e')
  refine (a.symm ≪≫ₗ (d'.quotKerEquivRange.prodCongr (.ofEq _ _ h1)) ≪≫ₗ .prodComm ℝ _ _ ≪≫ₗ
    (e'.quotKerEquivRange.prodCongr (.ofEq _ _ h2)).symm ≪≫ₗ b).finrank_eq

/-! ### Representations that are the sum of their weight parts -/

theorem iSup_weightPart_of_surjective {f : V →ₗ[ℝ] W} (hf : ∀ c v, f (ρ c v) = σ c (f v))
    (hs : Surjective f) (hρ : ⨆ k, weightPart ρ k = ⊤) : ⨆ k, weightPart σ k = ⊤ := by
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 hs, LinearMap.range_eq_map, ← hρ, Submodule.map_iSup]
  exact iSup_mono fun k => Submodule.map_le_iff_le_comap.2 fun v hv => map_mem_weightPart hf hv

theorem iSup_weightPart_of_injective {f : V →ₗ[ℝ] W} (hf : ∀ c v, f (ρ c v) = σ c (f v))
    (hi : Injective f) (hσ : ⨆ k, weightPart σ k = ⊤) : ⨆ k, weightPart ρ k = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨s, hs, h⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (f v)).1 (hσ.ge trivial)
  let q := σ.quotient (LinearMap.range f) (by
    rintro c _ ⟨v, rfl⟩
    exact ⟨ρ c v, hf c v⟩)
  have h1 : ∀ k ∈ s.support, (LinearMap.range f).mkQ (s k) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (iSupIndep_weightPart q) s.support
      (fun k => (LinearMap.range f).mkQ (s k))
      (fun k _ => map_mem_weightPart (ρ := σ) (fun _ _ => rfl) (hs k)) (by
        rw [← map_sum]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, h.symm⟩)
  have h2 (k : ℕ) : ∃ u, f u = s k := by
    by_cases hk : k ∈ s.support
    · exact (Submodule.Quotient.mk_eq_zero _).1 (h1 k hk)
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.1 hk]⟩
  choose u hu using h2
  have h3 : v = ∑ k ∈ s.support, u k := hi (by
    rw [map_sum, ← h]
    exact Finset.sum_congr rfl fun k _ => (hu k).symm)
  rw [h3]
  exact sum_mem fun k _ => Submodule.mem_iSup_of_mem k
    ((map_mem_weightPart_iff hf hi).1 (hu k ▸ hs k))

/-! ### Sums of representations -/

/-- The sum of finitely many representations of the circle. -/
@[simps]
def piRepresentation {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (ρ : ∀ i, Representation ℝ Circle (V i)) : Representation ℝ Circle (∀ i, V i) where
  toFun c := LinearMap.pi fun i => ρ i c ∘ₗ LinearMap.proj i
  map_one' := by ext; simp
  map_mul' c d := by ext; simp

section

variable {ι : Type*} {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
  (χ : ∀ i, Representation ℝ Circle (X i))

theorem mem_weightPart_pi {v : ∀ i, X i} :
    v ∈ weightPart (piRepresentation χ) k ↔ ∀ i, v i ∈ weightPart (χ i) k :=
  ⟨fun h i c => congrFun (h c) i, fun h c => funext fun i => h i c⟩

theorem iSup_weightPart_pi [Finite ι] (h : ∀ i, ⨆ k, weightPart (χ i) k = ⊤) :
    ⨆ k, weightPart (piRepresentation χ) k = ⊤ := by
  classical
  rw [eq_top_iff, ← LinearMap.iSup_range_single ℝ X]
  refine iSup_le fun i => ?_
  rw [LinearMap.range_eq_map, ← h i, Submodule.map_iSup]
  refine iSup_mono fun k => Submodule.map_le_iff_le_comap.2 fun v hv => ?_
  refine (mem_weightPart_pi χ).2 fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · rwa [LinearMap.single_apply, Pi.single_eq_same]
  · rw [LinearMap.single_apply, Pi.single_eq_of_ne hj]
    exact zero_mem _

theorem finrank_weightPart_pi [Fintype ι] [∀ i, FiniteDimensional ℝ (X i)] (k : ℕ) :
    finrank ℝ (weightPart (piRepresentation χ) k) = ∑ i, finrank ℝ (weightPart (χ i) k) := by
  let e : weightPart (piRepresentation χ) k ≃ₗ[ℝ] ∀ i, weightPart (χ i) k :=
    { toFun v i := ⟨v.1 i, (mem_weightPart_pi χ).1 v.2 i⟩
      invFun v := ⟨fun i => (v i).1, (mem_weightPart_pi χ).2 fun i => (v i).2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  rw [e.finrank_eq, finrank_pi_fintype]

end

theorem mem_weightPart_prod {v : V × W} :
    v ∈ weightPart (ρ.prod σ) k ↔ v.1 ∈ weightPart ρ k ∧ v.2 ∈ weightPart σ k :=
  ⟨fun h => ⟨fun c => congrArg Prod.fst (h c), fun c => congrArg Prod.snd (h c)⟩,
    fun h c => Prod.ext (h.1 c) (h.2 c)⟩

theorem iSup_weightPart_prod (hρ : ⨆ k, weightPart ρ k = ⊤) (hσ : ⨆ k, weightPart σ k = ⊤) :
    ⨆ k, weightPart (ρ.prod σ) k = ⊤ := by
  rw [eq_top_iff, ← LinearMap.sup_range_inl_inr, LinearMap.range_eq_map, LinearMap.range_eq_map,
    ← hρ, ← hσ, Submodule.map_iSup, Submodule.map_iSup]
  refine sup_le (iSup_mono fun k => ?_) (iSup_mono fun k => ?_)
  · exact Submodule.map_le_iff_le_comap.2 fun v hv => mem_weightPart_prod.2 ⟨hv, zero_mem _⟩
  · exact Submodule.map_le_iff_le_comap.2 fun v hv => mem_weightPart_prod.2 ⟨zero_mem _, hv⟩

theorem finrank_weightPart_prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (ρ : Representation ℝ Circle V) (σ : Representation ℝ Circle W) (k : ℕ) :
    finrank ℝ (weightPart (ρ.prod σ) k) =
      finrank ℝ (weightPart ρ k) + finrank ℝ (weightPart σ k) := by
  let e : weightPart (ρ.prod σ) k ≃ₗ[ℝ] weightPart ρ k × weightPart σ k :=
    { toFun v := (⟨v.1.1, (mem_weightPart_prod.1 v.2).1⟩, ⟨v.1.2, (mem_weightPart_prod.1 v.2).2⟩)
      invFun v := ⟨(v.1.1, v.2.1), mem_weightPart_prod.2 ⟨v.1.2, v.2.2⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  rw [e.finrank_eq, finrank_prod]

/-! ### The Euler class -/

variable {K : Type*} [Field K] (w : K)

theorem movingEuler_congr (L : V ≃ₗ[ℝ] W) (hL : ∀ c v, L (ρ c v) = σ c (L v)) :
    movingEuler ρ w = movingEuler σ w :=
  finprod_congr fun k => by rw [finrank_weightPart_congr L hL]

theorem hasFiniteMulSupport_movingEuler [FiniteDimensional ℝ V] (ρ : Representation ℝ Circle V) :
    HasFiniteMulSupport fun k : ℕ => ((k + 1) * w) ^ (finrank ℝ (weightPart ρ (k + 1)) / 2) := by
  refine (WellFoundedGT.finite_ne_bot_of_iSupIndep
    ((iSupIndep_weightPart ρ).comp (add_left_injective 1))).subset fun k hk h => hk ?_
  rw [comp_apply] at h
  change ((k + 1) * w) ^ (finrank ℝ (weightPart ρ (k + 1)) / 2) = 1
  rw [h, finrank_bot, Nat.zero_div, pow_zero]

theorem movingEuler_prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (ρ : Representation ℝ Circle V) (σ : Representation ℝ Circle W) :
    movingEuler (ρ.prod σ) w = movingEuler ρ w * movingEuler σ w := by
  refine (finprod_congr fun k => ?_).trans (finprod_mul_distrib
    (hasFiniteMulSupport_movingEuler w ρ) (hasFiniteMulSupport_movingEuler w σ))
  rw [finrank_weightPart_prod, ← pow_add,
    Nat.add_div_of_dvd_right (even_finrank_weightPart ρ k.succ_ne_zero).two_dvd]

theorem movingEuler_piRepresentation {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, FiniteDimensional ℝ (X i)]
    (χ : ∀ i, Representation ℝ Circle (X i)) :
    movingEuler (piRepresentation χ) w = ∏ i, movingEuler (χ i) w := by
  refine (finprod_congr fun k => ?_).trans (finprod_prod_comm Finset.univ
    (fun (k : ℕ) i => ((k + 1) * w) ^ (finrank ℝ (weightPart (χ i) (k + 1)) / 2))
    fun i _ => hasFiniteMulSupport_movingEuler w (χ i))
  rw [finrank_weightPart_pi, Finset.prod_pow_eq_pow_sum,
    Nat.sum_div fun i _ => (even_finrank_weightPart (χ i) k.succ_ne_zero).two_dvd]

/-- In an exact sequence of representations that are sums of weight parts the class of the middle
term is the product of the classes of the others. -/
theorem movingEuler_of_exact [FiniteDimensional ℝ V] {f : U →ₗ[ℝ] V} {g : V →ₗ[ℝ] W}
    (hf : ∀ c v, f (τ c v) = ρ c (f v)) (hg : ∀ c v, g (ρ c v) = σ c (g v)) (hi : Injective f)
    (hfg : Exact f g) (hs : Surjective g) (hρ : ⨆ k, weightPart ρ k = ⊤) :
    movingEuler ρ w = movingEuler τ w * movingEuler σ w := by
  have := FiniteDimensional.of_injective f hi
  have := Module.Finite.of_surjective g hs
  have h1 : Exact (LinearMap.inr ℝ U W ∘ₗ g) (f ∘ₗ LinearMap.fst ℝ U W) := fun v => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hs v.2
      exact ⟨u, Prod.ext (hi (h.trans (map_zero f).symm)).symm hu⟩
    · rintro ⟨u, rfl⟩
      exact map_zero f
  have h2 : Exact (f ∘ₗ LinearMap.fst ℝ U W) (LinearMap.inr ℝ U W ∘ₗ g) := fun v => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := (hfg v).1 (congrArg Prod.snd h)
      exact ⟨(u, 0), rfl⟩
    · rintro ⟨u, rfl⟩
      exact Prod.ext rfl ((hfg _).2 ⟨u.1, rfl⟩)
  rw [← movingEuler_prod]
  refine finprod_congr fun k => ?_
  rw [finrank_weightPart_of_exact (σ := τ.prod σ) (fun c v => ?_) (fun c v => hf c v.1) h1 h2 hρ
    (iSup_weightPart_prod (iSup_weightPart_of_injective hf hi hρ)
      (iSup_weightPart_of_surjective hg hs hρ))]
  exact Prod.ext (map_zero (τ c)).symm (hg c v)

/-- In an exact sequence of five representations the product of the Euler classes of the odd terms
is that of the even terms. -/
theorem movingEuler_of_exact_five {V₁ V₂ V₃ V₄ V₅ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup V₄] [Module ℝ V₄]
    [AddCommGroup V₅] [Module ℝ V₅] [FiniteDimensional ℝ V₂] [FiniteDimensional ℝ V₃]
    [FiniteDimensional ℝ V₄] {ρ₁ : Representation ℝ Circle V₁}
    {ρ₂ : Representation ℝ Circle V₂} {ρ₃ : Representation ℝ Circle V₃}
    {ρ₄ : Representation ℝ Circle V₄} {ρ₅ : Representation ℝ Circle V₅} {f₁ : V₁ →ₗ[ℝ] V₂}
    {f₂ : V₂ →ₗ[ℝ] V₃} {f₃ : V₃ →ₗ[ℝ] V₄} {f₄ : V₄ →ₗ[ℝ] V₅}
    (h₁ : ∀ c v, f₁ (ρ₁ c v) = ρ₂ c (f₁ v)) (h₂ : ∀ c v, f₂ (ρ₂ c v) = ρ₃ c (f₂ v))
    (h₃ : ∀ c v, f₃ (ρ₃ c v) = ρ₄ c (f₃ v)) (h₄ : ∀ c v, f₄ (ρ₄ c v) = ρ₅ c (f₄ v))
    (hi : Injective f₁) (h₁₂ : Exact f₁ f₂) (h₂₃ : Exact f₂ f₃) (h₃₄ : Exact f₃ f₄)
    (hs : Surjective f₄) (hρ₂ : ⨆ k, weightPart ρ₂ k = ⊤) (hρ₃ : ⨆ k, weightPart ρ₃ k = ⊤)
    (hρ₄ : ⨆ k, weightPart ρ₄ k = ⊤) :
    movingEuler ρ₁ w * movingEuler ρ₃ w * movingEuler ρ₅ w =
      movingEuler ρ₂ w * movingEuler ρ₄ w := by
  have := FiniteDimensional.of_injective f₁ hi
  have := Module.Finite.of_surjective f₄ hs
  rw [← movingEuler_prod, ← movingEuler_prod, ← movingEuler_prod]
  have h₁' : Exact ((f₁.prodMap f₃) ∘ₗ LinearMap.fst ℝ (V₁ × V₃) V₅)
      ((LinearMap.inr ℝ V₁ V₃ ∘ₗ f₂).prodMap f₄) := fun y => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := (h₁₂ y.1).1 (congrArg (fun x => x.1.2) h)
      obtain ⟨b, hb⟩ := (h₃₄ y.2).1 (congrArg Prod.snd h)
      exact ⟨((a, b), 0), Prod.ext ha hb⟩
    · rintro ⟨x, rfl⟩
      exact Prod.ext (Prod.ext rfl ((h₁₂ _).2 ⟨_, rfl⟩)) ((h₃₄ _).2 ⟨_, rfl⟩)
  have h₂' : Exact ((LinearMap.inr ℝ V₁ V₃ ∘ₗ f₂).prodMap f₄)
      ((f₁.prodMap f₃) ∘ₗ LinearMap.fst ℝ (V₁ × V₃) V₅) := fun x => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := (h₂₃ x.1.2).1 (congrArg Prod.snd h)
      obtain ⟨b, hb⟩ := hs x.2
      exact ⟨(a, b), Prod.ext (Prod.ext (hi ((congrArg Prod.fst h).trans (map_zero f₁).symm)).symm
        ha) hb⟩
    · rintro ⟨y, rfl⟩
      exact Prod.ext (map_zero f₁) ((h₂₃ _).2 ⟨_, rfl⟩)
  exact finprod_congr fun k => by
    rw [finrank_weightPart_of_exact (fun c x => Prod.ext (h₁ c x.1.1) (h₃ c x.1.2))
      (fun c y => Prod.ext (Prod.ext (map_zero (ρ₁ c)).symm (h₂ c y.1)) (h₄ c y.2)) h₁' h₂'
      (iSup_weightPart_prod (iSup_weightPart_prod (iSup_weightPart_of_injective h₁ hi hρ₂) hρ₃)
        (iSup_weightPart_of_surjective h₄ hs hρ₄)) (iSup_weightPart_prod hρ₂ hρ₄)]

theorem movingEuler_ne_zero [CharZero K] (ρ : Representation ℝ Circle V) {w : K} (hw : w ≠ 0) :
    movingEuler ρ w ≠ 0 :=
  finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun k => pow_ne_zero _
    (mul_ne_zero (Nat.cast_add_one_ne_zero k) hw)

/-- A representation on which the circle acts trivially has no moving part. -/
theorem movingEuler_eq_one (hρ : ∀ c v, ρ c v = v) : movingEuler ρ w = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun k => ?_
  have h : weightPart ρ (k + 1) = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv =>
    Submodule.disjoint_def.1 ((iSupIndep_weightPart ρ).pairwiseDisjoint k.succ_ne_zero) v hv
      fun c => by rw [hρ, hρ, pow_zero, Complex.one_re, mul_one, two_smul]
  rw [h, finrank_bot, Nat.zero_div, pow_zero]

theorem weightPart_comp_pow (ρ : Representation ℝ Circle V) {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    weightPart (ρ.comp (powMonoidHom N) : Representation ℝ Circle V) (N * k) = weightPart ρ k := by
  ext v
  refine ⟨fun hv c => ?_, fun hv c => ?_⟩
  · have h : Circle.exp (Complex.arg c / N) ^ N = c := by
      rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN), Circle.exp_arg]
    have h1 := hv (Circle.exp (Complex.arg c / N))
    rwa [pow_mul, ← Circle.coe_pow, h, MonoidHom.comp_apply, MonoidHom.comp_apply,
      powMonoidHom_apply, powMonoidHom_apply, inv_pow, h] at h1
  · rw [pow_mul, ← Circle.coe_pow, ← hv, MonoidHom.comp_apply, MonoidHom.comp_apply,
      powMonoidHom_apply, powMonoidHom_apply, inv_pow]

theorem weightPart_comp_pow_eq_bot (ρ : Representation ℝ Circle V) {N : ℕ} (hN : N ≠ 0)
    (hk : ¬ N ∣ k) :
    weightPart (ρ.comp (powMonoidHom N) : Representation ℝ Circle V) k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have h : Circle.exp (2 * Real.pi / N) ^ N = 1 := by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN), Circle.exp_two_pi]
  have h1 := hv (Circle.exp (2 * Real.pi / N))
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, powMonoidHom_apply, powMonoidHom_apply, inv_pow,
    h, inv_one, map_one, re_exp_pow, Module.End.one_apply, ← two_smul ℝ v, ← sub_eq_zero,
    ← sub_smul] at h1
  refine (smul_eq_zero.1 h1).resolve_left fun h2 => hk ?_
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 (by linarith : Real.cos (k * (2 * Real.pi / N)) = 1)
  have h3 : (n : ℝ) * N = k := by
    have := Real.pi_ne_zero
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp at hn
    linarith
  exact Int.natCast_dvd_natCast.1 ⟨n, by rw [mul_comm]; exact_mod_cast h3.symm⟩

theorem iSup_weightPart_comp_pow {N : ℕ} (hN : N ≠ 0) (hρ : ⨆ k, weightPart ρ k = ⊤) :
    ⨆ k, weightPart (ρ.comp (powMonoidHom N) : Representation ℝ Circle V) k = ⊤ := by
  rw [eq_top_iff, ← hρ]
  exact iSup_le fun k => (weightPart_comp_pow ρ hN k).ge.trans (le_iSup _ (N * k))

/-- If the circle acts through its `N`-fold cover, the weights are multiplied by `N`. -/
theorem movingEuler_comp_pow (ρ : Representation ℝ Circle V) {N : ℕ} (hN : N ≠ 0) :
    movingEuler (ρ.comp (powMonoidHom N) : Representation ℝ Circle V) w =
      movingEuler ρ (N * w) := by
  have hg (m : ℕ) : N * m + (N - 1) + 1 = N * (m + 1) := by
    rw [add_assoc, Nat.sub_add_cancel (Nat.pos_of_ne_zero hN), mul_add_one]
  have hi : Injective fun m => N * m + (N - 1) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hN) (Nat.add_right_cancel h)
  rw [movingEuler, ← finprod_mem_univ, ← finprod_mem_inter_mulSupport_eq' _ (range _) univ
    fun k hk => ?_, finprod_mem_range hi]
  · refine finprod_congr fun m => ?_
    rw [hg, weightPart_comp_pow ρ hN]
    congr 1
    have := congrArg (Nat.cast (R := K)) (hg m)
    push_cast at this ⊢
    rw [this]
    ring
  · obtain ⟨m, hm⟩ : N ∣ k + 1 := by
      by_contra h
      refine hk ?_
      change ((k + 1) * w) ^ (finrank ℝ (weightPart _ (k + 1)) / 2) = 1
      rw [weightPart_comp_pow_eq_bot ρ hN h, finrank_bot, Nat.zero_div, pow_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h => by simp [h] at hm
    exact iff_of_true ⟨m, Nat.add_right_cancel ((hg m).trans hm.symm)⟩ trivial

/-! ### Characters -/

/-- The circle acting on `ℂ` with weight `n`. -/
@[simps]
def character (n : ℤ) : Representation ℝ Circle ℂ where
  toFun c := LinearMap.mulLeft ℝ ((c : ℂ) ^ n)
  map_one' := by ext; simp
  map_mul' c d := by ext; simp [mul_zpow]

theorem weightPart_character (n : ℤ) : weightPart (character n) n.natAbs = ⊤ := by
  refine eq_top_iff.2 fun z _ c => ?_
  have h : ((c : ℂ) ^ n).re = ((c : ℂ) ^ n.natAbs).re := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, Int.natAbs_natCast]
    · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← Circle.coe_pow,
        ← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.conj_re]
  rw [character_apply, character_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    ← add_mul, Circle.coe_inv, inv_zpow, ← h, ← Circle.coe_zpow, ← Circle.coe_inv,
    Circle.coe_inv_eq_conj, Complex.add_conj, Complex.real_smul]

theorem weightPart_character_of_ne {n : ℤ} (hk : k ≠ n.natAbs) : weightPart (character n) k = ⊥ := by
  have h := (iSupIndep_weightPart (character n)).pairwiseDisjoint hk
  rwa [onFun, weightPart_character, disjoint_top] at h

theorem movingEuler_character (n : ℤ) :
    movingEuler (character n) w = if n = 0 then 1 else n.natAbs * w := by
  split_ifs with h
  · exact movingEuler_eq_one w fun c v => by simp [h]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 h)
    have h1 := weightPart_character n
    rw [hm] at h1 ⊢
    rw [movingEuler, finprod_eq_single _ m fun k hk => ?_, h1, finrank_top,
      Complex.finrank_real_complex, Nat.div_self two_pos, pow_one, Nat.cast_succ]
    rw [weightPart_character_of_ne (by rw [hm]; exact (add_left_injective 1).ne hk), finrank_bot,
      Nat.zero_div, pow_zero]

variable {J : Type*} {n : J → ℤ}

/-- A representation in a finite sum of characters is the sum of its weight parts. -/
theorem iSup_weightPart_of_characters [Finite J] {L : V →ₗ[ℝ] (J → ℂ)} (hi : Injective L)
    (hL : ∀ (c : Circle) v j, L (ρ c v) j = (c : ℂ) ^ n j * L v j) :
    ⨆ k, weightPart ρ k = ⊤ :=
  iSup_weightPart_of_injective (σ := piRepresentation fun j => character (n j))
    (fun c v => funext fun j => hL c v j) hi <| iSup_weightPart_pi _ fun j =>
      eq_top_iff.2 ((weightPart_character (n j)).ge.trans (le_iSup _ _))

/-- The Euler class of a sum of characters and of a part on which the circle acts trivially. -/
theorem movingEuler_of_characters [Fintype J] [FiniteDimensional ℝ W] (L : V ≃ₗ[ℝ] (J → ℂ) × W)
    (h1 : ∀ (c : Circle) v j, (L (ρ c v)).1 j = (c : ℂ) ^ n j * (L v).1 j)
    (h2 : ∀ c v, (L (ρ c v)).2 = (L v).2) :
    movingEuler ρ w = ∏ j with n j ≠ 0, (n j).natAbs * w := by
  rw [movingEuler_congr w (σ := (piRepresentation fun j => character (n j)).prod 1) L
    fun c v => Prod.ext (funext fun j => h1 c v j) (h2 c v), movingEuler_prod,
    movingEuler_piRepresentation, movingEuler_eq_one w fun _ _ => rfl, mul_one, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [movingEuler_character, ite_not]

/-- The Euler class of a sum of characters is the product of the weights that are not zero. -/
theorem movingEuler_pi [Fintype J] (L : V ≃ₗ[ℝ] (J → ℂ))
    (hL : ∀ (c : Circle) v j, L (ρ c v) j = (c : ℂ) ^ n j * L v j) :
    movingEuler ρ w = ∏ j with n j ≠ 0, (n j).natAbs * w :=
  movingEuler_of_characters w (L ≪≫ₗ (LinearEquiv.prodUnique (M₂ := Unit)).symm) hL fun _ _ => rfl

end GromovWitten.TorusKnotBrane
