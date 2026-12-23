/-
The blow-down of the total space for the functions that differ by a phase.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BigonPlace
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCoordinate
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalBlowDown

/-!
# The blow-down for multiples of the function of the poles

The discs with one pole are counted for a multiple `c • f` of the function whose zeros are the
poles.  The blow-down of the total space for `f` is one for `c • f`, with another second coordinate,
and the residue and the place of the pole are measured by functions on the whole part of the total
space where `f` is defined.

## Main definitions and results

* `SeidelSmith.BlowDown.constSMul`: the blow-down for a multiple of the function.
* `SymplecticKhovanov.IsFirstRow.exists_blowDown_smul`: the blow-down of the total space.
* `SymplecticKhovanov.IsPoleTarget.isNumerator_one_totalSpace`,
  `SymplecticKhovanov.IsPoleTarget.isNumerator_bigonPlace`: the residue and the place.
-/

open Function HeegaardFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeidelSmith

section Multiples

variable {d : ℕ} {X F : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {O U : Set X} {f p : X → ℂ} {e : X} {c : ℂ}

/-- A blow-down for a multiple of the function. -/
def BlowDown.constSMul (B : BlowDown J O f e F) (hc : c ≠ 0) : BlowDown J O (c • f) e F where
  __ := B
  snd := c⁻¹ • B.snd
  vector := c • B.vector
  slope := c⁻¹ • B.slope
  fst_vector := by rw [map_smul, B.fst_vector, smul_zero]
  snd_vector := by
    rw [smul_apply, map_smul, B.snd_vector, smul_smul, inv_mul_cancel₀ hc, one_smul]
  contMDiffOn_inverse := B.contMDiffOn_inverse.mono fun y hy => ⟨hy.1, by simpa [hc] using hy.2⟩
  inverse_mem y hy hy0 := B.inverse_mem y hy (by simpa [hc] using hy0)
  inverse_toFun x hx hx0 := B.inverse_toFun x hx (by simpa [hc] using hx0)
  mem_of_snd_ne_zero x hx hx0 := B.mem_of_snd_ne_zero x hx (by simpa [hc] using hx0)
  mul_snd x hx := by
    rw [← B.mul_snd x hx]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
    field_simp
  contMDiffOn_slope := (ContinuousLinearMap.mul ℝ ℂ c⁻¹).contMDiff.comp_contMDiffOn
    B.contMDiffOn_slope
  snd_eq x hx := by
    rw [smul_apply, B.snd_eq x hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  bijective := by
    convert B.bijective using 4 with x
    rw [smul_apply, Pi.smul_apply, ← smul_sub, smul_smul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ hc, one_mul]

/-- The quotient by a multiple of the function is a submersion, too. -/
theorem IsNumerator.const_smul (hp : IsNumerator J O f U p) (hc : c ≠ 0) :
    IsNumerator J O (c • f) U p where
  toIsHolomorphicFunction := hp.toIsHolomorphicFunction
  surjective_div x hx h0 := by
    have hs := hp.surjective_div x hx fun h => h0 (by rw [Pi.smul_apply, h, smul_zero])
    have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun x => p x / f x) x := by
      by_contra h
      obtain ⟨v, hv⟩ := hs 1
      rw [derivAt, mfderiv_zero_of_not_mdifferentiableAt h] at hv
      exact zero_ne_one (α := ℂ) hv
    have h1 := ((ContinuousLinearMap.mul ℝ ℂ c⁻¹).hasMFDerivAt (x := p x / f x)).comp x
      hd.hasMFDerivAt
    have h2 : (fun x => p x / (c • f) x) = ContinuousLinearMap.mul ℝ ℂ c⁻¹ ∘ fun x => p x / f x :=
      funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, comp_apply, ContinuousLinearMap.mul_apply']
        rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
    intro z
    obtain ⟨v, hv⟩ := hs (c * z)
    refine ⟨v, ?_⟩
    rw [h2]
    refine (congrArg (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] ℂ => L v) h1.mfderiv).trans ?_
    exact (congrArg (c⁻¹ * ·) hv).trans (inv_mul_cancel_left₀ hc z)

/-- The numerator `1` belongs to every structure. -/
theorem IsNumerator.one_of (hp : IsNumerator J' O f univ 1) : IsNumerator J O f univ 1 where
  isOpen := isOpen_univ
  contMDiffOn := contMDiffOn_const
  holomorphic s _ x _ v := by
    have h : derivAt (E := Fin d → ℂ) (1 : X → ℂ) x = 0 := mfderiv_const
    rw [h, zero_apply, zero_apply, mul_zero]
  surjective_div := hp.surjective_div

end Multiples

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {O : Set X} {O' : Set (X × PlanePair)} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}

/-- The place of a pole over the bigon is independent of the functions of the fibre. -/
theorem IsSheared.isNumerator_bigonPlace (hA : IsSheared J O' A)
    (hf : ∀ x ∈ O, MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f x) (c : ℂ) :
    IsNumerator A (Prod.fst ⁻¹' O) (f ∘ Prod.fst) {p | p.2.2 ∈ bigonDomain}
      fun p => bigonPlace p - c := by
  have hd : ∀ p : X × PlanePair, p.2.2 ∈ bigonDomain →
      MDifferentiableAt 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) bigonPlace p := fun p hp =>
    (contMDiffOn_bigonPlace.contMDiffAt ((isOpen_bigonDomain.preimage
      (continuous_snd.comp continuous_snd)).mem_nhds hp)).mdifferentiableAt (by simp)
  have hc : ∀ p : X × PlanePair, p.2.2 ∈ bigonDomain →
      derivAt (E := Fin (d + (1 + 1)) → ℂ) (fun p => bigonPlace p - c) p = derivAt bigonPlace p :=
    fun p hp => (((hd p hp).hasMFDerivAt.sub (hasMFDerivAt_const (c := c) (x := p))).mfderiv).trans
      (sub_zero _)
  refine ⟨⟨isOpen_bigonDomain.preimage (continuous_snd.comp continuous_snd),
    contMDiffOn_bigonPlace.sub contMDiffOn_const, fun s hs p hp v => ?_⟩, fun p hp h0 z => ?_⟩
  · obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (1 + 1)).surjective v
    obtain ⟨⟨t₁, t₂⟩, rfl⟩ := (joinEquiv 1 1).surjective t
    obtain ⟨w, -, h⟩ := exists_derivAt_bigonPlace (d := d) hp
    obtain ⟨b, hb⟩ := hA.exists_shear s hs p
    rw [hc p hp, hb]
    refine (congrArg (derivAt bigonPlace p) (shearedMap_joinEquiv _ b a _)).trans ?_
    rw [← joinEquiv_smul]
    refine (h _ (Complex.I • t₁) (Complex.I • t₂)).trans ?_
    refine Eq.trans ?_ (congrArg (Complex.I * ·) (h a t₁ t₂)).symm
    exact mul_left_comm _ _ _
  · obtain ⟨w, hw, h⟩ := exists_derivAt_bigonPlace (d := d) hp.2
    have h1 := hf p.1 hp.1
    have h2 : derivAt (f ∘ Prod.fst) p (joinEquiv d (1 + 1) (0, joinEquiv 1 1
        (0, fun _ => w⁻¹ * (f p.1 * z)))) = 0 :=
      (derivAt_comp_fst _ _ h1).trans (map_zero (derivAt f p.1))
    refine ⟨joinEquiv d (1 + 1) (0, joinEquiv 1 1 (0, fun _ => w⁻¹ * (f p.1 * z))),
      (derivAt_div (p := fun p => bigonPlace p - c) ((hd p hp.2).sub mdifferentiableAt_const)
        (h1.comp p (hasMFDerivAt_joinFst (n := 1 + 1) p).mdifferentiableAt) h0 _).trans ?_⟩
    rw [hc p hp.2, h2, h, mul_zero, sub_zero, mul_inv_cancel_left₀ hw]
    exact inv_mul_cancel_left₀ h0 z

end SeidelSmith

namespace SymplecticKhovanov

open EmbeddedKahler FurtherProofs.SeidelSmith SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {n N : ℕ} {M P X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
  (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {c : ℂ} (hc : c ≠ 0)

include h in
/-- The poles have coordinates. -/
theorem IsPoleTarget.compl_range_subset_range : (range j)ᶜ ⊆ range i := fun x hx =>
  (h.range_union_range.ge (mem_univ x)).resolve_left hx

include h hn hY hZ hf hc in
/-- The poles are the zeros of the function on the whole part of the total space where it is
defined. -/
theorem IsPoleTarget.mem_and_eq_zero_iff_totalSpace {K : Set M}
    (x : (X × (Fin N → ℂ)) × PlanePair) :
    x ∈ Prod.fst ⁻¹' (Prod.fst ⁻¹' range i) ∧ ((c • f) ∘ Prod.fst) x = 0 ↔
      x ∈ Prod.fst ⁻¹' {p : X × (Fin N → ℂ) | p.1 ∈ range i \ j '' K} ∧
        ((c • f) ∘ Prod.fst) x = 0 := by
  subst hf
  have key : ∀ {O : Set X}, O ⊆ range i → (range j)ᶜ ⊆ O → (x.1.1 ∈ O ∧
      c * extend i (fun z => poleFunction n (κ z)) 0 x.1.1 = 0 ↔ x.1.1 ∉ range j) := fun hi hj => by
    rw [mul_eq_zero, or_iff_right hc]
    exact h.mem_and_eq_zero_iff hn hY hZ hi hj x.1.1
  exact (key subset_rfl h.compl_range_subset_range).trans (key sdiff_subset fun x hx =>
    ⟨h.compl_range_subset_range hx, fun hx' => hx (image_subset_range j K hx')⟩).symm

variable (hκ : IsKahlerEmbedding (d := 2 * n) κ)

include h hn hY hZ hf hκ in
/-- The function of the poles on the product of the target with some planes. -/
theorem IsPoleTarget.isPoleFunction_planes :
    IsPoleFunction (complexStructurePath (d := 2 * n + N) _) (Prod.fst ⁻¹' range i) f := by
  subst hf
  exact (h.isPoleFunction hn hκ hY hZ (J := complexStructurePath (d := 2 * n) X)
    h.isLocalDiffeomorph.isOpen_range subset_rfl h.compl_range_subset_range
      fun _ _ _ _ => rfl).comp_fst (B := Fin N → ℂ)
        fun _ _ _ _ v => congrArg Prod.fst (joinEquiv_symm_smul Complex.I v)

include h hn hY hZ hf hc hκ in
/-- **The residue of a pole** is measured on the whole part of the total space where the function of
the poles is defined. -/
theorem IsPoleTarget.isNumerator_one_totalSpace
    (A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)) :
    IsNumerator A (Prod.fst ⁻¹' (Prod.fst ⁻¹' range i)) ((c • f) ∘ Prod.fst) univ 1 :=
  (((h.isPoleFunction_planes hn hY hZ hf hκ).comp_fst (B := PlanePair)
    (A := complexStructurePath (d := 2 * n + N + (1 + 1)) _) fun _ _ _ _ v =>
      congrArg Prod.fst (joinEquiv_symm_smul Complex.I v)).isNumerator_one.one_of).const_smul hc

variable [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X]

include h hn hY hZ hf hc hκ in
/-- **The place of a pole** is measured on the whole part of the total space where the function of
the poles is defined. -/
theorem IsPoleTarget.isNumerator_bigonPlace
    {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (X × (Fin N → ℂ))}
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsSheared J O A) (w : ℂ) :
    IsNumerator A (Prod.fst ⁻¹' (Prod.fst ⁻¹' range i)) ((c • f) ∘ Prod.fst)
      {p | p.2.2 ∈ bigonDomain} fun p => bigonPlace p - w := by
  have h1 := h.isPoleFunction_planes hn hY hZ hf hκ
  exact (hA.isNumerator_bigonPlace (fun x hx => (h1.contMDiffOn.contMDiffAt
    (h1.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) w).const_smul hc

/-- **The first row blows the total space down** for every multiple of the function of the poles. -/
theorem IsFirstRow.exists_blowDown_smul [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] {r : X → Fin 2 → Fin n → ℂ}
    (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ) (hn : n ≠ 0)
    {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
    (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {c : ℂ} (hc : c ≠ 0)
    {e : (X × (Fin N → ℂ)) × PlanePair} {x : M} (hxe : j x = e.1.1) (hx : rowResultant (ι x) = 0)
    (hx' : derivAt (E := Fin (2 * n) → ℂ) (fun x => rowResultant (ι x)) x ≠ 0) {U : Set PlanePair}
    (hU : U ∈ 𝓝 e.2)
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    {S : Set ℝ} (hA : ∀ s ∈ S, ∀ q, q.2 ∈ U → ∀ v : Fin (2 * n + N + (1 + 1)) → ℂ,
      derivAt (withPlanes N r) q (A s q v) = Complex.I • derivAt (withPlanes N r) q v) :
    ∃ B : BlowDown A (Prod.fst ⁻¹' (Prod.fst ⁻¹' range i)) ((c • f) ∘ Prod.fst) e
        (((Fin 2 → Fin n → ℂ) × (Fin N → ℂ)) × (Fin 1 → ℂ) × (Fin 1 → ℂ)),
      B.times = S ∧ (∀ q, B.fst (B.toFun q) = coeffResultant (r q.1.1)) ∧
        ∃ V ∈ 𝓝 (withPlanes N r e), withPlanes N r ⁻¹' V ⊆ B.source := by
  subst hf
  obtain ⟨B, hB, hB', hB''⟩ := hr.exists_blowDown h hι hκ hn hμ hY hZ hxe hx hx' hU hA
  exact ⟨B.constSMul hc, hB, hB', hB''⟩

end SymplecticKhovanov
