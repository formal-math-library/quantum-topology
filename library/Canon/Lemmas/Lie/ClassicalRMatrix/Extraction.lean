import Canon.Lemmas.Lie.ClassicalRMatrix.TripleOperator

/-!
# The triple of an operator in standard position

An operator in standard position that satisfies the Cayley equations is the operator of a
Belavin-Drinfeld triple and adapted root vectors: its pairs on positive root vectors relate roots,
related simple roots are the bijection, and the pairs are the graph of the isomorphism of the
triple.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsStandard.exists_isTripleOperator`: the triple and the vectors.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g] {base : (rootSystem H).Base} {f : Module.End K g}

omit [CharZero K] [IsKilling K g] [IsTriangularizable K H g] in
/-- Roots with a common nonzero root vector are equal. -/
theorem eq_of_mem_rootSpace {α β : H.root} {x : g} (hα : x ∈ rootSpace H α.1)
    (hβ : x ∈ rootSpace H β.1) (hx : x ≠ 0) : α = β := by
  by_contra hne
  refine hx ?_
  have hdisj := LieModule.disjoint_genWeightSpace K H g (χ₁ := ⇑α.1) (χ₂ := ⇑β.1)
    (fun h ↦ hne (Subtype.ext (DFunLike.coe_injective h)))
  have hmem : x ∈ rootSpace H α.1 ⊓ rootSpace H β.1 := ⟨hα, hβ⟩
  rw [disjoint_iff.mp hdisj] at hmem
  exact hmem

omit [CharZero K] [IsKilling K g] in
/-- Root vectors with a nonzero product have opposite roots. -/
theorem eq_neg_of_killingForm_ne_zero {χ ψ : H → K} {x y : g} (hx : x ∈ rootSpace H χ)
    (hy : y ∈ rootSpace H ψ) (h : killingForm K g x y ≠ 0) : ψ = -χ :=
  eq_neg_of_add_eq_zero_right (by_contra fun hne ↦
    h (killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H hx hy hne))

/-- The negatives of the roots of `(-k)`. -/
theorem coe_neg_root (k : H.root) :
    letI := (rootSystem H).indexNeg
    ((-k : H.root).1 : H → K) = -(k.1 : H → K) :=
  congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg k)

namespace IsStandard

theorem isUnipotentOn (hstd : IsStandard base f) : IsUnipotentOn f {k | base.IsPos k} where
  map_mem := hstd.map_pos
  map_cartan := hstd.map_cartan
  le := hstd.pos_le
  root_add_mem hi hj h := RootPairing.Base.IsPos.add hi hj (DFunLike.coe_injective h)
  root_add_ne_zero {i j} hi hj h := by
    let := (rootSystem H).indexNeg
    have : j = -i := (rootSystem H).root.injective (DFunLike.coe_injective
      ((eq_neg_of_add_eq_zero_right h).trans (coe_neg_root i).symm))
    exact (RootPairing.Base.IsPos.neg_iff_not base i).mp (this ▸ hj) hi

theorem isUnipotentOn_one_sub (hstd : IsStandard base f) :
    IsUnipotentOn (1 - f) {k | ¬ base.IsPos k} where
  map_mem x hx := by
    rw [LinearMap.sub_apply, Module.End.one_apply]
    exact sub_mem hx (hstd.map_neg x hx)
  map_cartan x hx := by
    rw [LinearMap.sub_apply, Module.End.one_apply]
    exact sub_mem hx (hstd.map_cartan x hx)
  le := by
    rw [IsCayley.maxGenEigenspace_one_sub, sub_self]
    exact hstd.neg_le
  root_add_mem {i j k} hi hj h := by
    let := (rootSystem H).indexNeg
    refine (RootPairing.Base.IsPos.neg_iff_not base k).mp (RootPairing.Base.IsPos.add
      ((RootPairing.Base.IsPos.neg_iff_not base i).mpr hi)
      ((RootPairing.Base.IsPos.neg_iff_not base j).mpr hj) (DFunLike.coe_injective ?_))
    change ((-k : H.root).1 : H → K) = ((-i : H.root).1 : H → K) + (-j : H.root).1
    rw [coe_neg_root, coe_neg_root, coe_neg_root, h, neg_add]
  root_add_ne_zero {i j} hi hj h := by
    let := (rootSystem H).indexNeg
    have : j = -i := (rootSystem H).root.injective (DFunLike.coe_injective
      ((eq_neg_of_add_eq_zero_right h).trans (coe_neg_root i).symm))
    exact hj (this ▸ (RootPairing.Base.IsPos.neg_iff_not base i).mpr hi)

end IsStandard

/-- Two positive roots are related when nonzero root vectors of them form a pair. -/
def IsRelated (base : (rootSystem H).Base) (f : Module.End K g) (α β : H.root) : Prop :=
  base.IsPos α ∧ base.IsPos β ∧
    ∃ u ∈ rootSpace H α.1, ∃ v ∈ rootSpace H β.1, u ≠ 0 ∧ v ≠ 0 ∧ IsPair f u v

namespace IsStandard

variable (hstd : IsStandard base f) (hf : IsCayley (killingForm K g) f)
include hstd hf

/-- A positive root vector is paired with zero, or its root is related. -/
theorem pair_zero_or {α : H.root} (hα : base.IsPos α) {u : g} (hu : u ∈ rootSpace H α.1)
    (hu0 : u ≠ 0) : IsPair f u 0 ∨ ∃ β, ∃ v ∈ rootSpace H β.1,
      v ≠ 0 ∧ IsPair f u v ∧ IsRelated base f α β := by
  obtain ⟨v, hv, h⟩ := hstd.isUnipotentOn.exists_pair (rootSpace_le_rootsSpan hα hu)
  by_cases hv0 : v = 0
  · exact Or.inl (hv0 ▸ h)
  · obtain ⟨β, hβ, hvβ, -⟩ := hstd.isUnipotentOn.exists_root hf hu hv h hv0
    exact Or.inr ⟨β, v, hvβ, hv0, h, hα, hβ, u, hu, v, hvβ, hu0, hv0, h⟩

/-- Related roots: the pair in the Cartan subalgebra. -/
theorem cartan_pair {α β : H.root} (h : IsRelated base f α β) :
    IsPair f ((cartanEquivDual H).symm ((rootSystem H).root α) : g)
      ((cartanEquivDual H).symm ((rootSystem H).root β) : g) := by
  obtain ⟨-, hβ, u, hu, v, hv, -, hv0, h⟩ := h
  obtain ⟨β', -, hvβ', hp⟩ :=
    hstd.isUnipotentOn.exists_root hf hu (rootSpace_le_rootsSpan hβ hv) h hv0
  rwa [eq_of_mem_rootSpace hv hvβ' hv0]

theorem related_left_unique {α α' β : H.root} (h : IsRelated base f α β)
    (h' : IsRelated base f α' β) : α = α' :=
  IsUnipotentOn.left_unique hf (hstd.cartan_pair hf h) (hstd.cartan_pair hf h')

omit hf in
theorem related_right_unique {α β β' : H.root} (h : IsRelated base f α β)
    (h' : IsRelated base f α β') : β = β' := by
  obtain ⟨-, hβ, u, hu, v, hv, hu0, hv0, h⟩ := h
  obtain ⟨-, hβ', u', hu', v', hv', hu'0, hv'0, h'⟩ := h'
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root α) hu hu0 hu'
  have : c • v = v' := hstd.isUnipotentOn.pair_unique
    (Submodule.smul_mem _ c (rootSpace_le_rootsSpan hβ hv)) (rootSpace_le_rootsSpan hβ' hv')
    (h.smul c) h'
  exact eq_of_mem_rootSpace (this ▸ Submodule.smul_mem _ c hv) hv' hv'0

/-- A relation of a sum splits. -/
theorem related_split {i j k l : H.root} (hi : base.IsPos i) (hj : base.IsPos j)
    (hk : (k.1 : H → K) = i.1 + j.1) (h : IsRelated base f k l) :
    ∃ i' j', IsRelated base f i i' ∧ IsRelated base f j j' ∧
      (l.1 : H → K) = i'.1 + j'.1 := by
  obtain ⟨hkpos, hl, u, hu, v, hv, hu0, hv0, h⟩ := h
  obtain ⟨a, ha, b, hb, hab⟩ := exists_lie_ne_zero_of_add (H.isNonZero_coe_root i) (β := j.1) hk
  have ha0 : a ≠ 0 := fun e ↦ hab (by rw [e, zero_lie])
  have hb0 : b ≠ 0 := fun e ↦ hab (by rw [e, lie_zero])
  have hmem : ⁅a, b⁆ ∈ rootSpace H k.1 := by
    rw [hk]; exact lie_mem_genWeightSpace_of_mem_genWeightSpace ha hb
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) hmem hab hu
  have hc : c ≠ 0 := fun e ↦ hu0 (by rw [e, zero_smul])
  have hzero : ∀ w ∈ rootsSpan {k | base.IsPos k}, IsPair f ⁅a, b⁆ w → w ≠ 0 := by
    intro w hw hp hw0
    refine hv0 (hstd.isUnipotentOn.pair_unique (rootSpace_le_rootsSpan hl hv)
      (Submodule.zero_mem _) h ?_)
    simpa [hw0] using hp.smul c
  rcases hstd.pair_zero_or hf hi ha ha0 with hp | ⟨i', v₁, hv₁, hv₁0, hp₁, hR₁⟩
  · obtain ⟨w, -, hq⟩ := hstd.isUnipotentOn.exists_pair (rootSpace_le_rootsSpan hj hb)
    exact absurd rfl (hzero 0 (Submodule.zero_mem _) (by simpa using IsPair.lie hf hp hq))
  rcases hstd.pair_zero_or hf hj hb hb0 with hq | ⟨j', v₂, hv₂, hv₂0, hp₂, hR₂⟩
  · exact absurd rfl (hzero 0 (Submodule.zero_mem _) (by simpa using IsPair.lie hf hp₁ hq))
  refine ⟨i', j', hR₁, hR₂, ?_⟩
  have heq : v = c • ⁅v₁, v₂⁆ := hstd.isUnipotentOn.pair_unique (rootSpace_le_rootsSpan hl hv)
    (Submodule.smul_mem _ c (hstd.isUnipotentOn.lie_mem (rootSpace_le_rootsSpan hR₁.2.1 hv₁)
      (rootSpace_le_rootsSpan hR₂.2.1 hv₂))) h ((IsPair.lie hf hp₁ hp₂).smul c)
  by_contra hne
  refine hv0 ?_
  have hdisj := LieModule.disjoint_genWeightSpace K H g hne
  have hmem' : v ∈ rootSpace H l.1 ⊓ rootSpace H ((i'.1 : H → K) + j'.1) :=
    ⟨hv, heq ▸ Submodule.smul_mem _ c (lie_mem_genWeightSpace_of_mem_genWeightSpace hv₁ hv₂)⟩
  rw [disjoint_iff.mp hdisj] at hmem'
  exact hmem'

/-- The opposite vectors of related roots form a pair, with equal products. -/
theorem neg_pair {α β : H.root} (hβ : base.IsPos β) {u v w : g}
    (hu : u ∈ rootSpace H α.1) (hp : IsPair f u v)
    (hw : w ∈ rootSpace H (-(β.1 : H → K))) (hvw : killingForm K g v w ≠ 0) :
    ∃ z ∈ rootSpace H (-(α.1 : H → K)), IsPair f z w ∧
      killingForm K g u z = killingForm K g v w := by
  let := (rootSystem H).indexNeg
  have hn : ¬ base.IsPos (-β) := fun h ↦ (RootPairing.Base.IsPos.neg_iff_not base β).mp h hβ
  rw [← coe_neg_root] at hw
  obtain ⟨z, hz, h⟩ := hstd.isUnipotentOn_one_sub.exists_pair (rootSpace_le_rootsSpan hn hw)
  have hzw := IsPair.one_sub_iff.mp h
  have hform : killingForm K g u z = killingForm K g v w := IsPair.form hf hp hzw
  have hz0 : z ≠ 0 := fun e ↦ hvw (by rw [← hform, e, map_zero])
  obtain ⟨α', hα', hzα', -⟩ := hstd.isUnipotentOn_one_sub.exists_root hf.one_sub hw hz h hz0
  have := eq_neg_of_killingForm_ne_zero hu hzα' (hform ▸ hvw)
  exact ⟨z, this ▸ hzα', hzw, hform⟩

/-- A root related to a simple root is simple. -/
theorem related_support {γ β : H.root} (hγ : γ ∈ base.support) (h : IsRelated base f γ β) :
    β ∈ base.support := by
  let := (rootSystem H).indexNeg
  have hsplit : β ∈ base.support ∨ ∃ i j, base.IsPos i ∧ j ∈ base.support ∧
      (β.1 : H → K) = i.1 + j.1 := by
    refine (h.2.1.induction_on_add (p := fun k ↦ base.IsPos k ∧ (k ∈ base.support ∨
      ∃ i j, base.IsPos i ∧ j ∈ base.support ∧ (k.1 : H → K) = i.1 + j.1)) ?_ ?_).2
    · exact fun k hk ↦ ⟨RootPairing.Base.isPos_of_mem_support hk, Or.inl hk⟩
    · intro i j k hk ⟨hi, _⟩ hj
      refine ⟨hi.add (RootPairing.Base.isPos_of_mem_support hj) hk, Or.inr ⟨i, j, hi, hj, ?_⟩⟩
      funext t
      simpa using LinearMap.congr_fun hk t
  refine hsplit.resolve_right fun ⟨μ, ν, hμ, hν, hβ⟩ ↦ ?_
  obtain ⟨hγpos, hβpos, u, hu, v, hv, hu0, hv0, hp⟩ := h
  obtain ⟨a, ha, b, hb, hab⟩ := exists_lie_ne_zero_of_add (H.isNonZero_coe_root (-μ))
    (β := (-ν : H.root).1) (γ := (-β : H.root).1)
    (by rw [coe_neg_root, coe_neg_root, coe_neg_root, hβ, neg_add])
  have hw : ⁅a, b⁆ ∈ rootSpace H (-(β.1 : H → K)) := by
    rw [hβ, neg_add, ← coe_neg_root, ← coe_neg_root]
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace ha hb
  have hvw : killingForm K g v ⁅a, b⁆ ≠ 0 := by
    obtain ⟨w, hwm, hvw⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hv hv0
    rw [← coe_neg_root] at hw hwm
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root (-β)) hw hab hwm
    intro e
    rw [map_smul, e, smul_zero] at hvw
    exact zero_ne_one hvw
  obtain ⟨z, hz, hzw, hform⟩ := hstd.neg_pair hf hβpos hu hp hw hvw
  have hz0 : z ≠ 0 := fun e ↦ hvw (by rw [← hform, e, map_zero])
  -- the preimages of the two summands
  have hμ' : ¬ base.IsPos (-μ) := fun h' ↦ (RootPairing.Base.IsPos.neg_iff_not base μ).mp h' hμ
  have hν' : ¬ base.IsPos (-ν) := fun h' ↦ (RootPairing.Base.IsPos.neg_iff_not base ν).mp h'
    (RootPairing.Base.isPos_of_mem_support hν)
  obtain ⟨z₁, hz₁, h₁⟩ := hstd.isUnipotentOn_one_sub.exists_pair (rootSpace_le_rootsSpan hμ' ha)
  obtain ⟨z₂, hz₂, h₂⟩ := hstd.isUnipotentOn_one_sub.exists_pair (rootSpace_le_rootsSpan hν' hb)
  have hn : ¬ base.IsPos (-γ) := fun h' ↦ (RootPairing.Base.IsPos.neg_iff_not base γ).mp h' hγpos
  rw [← coe_neg_root] at hz
  have heq : z = ⁅z₁, z₂⁆ := hstd.isUnipotentOn_one_sub.pair_unique
    (rootSpace_le_rootsSpan hn hz) (hstd.isUnipotentOn_one_sub.lie_mem hz₁ hz₂)
    (IsPair.one_sub_iff.mpr hzw) (IsPair.lie hf.one_sub h₁ h₂)
  obtain ⟨α₁, hα₁, hz₁', -⟩ := hstd.isUnipotentOn_one_sub.exists_root hf.one_sub ha hz₁ h₁
    (fun e ↦ hz0 (by rw [heq, e, zero_lie]))
  obtain ⟨α₂, hα₂, hz₂', -⟩ := hstd.isUnipotentOn_one_sub.exists_root hf.one_sub hb hz₂ h₂
    (fun e ↦ hz0 (by rw [heq, e, lie_zero]))
  have hsum : ((-γ : H.root).1 : H → K) = α₁.1 + α₂.1 := by
    by_contra hne
    refine hz0 ?_
    have hmem : z ∈ rootSpace H (-γ : H.root).1 ⊓ rootSpace H ((α₁.1 : H → K) + α₂.1) :=
      ⟨hz, heq ▸ lie_mem_genWeightSpace_of_mem_genWeightSpace hz₁' hz₂'⟩
    rw [disjoint_iff.mp (LieModule.disjoint_genWeightSpace K H g hne)] at hmem
    exact hmem
  have h1 := (RootPairing.Base.IsPos.neg_iff_not base α₁).mpr hα₁
  have h2 := (RootPairing.Base.IsPos.neg_iff_not base α₂).mpr hα₂
  have hroot : (rootSystem H).root γ = (rootSystem H).root (-α₁) + (rootSystem H).root (-α₂) := by
    refine DFunLike.coe_injective ?_
    change (γ.1 : H → K) = ((-α₁ : H.root).1 : H → K) + (-α₂ : H.root).1
    rw [coe_neg_root, coe_neg_root, ← neg_add, ← hsum, coe_neg_root, neg_neg]
  have := base.height_add hroot
  rw [base.height_one_of_mem_support hγ] at this
  rw [RootPairing.Base.isPos_iff] at h1 h2
  omega

end IsStandard

open IsStandard in
/-- The operator in standard position is the operator of a triple and adapted root vectors. -/
theorem IsStandard.exists_isTripleOperator (hstd : IsStandard base f)
    (hf : IsCayley (killingForm K g) f) {Φ : LinearMap.BilinForm K (Dual K H)} {d : K}
    (hΦ : ∀ μ ν, Φ μ ν = d * μ ((cartanEquivDual H).symm ν))
    {B : LinearMap.BilinForm K g} {c : K} (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y) :
    ∃ (T : BelavinDrinfeldTriple Φ (simpleRoot base))
      (θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
        rootSubalgebra (simpleRoot base) T.target)
      (e : Dual K H → g), T.IsTransport θ ∧ IsNormalisedRootVectors B H e ∧
        (∀ (β : H.root) (β' : Dual K H), T.Maps ((rootSystem H).root β) β' →
          ∃ hβ : e ((rootSystem H).root β) ∈ rootSubalgebra (simpleRoot base) T.source,
            (θ ⟨_, hβ⟩ : g) = e β') ∧ IsTripleOperator T e f := by
  classical
  let := (rootSystem H).indexNeg
  let R : base.support → base.support → Prop := fun γ δ ↦ IsRelated base f γ.1 δ.1
  let src : Finset base.support := Finset.univ.filter fun γ ↦ ∃ δ, R γ δ
  let tgt : Finset base.support := Finset.univ.filter fun δ ↦ ∃ γ, R γ δ
  have hsrc : ∀ γ : src, ∃ δ, R γ δ := fun γ ↦ (Finset.mem_filter.mp γ.2).2
  choose img himg using hsrc
  have himg_mem : ∀ γ : src, img γ ∈ tgt := fun γ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.1, himg γ⟩
  let F : src → tgt := fun γ ↦ ⟨img γ, himg_mem γ⟩
  have hF : Function.Bijective F := by
    refine ⟨fun γ γ' h ↦ ?_, fun δ ↦ ?_⟩
    · have h' : img γ = img γ' := congrArg Subtype.val h
      have h1 := himg γ
      rw [h'] at h1
      exact Subtype.ext (Subtype.ext (hstd.related_left_unique hf h1 (himg γ')))
    · obtain ⟨γ, hγ⟩ := (Finset.mem_filter.mp δ.2).2
      have hγs : γ ∈ src := Finset.mem_filter.mpr ⟨Finset.mem_univ _, δ.1, hγ⟩
      exact ⟨⟨γ, hγs⟩, Subtype.ext (Subtype.ext
        (hstd.related_right_unique (himg ⟨γ, hγs⟩) hγ))⟩
  have hiso : ∀ i j : src,
      simpleRoot base (img i) ((cartanEquivDual H).symm (simpleRoot base (img j))) =
        simpleRoot base i ((cartanEquivDual H).symm (simpleRoot base j)) := by
    intro i j
    have := IsPair.form hf (hstd.cartan_pair hf (himg i)) (hstd.cartan_pair hf (himg j))
    simp only [killingForm_cartanEquivDual_symm] at this
    exact this.symm
  -- chains of related vectors are finite
  obtain ⟨N, hN⟩ := hstd.isUnipotentOn.exists_chain_bound
  let next : src → src := fun γ ↦ if h : img γ ∈ src then ⟨img γ, h⟩ else γ
  have hnil : ∀ γ : src, ∃ k, img (next^[k] γ) ∉ src := by
    intro γ
    by_contra! hcon
    have hnext : ∀ k, ((next^[k + 1] γ : src) : base.support) = img (next^[k] γ) := fun k ↦ by
      rw [Function.iterate_succ_apply']
      simp only [next, dif_pos (hcon k)]
    let M : g → g := fun u ↦ if h : u ∈ rootsSpan {k | base.IsPos k} then
      (hstd.isUnipotentOn.exists_pair h).choose else 0
    obtain ⟨u₀, hu₀, hu₀0⟩ := γ.1.1.1.exists_ne_zero
    let x : ℕ → g := fun k ↦ M^[k] u₀
    have hx : ∀ k, x k ∈ rootSpace H (next^[k] γ).1.1.1 ∧ x k ≠ 0 ∧
        IsPair f (x k) (x (k + 1)) := by
      intro k
      have step : ∀ k, x k ∈ rootSpace H (next^[k] γ).1.1.1 → x k ≠ 0 →
          IsPair f (x k) (x (k + 1)) ∧ x (k + 1) ∈ rootSpace H (next^[k + 1] γ).1.1.1 ∧
            x (k + 1) ≠ 0 := by
        intro k hk hk0
        have hpos := (himg (next^[k] γ)).1
        have hmem : x k ∈ rootsSpan {k | base.IsPos k} := rootSpace_le_rootsSpan hpos hk
        have hM : x (k + 1) = (hstd.isUnipotentOn.exists_pair hmem).choose := by
          simp only [x, Function.iterate_succ_apply', M]
          exact dif_pos hmem
        obtain ⟨hv, hp⟩ := (hstd.isUnipotentOn.exists_pair hmem).choose_spec
        rw [← hM] at hv hp
        obtain ⟨-, hδ, u, hu, v, hv', hu0, hv0, hpuv⟩ := himg (next^[k] γ)
        obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _) hu hu0 hk
        have ha0 : a ≠ 0 := fun e ↦ hk0 (by rw [← ha, e, zero_smul])
        have hval : x (k + 1) = a • v := hstd.isUnipotentOn.pair_unique hv
          (Submodule.smul_mem _ a (rootSpace_le_rootsSpan hδ hv')) hp (ha ▸ hpuv.smul a)
        refine ⟨hp, ?_, ?_⟩
        · rw [hnext, hval]; exact Submodule.smul_mem _ a hv'
        · rw [hval]; exact smul_ne_zero ha0 hv0
      have main : ∀ k, x k ∈ rootSpace H (next^[k] γ).1.1.1 ∧ x k ≠ 0 := by
        intro k
        induction k with
        | zero => exact ⟨hu₀, hu₀0⟩
        | succ k ih => exact (step k ih.1 ih.2).2
      exact ⟨(main k).1, (main k).2, (step k (main k).1 (main k).2).1⟩
    exact (hx N).2.1 (hN x (fun k ↦ rootSpace_le_rootsSpan (himg (next^[k] γ)).1 (hx k).1)
      fun k ↦ (hx k).2.2)
  let T : BelavinDrinfeldTriple Φ (simpleRoot base) :=
    { source := src
      target := tgt
      map := Equiv.ofBijective F hF
      form_map := fun γ δ ↦ by
        change Φ (simpleRoot base (img γ)) (simpleRoot base (img δ)) = _
        rw [hΦ, hΦ, hiso]
      nilpotent := fun γ ↦ by
        refine ⟨Nat.find (hnil γ), fun j ↦ next^[j.1] γ, rfl, fun j ↦ ?_, Nat.find_spec (hnil γ)⟩
        have hj : img (next^[j.1] γ) ∈ src := not_not.mp (Nat.find_min (hnil γ) j.2)
        simp only [Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
        simp only [next, dif_pos hj]
        rfl }
  -- related roots are mapped
  have hmaps : ∀ k l, IsRelated base f k l →
      T.Maps ((rootSystem H).root k) ((rootSystem H).root l) := by
    intro k l h
    refine (h.1.induction_on_add (p := fun k ↦ base.IsPos k ∧ ∀ l, IsRelated base f k l →
      T.Maps ((rootSystem H).root k) ((rootSystem H).root l)) ?_ ?_).2 l h
    · intro k hk
      refine ⟨RootPairing.Base.isPos_of_mem_support hk, fun l h ↦ ?_⟩
      have hl := hstd.related_support hf hk h
      have hks : (⟨k, hk⟩ : base.support) ∈ src :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, hl⟩, h⟩
      have heq : img ⟨_, hks⟩ = ⟨l, hl⟩ :=
        Subtype.ext (hstd.related_right_unique (himg ⟨_, hks⟩) h)
      have := T.maps_simple ⟨_, hks⟩
      change T.Maps _ (simpleRoot base (img ⟨_, hks⟩)) at this
      rwa [heq] at this
    · intro i j k hk ⟨hi, hip⟩ hj
      refine ⟨hi.add (RootPairing.Base.isPos_of_mem_support hj) hk, fun l h ↦ ?_⟩
      have hk' : (k.1 : H → K) = i.1 + j.1 := by
        funext t
        simpa using LinearMap.congr_fun hk t
      obtain ⟨i', j', hi', hj', hl⟩ :=
        hstd.related_split hf hi (RootPairing.Base.isPos_of_mem_support hj) hk' h
      have hj's := hstd.related_support hf hj hj'
      have hjs : (⟨j, hj⟩ : base.support) ∈ src :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j', hj's⟩, hj'⟩
      have heq : img ⟨_, hjs⟩ = ⟨j', hj's⟩ :=
        Subtype.ext (hstd.related_right_unique (himg ⟨_, hjs⟩) hj')
      have h2 := T.maps_simple ⟨_, hjs⟩
      change T.Maps _ (simpleRoot base (img ⟨_, hjs⟩)) at h2
      rw [heq] at h2
      have h3 := T.maps_add (hip i' hi') h2
      rw [hk, show (rootSystem H).root l =
        (rootSystem H).root i' + (rootSystem H).root j' from DFunLike.coe_injective hl]
      exact h3
  -- the isomorphism with the values of the pairs
  choose x hx x' hx' hx0 hx'0 hxp using fun i : src ↦ (himg i).2.2
  obtain ⟨θ, hθ, hθx⟩ := BelavinDrinfeldTriple.exists_isTransport (T := T) hiso x x' hx hx0 hx'
    hx'0
  obtain ⟨e, he, hadapt⟩ := hθ.exists_isNormalisedRootVectors hc hB
  have heR : ∀ k : H.root, e ((rootSystem H).root k) ∈ rootSpace H k.1 := fun k ↦ (he k).1
  have hek : ∀ k : H.root, killingForm K g (e ((rootSystem H).root k))
      (e (-(rootSystem H).root k)) = c⁻¹ := fun k ↦ by
    have := (he k).2
    rw [hB] at this
    exact eq_inv_of_mul_eq_one_right this
  have he0 : ∀ k : H.root, e ((rootSystem H).root k) ≠ 0 := fun k h0 ↦ by
    have := hek k
    rw [h0, map_zero, LinearMap.zero_apply] at this
    exact inv_ne_zero hc this.symm
  -- on positive roots of the domain the isomorphism gives the pairs
  have hgraph : ∀ k : H.root, base.IsPos k → ∀ y, T.Maps ((rootSystem H).root k) y →
      ∀ z ∈ rootSpace H k.1, ∀ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
        IsPair f z (θ ⟨z, hz⟩ : g) := by
    intro k hk
    refine (hk.induction_on_add (p := fun k ↦ base.IsPos k ∧ ∀ y,
      T.Maps ((rootSystem H).root k) y → ∀ z ∈ rootSpace H k.1,
        ∀ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
          IsPair f z (θ ⟨z, hz⟩ : g)) ?_ ?_).2
    · intro k hk
      refine ⟨RootPairing.Base.isPos_of_mem_support hk, fun y h z hz hzS ↦ ?_⟩
      obtain ⟨-, -, -, -, -, hoff, -⟩ := T.maps_repr h
      have hks : (⟨k, hk⟩ : base.support) ∈ T.source := by
        by_contra hks
        have h0 := hoff _ hks
        rw [show (rootSystem H).root k = (rootSystem H).root ((⟨k, hk⟩ : base.support) : H.root)
          from rfl, base.toWeightBasis_repr_root, Finsupp.single_eq_same] at h0
        exact one_ne_zero h0
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) (hx ⟨_, hks⟩)
        (hx0 _) hz
      have hxS := T.rootSpace_le_source ⟨_, hks⟩ (Or.inl (hx ⟨_, hks⟩))
      have hsmul : θ ⟨a • x ⟨_, hks⟩, hzS⟩ = a • θ ⟨x ⟨_, hks⟩, hxS⟩ :=
        map_smul θ a ⟨x ⟨_, hks⟩, hxS⟩
      rw [hsmul, SetLike.val_smul, hθx ⟨_, hks⟩ hxS]
      exact (hxp _).smul a
    · intro i j k hk ⟨hi, hip⟩ hj
      refine ⟨hi.add (RootPairing.Base.isPos_of_mem_support hj) hk, fun y h z hz hzS ↦ ?_⟩
      obtain ⟨hjs, hiy⟩ := T.maps_split hk hi hj h
      have hk' : (k.1 : H → K) = i.1 + j.1 := by
        funext t
        simpa using LinearMap.congr_fun hk t
      obtain ⟨a, ha, b, hb, hab⟩ :=
        exists_lie_ne_zero_of_add (H.isNonZero_coe_root i) (β := j.1) hk'
      have hmem : ⁅a, b⁆ ∈ rootSpace H k.1 := by
        rw [hk']; exact lie_mem_genWeightSpace_of_mem_genWeightSpace ha hb
      obtain ⟨s, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) hmem hab hz
      obtain ⟨haS, -⟩ := hθ.map_root i _ hiy a ha
      have hbS := T.rootSpace_le_source ⟨_, hjs⟩ (Or.inl hb)
      have hsimple : IsPair f b (θ ⟨b, hbS⟩ : g) := by
        obtain ⟨t, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root j) (hx ⟨_, hjs⟩)
          (hx0 _) hb
        have hxS := T.rootSpace_le_source ⟨_, hjs⟩ (Or.inl (hx ⟨_, hjs⟩))
        have hsmul : θ ⟨t • x ⟨_, hjs⟩, hbS⟩ = t • θ ⟨x ⟨_, hjs⟩, hxS⟩ :=
          map_smul θ t ⟨x ⟨_, hjs⟩, hxS⟩
        rw [hsmul, SetLike.val_smul, hθx ⟨_, hjs⟩ hxS]
        exact (hxp _).smul t
      have h1 : θ ⟨s • ⁅a, b⁆, hzS⟩ = s • ⁅θ ⟨a, haS⟩, θ ⟨b, hbS⟩⁆ := by
        rw [← LieEquiv.map_lie, ← map_smul]
        rfl
      rw [h1, SetLike.val_smul, LieSubalgebra.coe_bracket]
      exact ((IsPair.lie hf (hip _ hiy a ha haS) hsimple)).smul s
  have hpos_maps : ∀ (k : H.root) y, base.IsPos k → T.Maps ((rootSystem H).root k) y →
      IsPair f (e ((rootSystem H).root k)) (e y) := by
    intro k y hk h
    obtain ⟨hS, hval⟩ := hadapt k y h
    rw [← hval]
    exact hgraph k hk y h _ (heR k) hS
  refine ⟨T, θ, e, hθ, he, hadapt, ?_⟩
  constructor
  · exact hstd.map_cartan
  · intro k y h
    obtain ⟨k', rfl, hpos⟩ := hθ.exists_root h
    by_cases hk : base.IsPos k
    · exact hpos_maps k _ hk h
    -- negative roots: through the products with the positive ones
    have hp : base.IsPos (-k) := (RootPairing.Base.IsPos.neg_iff_not base k).mpr hk
    have hp' : base.IsPos (-k') := (RootPairing.Base.IsPos.neg_iff_not base k').mpr
      fun h' ↦ hk (hpos.mpr h')
    have hmap : T.Maps ((rootSystem H).root (-k)) ((rootSystem H).root (-k')) := by
      rw [BelavinDrinfeldTriple.root_neg, BelavinDrinfeldTriple.root_neg]
      exact T.maps_neg h
    have hneg : ∀ l : H.root, e ((rootSystem H).root l) ∈
        rootSpace H (-((-l : H.root).1 : H → K)) := fun l ↦ by
      rw [coe_neg_root, neg_neg]; exact heR l
    have hpair : ∀ l : H.root, killingForm K g (e ((rootSystem H).root (-l)))
        (e ((rootSystem H).root l)) = c⁻¹ := fun l ↦ by
      have := hek (-l)
      rwa [BelavinDrinfeldTriple.root_neg, neg_neg, ← BelavinDrinfeldTriple.root_neg] at this
    obtain ⟨z, hz, hzw, hform⟩ := hstd.neg_pair hf hp' (heR (-k))
      (hpos_maps _ _ hp hmap) (hneg k') (by rw [hpair]; exact inv_ne_zero hc)
    rw [coe_neg_root, neg_neg] at hz
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) (heR k) (he0 k) hz
    rw [map_smul, hpair, hpair, smul_eq_mul] at hform
    have ha : a = 1 := mul_right_cancel₀ (inv_ne_zero hc) (hform.trans (one_mul _).symm)
    rwa [ha, one_smul] at hzw
  · intro k hk hout
    refine (hstd.pair_zero_or hf hk (heR k) (he0 k)).resolve_right ?_
    rintro ⟨β, v, -, -, -, hR⟩
    exact hout _ (hmaps _ _ hR)
  · intro k hk hout
    obtain ⟨z, hz, h⟩ :=
      hstd.isUnipotentOn_one_sub.exists_pair (rootSpace_le_rootsSpan hk (heR k))
    by_cases hz0 : z = 0
    · exact IsPair.one_sub_iff.mp (hz0 ▸ h)
    exfalso
    obtain ⟨α, hα, hzα, -⟩ :=
      hstd.isUnipotentOn_one_sub.exists_root hf.one_sub (heR k) hz h hz0
    have hnα : base.IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not base α).mpr hα
    obtain ⟨u, hu, hzu⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hzα hz0
    rw [← coe_neg_root] at hu
    obtain ⟨v, hv, hp⟩ := hstd.isUnipotentOn.exists_pair (rootSpace_le_rootsSpan hnα hu)
    have hform : killingForm K g u z = killingForm K g v (e ((rootSystem H).root k)) :=
      IsPair.form hf hp (IsPair.one_sub_iff.mp h)
    rw [LieModule.traceForm_comm] at hform
    have hne : killingForm K g v (e ((rootSystem H).root k)) ≠ 0 := by
      rw [← hform, hzu]; exact one_ne_zero
    have hv0 : v ≠ 0 := fun e0 ↦ hne (by rw [e0, map_zero, LinearMap.zero_apply])
    obtain ⟨β, hβ, hvβ, -⟩ := hstd.isUnipotentOn.exists_root hf hu hv hp hv0
    have hβk := eq_neg_of_killingForm_ne_zero hvβ (heR k) hne
    have hu0 : u ≠ 0 := fun e0 ↦ by
      rw [e0, map_zero] at hzu
      exact zero_ne_one hzu
    have hm := T.maps_neg (hmaps _ _ ⟨hnα, hβ, u, hu, v, hvβ, hu0, hv0, hp⟩)
    rw [show -(rootSystem H).root β = (rootSystem H).root k from
      DFunLike.coe_injective hβk.symm] at hm
    exact hout _ hm
  · exact fun γ ↦ hstd.cartan_pair hf (himg γ)

end LieAlgebra.BelavinDrinfeld
