/-
Lagrangian relations carry Lagrangian subspaces, and the exchange identity of the Maslov index.
-/
import Canon.Lemmas.LinearAlgebra.MaslovCocycle

/-!
# Lagrangian relations and the Maslov index

Let `ω` and `ω'` be alternating forms on real spaces `V` and `V'` of finite dimension, possibly
degenerate, and let linear maps `i : C → V` and `o : C → V'` have as range of their pair a
Lagrangian subspace for `-ω ⊕ ω'`.  The subspaces `o (i⁻¹ L)` and `i (o⁻¹ L')` of Lagrangian
subspaces are Lagrangian, and for Lagrangian `a`, `b` of `V` and `e`, `f` of `V'` the two orders
of correcting by Maslov indices agree:
`μ(a, b, i o⁻¹ e) + μ(o i⁻¹ a, e, f) = μ(o i⁻¹ b, e, f) + μ(a, b, i o⁻¹ f)`.
This identity makes the composition of weighted bordisms associative.  It follows from two
instances of the cocycle identity in `V × V'`.

## Main results

* `LinearMap.BilinForm.IsLagrangianB.map_comap`, `LinearMap.BilinForm.IsLagrangianB.map_comap'`:
  carried subspaces are Lagrangian.
* `LinearMap.BilinForm.maslovIndexB_exchange`: the identity.
-/

open Module QuadraticMap

noncomputable section

namespace LinearMap.BilinForm

variable {V V' C : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup C] [Module ℝ C]

/-- The form `-ω ⊕ ω'` on a product, for which the graphs of isometries are isotropic. -/
abbrev diffForm (ω : LinearMap.BilinForm ℝ V) (ω' : LinearMap.BilinForm ℝ V') :
    LinearMap.BilinForm ℝ (V × V') :=
  (-ω).compl₁₂ (LinearMap.fst ℝ V V') (LinearMap.fst ℝ V V') +
    ω'.compl₁₂ (LinearMap.snd ℝ V V') (LinearMap.snd ℝ V V')

variable {ω : LinearMap.BilinForm ℝ V} {ω' : LinearMap.BilinForm ℝ V'}

/-- The value of `-ω ⊕ ω'`. -/
theorem diffForm_apply (p q : V × V') : diffForm ω ω' p q = -ω p.1 q.1 + ω' p.2 q.2 := rfl

/-- The difference of two alternating forms is alternating. -/
theorem isAlt_diffForm (hω : ω.IsAlt) (hω' : ω'.IsAlt) : (diffForm ω ω').IsAlt := fun p => by
  simp [hω p.1, hω' p.2]

/-- A product of Lagrangian subspaces is Lagrangian for the difference of the forms. -/
theorem IsLagrangianB.prod_diffForm (hω : ω.IsAlt) (hω' : ω'.IsAlt) {L : Submodule ℝ V}
    {L' : Submodule ℝ V'} (hL : ω.IsLagrangianB L) (hL' : ω'.IsLagrangianB L') :
    (diffForm ω ω').IsLagrangianB (L.prod L') := by
  refine isLagrangian_of_forall_mem_iff fun p => ⟨fun hp q hq => ?_, fun h => ⟨?_, ?_⟩⟩
  · simp [hL.apply_eq_zero hp.1 hq.1, hL'.apply_eq_zero hp.2 hq.2]
  · exact hL.mem_of_forall_apply_eq_zero hω fun b hb => by
      simpa [diffForm_apply] using h (b, 0) ⟨hb, L'.zero_mem⟩
  · exact hL'.mem_of_forall_apply_eq_zero hω' fun b hb => by
      simpa [diffForm_apply] using h (0, b) ⟨L.zero_mem, hb⟩

/-- Exchanging the factors negates the difference of the forms and keeps Lagrangian subspaces. -/
theorem IsLagrangianB.range_prod_swap {i : C →ₗ[ℝ] V} {o : C →ₗ[ℝ] V'} (hω : ω.IsAlt)
    (hω' : ω'.IsAlt) (h : (diffForm ω ω').IsLagrangianB (LinearMap.range (i.prod o))) :
    (diffForm ω' ω).IsLagrangianB (LinearMap.range (o.prod i)) := by
  have hmem : ∀ p : V' × V,
      p ∈ LinearMap.range (o.prod i) ↔ p.swap ∈ LinearMap.range (i.prod o) := fun p =>
    exists_congr fun c => ⟨fun e => by rw [← e]; rfl,
      fun e => by rw [← p.swap_swap, ← e]; rfl⟩
  have hval : ∀ p q : V' × V, diffForm ω' ω p q = -diffForm ω ω' p.swap q.swap := fun p q => by
    simp only [diffForm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  refine isLagrangian_of_forall_mem_iff fun p => ?_
  rw [hmem, h.mem_iff (isAlt_diffForm hω hω')]
  refine ⟨fun hp q hq => by rw [hval, hp _ ((hmem q).1 hq), neg_zero], fun hp q hq => ?_⟩
  have := hp q.swap ((hmem _).2 (by rwa [Prod.swap_swap]))
  rwa [hval, Prod.swap_swap, neg_eq_zero] at this

/-- For an alternating form on a space of finite dimension, a subspace which contains the kernel
of the form is the orthogonal of its orthogonal. -/
theorem orthogonal_orthogonal_of_ker_le [FiniteDimensional ℝ V] (hω : ω.IsAlt)
    {X : Submodule ℝ V} (hX : LinearMap.ker ω ≤ X) : ω.orthogonal (ω.orthogonal X) = X := by
  have hker : LinearMap.ker ω ≤ ω.orthogonal X := fun x hx y _ => by
    show ω y x = 0
    rw [← hω.neg_eq, LinearMap.mem_ker.1 hx, LinearMap.zero_apply, neg_zero]
  refine (Submodule.eq_of_le_of_finrank_le (show X ≤ ω.orthogonal (ω.orthogonal X) from fun x hx y hy => ?_) ?_).symm
  · show ω y x = 0
    rw [← hω.neg_eq, show ω x y = 0 from hy x hx, neg_zero]
  · have h₁ := finrank_add_finrank_orthogonal_of_ker_le (β := ω) hX
    have h₂ := finrank_add_finrank_orthogonal_of_ker_le (β := ω) hker
    omega

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] {i : C →ₗ[ℝ] V} {o : C →ₗ[ℝ] V'}

/-- **Lagrangian relations carry Lagrangian subspaces forwards.** -/
theorem IsLagrangianB.map_comap (hω : ω.IsAlt) (hω' : ω'.IsAlt)
    (h : (diffForm ω ω').IsLagrangianB (LinearMap.range (i.prod o))) {L : Submodule ℝ V}
    (hL : ω.IsLagrangianB L) : ω'.IsLagrangianB ((L.comap i).map o) := by
  set B := diffForm ω ω'
  set N := LinearMap.range (i.prod o)
  have hB : B.IsAlt := isAlt_diffForm hω hω'
  have oN : B.orthogonal N = N := hB.isLagrangian_iff_orthogonal_eq.1 h
  set T := L.prod (⊤ : Submodule ℝ V')
  have hker : LinearMap.ker B ≤ T := fun p hp => ⟨hL.mem_of_forall_apply_eq_zero hω fun b _ => by
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 hp) (b, (0 : V'))
    simpa [B, diffForm_apply] using this, Submodule.mem_top⟩
  -- the orthogonal of the part of the relation over `L`
  have horth : B.orthogonal (N ⊓ T) = N ⊔ B.orthogonal T := by
    rw [← orthogonal_orthogonal_of_ker_le hB (X := N ⊔ B.orthogonal T)
      ((h.ker_le hB).trans le_sup_left), orthogonal_sup_eq, oN,
      orthogonal_orthogonal_of_ker_le hB hker]
  have hT : ∀ p ∈ B.orthogonal T, p.1 ∈ L ∧ ∀ w, ω' w p.2 = 0 := fun p hp =>
    ⟨hL.mem_of_forall_apply_eq_zero hω fun b hb => by
      have h1 : B (b, 0) p = 0 := hp (b, 0) ⟨hb, Submodule.mem_top⟩
      rw [← hω.neg_eq, neg_eq_zero]
      simpa [B, diffForm_apply] using h1,
    fun w => by
      have h1 : B (0, w) p = 0 := hp (0, w) ⟨L.zero_mem, Submodule.mem_top⟩
      simpa [B, diffForm_apply] using h1⟩
  refine isLagrangian_of_orthogonal_eq (le_antisymm (fun y hy => ?_) ?_)
  · have hy' : ((0 : V), y) ∈ B.orthogonal (N ⊓ T) := by
      rintro q ⟨⟨c, rfl⟩, hq, -⟩
      show B _ _ = 0
      simp only [B, diffForm_apply, map_zero, neg_zero, zero_add]
      exact hy _ ⟨c, hq, rfl⟩
    rw [horth, Submodule.mem_sup] at hy'
    obtain ⟨_, ⟨c, rfl⟩, t, ht, he⟩ := hy'
    obtain ⟨htL, htK⟩ := hT t ht
    have hk : ((0 : V), t.2) ∈ N := h.mem_of_forall_apply_eq_zero hB fun q _ => by
      rw [diffForm_apply, ← hω'.neg_eq, htK]
      simp
    obtain ⟨d, hd⟩ := hk
    obtain ⟨hd₁, hd₂⟩ := Prod.ext_iff.1 hd
    obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
    refine ⟨c + d, ?_, ?_⟩
    · show i (c + d) ∈ L
      have hc : i c = -t.1 := eq_neg_of_add_eq_zero_left he₁
      rw [map_add, hc, show i d = 0 from hd₁, add_zero]
      exact L.neg_mem htL
    · rw [map_add, show o d = t.2 from hd₂]
      exact he₂
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
    show ω' (o d) (o c) = 0
    have h1 := h.apply_eq_zero (LinearMap.mem_range_self _ d) (LinearMap.mem_range_self _ c)
    simpa [B, diffForm_apply, hL.apply_eq_zero hd hc] using h1

/-- **Lagrangian relations carry Lagrangian subspaces backwards.** -/
theorem IsLagrangianB.map_comap' (hω : ω.IsAlt) (hω' : ω'.IsAlt)
    (h : (diffForm ω ω').IsLagrangianB (LinearMap.range (i.prod o))) {L' : Submodule ℝ V'}
    (hL' : ω'.IsLagrangianB L') : ω.IsLagrangianB ((L'.comap o).map i) :=
  IsLagrangianB.map_comap hω' hω (h.range_prod_swap hω hω') hL'

/-- Read in the product, the index of a relation and two products with one Lagrangian first
factor is the index of the subspace carried forwards. -/
theorem maslovIndexB_range_prod_prod_right {L : Submodule ℝ V} (hL : ω.IsLagrangianB L)
    (e f : Submodule ℝ V') :
    (diffForm ω ω').maslovIndexB (LinearMap.range (i.prod o)) (L.prod e) (L.prod f) =
      ω'.maslovIndexB ((L.comap i).map o) e f := by
  set N := LinearMap.range (i.prod o)
  let g : maslovDomain N (L.prod e) (L.prod f) →ₗ[ℝ] maslovDomain ((L.comap i).map o) e f :=
    { toFun := fun p => ⟨(p.1.1.2, p.1.2.2), ⟨⟨by
        obtain ⟨⟨⟨c, hc⟩, hB⟩, hC⟩ := p.2
        refine ⟨c, ?_, congrArg Prod.snd hc⟩
        show i c ∈ L
        rw [show i c = p.1.1.1 from congrArg Prod.fst hc]
        simpa using L.sub_mem hC.1 hB.1, p.2.1.2.2⟩, p.2.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Surjective g := by
    rintro ⟨⟨w, x⟩, hmem⟩
    have hmem' := hmem
    obtain ⟨⟨⟨c, hc, hw⟩, hx⟩, hs⟩ := hmem'
    subst hw
    refine ⟨⟨((i c, o c), (0, x)), ⟨⟨c, rfl⟩, L.zero_mem, hx⟩, ?_, hs⟩, rfl⟩
    show i c + 0 ∈ L
    rw [add_zero]
    exact hc
  have hv : maslovForm (diffForm ω ω') N (L.prod e) (L.prod f) =
      (maslovForm ω' ((L.comap i).map o) e f).comp g := QuadraticMap.ext fun p => by
    show diffForm ω ω' p.1.2 (p.1.1 + p.1.2) = ω' p.1.2.2 (p.1.1.2 + p.1.2.2)
    rw [diffForm_apply, hL.apply_eq_zero p.2.1.2.1 (show (p.1.1 + p.1.2).1 ∈ L from p.2.2.1),
      neg_zero, zero_add]
    rfl
  show Goeritz.sig (maslovForm (diffForm ω ω') N (L.prod e) (L.prod f)) = _
  rw [hv, Goeritz.sig_comp_of_surjective _ g hg]
  rfl

/-- Read in the product, the index of a relation and two products with one Lagrangian second
factor is minus the index of the subspace carried backwards. -/
theorem maslovIndexB_range_prod_prod_left (a b : Submodule ℝ V) {e : Submodule ℝ V'}
    (he : ω'.IsLagrangianB e) :
    (diffForm ω ω').maslovIndexB (LinearMap.range (i.prod o)) (a.prod e) (b.prod e) =
      -ω.maslovIndexB ((e.comap o).map i) a b := by
  set N := LinearMap.range (i.prod o)
  let g : maslovDomain N (a.prod e) (b.prod e) →ₗ[ℝ] maslovDomain ((e.comap o).map i) a b :=
    { toFun := fun p => ⟨(p.1.1.1, p.1.2.1), ⟨⟨by
        obtain ⟨⟨⟨c, hc⟩, hB⟩, hC⟩ := p.2
        refine ⟨c, ?_, congrArg Prod.fst hc⟩
        show o c ∈ e
        rw [show o c = p.1.1.2 from congrArg Prod.snd hc]
        simpa using e.sub_mem hC.2 hB.2, p.2.1.2.1⟩, p.2.2.1⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Surjective g := by
    rintro ⟨⟨v, x⟩, hmem⟩
    have hmem' := hmem
    obtain ⟨⟨⟨c, hc, hv⟩, hx⟩, hs⟩ := hmem'
    subst hv
    refine ⟨⟨((i c, o c), (x, 0)), ⟨⟨c, rfl⟩, hx, e.zero_mem⟩, hs, ?_⟩, rfl⟩
    show o c + 0 ∈ e
    rw [add_zero]
    exact hc
  have hv : maslovForm (diffForm ω ω') N (a.prod e) (b.prod e) =
      (-maslovForm ω ((e.comap o).map i) a b).comp g := QuadraticMap.ext fun p => by
    show diffForm ω ω' p.1.2 (p.1.1 + p.1.2) = -ω p.1.2.1 (p.1.1.1 + p.1.2.1)
    rw [diffForm_apply, he.apply_eq_zero p.2.1.2.2 (show (p.1.1 + p.1.2).2 ∈ e from p.2.2.2),
      add_zero]
    rfl
  show Goeritz.sig (maslovForm (diffForm ω ω') N (a.prod e) (b.prod e)) = _
  rw [hv, Goeritz.sig_comp_of_surjective _ g hg]
  show (sigPos (-maslovForm ω _ a b) : ℤ) - sigNeg (-maslovForm ω _ a b) =
    -((sigPos (maslovForm ω _ a b) : ℤ) - sigNeg (maslovForm ω _ a b))
  rw [sigPos_neg, sigNeg_neg, neg_sub]

/-- Two indices of products which degenerate. -/
theorem maslovIndexB_prod_degenerate {a b : Submodule ℝ V} {e f : Submodule ℝ V'}
    (ha : ω.IsLagrangianB a) (hb : ω.IsLagrangianB b) (he : ω'.IsLagrangianB e)
    (hf : ω'.IsLagrangianB f) :
    (diffForm ω ω').maslovIndexB (a.prod e) (a.prod f) (b.prod f) = 0 ∧
      (diffForm ω ω').maslovIndexB (a.prod e) (b.prod e) (b.prod f) = 0 := by
  have key : ∀ X Y Z : Submodule ℝ (V × V'),
      (∀ p : maslovDomain X Y Z, diffForm ω ω' p.1.2 (p.1.1 + p.1.2) = 0) →
        (diffForm ω ω').maslovIndexB X Y Z = 0 := fun X Y Z h => by
    show Goeritz.sig (maslovForm (diffForm ω ω') X Y Z) = 0
    rw [show maslovForm (diffForm ω ω') X Y Z = 0 from QuadraticMap.ext h, Goeritz.sig_zero]
  refine ⟨key _ _ _ fun p => ?_, key _ _ _ fun p => ?_⟩
  · rw [diffForm_apply, ha.apply_eq_zero p.2.1.2.1 (show (p.1.1 + p.1.2).1 ∈ a from a.add_mem p.2.1.1.1 p.2.1.2.1),
      hf.apply_eq_zero p.2.1.2.2 (show (p.1.1 + p.1.2).2 ∈ f from p.2.2.2), neg_zero, add_zero]
  · rw [diffForm_apply, hb.apply_eq_zero p.2.1.2.1 (show (p.1.1 + p.1.2).1 ∈ b from p.2.2.1),
      he.apply_eq_zero p.2.1.2.2 (show (p.1.1 + p.1.2).2 ∈ e from e.add_mem p.2.1.1.2 p.2.1.2.2), neg_zero, add_zero]

/-- **The exchange identity.**  Across a Lagrangian relation, correcting at the source and then
at the target by Maslov indices agrees with the other order. -/
theorem maslovIndexB_exchange (hω : ω.IsAlt) (hω' : ω'.IsAlt)
    (h : (diffForm ω ω').IsLagrangianB (LinearMap.range (i.prod o))) {a b : Submodule ℝ V}
    {e f : Submodule ℝ V'} (ha : ω.IsLagrangianB a) (hb : ω.IsLagrangianB b)
    (he : ω'.IsLagrangianB e) (hf : ω'.IsLagrangianB f) :
    ω.maslovIndexB a b ((e.comap o).map i) + ω'.maslovIndexB ((a.comap i).map o) e f =
      ω'.maslovIndexB ((b.comap i).map o) e f + ω.maslovIndexB a b ((f.comap o).map i) := by
  have hB := isAlt_diffForm hω hω'
  have c₁ := maslovIndexB_cocycle hB h (ha.prod_diffForm hω hω' he) (ha.prod_diffForm hω hω' hf) (hb.prod_diffForm hω hω' hf)
  have c₂ := maslovIndexB_cocycle hB h (ha.prod_diffForm hω hω' he) (hb.prod_diffForm hω hω' he) (hb.prod_diffForm hω hω' hf)
  rw [maslovIndexB_range_prod_prod_right ha, maslovIndexB_range_prod_prod_left a b hf,
    (maslovIndexB_prod_degenerate ha hb he hf).1] at c₁
  rw [maslovIndexB_range_prod_prod_right hb, maslovIndexB_range_prod_prod_left a b he,
    (maslovIndexB_prod_degenerate ha hb he hf).2] at c₂
  rw [maslovIndexB_rotate hω (IsLagrangianB.map_comap' hω hω' h he) ha hb,
    maslovIndexB_rotate hω (IsLagrangianB.map_comap' hω hω' h hf) ha hb]
  linarith

end LinearMap.BilinForm

end
