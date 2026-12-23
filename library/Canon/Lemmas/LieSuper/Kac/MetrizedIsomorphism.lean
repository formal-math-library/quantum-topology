/-
The isomorphism theorem for Chevalley generators, with an invariant form on the second algebra.
-/
import Canon.Lemmas.LieSuper.Kac.Isomorphism
import Canon.Lemmas.LieSuper.Kac.WeightPairing

/-!
# The isomorphism theorem for Chevalley generators and invariant forms

In the isomorphism theorem for Chevalley generators
(`LieSuperalgebraB.CartanDatum.exists_linearEquiv_of_eq`) the simplicity of the second algebra
can be replaced by a non-degenerate invariant form on it.  This is the form in which the theorem
identifies an abstract simple Lie superalgebra with a model given by matrices or by a table: for
the model only generators and a form are needed, and its simplicity follows.

The `h i` of Chevalley generators span a Cartan subspace, and an ideal of a Lie superalgebra
with a metrizing form that meets a Cartan subspace in zero vanishes: it is the sum of its weight
components, and a nonzero vector `v` of the ideal of weight `α` is paired by the form with a
vector `w` of weight `-α`; then `[w, v]` is in the ideal and in the Cartan subspace, so it
vanishes, whereas the form pairs it with `x` to `-α x • B(w, v)`.

## Main results

* `LieSuperalgebraB.CartanDatum.isCartanSubspace`: the span of the `h i` is a Cartan subspace.
* `LieSuperalgebraB.IsCartanSubspace.eq_bot_of_isIdeal`: an ideal of a metrized Lie superalgebra
  that meets a Cartan subspace in zero is zero.
* `LieSuperalgebraB.CartanDatum.exists_linearEquiv_of_eq_of_isMetrized`,
  `LieSuperalgebraB.CartanDatum.isIsomorphic_of_hasGram_of_isMetrized`: the isomorphism theorem
  for a simple Lie superalgebra and a metrized one.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {L' : Type*} [AddCommGroup L'] [Module K L']

section Ideal

variable {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H J : Submodule K L}

/-- If a sum of weight vectors of distinct weights lies in a subspace that is stable under the
brackets with `H`, then so does each of them. -/
theorem mem_of_sum_mem_of_mem_weightSpace (hJ : ∀ x ∈ H, ∀ y ∈ J, g.bracket x y ∈ J)
    (s : Finset (Module.Dual K H)) (v : Module.Dual K H → L)
    (hv : ∀ α ∈ s, v α ∈ g.weightSpace H α) (hsum : ∑ α ∈ s, v α ∈ J) :
    ∀ α ∈ s, v α ∈ J := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => exact fun α hα => absurd hα (Finset.notMem_empty α)
  | insert β s hβ ih =>
    have hs : ∀ α ∈ s, v α ∈ J := by
      intro α hα
      have hne : α ≠ β := fun h => hβ (h ▸ hα)
      obtain ⟨x, hx⟩ : ∃ x : H, α x ≠ β x := by
        by_contra hcon
        push Not at hcon
        exact hne (LinearMap.ext hcon)
      have h1 := ih (fun γ => (γ x - β x) • v γ)
        (fun γ hγ => Submodule.smul_mem _ _ (hv γ (Finset.mem_insert_of_mem hγ))) ?_ α hα
      · have h2 := J.smul_mem (α x - β x)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hx), one_smul] at h2
      · have h2 : g.bracket (x : L) (∑ γ ∈ insert β s, v γ) - β x • ∑ γ ∈ insert β s, v γ ∈ J :=
          J.sub_mem (hJ x x.2 _ hsum) (J.smul_mem _ hsum)
        rw [Finset.sum_insert hβ, map_add, smul_add, hv β (Finset.mem_insert_self β s) x,
          map_sum, Finset.smul_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h2
        have h3 : ∑ γ ∈ s, (γ x - β x) • v γ =
            ∑ γ ∈ s, (g.bracket (x : L) (v γ) - β x • v γ) :=
          Finset.sum_congr rfl fun γ hγ => by
            rw [hv γ (Finset.mem_insert_of_mem hγ) x, sub_smul]
        rw [h3]
        exact h2
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert hβ] at hsum
      have h2 := J.sub_mem hsum (J.sum_mem hs)
      rwa [add_sub_cancel_right] at h2
    · exact hs i hi

/-- A subspace that is stable under the brackets with a subspace `H` whose weight spaces span
is the sum of its intersections with the weight spaces of `H`. -/
theorem le_iSup_inf_weightSpace (hJ : ∀ x ∈ H, ∀ y ∈ J, g.bracket x y ∈ J)
    (htop : ⨆ α : Module.Dual K H, g.weightSpace H α = ⊤) :
    J ≤ ⨆ α : Module.Dual K H, J ⊓ g.weightSpace H α := by
  intro y hy
  have hy' : y ∈ ⨆ α : Module.Dual K H, g.weightSpace H α := htop ▸ Submodule.mem_top
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hy'
  have h := mem_of_sum_mem_of_mem_weightSpace hJ f.support f (fun α _ => hf α) hy
  exact Submodule.sum_mem _ fun α hα => Submodule.mem_iSup_of_mem α ⟨h α hα, hf α⟩

/-- An ideal of a Lie superalgebra with a metrizing form that meets a Cartan subspace in zero is
zero. -/
theorem IsCartanSubspace.eq_bot_of_isIdeal (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hJ : g.IsIdeal J) (hJH : J ⊓ H = ⊥) : J = ⊥ := by
  rw [eq_bot_iff]
  refine (le_iSup_inf_weightSpace (fun x _ y hy => hJ.2 x y hy) hH.iSup_weightSpace).trans
    (iSup_le fun α v hv => ?_)
  rw [Submodule.mem_bot]
  by_contra hv0
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ g.weightSpace H (-α), B w v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hv0 (h.nondegenerate.2 v fun y => ?_)
    have hy : y ∈ ⨆ β : Module.Dual K H, g.weightSpace H β := by
      rw [hH.iSup_weightSpace]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun y => B y v = 0) hy (fun β w hw => ?_)
      (by rw [map_zero, LinearMap.zero_apply])
      fun y z hy hz => by rw [map_add, LinearMap.add_apply, hy, hz, add_zero]
    by_cases hαβ : β + α = 0
    · rw [eq_neg_of_add_eq_zero_left hαβ] at hw
      exact hcon w hw
    · exact h.form_eq_zero_of_mem_weightSpace hH.le_part_zero hαβ hw hv.2
  have h0 : g.bracket w v = 0 := by
    have h1 : g.bracket w v ∈ J ⊓ H := by
      refine ⟨hJ.2 w v hv.1, ?_⟩
      have h2 := g.bracket_mem_weightSpace hH.le_part_zero hw hv.2
      rwa [neg_add_cancel, hH.weightSpace_zero] at h2
    rwa [hJH, Submodule.mem_bot] at h1
  have hα : α = 0 := by
    refine LinearMap.ext fun x => ?_
    have h1 : B (g.bracket w v) x = 0 := by rw [h0, map_zero, LinearMap.zero_apply]
    have h2 : g.bracket v (x : L) = -(α x • v) := by
      rw [← hv.2 x, g.bracket_eq_neg_of_mem_part_zero (hH.le_part_zero x.2) v, neg_neg]
    rw [h.invariant, h2, map_neg, map_smul, smul_eq_mul, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hwv
  have h1 : v ∈ J ⊓ H := by
    refine ⟨hv.1, ?_⟩
    rw [← hH.weightSpace_zero, ← hα]
    exact hv.2
  rw [hJH, Submodule.mem_bot] at h1
  exact hv0 h1

end Ideal

namespace CartanDatum

variable {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The weight of the generator `e i` of Chevalley generators: the linear form on the span of
the `h k` with the values `A k i`. -/
noncomputable def root (d : g.CartanDatum ι) (i : ι) :
    Module.Dual K (Submodule.span K (Set.range d.h)) :=
  (Module.Basis.span d.linearIndependent_h).constr K fun k => d.A k i

/-- The weight of `e i` takes the value `A k i` on `h k`. -/
theorem root_apply (d : g.CartanDatum ι) (i k : ι) :
    d.root i ⟨d.h k, Submodule.subset_span ⟨k, rfl⟩⟩ = d.A k i := by
  have h : (⟨d.h k, Submodule.subset_span ⟨k, rfl⟩⟩ : Submodule.span K (Set.range d.h)) =
      Module.Basis.span d.linearIndependent_h k :=
    (Module.Basis.span_apply d.linearIndependent_h k).symm
  rw [h, root, Module.Basis.constr_basis]

/-- A vector on which the `h k` act by the scalars `α (h k)` is a weight vector of weight `α`
for their span. -/
theorem mem_weightSpace_span (d : g.CartanDatum ι)
    {α : Module.Dual K (Submodule.span K (Set.range d.h))} {v : L}
    (hv : ∀ k, g.bracket (d.h k) v = α ⟨d.h k, Submodule.subset_span ⟨k, rfl⟩⟩ • v) :
    v ∈ g.weightSpace (Submodule.span K (Set.range d.h)) α := by
  intro x
  have h : (g.bracket.flip v).comp (Submodule.subtype _) = α.smulRight v := by
    refine (Module.Basis.span d.linearIndependent_h).ext fun k => ?_
    have hk : Module.Basis.span d.linearIndependent_h k =
        (⟨d.h k, Submodule.subset_span ⟨k, rfl⟩⟩ : Submodule.span K (Set.range d.h)) :=
      Module.Basis.span_apply d.linearIndependent_h k
    rw [hk]
    exact hv k
  exact LinearMap.congr_fun h x

/-- The generator `e i` is a weight vector of weight `root i` for the span of the `h k`. -/
theorem e_mem_weightSpace (d : g.CartanDatum ι) (i : ι) :
    d.e i ∈ g.weightSpace (Submodule.span K (Set.range d.h)) (d.root i) :=
  d.mem_weightSpace_span fun k => by rw [d.root_apply, d.bracket_h_e]

/-- The generator `f i` is a weight vector of weight `-root i` for the span of the `h k`. -/
theorem f_mem_weightSpace (d : g.CartanDatum ι) (i : ι) :
    d.f i ∈ g.weightSpace (Submodule.span K (Set.range d.h)) (-d.root i) :=
  d.mem_weightSpace_span fun k => by
    rw [LinearMap.neg_apply, d.root_apply, d.bracket_h_f]

/-- The span of the generators `h k` is even. -/
theorem span_h_le (d : g.CartanDatum ι) : Submodule.span K (Set.range d.h) ≤ g.part 0 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact d.h_mem k

/-- The span of the generators `h k` is commutative. -/
theorem bracket_eq_zero_of_mem_span (d : g.CartanDatum ι) {x y : L}
    (hx : x ∈ Submodule.span K (Set.range d.h)) (hy : y ∈ Submodule.span K (Set.range d.h)) :
    g.bracket x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact d.bracket_h_h k l
    | zero => rw [map_zero]
    | add y y' _ _ h h' => rw [map_add, h, h', add_zero]
    | smul c y _ h => rw [map_smul, h, smul_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x x' _ _ h h' => rw [map_add, LinearMap.add_apply, h, h', add_zero]
  | smul c x _ h => rw [map_smul, LinearMap.smul_apply, h, smul_zero]

/-- The subspace generated by the pairs of generators of one system of Chevalley generators with
itself lies in the diagonal. -/
theorem graph_self_le (d : g.CartanDatum ι) :
    graph d d ≤ LinearMap.ker (LinearMap.fst K L L - LinearMap.snd K L L) := by
  have key : ∀ x : ι → L, pairSpan g g (fun i => (x i, x i)) ≤
      LinearMap.ker (LinearMap.fst K L L - LinearMap.snd K L L) := by
    intro x
    refine pairSpan_le (fun i => ?_) fun i s _ hs => ?_
    · simp
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        sub_eq_zero] at hs ⊢
      rw [pairBracket_apply, hs]
  refine sup_le (sup_le (Submodule.span_le.mpr ?_) (key d.e)) (key d.f)
  rintro _ ⟨k, rfl⟩
  simp [pairH]

/-- The generators `h i` of Chevalley generators span a Cartan subspace. -/
theorem isCartanSubspace [CharZero K] (d : g.CartanDatum ι) :
    g.IsCartanSubspace (Submodule.span K (Set.range d.h)) := by
  refine ⟨d.span_h_le, fun x hx y hy => d.bracket_eq_zero_of_mem_span hx hy, ?_, ?_⟩
  · rw [eq_top_iff, ← d.lieSpan_eq_top]
    have hstab : ∀ {α : Module.Dual K (Submodule.span K (Set.range d.h))} {x : L},
        x ∈ g.weightSpace (Submodule.span K (Set.range d.h)) α →
        ∀ y ∈ ⨆ β, g.weightSpace (Submodule.span K (Set.range d.h)) β,
          g.bracket x y ∈ ⨆ β, g.weightSpace (Submodule.span K (Set.range d.h)) β := by
      intro α x hx y hy
      refine Submodule.iSup_induction _ (motive := fun y => g.bracket x y ∈
        ⨆ β, g.weightSpace (Submodule.span K (Set.range d.h)) β) hy (fun β w hw => ?_) ?_
        fun y z hy hz => ?_
      · exact Submodule.mem_iSup_of_mem _ (g.bracket_mem_weightSpace d.span_h_le hx hw)
      · rw [map_zero]
        exact Submodule.zero_mem _
      · rw [map_add]
        exact Submodule.add_mem _ hy hz
    refine g.lieSpan_le ?_ ?_
    · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.mem_iSup_of_mem _ (d.e_mem_weightSpace i)
      · exact Submodule.mem_iSup_of_mem _ (d.f_mem_weightSpace i)
    · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y hy
      · exact hstab (d.e_mem_weightSpace i) y hy
      · exact hstab (d.f_mem_weightSpace i) y hy
  · refine le_antisymm (fun x hx => ?_) fun x hx y => ?_
    · obtain ⟨s, hs, rfl⟩ : x ∈ (graph d d).map (LinearMap.fst K L L) := by
        rw [map_fst_graph rfl rfl]
        exact Submodule.mem_top
      have hdiag : s.1 = s.2 := by
        have h := d.graph_self_le hs
        rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          sub_eq_zero] at h
      have h0 : ∀ k, pairBracket g g (pairH d d k) s = 0 := by
        intro k
        have h1 : g.bracket (d.h k) s.1 = 0 := by
          have h2 := hx ⟨d.h k, Submodule.subset_span ⟨k, rfl⟩⟩
          rwa [LinearMap.zero_apply, zero_smul] at h2
        refine Prod.ext h1 ?_
        change g.bracket (d.h k) s.2 = 0
        rw [← hdiag]
        exact h1
      have h3 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.fst K L L)
        (mem_span_pairH_of_mem_graph rfl hs h0)
      rwa [← Set.range_comp] at h3
    · rw [LinearMap.zero_apply, zero_smul]
      exact d.bracket_eq_zero_of_mem_span y.2 hx

variable {d : g.CartanDatum ι} {d' : g'.CartanDatum ι} [CharZero K]

/-- With a metrizing form on the second algebra, the subspace generated by the pairs of
generators contains no pair `(0, y)` with `y ≠ 0`. -/
theorem comap_inr_graph_eq_bot_of_isMetrized (hA : d.A = d'.A) (hp : d.p = d'.p)
    {B' : LinearMap.BilinForm K L'} (h' : g'.IsMetrized B') :
    (graph d d').comap (LinearMap.inr K L L') = ⊥ := by
  refine d'.isCartanSubspace.eq_bot_of_isIdeal h' (isIdeal_comap_inr_graph hA hp) ?_
  rw [eq_bot_iff]
  rintro y ⟨hy, hyH⟩
  have h0 : ∀ k, pairBracket g g' (pairH d d' k) (0, y) = 0 := fun k =>
    Prod.ext (map_zero (g.bracket (d.h k)))
      (d'.bracket_eq_zero_of_mem_span (Submodule.subset_span ⟨k, rfl⟩) hyH)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (mem_span_pairH_of_mem_graph hA (Submodule.mem_comap.mp hy) h0)
  have h1 : ∑ k, c k • d.h k = 0 := by
    have := congrArg Prod.fst hc
    simpa [pairH, Prod.fst_sum] using this
  have hc0 := Fintype.linearIndependent_iff.mp d.linearIndependent_h c h1
  have h2 := congrArg Prod.snd hc
  simp only [hc0, zero_smul, Finset.sum_const_zero] at h2
  exact h2.symm

/-- **The isomorphism theorem, with an invariant form.**  A simple Lie superalgebra and a Lie
superalgebra with a metrizing form that have Chevalley generators for the same matrix and the
same parities are isomorphic, by an isomorphism that carries the generators of the first to
those of the second. -/
theorem exists_linearEquiv_of_eq_of_isMetrized (d : g.CartanDatum ι) (d' : g'.CartanDatum ι)
    (hs : g.IsSimple) {B' : LinearMap.BilinForm K L'} (h' : g'.IsMetrized B')
    (hA : d.A = d'.A) (hp : d.p = d'.p) :
    ∃ φ : L ≃ₗ[K] L', (∀ (i : ZMod 2) (x : L), x ∈ g.part i → φ x ∈ g'.part i) ∧
      (∀ x y : L, φ (g.bracket x y) = g'.bracket (φ x) (φ y)) ∧
      (∀ i, φ (d.e i) = d'.e i) ∧ (∀ i, φ (d.f i) = d'.f i) ∧ ∀ i, φ (d.h i) = d'.h i :=
  exists_linearEquiv_of_comap_graph_eq_bot d d' hA hp (comap_inl_graph_eq_bot hA hp hs)
    (comap_inr_graph_eq_bot_of_isMetrized hA hp h')

/-- A simple Lie superalgebra and a Lie superalgebra with a metrizing form that have Chevalley
generators whose matrices are row rescalings of one matrix, with the same parities, are
isomorphic. -/
theorem isIsomorphic_of_hasGram_of_isMetrized (d : g.CartanDatum ι) (d' : g'.CartanDatum ι)
    (hs : g.IsSimple) {B' : LinearMap.BilinForm K L'} (h' : g'.IsMetrized B')
    {G : Matrix ι ι K} {p : ι → ZMod 2} (hd : d.HasGram G p) (hd' : d'.HasGram G p) :
    g.IsIsomorphic g' := by
  obtain ⟨hp, c, hc, hA⟩ := hd
  obtain ⟨hp', c', hc', hA'⟩ := hd'
  have hcc : (d.rescale c hc).A = (d'.rescale c' hc').A := by
    funext i j
    change (c i)⁻¹ * d.A i j = (c' i)⁻¹ * d'.A i j
    rw [hA, hA', inv_mul_cancel_left₀ (hc i), inv_mul_cancel_left₀ (hc' i)]
  obtain ⟨φ, h1, h2, -⟩ := exists_linearEquiv_of_eq_of_isMetrized (d.rescale c hc)
    (d'.rescale c' hc') hs h' hcc (hp.trans hp'.symm)
  exact ⟨φ, h1, h2⟩

end CartanDatum

end LieSuperalgebraB
