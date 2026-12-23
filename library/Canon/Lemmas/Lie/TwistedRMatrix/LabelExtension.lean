import Canon.Lemmas.Lie.TwistedRMatrix.LabelGraph
import Mathlib.LinearAlgebra.LinearPMap

/-!
# The operator of an isometry of labels

An isometry between two proper sets of labels of a principal grading extends to an operator that
respects the brackets of the subalgebra of the first set and vanishes on the weight vectors outside
it.

## Main definitions

* `LieAlgebra.IsLabelExtension`: the operators.

## Main results

* `LieAlgebra.IsLabelPair.exists_isLabelExtension`: existence.
* `LieAlgebra.IsLabelExtension.eq_of_mem_labelGraph`: the operator and the graph.
-/

noncomputable section

open Module

namespace LieAlgebra

variable {K L ι κ : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N : ℕ} {V : ℤ → Submodule K L}
  {h : LieSubalgebra K L} {γ : ι → L} {a b : κ → ι} {e e' : κ → L} {f f' x y z : L} {i : κ}
  {l l' : ι} {m n : ℤ} {θ : Module.End K L}

/-- An operator that maps the weight spaces of some labels onto those of others, respects the
brackets of the subalgebra of the first labels and vanishes on the weight vectors outside it. -/
structure IsLabelExtension (V : ℤ → Submodule K L) (h : LieSubalgebra K L) (γ : ι → L) (a b : κ → ι)
    (θ : Module.End K L) : Prop where
  map_weight : ∀ i, (loopWeight V h (γ (a i)) 1).map θ = loopWeight V h (γ (b i)) 1
  map_lie : ∀ x ∈ labelSpan V h γ (Set.range a), ∀ y ∈ labelSpan V h γ (Set.range a),
    θ ⁅x, y⁆ = ⁅θ x, θ y⁆
  map_eq_zero : ∀ t ∈ h, ∀ n, ∀ x ∈ loopWeight V h t n, x ∉ labelSpan V h γ (Set.range a) → θ x = 0

variable [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K]
  (hV : IsPrincipalGrading N V h) (hγ : IsPrincipalLabelling V h γ)

/-- Every element of the subalgebra of the first labels is the first component of a pair. -/
theorem IsLabelPair.exists_mem_labelGraph (hp : IsLabelPair V h γ a b e e')
    (hV : IsPrincipalGrading N V h) (hγ : IsPrincipalLabelling V h γ)
    (hx : x ∈ labelSpan V h γ (Set.range a)) : ∃ y, (x, y) ∈ labelGraph K e e' := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨_, ⟨i, rfl⟩, hx⟩ := hx
    obtain ⟨c, rfl⟩ := hV.exists_eq_smul (hγ.isLoopWeight _).1
      (hV.ne_zero_of_isLoopWeight_one (hγ.isLoopWeight _)) (hp.mem_left i) (hp.ne_zero_left i) hx
    exact ⟨c • e' i, LieSubalgebra.smul_mem _ c (mem_labelGraph e e' i)⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add u v _ _ hu hv =>
    obtain ⟨u', hu⟩ := hu
    obtain ⟨v', hv⟩ := hv
    exact ⟨u' + v', add_mem hu hv⟩
  | smul c u _ hu =>
    obtain ⟨u', hu⟩ := hu
    exact ⟨c • u', LieSubalgebra.smul_mem _ c hu⟩
  | lie u v _ _ hu hv =>
    obtain ⟨u', hu⟩ := hu
    obtain ⟨v', hv⟩ := hv
    exact ⟨⁅u', v'⁆, LieSubalgebra.lie_mem _ hu hv⟩

/-- **Existence of the operator of an isometry of labels.** -/
theorem IsLabelPair.exists_isLabelExtension [Finite ι] (hp : IsLabelPair V h γ a b e e')
    (hV : IsPrincipalGrading N V h) (hγ : IsPrincipalLabelling V h γ) (hl : l ∉ Set.range a)
    (hl' : l' ∉ Set.range b) : ∃ θ, IsLabelExtension V h γ a b θ ∧ ∀ i, θ (e i) = e' i := by
  have := Fintype.ofFinite ι
  set G := labelSpan V h γ (Set.range a) with hG
  set D := labelGraph K e e' with hD
  -- the weight spaces outside the subalgebra
  let Z : Submodule K L := ⨆ p : {p : h × ℤ // loopWeight V h p.1 p.2 ⊓ G.toSubmodule = ⊥},
    loopWeight V h p.1.1 p.1.2
  have hGZ : ∀ x ∈ G, x ∈ Z → x = 0 := by
    intro x hxG hxZ
    refine (IsKilling.killingForm_nondegenerate K L).1 x fun w ↦ ?_
    refine hV.induction_loopWeight (p := fun w ↦ killingForm K L x w = 0) (by simp)
      (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun t ht n w hw ↦ ?_) w
    by_contra hne
    have hw' : w ∈ loopWeight V h (-(-t)) (-(-n)) := by simpa using hw
    obtain ⟨c, hc, hcn, u, hu, huw⟩ := hV.exists_mem_of_killingForm_ne_zero
      (fun c : {c : ι → ℕ // c ≠ 0 ∧ ∀ i ∉ Set.range a, c i = 0} ↦
        sum_mem fun i _ ↦ nsmul_mem (hγ.isLoopWeight i).1 _) (fun _ ↦ inf_le_left)
      (hV.labelSpan_le_iSup hxG) (neg_mem ht) hw' hne
    obtain ⟨⟨⟨s, m⟩, hsm⟩, hst, hmn, -⟩ := hV.exists_mem_of_killingForm_ne_zero
      (fun p : {p : h × ℤ // loopWeight V h p.1 p.2 ⊓ G.toSubmodule = ⊥} ↦ p.1.1.2)
      (fun _ ↦ le_rfl) hxZ (neg_mem ht) hw' hne
    simp only at hst hmn hsm
    have hu' : u ∈ loopWeight V h s m ⊓ G.toSubmodule := by
      refine ⟨?_, hu.2⟩
      rw [hst, ← hc, hV.loopWeight_eq_of_dvd (n := ((∑ i, c.1 i : ℕ) : ℤ))]
      · exact hu.1
      · simpa using dvd_sub hmn hcn
    rw [hsm, Submodule.mem_bot] at hu'
    exact huw (by simp [hu'])
  -- the graph of the operator
  let D' : Submodule K (L × L) := D.toSubmodule ⊔ Z.map (LinearMap.inl K L L)
  have hD' : ∀ d ∈ D', d.1 = 0 → d.2 = 0 := by
    rintro d hd hd0
    obtain ⟨c, hc, -, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hd
    have hc1 : c.1 = -z := eq_neg_of_add_eq_zero_left hd0
    have hc0 : c.1 = 0 := hGZ _ (hp.mem_labelSpan hc).1 (hc1 ▸ neg_mem hz)
    have := hp.eq_zero_of_mem hV hγ hl hl' (y := c.2) (by rw [← hc0]; exact hc)
    simp [this]
  obtain ⟨θ, hθ⟩ := LinearMap.exists_extend D'.toLinearPMap.toFun
  have hgraph : ∀ x y, (x, y) ∈ D' → θ x = y := fun x y hxy ↦ by
    have hx : x ∈ D'.map (LinearMap.fst K L L) := ⟨(x, y), hxy, rfl⟩
    have h1 := Submodule.mem_graph_toLinearPMap hD' ⟨x, hx⟩
    have h2 : θ x = D'.toLinearPMap ⟨x, hx⟩ := LinearMap.congr_fun hθ ⟨x, hx⟩
    have h3 := hD' _ (sub_mem h1 hxy) (sub_self x)
    rw [h2]
    exact sub_eq_zero.1 h3
  have hDθ : ∀ x y, (x, y) ∈ D → θ x = y := fun x y hxy ↦ hgraph x y (Submodule.mem_sup_left hxy)
  have he : ∀ i, θ (e i) = e' i := fun i ↦ hDθ _ _ (mem_labelGraph e e' i)
  refine ⟨θ, ⟨fun i ↦ le_antisymm ?_ fun y hy ↦ ?_, fun x hx y hy ↦ ?_, fun t ht n x hx hxG ↦ ?_⟩,
    he⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := hV.exists_eq_smul (hγ.isLoopWeight _).1
      (hV.ne_zero_of_isLoopWeight_one (hγ.isLoopWeight _)) (hp.mem_left i) (hp.ne_zero_left i) hx
    rw [map_smul, he]
    exact Submodule.smul_mem _ c (hp.mem_right i)
  · obtain ⟨c, rfl⟩ := hV.exists_eq_smul (hγ.isLoopWeight _).1
      (hV.ne_zero_of_isLoopWeight_one (hγ.isLoopWeight _)) (hp.mem_right i) (hp.ne_zero_right i) hy
    exact ⟨c • e i, Submodule.smul_mem _ c (hp.mem_left i), by rw [map_smul, he]⟩
  · obtain ⟨x', hx'⟩ := hp.exists_mem_labelGraph hV hγ hx
    obtain ⟨y', hy'⟩ := hp.exists_mem_labelGraph hV hγ hy
    rw [hDθ _ _ hx', hDθ _ _ hy', hDθ _ _ (LieSubalgebra.lie_mem _ hx' hy')]
  · refine hgraph x 0 (Submodule.mem_sup_right ⟨x, Submodule.mem_iSup_of_mem ⟨(⟨t, ht⟩, n), ?_⟩ hx,
      rfl⟩)
    refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
    by_contra hu0
    exact hxG (hV.loopWeight_le_labelSpan hγ hl hu.2 ht hu.1 hu0 hx)

namespace IsLabelExtension

variable (hθ : IsLabelExtension V h γ a b θ)
include hθ

/-- The pairs of vectors of degree one that the operator gives. -/
theorem isLabelPair (hV : IsPrincipalGrading N V h) (hγ : IsPrincipalLabelling V h γ)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hform : ∀ i j, killingForm K L (γ (a i)) (γ (a j)) = killingForm K L (γ (b i)) (γ (b j)))
    (he : ∀ i, e i ∈ loopWeight V h (γ (a i)) 1) (he0 : ∀ i, e i ≠ 0) :
    IsLabelPair V h γ a b e fun i ↦ θ (e i) where
  injective_left := ha
  injective_right := hb
  mem_left := he
  mem_right i := (hθ.map_weight i).le ⟨e i, he i, rfl⟩
  ne_zero_left := he0
  ne_zero_right i h0 := by
    obtain ⟨v, hv, hv0⟩ := (hγ.isLoopWeight (b i)).exists_mem
    obtain ⟨u, hu, rfl⟩ := (hθ.map_weight i).ge hv
    obtain ⟨c, rfl⟩ := hV.exists_eq_smul (hγ.isLoopWeight _).1
      (hV.ne_zero_of_isLoopWeight_one (hγ.isLoopWeight _)) (he i) (he0 i) hu
    exact hv0 (by rw [map_smul, h0, smul_zero])
  form_eq := hform

omit [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K] in
/-- The operator on the subalgebra is given by the graph. -/
theorem eq_of_mem_labelGraph (hp : IsLabelPair V h γ a b e fun i ↦ θ (e i)) {d : L × L}
    (hd : d ∈ labelGraph K e fun i ↦ θ (e i)) : θ d.1 = d.2 := by
  induction hd using LieSubalgebra.lieSpan_induction with
  | mem d hd =>
    obtain ⟨i, rfl⟩ := hd
    rfl
  | zero => simp
  | add c d _ _ hc hd => rw [Prod.fst_add, Prod.snd_add, map_add, hc, hd]
  | smul r d _ hd => rw [Prod.smul_fst, Prod.smul_snd, map_smul, hd]
  | lie c d hc' hd' hc hd =>
    rw [Prod.bracket_apply, hθ.map_lie _ (hp.mem_labelSpan hc').1 _ (hp.mem_labelSpan hd').1, hc,
      hd]

end IsLabelExtension

end LieAlgebra
