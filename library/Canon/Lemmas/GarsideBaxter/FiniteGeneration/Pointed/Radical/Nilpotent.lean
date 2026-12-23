/-
The forms of a pointed coalgebra that vanish on the group-like elements are nilpotent.
-/
import Canon.RingTheory.Coalgebra.Coradical
import Canon.Hopf.DualHopfAlgebra
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The radical of the dual of a pointed coalgebra

In the dual algebra of a finite-dimensional pointed coalgebra the forms vanishing on the
group-like elements form a nilpotent two-sided ideal: every proper two-sided ideal annihilates a
group-like element, as its annihilator is a non-zero subcoalgebra.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.vanishing`: those forms.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.exists_vanishing_pow_eq_bot`: they are nilpotent.
-/

noncomputable section

open TensorProduct Coalgebra Hopf

namespace GarsideBaxter.FiniteGeneration.Pointed

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The linear forms that vanish on every group-like element. -/
def vanishing : Submodule k (Dual k C) where
  carrier := {φ | ∀ g : C, IsGroupLikeElem k g → φ g = 0}
  zero_mem' _ _ := rfl
  add_mem' hφ hψ g hg := by simp [hφ g hg, hψ g hg]
  smul_mem' c φ hφ g hg := by simp [hφ g hg]

variable {k C}

/-- The product of the dual algebra is pointwise at a group-like element. -/
theorem dual_mul_apply_groupLike (φ ψ : Dual k C) {g : C} (hg : IsGroupLikeElem k g) :
    (φ * ψ) g = φ g * ψ g := by
  rw [Hopf.Dual.mul_apply_eq_dualDistrib, hg.comul_eq_tmul_self, Hopf.Dual.dualDistrib_tmul]

/-- The functionals vanishing on the group-like elements form a right ideal. -/
theorem mul_mem_vanishing_right {φ : Dual k C} (hφ : φ ∈ vanishing k C) (ψ : Dual k C) :
    φ * ψ ∈ vanishing k C :=
  fun g hg => by rw [dual_mul_apply_groupLike _ _ hg, hφ g hg, zero_mul]

/-- The functionals vanishing on the group-like elements form a left ideal. -/
theorem mul_mem_vanishing_left {φ : Dual k C} (hφ : φ ∈ vanishing k C) (ψ : Dual k C) :
    ψ * φ ∈ vanishing k C :=
  fun g hg => by rw [dual_mul_apply_groupLike _ _ hg, hφ g hg, mul_zero]

/-- A subspace with a projection along which every product vanishes is a subcoalgebra. -/
theorem isSubcoalgebra_of_forall_mul [FiniteDimensional k C] {P : Submodule k (Dual k C)}
    {W : Submodule k C}
    (hl : ∀ φ ∈ P, ∀ ψ, φ * ψ ∈ P) (hr : ∀ φ ∈ P, ∀ ψ, ψ * φ ∈ P)
    (hW : ∀ x, x ∈ W ↔ ∀ φ ∈ P, φ x = 0)
    (hP : ∀ φ : Dual k C, (∀ x ∈ W, φ x = 0) → φ ∈ P) : W.IsSubcoalgebra := by
  intro x hx
  obtain ⟨V, hV⟩ := W.exists_isCompl
  set π : C →ₗ[k] C := W.subtype ∘ₗ W.projectionOnto V hV with hπ
  have hπW : ∀ y, π y ∈ W := fun y => (W.projectionOnto V hV y).2
  have hπid : ∀ y ∈ W, π y = y := fun y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hV ⟨y, hy⟩)
  have e : TensorProduct.map π π (comul (R := k) x) = comul (R := k) x := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun F => ?_)
    rw [map_sub, sub_eq_zero]
    obtain ⟨s, rfl⟩ := (Hopf.Dual.dualDistribEquiv k C).surjective F
    simp only [Hopf.Dual.dualDistribEquiv_apply]
    induction s with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul φ ψ =>
      set φ' : Dual k C :=
        (Hopf.Dual.linearEquiv k C).symm (Hopf.Dual.linearEquiv k C φ ∘ₗ π) with hφ'
      set ψ' : Dual k C :=
        (Hopf.Dual.linearEquiv k C).symm (Hopf.Dual.linearEquiv k C ψ ∘ₗ π) with hψ'
      have hmap : ∀ t, Hopf.Dual.dualDistrib k C (φ ⊗ₜ ψ) (TensorProduct.map π π t) =
          Hopf.Dual.dualDistrib k C (φ' ⊗ₜ ψ') t := fun t => by
        induction t with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v => simp [hφ', hψ']
      have h1 : ((φ - φ') * ψ) x = 0 :=
        (hW x).1 hx _ (hl _ (hP _ fun y hy => by simp [hφ', hπid y hy]) _)
      have h2 : (φ' * (ψ - ψ')) x = 0 :=
        (hW x).1 hx _ (hr _ (hP _ fun y hy => by simp [hψ', hπid y hy]) _)
      rw [sub_mul, Hopf.Dual.sub_apply, sub_eq_zero] at h1
      rw [mul_sub, Hopf.Dual.sub_apply, sub_eq_zero] at h2
      rw [hmap, ← Hopf.Dual.mul_apply_eq_dualDistrib, ← Hopf.Dual.mul_apply_eq_dualDistrib, ← h2,
        h1]
  have hrange : LinearMap.range (TensorProduct.map π π) ≤
      Submodule.map₂ (TensorProduct.mk k C C) W W := by
    rw [TensorProduct.range_map]
    exact Submodule.map₂_le_map₂ (by rintro _ ⟨a, rfl⟩; exact hπW a)
      (by rintro _ ⟨a, rfl⟩; exact hπW a)
  exact e ▸ hrange ⟨_, rfl⟩

/-- The forms dual to finitely many group-like elements. -/
theorem exists_dual_isGroupLikeElem {s : Finset C} (hs : ∀ g ∈ s, IsGroupLikeElem k g) {g : C}
    (hg : g ∈ s) : ∃ φ : Dual k C, φ g = 1 ∧ ∀ h ∈ s, h ≠ g → φ h = 0 := by
  have hli : LinearIndependent k fun a : (s : Set C) => (a : C) :=
    linearIndepOn_isGroupLikeElem.mono (fun a ha => hs a ha)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (Finsupp.lapply (⟨g, hg⟩ : (s : Set C)) ∘ₗ hli.repr)
  have key : ∀ a : (s : Set C),
      φ a = Finsupp.single a (1 : k) (⟨g, hg⟩ : (s : Set C)) := fun a => by
    have h := LinearMap.congr_fun hφ ⟨(a : C), Submodule.subset_span ⟨a, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      hli.repr_eq_single a ⟨(a : C), _⟩ rfl] at h
    simpa using h
  refine ⟨WithConv.toConv φ, ?_, fun h hh hne => ?_⟩
  · exact (key ⟨g, hg⟩).trans (Finsupp.single_eq_same ..)
  · exact (key ⟨h, hh⟩).trans (Finsupp.single_eq_of_ne' fun e => hne (congrArg Subtype.val e))

/-- A non-zero subcoalgebra in the span of the group-like elements contains one of them. -/
theorem exists_isGroupLikeElem_mem {D : Submodule k C} (hD : D.IsSubcoalgebra) (h0 : D ≠ ⊥)
    (hle : D ≤ Submodule.span k {g : C | IsGroupLikeElem k g}) :
    ∃ g ∈ D, IsGroupLikeElem k g := by
  classical
  obtain ⟨x, hx, hx0⟩ := D.ne_bot_iff.1 h0
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_span_finite_of_mem_span (hle hx)
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset.1 hxs
  obtain ⟨g, hg, hcg⟩ : ∃ g ∈ s, c g ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (hc.2 ▸ Finset.sum_eq_zero fun a ha => by rw [h a ha, zero_smul])
  obtain ⟨φ, hφ, hφ'⟩ := exists_dual_isGroupLikeElem (fun a ha => hs ha) hg
  -- contract the coproduct of `x` with the form dual to `g`
  let L : C ⊗[k] C →ₗ[k] C := (TensorProduct.lid k C).toLinearMap ∘ₗ φ.ofConv.rTensor C
  have hmem : L (comul (R := k) x) ∈ D := by
    have hle' : Submodule.map₂ (TensorProduct.mk k C C) D D ≤ D.comap L :=
      Submodule.map₂_le.2 fun a _ b hb => by
        simpa [L] using D.smul_mem (φ a) hb
    exact hle' (hD x hx)
  have hval : L (comul (R := k) x) = c g • g := by
    rw [← hc.2, map_sum, map_sum, Finset.sum_eq_single g (fun a ha hne => ?_)
      fun h => absurd hg h]
    · simp [L, (hs hg).comul_eq_tmul_self, hφ]
    · simp [L, (hs ha).comul_eq_tmul_self, hφ' a ha hne]
  rw [hval] at hmem
  exact ⟨g, (D.smul_mem_iff hcg).1 hmem, hs hg⟩

/-- A non-zero finite-dimensional subcoalgebra contains a simple one. -/
theorem exists_simple_le [FiniteDimensional k C] {D : Submodule k C} (hD : D.IsSubcoalgebra)
    (h0 : D ≠ ⊥) : ∃ E ≤ D, E.IsSimpleSubcoalgebra := by
  obtain ⟨E, ⟨hED, hE, hE0⟩, hmin⟩ := (wellFounded_lt (α := Submodule k C)).has_min
    {E : Submodule k C | E ≤ D ∧ E.IsSubcoalgebra ∧ E ≠ ⊥} ⟨D, le_rfl, hD, h0⟩
  refine ⟨E, hED, hE, hE0, fun E' hle hE' => ?_⟩
  by_contra h
  push Not at h
  exact hmin E' ⟨hle.trans hED, hE', h.1⟩ (hle.lt_of_ne h.2)

/-- Every proper two-sided ideal of the dual of a pointed coalgebra vanishes at a group-like
element. -/
theorem exists_isGroupLikeElem_forall_eq_zero [FiniteDimensional k C]
    (hC : Coalgebra.IsPointed k C) {P : Submodule k (Dual k C)}
    (hl : ∀ φ ∈ P, ∀ ψ, φ * ψ ∈ P) (hr : ∀ φ ∈ P, ∀ ψ, ψ * φ ∈ P) (h1 : (1 : Dual k C) ∉ P) :
    ∃ g : C, IsGroupLikeElem k g ∧ ∀ φ ∈ P, φ g = 0 := by
  set P' : Submodule k (Module.Dual k C) := P.map (Hopf.Dual.linearEquiv k C).toLinearMap with hP'
  set W := P'.dualCoannihilator with hW
  have hmem : ∀ x, x ∈ W ↔ ∀ φ ∈ P, φ x = 0 := fun x => by
    rw [hW, Submodule.mem_dualCoannihilator]
    simp only [hP', Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  have hperp : ∀ φ : Dual k C, (∀ x ∈ W, φ x = 0) → φ ∈ P := fun φ hφ => by
    have hmem' : Hopf.Dual.linearEquiv k C φ ∈ W.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).2 hφ
    rw [hW, Subspace.dualCoannihilator_dualAnnihilator_eq, hP', Submodule.mem_map] at hmem'
    obtain ⟨ψ, hψ, e⟩ := hmem'
    rwa [(Hopf.Dual.linearEquiv k C).injective e] at hψ
  have hsub := isSubcoalgebra_of_forall_mul hl hr hmem hperp
  have hne : W ≠ ⊥ := fun h => h1 (hperp 1 fun x hx => by
    rw [h, Submodule.mem_bot] at hx
    rw [hx, map_zero])
  obtain ⟨E, hEW, hE⟩ := exists_simple_le hsub hne
  obtain ⟨g, hgE, hg⟩ := exists_isGroupLikeElem_mem hE.isSubcoalgebra hE.ne_bot
    (hC ▸ le_iSup₂ (f := fun (D : Submodule k C) (_ : D.IsSimpleSubcoalgebra) => D) E hE)
  exact ⟨g, hg, (hmem g).1 (hEW hgE)⟩

/-- The forms vanishing on the group-like elements lie in the Jacobson radical. -/
theorem mem_jacobson_of_mem_vanishing [FiniteDimensional k C] (hC : Coalgebra.IsPointed k C)
    {φ : Dual k C} (hφ : φ ∈ vanishing k C) : φ ∈ Ring.jacobson (Dual k C) := by
  have : IsArtinianRing (Dual k C) := IsArtinianRing.of_finite k (Dual k C)
  set R := Dual k C ⧸ Ring.jacobson (Dual k C)
  set π : Dual k C →+* R := Ideal.Quotient.mk _
  -- a complement of the image, a left ideal
  let I : Ideal R :=
    { carrier := π '' (vanishing k C : Set (Dual k C))
      zero_mem' := ⟨0, (vanishing k C).zero_mem, map_zero π⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, map_add π a b⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, rfl⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact ⟨b * a, mul_mem_vanishing_left ha b, map_mul π b a⟩ }
  obtain ⟨L, hL⟩ := exists_isCompl I
  let P : Submodule k (Dual k C) :=
    { carrier := {a | ∀ m ∈ vanishing k C, π (m * a) = 0}
      zero_mem' := fun m _ => by simp
      add_mem' := fun ha hb m hm => by simp [mul_add, ha m hm, hb m hm]
      smul_mem' := fun c a ha m hm => by
        rw [mul_smul_comm, ← smul_mul_assoc]
        exact ha _ ((vanishing k C).smul_mem c hm) }
  by_contra hne
  have h1 : (1 : Dual k C) ∉ P := fun h => hne <| Ideal.Quotient.eq_zero_iff_mem.1 (by
    simpa using h φ hφ)
  obtain ⟨g, hg, hPg⟩ := exists_isGroupLikeElem_forall_eq_zero hC (P := P)
    (fun a ha b m hm => by rw [← mul_assoc, map_mul, ha m hm, zero_mul])
    (fun a ha b m hm => by rw [← mul_assoc]; exact ha _ (mul_mem_vanishing_right hm b)) h1
  -- split the unit along the complement
  obtain ⟨u, hu, l, hl, hul⟩ := Submodule.mem_sup.1
    (hL.sup_eq_top.symm ▸ Submodule.mem_top : (1 : R) ∈ I ⊔ L)
  obtain ⟨a, ha, rfl⟩ := hu
  have hmem : (1 - a : Dual k C) ∈ P := fun m hm => by
    have hb : π (1 - a) = l := by rw [map_sub, map_one, ← hul, add_sub_cancel_left]
    rw [map_mul, hb]
    refine (Submodule.disjoint_def.1 hL.disjoint) _ ?_ (L.smul_mem (π m) hl)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective l
    exact ⟨m * b, mul_mem_vanishing_right hm b, map_mul π m b⟩
  have := hPg _ hmem
  rw [Hopf.Dual.sub_apply, ha g hg, sub_zero, Hopf.Dual.one_apply, hg.counit_eq_one] at this
  exact one_ne_zero this

/-- **The forms vanishing on the group-like elements are nilpotent.** -/
theorem exists_vanishing_pow_eq_bot [FiniteDimensional k C] (hC : Coalgebra.IsPointed k C) :
    ∃ N : ℕ, vanishing k C ^ N = ⊥ := by
  have : IsArtinianRing (Dual k C) := IsArtinianRing.of_finite k (Dual k C)
  obtain ⟨N, hN⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson (Dual k C)))
  refine ⟨N, eq_bot_iff.2 fun x hx => ?_⟩
  suffices ∀ n, ∀ y ∈ vanishing k C ^ n, y ∈ Ring.jacobson (Dual k C) ^ n by
    have := this N x hx
    rwa [hN] at this
  intro n
  induction n with
  | zero => intro y _; simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    intro y hy
    rw [Submodule.pow_succ] at hy ⊢
    exact Submodule.mul_induction_on hy
      (fun a ha b hb => Ideal.mul_mem_mul (ih a ha) (mem_jacobson_of_mem_vanishing hC hb))
      fun a b ha hb => add_mem ha hb

end GarsideBaxter.FiniteGeneration.Pointed
