/-
Subcoalgebras of a finite-dimensional coalgebra and ideals of its dual algebra.
-/
import Canon.Lemmas.Hopf.Dual
import Canon.RingTheory.Coalgebra.Semisimple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Ring

/-!
# A semisimple dual algebra and a direct sum of simple subcoalgebras

A linear form acts on a coalgebra from the left and from the right (`hitL`, `hitR`); a subspace
is a subcoalgebra iff both actions keep it.  So complements of ideals of the dual algebra give
complements of subcoalgebras, and the radical of the dual algebra kills every simple one.

* `HandleCalculus.Coalg.isSemisimpleRing_dual_iff`: the dual algebra is semisimple iff the
  coalgebra is a direct sum of simple subcoalgebras.
-/

open TensorProduct Coalgebra

noncomputable section

namespace HandleCalculus.Coalg

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The action `f ⇀ x = x₁ f(x₂)`. -/
def hitL (f : Hopf.Dual k C) : C →ₗ[k] C :=
  (TensorProduct.rid k C).toLinearMap ∘ₗ (Hopf.Dual.linearEquiv k C f).lTensor C ∘ₗ comul

/-- The action `x ↼ f = f(x₁) x₂`. -/
def hitR (f : Hopf.Dual k C) : C →ₗ[k] C :=
  (TensorProduct.lid k C).toLinearMap ∘ₗ (Hopf.Dual.linearEquiv k C f).rTensor C ∘ₗ comul

/-- The convolution product on one element. -/
theorem mul_apply (f g : Hopf.Dual k C) (x : C) :
    (f * g) x = LinearMap.mul' k k (TensorProduct.map (Hopf.Dual.linearEquiv k C f)
      (Hopf.Dual.linearEquiv k C g) (comul x)) :=
  rfl

theorem apply_hitL (f g : Hopf.Dual k C) (x : C) : g (hitL f x) = (g * f) x := by
  rw [mul_apply]
  simp only [hitL, LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add u v hu hv => simp [map_add, hu, hv]

theorem apply_hitR (f g : Hopf.Dual k C) (x : C) : g (hitR f x) = (f * g) x := by
  rw [mul_apply]
  simp only [hitR, LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v hu hv => simp [map_add, hu, hv]

omit [Coalgebra k C] in
/-- The linear forms separate the points. -/
theorem eq_of_apply_eq {x y : C} (h : ∀ g : Hopf.Dual k C, g x = g y) : x = y :=
  (Module.forall_dual_apply_eq_zero_iff k (x - y)).1
    (fun φ => by
      have := h ((Hopf.Dual.linearEquiv k C).symm φ)
      simpa [sub_eq_zero] using this) |> sub_eq_zero.1

theorem hitL_mul (f g : Hopf.Dual k C) (x : C) : hitL f (hitL g x) = hitL (f * g) x :=
  eq_of_apply_eq fun a => by rw [apply_hitL, apply_hitL, apply_hitL, mul_assoc]

theorem hitR_hitL (f g : Hopf.Dual k C) (x : C) : hitR f (hitL g x) = hitL g (hitR f x) :=
  eq_of_apply_eq fun a => by
    rw [apply_hitR, apply_hitL, apply_hitL, apply_hitR, mul_assoc]

theorem hitL_one (x : C) : hitL (1 : Hopf.Dual k C) x = x :=
  eq_of_apply_eq fun a => by rw [apply_hitL, mul_one]

/-- A subspace kept by both actions. -/
def IsStable (D : Submodule k C) : Prop :=
  ∀ f : Hopf.Dual k C, ∀ x ∈ D, hitL f x ∈ D ∧ hitR f x ∈ D

/-- A subcoalgebra is kept by both actions. -/
theorem isStable_of_isSubcoalgebra {D : Submodule k C} (h : D.IsSubcoalgebra) : IsStable D :=
  fun f x hx => by
    constructor
    · have hle : Submodule.map₂ (TensorProduct.mk k C C) D D ≤
          D.comap ((TensorProduct.rid k C).toLinearMap ∘ₗ
            (Hopf.Dual.linearEquiv k C f).lTensor C) :=
        Submodule.map₂_le.mpr fun y hy z _ => by simpa using D.smul_mem (f z) hy
      exact hle (h x hx)
    · have hle : Submodule.map₂ (TensorProduct.mk k C C) D D ≤
          D.comap ((TensorProduct.lid k C).toLinearMap ∘ₗ
            (Hopf.Dual.linearEquiv k C f).rTensor C) :=
        Submodule.map₂_le.mpr fun y _ z hz => by simpa using D.smul_mem (f y) hz
      exact hle (h x hx)

omit [Coalgebra k C] in
/-- Tensors on which all pairs of forms agree are equal. -/
theorem tensor_eq {z z' : C ⊗[k] C}
    (h : ∀ φ ψ : C →ₗ[k] k, LinearMap.mul' k k (TensorProduct.map φ ψ z) =
      LinearMap.mul' k k (TensorProduct.map φ ψ z')) : z = z' := by
  let b := Module.Free.chooseBasis k C
  have key : ∀ (i j) (w : C ⊗[k] C), (b.tensorProduct b).repr w (i, j) =
      LinearMap.mul' k k (TensorProduct.map (b.coord i) (b.coord j) w) := by
    intro i j w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [mul_comm]
    | add u v hu hv => simp [map_add, hu, hv]
  exact (b.tensorProduct b).ext_elem fun ⟨i, j⟩ => by rw [key, key, h]

/-- A subspace kept by both actions is a subcoalgebra. -/
theorem isSubcoalgebra_of_isStable {D : Submodule k C} (h : IsStable D) : D.IsSubcoalgebra := by
  obtain ⟨E, hE⟩ := D.exists_isCompl
  let π : C →ₗ[k] C := D.subtype ∘ₗ D.projectionOnto E hE
  have hπ : ∀ y, π y ∈ D := fun y => (D.projectionOnto E hE y).2
  have hπD : ∀ y ∈ D, π y = y := fun y hy => by
    show ((D.projectionOnto E hE y : D) : C) = y
    rw [show y = ((⟨y, hy⟩ : D) : C) from rfl, Submodule.projectionOnto_apply_left]
  intro x hx
  let of (φ : C →ₗ[k] k) : Hopf.Dual k C := (Hopf.Dual.linearEquiv k C).symm φ
  have he : TensorProduct.map π π (comul (R := k) x) = comul x := tensor_eq fun φ ψ => by
    have hm : ∀ α β : C →ₗ[k] k,
        LinearMap.mul' k k (TensorProduct.map α β (comul x)) = (of α * of β) x :=
      fun α β => rfl
    rw [TensorProduct.map_map]
    rw [hm, hm]
    have e1 : (of (φ ∘ₗ π) * of (ψ ∘ₗ π)) x = φ (π (hitL (of (ψ ∘ₗ π)) x)) := by
      rw [← apply_hitL]; rfl
    have e2 : (of φ * of (ψ ∘ₗ π)) x = ψ (π (hitR (of φ) x)) := by rw [← apply_hitR]; rfl
    rw [e1, hπD _ (h _ x hx).1,
      show φ (hitL (of (ψ ∘ₗ π)) x) = (of φ * of (ψ ∘ₗ π)) x from (apply_hitL _ (of φ) x),
      e2, hπD _ (h _ x hx).2]
    exact apply_hitR (of φ) (of ψ) x
  have hle : ∀ z : C ⊗[k] C,
      TensorProduct.map π π z ∈ Submodule.map₂ (TensorProduct.mk k C C) D D := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => exact Submodule.apply_mem_map₂ _ (hπ u) (hπ v)
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  exact he ▸ hle (comul x)

variable [FiniteDimensional k C]

/-- The dual algebra is Artinian. -/
instance : IsArtinianRing (Hopf.Dual k C) := IsArtinianRing.of_finite k _

/-- If simple subcoalgebras span the coalgebra, the dual algebra is semisimple: the radical,
being nilpotent, kills each of them. -/
theorem isSemisimpleRing_dual_of_sSup {S : Set (Submodule k C)}
    (hS : ∀ D ∈ S, D.IsSimpleSubcoalgebra) (htop : sSup S = ⊤) :
    IsSemisimpleRing (Hopf.Dual k C) := by
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro f hf
  obtain ⟨m, hm⟩ : IsNilpotent (Ring.jacobson (Hopf.Dual k C)) := IsSemiprimaryRing.isNilpotent
  set J := Ring.jacobson (Hopf.Dual k C)
  have hkill : ∀ D ∈ S, ∀ x ∈ D, hitL f x = 0 := by
    intro D hD x hx
    have hst := isStable_of_isSubcoalgebra (hS D hD).isSubcoalgebra
    set E := Submodule.span k {y : C | ∃ j ∈ J, ∃ z ∈ D, hitL j z = y}
    have hED : E ≤ D := Submodule.span_le.2 fun y ⟨j, _, z, hz, e⟩ => e ▸ (hst j z hz).1
    have hgen : hitL f x ∈ E := Submodule.subset_span ⟨f, hf, x, hx, rfl⟩
    have hEst : IsStable E := by
      intro g y hy
      constructor
      · refine (Submodule.span_le (p := E.comap (hitL g))).2 ?_ hy
        rintro _ ⟨j, hj, z, hz, rfl⟩
        exact Submodule.subset_span ⟨g * j, J.mul_mem_left g hj, z, hz, (hitL_mul g j z).symm⟩
      · refine (Submodule.span_le (p := E.comap (hitR g))).2 ?_ hy
        rintro _ ⟨j, hj, z, hz, rfl⟩
        exact Submodule.subset_span ⟨j, hj, hitR g z, (hst g z hz).2, (hitR_hitL g j z).symm⟩
    rcases (hS D hD).eq_bot_or_eq E hED (isSubcoalgebra_of_isStable hEst) with h0 | h0
    · rwa [h0, Submodule.mem_bot] at hgen
    · exfalso
      have key : ∀ l ≤ m, ∀ g ∈ J ^ (m - l), ∀ y ∈ D, hitL g y = 0 := by
        intro l
        induction l with
        | zero =>
          intro _ g hg y _
          rw [Nat.sub_zero, hm] at hg
          rw [show g = 0 from hg]
          exact eq_of_apply_eq fun a => by rw [apply_hitL, mul_zero, map_zero]; rfl
        | succ l ih =>
          intro hl g hg y hy
          rw [← h0] at hy
          refine (Submodule.span_le (p := LinearMap.ker (hitL g))).2 ?_ hy
          rintro _ ⟨j, hj, z, hz, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, hitL_mul]
          refine ih (by omega) _ ?_ z hz
          rw [show m - l = m - (l + 1) + 1 by omega, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
          exact Ideal.mul_mem_mul hg hj
      refine (hS D hD).ne_bot (eq_bot_iff.2 fun y hy => ?_)
      have := key m le_rfl 1 (by rw [Nat.sub_self, Submodule.pow_zero, Ideal.one_eq_top]; trivial) y hy
      rwa [hitL_one] at this
  refine Hopf.Dual.ext fun x => ?_
  have hx : x ∈ sSup S := htop ▸ trivial
  have : sSup S ≤ LinearMap.ker (Hopf.Dual.linearEquiv k C f) := sSup_le fun D hD y hy => by
    rw [LinearMap.mem_ker, Hopf.Dual.linearEquiv_apply, ← one_mul f, ← apply_hitL,
      hkill D hD y hy, map_zero]
  simpa using this hx

/-- A left ideal with zero products in a semisimple ring is zero. -/
theorem eq_bot_of_mul_eq_zero {A : Type*} [Ring A] [IsSemisimpleRing A] (N : Ideal A)
    (h : ∀ a ∈ N, ∀ b ∈ N, a * b = 0) : N = ⊥ := by
  obtain ⟨N', hN⟩ := exists_isCompl N
  obtain ⟨n, hn, n', hn', e⟩ := Submodule.mem_sup.1
    (hN.sup_eq_top ▸ Submodule.mem_top : (1 : A) ∈ N ⊔ N')
  have h1 : n * n' = n := by
    calc n * n' = n * n + n * n' := by rw [h n hn n hn, zero_add]
      _ = n * (n + n') := (mul_add _ _ _).symm
      _ = n := by rw [e, mul_one]
  have h0 : n = 0 := (Submodule.disjoint_def.1 hN.disjoint) n hn (h1 ▸ N'.mul_mem_left n hn')
  rw [h0, zero_add] at e
  have htop : N' = ⊤ := (Ideal.eq_top_iff_one _).2 (e ▸ hn')
  exact (eq_bot_of_top_isCompl (htop ▸ hN).symm)

/-- In a coalgebra with semisimple dual algebra a subcoalgebra has a complementary one. -/
theorem exists_isCompl_of_isSemisimpleRing [IsSemisimpleRing (Hopf.Dual k C)]
    {D : Submodule k C} (hD : IsStable D) :
    ∃ E : Submodule k C, IsStable E ∧ IsCompl D E := by
  let I : Ideal (Hopf.Dual k C) :=
    { carrier := {f | ∀ x ∈ D, f x = 0}
      add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
      zero_mem' := fun x _ => rfl
      smul_mem' := fun a f hf x hx => by
        show (a * f) x = 0
        rw [← apply_hitR]; exact hf _ (hD a x hx).2 }
  have hI : ∀ f ∈ I, ∀ a, f * a ∈ I := fun f hf a x hx => by
    show (f * a) x = 0
    rw [← apply_hitL]; exact hf _ (hD a x hx).1
  let K : Ideal (Hopf.Dual k C) :=
    { carrier := {g | ∀ f ∈ I, f * g = 0}
      add_mem' := fun ha hb f hf => by rw [mul_add, ha f hf, hb f hf, add_zero]
      zero_mem' := fun f _ => mul_zero f
      smul_mem' := fun a g hg f hf => by
        show f * (a * g) = 0
        rw [← mul_assoc]; exact hg _ (hI f hf a) }
  have hKI : I ⊓ K = ⊥ := eq_bot_of_mul_eq_zero _ fun a ha b hb => hb.2 a ha.1
  obtain ⟨L, hL⟩ := exists_isCompl I
  have hLK : L ≤ K := fun l hl f hf =>
    (Submodule.disjoint_def.1 hL.disjoint) _ (hI f hf l) (L.mul_mem_left f hl)
  let Kk : Submodule k (Module.Dual k C) :=
    (K.restrictScalars k).map (Hopf.Dual.linearEquiv k C).toLinearMap
  refine ⟨Kk.dualCoannihilator, fun f x hx => ?_, ?_, ?_⟩
  · rw [Submodule.mem_dualCoannihilator] at hx
    constructor <;> rw [Submodule.mem_dualCoannihilator] <;> rintro _ ⟨g, hg, rfl⟩
    · show g (hitL f x) = 0
      rw [apply_hitL]
      refine hx _ ⟨g * f, fun a ha => ?_, rfl⟩
      rw [← mul_assoc, hg a ha, zero_mul]
    · show g (hitR f x) = 0
      rw [apply_hitR]
      exact hx _ ⟨f * g, K.mul_mem_left f hg, rfl⟩
  · rw [Submodule.disjoint_def]
    intro x hxD hxE
    refine eq_of_apply_eq (k := k) (y := (0 : C)) fun a => ?_
    obtain ⟨i, hi, l, hl, rfl⟩ := Submodule.mem_sup.1
      (hL.sup_eq_top ▸ Submodule.mem_top : a ∈ I ⊔ L)
    have hl0 : l x = 0 :=
      (Submodule.mem_dualCoannihilator _).1 hxE _ ⟨l, hLK hl, rfl⟩
    rw [Hopf.Dual.add_apply, hi x hxD, hl0, add_zero, map_zero]
  · rw [codisjoint_iff, ← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_top,
      eq_bot_iff]
    intro φ hφ
    rw [Submodule.dualAnnihilator_sup_eq] at hφ
    have h2 : φ ∈ Kk := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Kk)]
      exact hφ.2
    obtain ⟨g, hg, rfl⟩ := h2
    have hgI : g ∈ I := fun x hx => (Submodule.mem_dualAnnihilator _).1 hφ.1 x hx
    have : g ∈ I ⊓ K := ⟨hgI, hg⟩
    rw [hKI, Submodule.mem_bot] at this
    simp [this]

/-- A nonzero subspace kept by both actions contains a simple subcoalgebra. -/
theorem exists_simple_le {D : Submodule k C} (hD : IsStable D) (h0 : D ≠ ⊥) :
    ∃ E ≤ D, E.IsSimpleSubcoalgebra := by
  obtain ⟨E, ⟨hEs, hE0, hED⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt (α := Submodule k C)) {E | IsStable E ∧ E ≠ ⊥ ∧ E ≤ D}
    ⟨D, hD, h0, le_rfl⟩
  refine ⟨E, hED, isSubcoalgebra_of_isStable hEs, hE0, fun F hF hFs => ?_⟩
  by_contra hc
  push Not at hc
  exact hmin F ⟨isStable_of_isSubcoalgebra hFs, hc.1, hF.trans hED⟩ (lt_of_le_of_ne hF hc.2)

omit [FiniteDimensional k C] in
/-- A supremum of subcoalgebras is kept by both actions. -/
theorem isStable_sSup {S : Set (Submodule k C)} (h : ∀ D ∈ S, IsStable D) : IsStable (sSup S) :=
  fun f x hx => by
    constructor
    · exact (sSup_le fun D hD y hy => le_sSup hD ((h D hD) f y hy).1 :
        sSup S ≤ (sSup S).comap (hitL f)) hx
    · exact (sSup_le fun D hD y hy => le_sSup hD ((h D hD) f y hy).2 :
        sSup S ≤ (sSup S).comap (hitR f)) hx

/-- A coalgebra with semisimple dual algebra is a direct sum of simple subcoalgebras. -/
theorem isCosemisimple_of_isSemisimpleRing [IsSemisimpleRing (Hopf.Dual k C)] :
    Coalgebra.IsCosemisimple k C := by
  obtain ⟨M, ⟨S, hS, hind, rfl⟩, hmax⟩ := WellFounded.has_min
    (wellFounded_gt (α := Submodule k C))
    {M | ∃ S : Set (Submodule k C), (∀ D ∈ S, D.IsSimpleSubcoalgebra) ∧ sSupIndep S ∧ sSup S = M}
    ⟨⊥, ∅, fun _ h => h.elim, sSupIndep_empty, sSup_empty⟩
  refine ⟨S, hS, hind, ?_⟩
  by_contra hne
  obtain ⟨E, hE, hc⟩ := exists_isCompl_of_isSemisimpleRing
    (isStable_sSup fun D hD => isStable_of_isSubcoalgebra (hS D hD).isSubcoalgebra)
  have hE0 : E ≠ ⊥ := fun h => hne (eq_top_of_isCompl_bot (h ▸ hc))
  obtain ⟨F, hFE, hF⟩ := exists_simple_le hE hE0
  have hdis : Disjoint F (sSup S) := hc.disjoint.symm.mono_left hFE
  refine hmax (sSup (insert F S)) ⟨insert F S, ?_, ?_, rfl⟩ ?_
  · rintro D (rfl | hD)
    · exact hF
    · exact hS D hD
  · intro D hD
    rcases hD with rfl | hD
    · exact hdis.mono_right (sSup_le_sSup fun G hG => hG.1.resolve_left hG.2)
    · have hsub : sSup (insert F S \ {D}) ≤ sSup (S \ {D}) ⊔ F := sSup_le fun G hG => by
        rcases hG.1 with rfl | hG'
        · exact le_sup_right
        · exact (le_sSup (show G ∈ S \ {D} from ⟨hG', hG.2⟩)).trans le_sup_left
      refine Disjoint.mono_right hsub (Disjoint.disjoint_sup_right_of_disjoint_sup_left (hind hD) ?_)
      exact hdis.symm.mono_left (sup_le (le_sSup hD) (sSup_le_sSup Set.sdiff_subset))
  · rw [sSup_insert]
    exact lt_of_le_of_ne le_sup_right fun e =>
      hF.ne_bot (hdis.eq_bot_of_le (le_sup_left.trans e.ge))

/-- The dual algebra is semisimple iff the coalgebra is a direct sum of simple subcoalgebras. -/
theorem isSemisimpleRing_dual_iff :
    IsSemisimpleRing (Hopf.Dual k C) ↔ Coalgebra.IsCosemisimple k C :=
  ⟨fun _ => isCosemisimple_of_isSemisimpleRing, fun ⟨_, hS, _, htop⟩ =>
    isSemisimpleRing_dual_of_sSup hS htop⟩

end HandleCalculus.Coalg

end
