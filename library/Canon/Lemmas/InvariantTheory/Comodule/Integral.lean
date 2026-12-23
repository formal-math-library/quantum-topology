/-
The normalised integral of a commutative Hopf algebra with completely reducible coactions.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Complete reducibility gives a normalised integral

Let `H` be a commutative Hopf algebra over a field such that every stable submodule of a
finite-dimensional stable submodule of `H` has a stable complement in it.  Then on each
finite-dimensional stable submodule containing `1` there is exactly one invariant functional
with value one at `1`, and these glue to an integral; composed with the antipode it becomes a
normalised integral in the sense of `RightComodule.IsNormalizedIntegral`.

## Main results

* `RightComodule.exists_isNormalizedIntegral`: existence of a normalised integral.
-/

noncomputable section

open Coalgebra TensorProduct HopfAlgebra WithConv

namespace RightComodule

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A functional is invariant on a submodule when its contraction with the first leg of the
comultiplication is the functional times one there. -/
def IsInvariantFunctionalOn (W : Submodule k H) (g : H →ₗ[k] k) : Prop :=
  ∀ w ∈ W, TensorProduct.lid k H (g.rTensor H (comul w)) = g w • (1 : H)

/-- Stable submodules have complements inside finite-dimensional stable submodules of `H`. -/
def HasStableComplements (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H] : Prop :=
  ∀ W N : Submodule k H, Module.Finite k W → (RightComodule.self k H).IsStable W →
    (RightComodule.self k H).IsStable N → N ≤ W →
      ∃ N' : Submodule k H, (RightComodule.self k H).IsStable N' ∧ N ⊓ N' = ⊥ ∧ N ⊔ N' = W

/-- The antipode of a commutative Hopf algebra is an involution. -/
theorem antipode_antipode_of_commRing (h : H) :
    antipode k (antipode k h) = h := by
  have := inv_inv (toConv (AlgHom.id k H))
  exact DFunLike.congr_fun (congrArg WithConv.ofConv this) h

/-- The line through `1` is stable. -/
theorem isStable_span_one : (RightComodule.self k H).IsStable (k ∙ (1 : H)) := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨⟨a • 1, hx⟩ ⊗ₜ 1, ?_⟩
  show _ = comul (R := k) (a • (1 : H))
  simp [Algebra.TensorProduct.one_def, smul_tmul']

/-- A functional that kills `N` kills, on the first leg, the tensor product with `N`. -/
theorem lid_rTensor_eq_zero_of_mem_range {N : Submodule k H} {g : H →ₗ[k] k}
    (hg : ∀ n ∈ N, g n = 0) {x : H ⊗[k] H} (hx : x ∈ LinearMap.range (N.subtype.rTensor H)) :
    TensorProduct.lid k H (g.rTensor H x) = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [← LinearMap.rTensor_comp_apply,
    show g ∘ₗ N.subtype = 0 from LinearMap.ext fun n ↦ hg n n.2]
  simp

/-- An invariant functional with value one at `1` exists on every finite-dimensional stable
submodule containing `1`. -/
theorem exists_isInvariantFunctionalOn [Nontrivial H] (hH : HasStableComplements k H)
    {W : Submodule k H} (hfin : Module.Finite k W) (hW : (RightComodule.self k H).IsStable W)
    (h1 : (1 : H) ∈ W) : ∃ g : H →ₗ[k] k, g 1 = 1 ∧ IsInvariantFunctionalOn W g := by
  obtain ⟨N', hN', hinf, hsup⟩ :=
    hH W _ hfin hW isStable_span_one (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1))
  have hnot : (1 : H) ∉ N' := fun h ↦ one_ne_zero (α := H) <| by
    have : (1 : H) ∈ (k ∙ (1 : H)) ⊓ N' := ⟨Submodule.mem_span_singleton_self 1, h⟩
    rwa [hinf, Submodule.mem_bot] at this
  obtain ⟨g₀, hg₀, hgN⟩ : ∃ g₀ : H →ₗ[k] k, g₀ 1 ≠ 0 ∧ ∀ n ∈ N', g₀ n = 0 := by
    obtain ⟨f, hf, hfN⟩ := N'.exists_le_ker_of_notMem hnot
    exact ⟨f, hf, fun n hn ↦ hfN hn⟩
  refine ⟨(g₀ 1)⁻¹ • g₀, by simp [hg₀], fun w hw ↦ ?_⟩
  rw [← hsup, Submodule.mem_sup] at hw
  obtain ⟨a, ha, n, hn, rfl⟩ := hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  have := lid_rTensor_eq_zero_of_mem_range hgN (hN' n hn)
  simp only [RightComodule.self] at this
  simp [map_add, LinearMap.rTensor_smul, this, hgN n hn, Algebra.TensorProduct.one_def, hg₀,
    smul_smul, mul_comm]

/-- Two invariant functionals that agree at `1` agree on a finite-dimensional stable submodule
containing `1`. -/
theorem IsInvariantFunctionalOn.eq_of_apply_one (hH : HasStableComplements k H)
    {W : Submodule k H} (hfin : Module.Finite k W) (hW : (RightComodule.self k H).IsStable W)
    {g g' : H →ₗ[k] k} (hg : IsInvariantFunctionalOn W g)
    (hg' : IsInvariantFunctionalOn W g') (h : g 1 = g' 1) {w : H} (hw : w ∈ W) :
    g w = g' w := by
  set d := g - g' with hd_def
  have hd : IsInvariantFunctionalOn W d := fun x hx ↦ by
    simp [d, LinearMap.rTensor_sub, map_sub, hg x hx, hg' x hx, sub_smul]
  set N := W ⊓ LinearMap.ker d with hN_def
  have hNs : (RightComodule.self k H).IsStable N := by
    intro x ⟨hxW, hxd⟩
    obtain ⟨y, hy⟩ := hW x hxW
    let j : N →ₗ[k] W := Submodule.inclusion inf_le_left
    have hex : Function.Exact j (d ∘ₗ W.subtype) := by
      intro z
      refine ⟨fun hz ↦ ⟨⟨z, z.2, hz⟩, rfl⟩, ?_⟩
      rintro ⟨n, rfl⟩
      exact n.2.2
    have hy0 : (d ∘ₗ W.subtype).rTensor H y = 0 := by
      refine (TensorProduct.lid k H).injective ?_
      rw [LinearMap.rTensor_comp_apply, hy]
      show TensorProduct.lid k H (d.rTensor H (comul x)) = _
      rw [hd x hxW, LinearMap.mem_ker.mp hxd, zero_smul, map_zero]
    obtain ⟨y', rfl⟩ := (Module.Flat.rTensor_exact H hex y).mp hy0
    exact ⟨y', by rw [← hy, ← LinearMap.rTensor_comp_apply]; rfl⟩
  obtain ⟨N', hN', hinf, hsup⟩ := hH W N hfin hW hNs inf_le_left
  have hN'le : N' ≤ W := hsup ▸ le_sup_right
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← hd_def]
  rw [← hsup, Submodule.mem_sup] at hw
  obtain ⟨a, ha, n, hn, rfl⟩ := hw
  rw [map_add, LinearMap.mem_ker.mp ha.2, zero_add]
  by_contra hne
  -- every element of `N'` is a multiple of `n`
  have hline : ∀ x ∈ N', x = (d x * (d n)⁻¹) • n := fun x hx ↦ by
    have hmem : x - (d x * (d n)⁻¹) • n ∈ N ⊓ N' := by
      refine ⟨⟨sub_mem (hN'le hx) (W.smul_mem _ (hN'le hn)), ?_⟩,
        sub_mem hx (N'.smul_mem _ hn)⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ hne, mul_one, sub_self]
    rwa [hinf, Submodule.mem_bot, sub_eq_zero] at hmem
  obtain ⟨y, hy⟩ := hN' n hn
  obtain ⟨z, hz⟩ : ∃ z : H, comul (R := k) n = n ⊗ₜ z := by
    rw [show comul (R := k) n = (RightComodule.self k H).coact n from rfl, ← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x c =>
      refine ⟨(d x * (d n)⁻¹) • c, ?_⟩
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
      conv_lhs => rw [hline x x.2]
      rw [smul_tmul]
    | add u v hu hv =>
      obtain ⟨p, hp⟩ := hu
      obtain ⟨q, hq⟩ := hv
      exact ⟨p + q, by rw [map_add, hp, hq, tmul_add]⟩
  have hz1 : z = 1 := by
    have := hd n (hN'le hn)
    rw [hz, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at this
    exact smul_right_injective H hne this
  have hn1 : n = counit (R := k) n • (1 : H) := by
    have := congrArg (TensorProduct.lid k H) (Coalgebra.rTensor_counit_comul (R := k) n)
    rw [hz, hz1, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      one_smul] at this
    exact this.symm
  exact hne (by rw [hn1, map_smul, hd_def, LinearMap.sub_apply, h, sub_self, smul_zero])

/-- A commutative Hopf algebra with stable complements has a normalised integral. -/
theorem exists_isNormalizedIntegral [Nontrivial H] (hH : HasStableComplements k H) :
    ∃ μ : H →ₗ[k] k, IsNormalizedIntegral μ := by
  classical
  have hex : ∀ h : H, ∃ W : Submodule k H, h ∈ W ∧ (1 : H) ∈ W ∧ Module.Finite k W ∧
      (RightComodule.self k H).IsStable W := fun h ↦ by
    obtain ⟨V, hV, hVf, hVs⟩ := (RightComodule.self k H).exists_finite_stable h
    exact ⟨V ⊔ (k ∙ 1), Submodule.mem_sup_left hV,
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self 1), inferInstance,
      hVs.sup isStable_span_one⟩
  choose W hmem h1 hfin hst using hex
  have hg : ∀ h, ∃ g : H →ₗ[k] k, g 1 = 1 ∧ IsInvariantFunctionalOn (W h) g :=
    fun h ↦ exists_isInvariantFunctionalOn hH (hfin h) (hst h) (h1 h)
  choose g hg1 hginv using hg
  -- the value at `h` of the local functional does not depend on the submodule
  have hkey : ∀ (V : Submodule k H), Module.Finite k V →
      (RightComodule.self k H).IsStable V → ∀ f : H →ₗ[k] k, f 1 = 1 →
      IsInvariantFunctionalOn V f → (1 : H) ∈ V → ∀ h ∈ V, g h h = f h :=
    fun V hVf hVs f hf1 hf hV1 h hv ↦ by
      obtain ⟨f', hf'1, hf'⟩ := exists_isInvariantFunctionalOn hH
        (W := W h ⊔ V) inferInstance ((hst h).sup hVs) (Submodule.mem_sup_left (h1 h))
      rw [IsInvariantFunctionalOn.eq_of_apply_one hH (hfin h) (hst h) (hginv h)
          (fun x hx ↦ hf' x (Submodule.mem_sup_left hx)) (by rw [hg1, hf'1]) (hmem h),
        IsInvariantFunctionalOn.eq_of_apply_one hH hVf hVs
          (fun x hx ↦ hf' x (Submodule.mem_sup_right hx)) hf (by rw [hf'1, hf1]) hv]
  let μ₀ : H →ₗ[k] k :=
    { toFun := fun h ↦ g h h
      map_add' := fun a b ↦ by
        obtain ⟨f, hf1, hf⟩ := exists_isInvariantFunctionalOn hH (W := W a ⊔ W b) inferInstance
          ((hst a).sup (hst b)) (Submodule.mem_sup_left (h1 a))
        have h1' : (1 : H) ∈ W a ⊔ W b := Submodule.mem_sup_left (h1 a)
        rw [hkey _ inferInstance ((hst a).sup (hst b)) f hf1 hf h1' a
            (Submodule.mem_sup_left (hmem a)),
          hkey _ inferInstance ((hst a).sup (hst b)) f hf1 hf h1' b
            (Submodule.mem_sup_right (hmem b)),
          hkey _ inferInstance ((hst a).sup (hst b)) f hf1 hf h1' (a + b)
            (add_mem (Submodule.mem_sup_left (hmem a)) (Submodule.mem_sup_right (hmem b))),
          map_add]
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, hkey _ (hfin a) (hst a) (g a) (hg1 a) (hginv a) (h1 a) (c • a)
          ((W a).smul_mem c (hmem a)), map_smul] }
  have hμ₀one : μ₀ 1 = 1 := hg1 1
  have hμ₀ : ∀ h, TensorProduct.lid k H (μ₀.rTensor H (comul h)) = μ₀ h • (1 : H) := fun h ↦ by
    obtain ⟨y, hy⟩ := hst h h (hmem h)
    have : μ₀ ∘ₗ (W h).subtype = g h ∘ₗ (W h).subtype := LinearMap.ext fun v ↦
      hkey _ (hfin h) (hst h) (g h) (hg1 h) (hginv h) (h1 h) v v.2
    refine Eq.trans ?_ (hginv h h (hmem h))
    rw [show comul (R := k) h = (RightComodule.self k H).coact h from rfl, ← hy,
      ← LinearMap.rTensor_comp_apply, this, LinearMap.rTensor_comp_apply]
  refine ⟨μ₀ ∘ₗ antipode k (A := H), by simp [hμ₀one], fun h ↦ ?_⟩
  -- transport along the antipode
  have hc := hμ₀ (antipode k h)
  have key : ∀ z : H ⊗[k] H, TensorProduct.rid k H ((μ₀ ∘ₗ antipode k (A := H)).lTensor H z) =
      antipode k (TensorProduct.lid k H (μ₀.rTensor H (TensorProduct.map (antipode k) (antipode k)
        (TensorProduct.comm k H H z)))) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [map_smul, antipode_antipode_of_commRing]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [key, ← Hopf.comul_antipode, hc, map_smul, antipode_one]
  rfl

end RightComodule
