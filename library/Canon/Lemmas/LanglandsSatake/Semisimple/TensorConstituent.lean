/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootDatum.HighestWeight.LowerBound
import Mathlib.RingTheory.Flat.Basic

/-!
# A highest weight far in the chamber is a constituent of its product with a weight zero

Let `σ` be a finite-dimensional weighted representation of a based root datum with a non-zero
weight space of weight `0`. Far enough in the dominant chamber there is a weight `l` such that
the irreducible representation of highest weight `l` occurs in its product with `σ`.

The multiplicities near the top of the irreducible representations grow with the highest weight
and are bounded by numbers of words, so they are constant far in the chamber. A singular vector
of the product is known by its top coordinate, so there are at most `dim σ_μ` of weight `l + μ`;
as they generate, counting the vectors of weight `l` leaves one of weight `l`.

## Main results

* `LanglandsSatake.exists_stable_multiplicities`: the multiplicities stabilise.
* `LanglandsSatake.topCoordinate_injective`: singular vectors are known by their top coordinate.
* `LanglandsSatake.exists_forall_exists_hom_tensor`: the constituent.
-/

noncomputable section

open Function RootPairing RootPairing.Base RootPairing.Base.WeightRep

open scoped TensorProduct

namespace LanglandsSatake

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] {b : P.Base} {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : WeightRep k b V} {σ : WeightRep k b W}

/-- The multiplicity of the weight `l - β` in the representation of highest weight `l`. -/
def topMultiplicity (k : Type*) [Field k] {b : P.Base} (l β : X) : ℕ :=
  Module.finrank k ((WeightRep.restrict (isStable_highestSubmodule k b l)).wt (l - β))

/-- The lowered vectors by the words of a given length span the weight space at that height. -/
theorem wt_le_span_lowerVec [Fintype ι] [P.IsReduced] {l β : X} {v : V} (hv : v ∈ ρ.wt l)
    (hgen : ρ.lowerSpan v = ⊤) :
    ρ.wt (l - β) ≤ Submodule.span k
      (ρ.lowerVec v '' {w | w.length = (WeightRep.height b β / 2).toNat}) := by
  classical
  intro x hx
  have hle : ρ.lowerSpan v ≤ (Submodule.span k
      (ρ.lowerVec v '' {w | w.length = (WeightRep.height b β / 2).toNat})).comap
        (ρ.component (l - β)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap,
      ρ.component_apply_of_mem _ (ρ.lowerVec_mem hv w)]
    split_ifs with h
    · refine Submodule.subset_span ⟨w, ?_, rfl⟩
      show w.length = (WeightRep.height b β / 2).toNat
      rw [← sub_right_injective h, WeightRep.height, b.rootSum_height]
      omega
    · exact zero_mem _
  have h := hle (hgen ▸ Submodule.mem_top : x ∈ ρ.lowerSpan v)
  rwa [Submodule.mem_comap, ρ.component_apply_of_mem _ hx, if_pos rfl] at h

omit [AddCommGroup X] in
/-- Bases of independent subspaces are independent together. -/
theorem linearIndependent_sigma_bases {N : Type*} [AddCommGroup N] [Module k N] {J : Type*}
    {p : J → Submodule k N} (hp : iSupIndep p) {α : J → Type*}
    (a : ∀ j, Module.Basis (α j) k (p j)) :
    LinearIndependent k fun j : Σ j, α j => (a j.1 j.2 : N) := by
  refine linearIndependent_iUnion_finite (f := fun j x => (a j x : N))
    (fun j => (a j).linearIndependent.map' (p j).subtype (Submodule.ker_subtype _))
    fun i t _ hit => ?_
  refine (hp i).mono (Submodule.span_le.2 ?_) (iSup₂_le fun j hj => ?_)
  · rintro _ ⟨x, rfl⟩
    exact (a i x).2
  · refine le_iSup₂_of_le j (fun h => hit (h ▸ hj)) (Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    exact (a j x).2

variable [CharZero k] [Fintype ι] [P.IsReduced]

/-- An irreducible representation has the multiplicities of its highest weight. -/
theorem finrank_wt_eq_topMultiplicity [FiniteDimensional k V] (hρ : ρ.IsSimple) {l : X} {v : V}
    (hv : ρ.IsSingular l v) (hv0 : v ≠ 0) (β : X) :
    Module.finrank k (ρ.wt (l - β)) = topMultiplicity k (b := b) l β := by
  obtain ⟨g, hg, -⟩ := hρ.exists_equiv_highest hv hv0
  have hmap : (ρ.wt (l - β)).map g.toLinearMap =
      (WeightRep.restrict (isStable_highestSubmodule k b l)).wt (l - β) := by
    refine le_antisymm ?_ fun y hy => ⟨g.symm y, (IsHom.symm ρ hg).wt_mem _ y hy,
      g.apply_symm_apply y⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hg.wt_mem _ x hx
  exact (Submodule.equivMapOfInjective g.toLinearMap g.injective (ρ.wt (l - β))).finrank_eq.trans
    (by rw [hmap]; rfl)

/-- The words of a length bound the multiplicity. -/
theorem topMultiplicity_le {l : X} (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) (β : X) :
    topMultiplicity k (b := b) l β ≤
      Set.ncard {w : List b.support | w.length = (WeightRep.height b β / 2).toNat} := by
  classical
  have := b.finiteDimensional_highestSubmodule k hl
  set ρ₀ := WeightRep.restrict (isStable_highestSubmodule k b l)
  have hs := isSingular_highestSubmodule (k := k) (b := b) l
  set v₀ : b.highestSubmodule k l := ⟨Finsupp.single [] 1, Submodule.subset_span ⟨[], rfl⟩⟩
  have hv0 : v₀ ≠ 0 := fun h => by
    simpa [v₀] using DFunLike.congr_fun (congrArg Subtype.val h) []
  have hfin : {w : List b.support | w.length = (WeightRep.height b β / 2).toNat}.Finite :=
    List.finite_length_eq _ _
  have := hfin.fintype
  have := Module.Finite.span_of_finite k (hfin.image (ρ₀.lowerVec v₀))
  refine le_trans (Submodule.finrank_mono (wt_le_span_lowerVec hs.mem
    ((isSimple_highestSubmodule hl).lowerSpan_eq_top hs hv0))) ?_
  rw [Set.image_eq_range, Set.ncard_eq_toFinset_card' {w : List b.support | _}, Set.toFinset_card]
  exact finrank_range_le_card (R := k) _

/-- The multiplicities grow with the highest weight. -/
theorem topMultiplicity_mono {l m : X} (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l)
    (hlm : ∀ i ∈ b.support, P.coroot' i l ≤ P.coroot' i m) (β : X) :
    topMultiplicity k (b := b) l β ≤ topMultiplicity k (b := b) m β := by
  have hδ : ∀ i ∈ b.support, 0 ≤ P.coroot' i (m - l) := fun i hi => by
    rw [map_sub]; exact sub_nonneg.2 (hlm i hi)
  have hm : ∀ i ∈ b.support, 0 ≤ P.coroot' i m := fun i hi => (hl i hi).trans (hlm i hi)
  have := b.finiteDimensional_highestSubmodule k hl
  have := b.finiteDimensional_highestSubmodule k hδ
  have := b.finiteDimensional_highestSubmodule k hm
  have h0 : ∀ a : X, (⟨Finsupp.single [] 1, Submodule.subset_span ⟨[], rfl⟩⟩ :
      b.highestSubmodule k a) ≠ 0 := fun a h => by
    simpa using DFunLike.congr_fun (congrArg Subtype.val h) []
  have hkey := finrank_wt_le (isSimple_highestSubmodule hl) (isSimple_highestSubmodule hδ)
    (isSimple_highestSubmodule hm) (isSingular_highestSubmodule (k := k) l) (h0 l)
    (isSingular_highestSubmodule (k := k) (m - l)) (h0 _) (u := ⟨Finsupp.single [] 1, _⟩)
    (by rw [add_sub_cancel]; exact isSingular_highestSubmodule (k := k) m) (h0 m) β
  rwa [add_sub_cancel] at hkey

/-- Far in the chamber the multiplicities of finitely many differences are constant. -/
theorem exists_stable_multiplicities (k : Type*) [Field k] [CharZero k] {b : P.Base}
    (S : Finset X) (C : ℤ) :
    ∃ l₀ : X, (∀ i ∈ b.support, C ≤ P.coroot' i l₀ ∧ 0 ≤ P.coroot' i l₀) ∧
      ∀ l, (∀ i ∈ b.support, P.coroot' i l₀ ≤ P.coroot' i l) → ∀ β ∈ S,
        topMultiplicity k (b := b) l β = topMultiplicity k (b := b) l₀ β := by
  classical
  let p : ℕ → Prop := fun n => ∃ l : X, (∀ i ∈ b.support, C ≤ P.coroot' i l ∧
    0 ≤ P.coroot' i l) ∧ ∑ β ∈ S, topMultiplicity k (b := b) l β = n
  set B := ∑ β ∈ S, Set.ncard {w : List b.support | w.length = (WeightRep.height b β / 2).toNat}
  have hB : ∀ n, p n → n ≤ B := by
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.sum_le_sum fun β _ => topMultiplicity_le (fun i hi => (hl i hi).2) β
  have hstart : ∀ i ∈ b.support, C ≤ P.coroot' i (C.toNat • b.twoRho) ∧
      0 ≤ P.coroot' i (C.toNat • b.twoRho) := fun i hi => by
    rw [map_nsmul, b.coroot'_twoRho hi, nsmul_eq_mul]
    constructor <;> omega
  have hp : p (∑ β ∈ S, topMultiplicity k (b := b) (C.toNat • b.twoRho) β) := ⟨_, hstart, rfl⟩
  obtain ⟨l₀, hl₀, hmax⟩ := Nat.findGreatest_spec (P := p) (hB _ hp) hp
  refine ⟨l₀, hl₀, fun l hl β hβ => ?_⟩
  have hge : ∀ γ ∈ S, topMultiplicity k (b := b) l₀ γ ≤ topMultiplicity k (b := b) l γ :=
    fun γ _ => topMultiplicity_mono (fun i hi => (hl₀ i hi).2) hl γ
  have hpl : p (∑ γ ∈ S, topMultiplicity k (b := b) l γ) :=
    ⟨l, fun i hi => ⟨(hl₀ i hi).1.trans (hl i hi), (hl₀ i hi).2.trans (hl i hi)⟩, rfl⟩
  have hle := Nat.le_findGreatest (hB _ hpl) hpl
  rw [← hmax] at hle
  exact ((Finset.sum_eq_sum_iff_of_le hge).1 (le_antisymm (Finset.sum_le_sum hge) hle) β hβ).symm

variable [FiniteDimensional k V]

/-- The coordinate of a tensor along a linear form of the first factor. -/
def formCoordinate (c : V →ₗ[k] k) : V ⊗[k] W →ₗ[k] W :=
  (TensorProduct.lid k W).toLinearMap ∘ₗ c.rTensor W

omit [CharZero k] [Fintype ι] [P.IsReduced] [FiniteDimensional k V] in
/-- The coordinate of a pure tensor. -/
theorem formCoordinate_tmul (c : V →ₗ[k] k) (x : V) (y : W) :
    formCoordinate c (x ⊗ₜ[k] y) = c x • y := by
  simp [formCoordinate]

omit [CharZero k] [Fintype ι] [P.IsReduced] in
/-- The top coordinate lowers the weight by the top weight. -/
theorem formCoordinate_mem {l : X} {c : V →ₗ[k] k}
    (hc : ∀ μ, μ ≠ l → ∀ x ∈ ρ.wt μ, c x = 0) {p : X} {z : V ⊗[k] W}
    (hz : z ∈ (tensor ρ σ).wt p) : formCoordinate c z ∈ σ.wt (p - l) := by
  refine tensorWt_induction ρ σ (p := fun z => formCoordinate c z ∈ σ.wt (p - l))
    (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) ?_ hz
  intro ν ν' hν x hx y hy
  rw [formCoordinate_tmul]
  by_cases h : ν = l
  · rw [← hν, h, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hy
  · rw [hc ν h x hx, zero_smul]
    exact zero_mem _

/-- **Singular vectors of a product with an irreducible representation are known by their top
coordinate.** -/
theorem topCoordinate_injective (hρ : ρ.IsSimple) {l : X} {v : V} (hv : ρ.IsSingular l v)
    {c : V →ₗ[k] k} (hcv : c v = 1) (hc : ∀ μ, μ ≠ l → ∀ x ∈ ρ.wt μ, c x = 0)
    (hf : ∀ i x, c (ρ.f i x) = 0) {z : V ⊗[k] W} (he : ∀ i, (tensor ρ σ).e i z = 0)
    (h0 : formCoordinate c z = 0) : z = 0 := by
  classical
  obtain ⟨-, htop⟩ := range_toCoinduced hc hf hv.e_eq_zero hcv
  have hinj : Injective (ρ.toCoinduced c) := LinearMap.ker_eq_bot.1 <|
    (hρ.eq_bot_or_eq_top _ (ρ.isHom_toCoinduced hc hf).isStable_ker).resolve_right fun h => by
      have h1 : ρ.toCoinduced c v = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
      rw [htop] at h1
      simpa using DFunLike.congr_fun h1 []
  -- every raised coordinate vanishes
  have hzero : ∀ w, formCoordinate (c ∘ₗ ρ.raiseVec w) z = 0 := by
    intro w
    induction w with
    | nil => simpa [raiseVec, Module.End.one_eq_id] using h0
    | cons i w ih =>
      have key : ∀ y, formCoordinate (c ∘ₗ ρ.raiseVec w) ((tensor ρ σ).e i y) =
          formCoordinate (c ∘ₗ ρ.raiseVec (i :: w)) y +
            σ.e i (formCoordinate (c ∘ₗ ρ.raiseVec w) y) := fun y => by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          simp [tensor_e_tmul, formCoordinate_tmul, raiseVec, Module.End.mul_apply]
        | add x y hx hy =>
          simp only [map_add, hx, hy]
          abel
      simpa [he i, ih] using (key z).symm
  -- and they separate the points
  let bW := Module.Free.chooseBasis k W
  refine (TensorProduct.equivFinsuppOfBasisRight bW).injective ?_
  rw [map_zero]
  ext a
  refine hinj (Finsupp.ext fun w => ?_)
  simp only [Finsupp.coe_zero, Pi.zero_apply, map_zero, toCoinduced_apply]
  have key : ∀ y, c (ρ.raiseVec w (TensorProduct.equivFinsuppOfBasisRight bW y a)) =
      bW.repr (formCoordinate (c ∘ₗ ρ.raiseVec w) y) a := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [formCoordinate_tmul, mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [key z, hzero w, map_zero, Finsupp.coe_zero, Pi.zero_apply]

omit [CharZero k] [Fintype ι] [P.IsReduced] in
/-- The tensors of weight vectors in the first factor and the second are independent. -/
theorem sum_mul_le_finrank_tensorWt [FiniteDimensional k W] (S : Finset X) (p : X) :
    ∑ μ ∈ S, Module.finrank k (ρ.wt (p - μ)) * Module.finrank k (σ.wt μ) ≤
      Module.finrank k ((tensor ρ σ).wt p) := by
  classical
  let a := fun μ : S => Module.finBasis k (ρ.wt (p - μ))
  let c := fun μ : S => Module.finBasis k (σ.wt μ)
  let A : (Σ μ : S, Fin (Module.finrank k (ρ.wt (p - μ)))) → V := fun j => a j.1 j.2
  let B : (Σ μ : S, Fin (Module.finrank k (σ.wt μ))) → W := fun j => c j.1 j.2
  have hA : LinearIndependent k A :=
    linearIndependent_sigma_bases (ρ.iSupIndep_wt.comp (f := fun μ : S => p - (μ : X))
      (fun μ μ' h => Subtype.ext (sub_right_injective h))) a
  have hB : LinearIndependent k B :=
    linearIndependent_sigma_bases
      (σ.iSupIndep_wt.comp (f := fun μ : S => (μ : X)) Subtype.val_injective) c
  let J := Σ μ : S, Fin (Module.finrank k (ρ.wt (p - μ))) × Fin (Module.finrank k (σ.wt μ))
  let e : J → _ × _ := fun j =>
    ((⟨j.1, j.2.1⟩ : Σ μ : S, Fin (Module.finrank k (ρ.wt (p - μ)))),
      (⟨j.1, j.2.2⟩ : Σ μ : S, Fin (Module.finrank k (σ.wt μ))))
  have he : Injective e := by
    rintro ⟨μ, x, y⟩ ⟨μ', x', y'⟩ h
    simp only [e, Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨⟨rfl, hx⟩, -, hy⟩ := h
    simp [eq_of_heq hx, eq_of_heq hy]
  have hJ := (hA.tmul_of_flat_left hB).comp e he
  have hmem : ∀ j : J, A (e j).1 ⊗ₜ[k] B (e j).2 ∈ (tensor ρ σ).wt p := fun j => by
    have := tmul_mem_wt ρ σ (a j.1 j.2.1).2 (c j.1 j.2.2).2
    rwa [sub_add_cancel] at this
  have h := (LinearIndependent.of_comp ((tensor ρ σ).wt p).subtype
    (v := fun j : J => (⟨_, hmem j⟩ : (tensor ρ σ).wt p)) hJ).fintype_card_le_finrank
  simpa [J, Fintype.card_sigma, Finset.univ_eq_attach,
    Finset.sum_attach S fun μ => Module.finrank k (ρ.wt (p - μ)) * Module.finrank k (σ.wt μ)]
    using h

omit [FiniteDimensional k V] in
/-- **A highest weight far in the chamber is a constituent of its product with a representation
that has the weight `0`.** -/
theorem exists_forall_exists_hom_tensor [FiniteDimensional k W] (σ : WeightRep k b W)
    (hσ : σ.wt 0 ≠ ⊥) (C : ℤ) :
    ∃ l : X, (∀ i ∈ b.support, C ≤ P.coroot' i l ∧ 0 ≤ P.coroot' i l) ∧
      ∀ (V : Type _) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (ρ : WeightRep k b V), ρ.IsSimple → ∀ v : V, ρ.IsSingular l v → v ≠ 0 →
          ∃ g : V →ₗ[k] V ⊗[k] W, ρ.IsHom (tensor ρ σ) g ∧ g ≠ 0 := by
  classical
  set S := (WellFoundedGT.finite_ne_bot_of_iSupIndep σ.iSupIndep_wt).toFinset with hS
  have hmemS : ∀ μ, μ ∈ S ↔ σ.wt μ ≠ ⊥ := fun μ => by rw [hS, Set.Finite.mem_toFinset]; rfl
  obtain ⟨l₀, hl₀, hstab⟩ := exists_stable_multiplicities k (b := b) S C
  set M : ℕ := ∑ μ ∈ S, ∑ i ∈ b.support, (P.coroot' i μ).natAbs with hM
  set l := l₀ + M • b.twoRho with hl
  have hval : ∀ i ∈ b.support, P.coroot' i l = P.coroot' i l₀ + 2 * (M : ℤ) := fun i hi => by
    rw [hl, map_add, map_nsmul, b.coroot'_twoRho hi, nsmul_eq_mul]
    ring
  have hfar : ∀ μ ∈ S, ∀ i ∈ b.support, P.coroot' i l₀ ≤ P.coroot' i (l + μ) := by
    intro μ hμ i hi
    have h1 : (P.coroot' i μ).natAbs ≤ M :=
      (Finset.single_le_sum (f := fun j => (P.coroot' j μ).natAbs) (fun j _ => Nat.zero_le _)
        hi).trans (Finset.single_le_sum
          (f := fun ν => ∑ j ∈ b.support, (P.coroot' j ν).natAbs) (fun ν _ => Nat.zero_le _) hμ)
    rw [map_add, hval i hi]
    omega
  have h0S : (0 : X) ∈ S := (hmemS 0).2 hσ
  refine ⟨l, fun i hi => ?_, ?_⟩
  · have := hl₀ i hi
    rw [hval i hi]
    constructor <;> omega
  intro V _ _ _ ρ hρ v hv hv0
  obtain ⟨c, hcv, hc, hf⟩ := exists_topForm hρ hv hv0
  set T := tensor ρ σ
  suffices h : ∃ z, T.IsSingular l z ∧ z ≠ 0 by
    obtain ⟨z, hz, hz0⟩ := h
    obtain ⟨g, hg⟩ := hρ.exists_equiv (hz.isSimple_lowerSpan hz0) hv hv0
      (x := (⟨z, T.self_mem_lowerSpan z⟩ : T.lowerSpan z))
      ⟨hz.mem, fun i => Subtype.ext (hz.e_eq_zero i)⟩ (fun h => hz0 (congrArg Subtype.val h))
    refine ⟨(T.lowerSpan z).subtype ∘ₗ g.toLinearMap, ⟨fun μ x hx => hg.wt_mem μ x hx,
      fun i x => congrArg Subtype.val (hg.map_e i x),
      fun i x => congrArg Subtype.val (hg.map_f i x)⟩, fun h => hv0 ?_⟩
    have h1 : g v = 0 := Subtype.ext (LinearMap.congr_fun h v)
    exact g.map_eq_zero_iff.1 h1
  by_contra! hno
  -- the singular vectors of each weight
  let Sing : S → Submodule k (V ⊗[k] W) := fun μ =>
    T.wt (l + μ) ⊓ ⨅ i, LinearMap.ker (T.e i)
  have hsing : ∀ μ z, z ∈ Sing μ ↔ T.IsSingular (l + μ) z := fun μ z => by
    simp only [Sing, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have hn : ∀ μ, Module.finrank k (Sing μ) ≤ Module.finrank k (σ.wt (μ : X)) := fun μ => by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((formCoordinate c).domRestrict (Sing μ)).codRestrict (σ.wt (μ : X)) fun z => by
        have := formCoordinate_mem hc ((hsing μ z).1 z.2).mem
        rwa [add_sub_cancel_left] at this) fun z z' h => ?_
    refine sub_eq_zero.1 (Subtype.ext (topCoordinate_injective hρ hv hcv hc hf
      ((hsing μ _).1 (z - z').2).e_eq_zero ?_))
    change formCoordinate c ((((z - z') : Sing μ) : V ⊗[k] W)) = 0
    rw [AddSubgroupClass.coe_sub, map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  have hn0 : Module.finrank k (Sing ⟨0, h0S⟩) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro z hz
    exact hno z (by simpa using (hsing ⟨0, h0S⟩ z).1 hz)
  -- each of them generates a bounded part of the weight `l`
  let z := fun μ : S => Module.finBasis k (Sing μ)
  let U : (Σ μ : S, Fin (Module.finrank k (Sing μ))) → Submodule k (V ⊗[k] W) := fun j =>
    T.lowerSpan (z j.1 j.2 : V ⊗[k] W) ⊓ T.wt l
  have hU : ∀ j, Module.finrank k (U j) ≤ topMultiplicity k (b := b) l₀ (j.1 : X) := fun j => by
    have hs : T.IsSingular (l + j.1) (z j.1 j.2 : V ⊗[k] W) := (hsing j.1 _).1 (z j.1 j.2).2
    have hs0 : (z j.1 j.2 : V ⊗[k] W) ≠ 0 := fun h =>
      (z j.1).ne_zero j.2 (Subtype.ext h)
    have he := finrank_wt_eq_topMultiplicity (hs.isSimple_lowerSpan hs0)
      (v := (⟨_, T.self_mem_lowerSpan _⟩ : T.lowerSpan (z j.1 j.2 : V ⊗[k] W)))
      ⟨hs.mem, fun i => Subtype.ext (hs.e_eq_zero i)⟩ (fun h => hs0 (congrArg Subtype.val h))
      (j.1 : X)
    rw [hstab _ (hfar _ j.1.2) _ j.1.2, add_sub_cancel_right] at he
    rw [← he]
    exact (Submodule.comapSubtypeEquivOfLe (p := U j)
      (q := T.lowerSpan (z j.1 j.2 : V ⊗[k] W)) inf_le_left).finrank_eq.ge.trans
        (Submodule.finrank_mono fun x hx => hx.2)
  have hgen : (⨆ j : Σ μ : S, Fin (Module.finrank k (Sing μ)),
      T.lowerSpan (z j.1 j.2 : V ⊗[k] W)) = ⊤ := by
    refine T.eq_top_of_forall_lowerVec_mem fun p x hx w => ?_
    by_cases hx0 : x = 0
    · suffices T.lowerVec x w = 0 by rw [this]; exact zero_mem _
      induction w with
      | nil => exact hx0
      | cons i w ih => rw [lowerVec, ih, map_zero]
    have hπ : formCoordinate c x ≠ 0 := fun h =>
      hx0 (topCoordinate_injective hρ hv hcv hc hf hx.e_eq_zero h)
    have hμ : p - l ∈ S :=
      (hmemS _).2 ((Submodule.ne_bot_iff _).2 ⟨_, formCoordinate_mem hc hx.mem, hπ⟩)
    have hxs : x ∈ Sing ⟨p - l, hμ⟩ := (hsing _ _).2 (by simpa using hx)
    let L : V ⊗[k] W →ₗ[k] V ⊗[k] W := w.foldr (fun i g => T.f i ∘ₗ g) LinearMap.id
    have hL : ∀ y, L y = T.lowerVec y w := fun y => by
      simp only [L]
      induction w with
      | nil => rfl
      | cons i w ih => simp [lowerVec, ih]
    rw [← hL]
    have hle : (Submodule.span k (Set.range (z ⟨p - l, hμ⟩))).map (Sing _).subtype ≤
        (⨆ j : Σ μ : S, Fin (Module.finrank k (Sing μ)),
          T.lowerSpan (z j.1 j.2 : V ⊗[k] W)).comap L := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hL]
      exact Submodule.mem_iSup_of_mem ⟨⟨p - l, hμ⟩, a⟩ (Submodule.subset_span ⟨w, rfl⟩)
    exact hle ⟨⟨x, hxs⟩, by rw [Module.Basis.span_eq]; trivial, rfl⟩
  have hTl : T.wt l ≤ ⨆ j, U j := by
    intro x hx
    have hle : (⨆ j : Σ μ : S, Fin (Module.finrank k (Sing μ)),
        T.lowerSpan (z j.1 j.2 : V ⊗[k] W)) ≤ (⨆ j, U j).comap (T.component l) :=
      iSup_le fun j y hy => Submodule.mem_iSup_of_mem j
        ⟨T.component_mem_of_isStable ((hsing j.1 _).1 (z j.1 j.2).2).isStable_lowerSpan l hy,
          T.component_mem l y⟩
    have := hle (hgen ▸ Submodule.mem_top : x ∈ _)
    rwa [Submodule.mem_comap, T.component_apply_of_mem _ hx, if_pos rfl] at this
  -- count
  have hfin : ∀ s : Finset (Σ μ : S, Fin (Module.finrank k (Sing μ))),
      Module.finrank k ↥(s.sup U) ≤ ∑ j ∈ s, Module.finrank k (U j) := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
  have hup : Module.finrank k (T.wt l) ≤
      ∑ μ : S, Module.finrank k (Sing μ) * topMultiplicity k (b := b) l₀ (μ : X) := by
    refine (Submodule.finrank_mono (hTl.trans (le_of_eq (Finset.sup_univ_eq_iSup U).symm))).trans
      ((hfin Finset.univ).trans ((Finset.sum_le_sum fun j _ => hU j).trans (le_of_eq ?_)))
    rw [Fintype.sum_sigma]
    simp
  have hlow : ∑ μ : S, topMultiplicity k (b := b) l₀ (μ : X) * Module.finrank k (σ.wt (μ : X)) ≤
      Module.finrank k (T.wt l) := by
    refine le_trans (le_of_eq ?_) (sum_mul_le_finrank_tensorWt S l)
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [finrank_wt_eq_topMultiplicity hρ hv hv0, hstab l (fun i hi => by rw [hval i hi]; omega) _ μ.2]
  refine lt_irrefl _ ((hlow.trans hup).trans_lt (Finset.sum_lt_sum
    (fun μ _ => by rw [mul_comm]; exact Nat.mul_le_mul_left _ (hn μ))
    ⟨⟨0, h0S⟩, Finset.mem_univ _, ?_⟩))
  rw [hn0, zero_mul]
  refine Nat.mul_pos ?_ ((Submodule.one_le_finrank_iff).2 hσ)
  have h1 := finrank_wt_eq_topMultiplicity hρ hv hv0 0
  rw [hstab l (fun i hi => by rw [hval i hi]; omega) _ h0S, sub_zero] at h1
  rw [← h1]
  exact (Submodule.one_le_finrank_iff).2 ((Submodule.ne_bot_iff _).2 ⟨v, hv.mem, hv0⟩)

end LanglandsSatake

end
