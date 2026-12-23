/-
Weight spaces of submodules and quotients of modules over the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.Weights
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Weight spaces of submodules and quotients

A submodule contains the weight components of each of its vectors, so a module map maps weight
spaces to weight spaces, surjectively if it is surjective, and category `O` is closed under
submodules and quotients.

## Main statements

* `GarsideBaxter.QChar.mem_of_sum_mem`
* `GarsideBaxter.QChar.map_weightSpace_of_surjective`
* `GarsideBaxter.QChar.isCategoryO_of_injective`, `GarsideBaxter.QChar.isCategoryO_of_surjective`
-/

open QuantumGroup QuantumGroup.QuantumAffine.Borel
open QuantumGroup.QuantumAffine (borel)

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (borel C q) W]
  [IsScalarTower ℂ (borel C q) W]

/-- The vectors of weight `ω`. -/
theorem mem_weightSpace {ω : I → ℂˣ} {v : V} :
    v ∈ weightSpace C q V ω ↔ ∀ i, k C q 1 i • v = (ω i : ℂ) • v :=
  Borel.mem_weightSpace_iff

/-- **Submodules are graded by weight**: the components of a vector of a submodule lie in it. -/
theorem mem_of_sum_mem (N : Submodule (borel C q) V) :
    ∀ (s : Finset (I → ℂˣ)) (v : (I → ℂˣ) → V),
      (∀ ω ∈ s, v ω ∈ weightSpace C q V ω) → ∑ ω ∈ s, v ω ∈ N → ∀ ω ∈ s, v ω ∈ N := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    intro v hv hsum
    have h' : ∀ ω ∈ s, v ω ∈ N := by
      intro ω hω
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem hω ha)
      have hk : ∀ ν ∈ insert a s, k C q 1 i • v ν - (a i : ℂ) • v ν =
          ((ν i : ℂ) - (a i : ℂ)) • v ν := fun ν hν => by
        rw [mem_weightSpace.1 (hv ν hν) i, sub_smul]
      have hmem : ∑ ν ∈ s, ((ν i : ℂ) - (a i : ℂ)) • v ν ∈ N := by
        have h := N.sub_mem (N.smul_mem (k C q 1 i) hsum) (N.smul_of_tower_mem (a i : ℂ) hsum)
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hk,
          Finset.sum_insert ha, sub_self, zero_smul, zero_add] at h
        exact h
      have h := ih (fun ν => ((ν i : ℂ) - (a i : ℂ)) • v ν)
        (fun ν hν => Submodule.smul_mem _ _ (hv ν (Finset.mem_insert_of_mem hν))) hmem ω hω
      have hne : (ω i : ℂ) - (a i : ℂ) ≠ 0 := sub_ne_zero.2 fun h0 => hi (Units.ext h0)
      simpa [smul_smul, inv_mul_cancel₀ hne] using
        N.smul_of_tower_mem ((ω i : ℂ) - (a i : ℂ))⁻¹ h
    rw [Finset.sum_insert ha, N.add_mem_iff_left (N.sum_mem h')] at hsum
    exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hsum, h'⟩

/-- A vector of a module spanned by its weight spaces is a finite sum of weight vectors. -/
theorem exists_sum_eq (hV : (⨆ ω, weightSpace C q V ω) = ⊤) (x : V) :
    ∃ (s : Finset (I → ℂˣ)) (v : (I → ℂˣ) → V),
      (∀ ω ∈ s, v ω ∈ weightSpace C q V ω) ∧ ∑ ω ∈ s, v ω = x := by
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1 (hV ▸ Submodule.mem_top)
  exact ⟨f.support, f, fun ω _ => hf ω, hsum⟩

/-- A module map maps weight spaces to weight spaces. -/
theorem apply_mem_weightSpace (f : V →ₗ[borel C q] W) {ω : I → ℂˣ} {v : V}
    (hv : v ∈ weightSpace C q V ω) : f v ∈ weightSpace C q W ω :=
  mem_weightSpace.2 fun i => by
    rw [← map_smul, mem_weightSpace.1 hv i, f.map_smul_of_tower]

/-- A surjective module map is surjective on weight spaces. -/
theorem map_weightSpace_of_surjective (hV : (⨆ ω, weightSpace C q V ω) = ⊤)
    {f : V →ₗ[borel C q] W} (hf : Function.Surjective f) (ω : I → ℂˣ) :
    (weightSpace C q V ω).map (f.restrictScalars ℂ) = weightSpace C q W ω := by
  classical
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv => apply_mem_weightSpace f hv)
    fun w hw => ?_
  obtain ⟨x, rfl⟩ := hf w
  obtain ⟨s, v, hv, rfl⟩ := exists_sum_eq hV x
  refine ⟨if ω ∈ s then v ω else 0, ?_, ?_⟩
  · split_ifs with h
    exacts [hv ω h, Submodule.zero_mem _]
  let u : (I → ℂˣ) → W := fun ν =>
    (if ν ∈ s then f (v ν) else 0) - if ν = ω then f (∑ ν ∈ s, v ν) else 0
  have hu : ∀ ν ∈ insert ω s, u ν ∈ weightSpace C q W ν := fun ν _ => by
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs with h
      exacts [apply_mem_weightSpace f (hv ν h), Submodule.zero_mem _]
    · split_ifs with h
      exacts [h ▸ hw, Submodule.zero_mem _]
  have hsum : ∑ ν ∈ insert ω s, u ν ∈ (⊥ : Submodule (borel C q) W) := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_insert_self, if_true,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert ω s), ← map_sum, sub_self,
      Submodule.mem_bot]
  have h := mem_of_sum_mem ⊥ _ u hu hsum ω (Finset.mem_insert_self ω s)
  simp only [u, if_true, Submodule.mem_bot, sub_eq_zero] at h
  rw [LinearMap.restrictScalars_apply, ← h]
  split_ifs with h' <;> simp

/-- An injective module map identifies the weight spaces of its source with their traces. -/
theorem map_weightSpace_of_injective {f : V →ₗ[borel C q] W} (hf : Function.Injective f)
    (ω : I → ℂˣ) :
    (weightSpace C q V ω).map (f.restrictScalars ℂ) =
      weightSpace C q W ω ⊓ LinearMap.range (f.restrictScalars ℂ) := by
  refine le_antisymm (le_inf (Submodule.map_le_iff_le_comap.2 fun v hv =>
    apply_mem_weightSpace f hv) LinearMap.map_le_range) ?_
  rintro _ ⟨hw, v, rfl⟩
  refine ⟨v, mem_weightSpace.2 fun i => hf ?_, rfl⟩
  rw [map_smul, f.map_smul_of_tower]
  exact mem_weightSpace.1 hw i

/-- A module mapping injectively to one spanned by its weight spaces is spanned by its own. -/
theorem iSup_weightSpace_of_injective (hW : (⨆ ω, weightSpace C q W ω) = ⊤)
    {f : V →ₗ[borel C q] W} (hf : Function.Injective f) :
    (⨆ ω, weightSpace C q V ω) = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨s, w, hw, hsum⟩ := exists_sum_eq hW (f x)
  have hrange := mem_of_sum_mem (LinearMap.range f) s w hw ⟨x, hsum.symm⟩
  choose y hy using hrange
  have hy' : ∀ ω (h : ω ∈ s), y ω h ∈ weightSpace C q V ω := fun ω h =>
    mem_weightSpace.2 fun i => hf <| by
      rw [map_smul, f.map_smul_of_tower, hy ω h]
      exact mem_weightSpace.1 (hw ω h) i
  have hx : x = ∑ ω : s, y ω.1 ω.2 := hf <| by
    simp only [map_sum, hy, Finset.sum_coe_sort, hsum]
  rw [hx]
  exact Submodule.sum_mem _ fun ω _ => Submodule.mem_iSup_of_mem ω.1 (hy' _ ω.2)

/-- **Category `O` is closed under submodules.** -/
theorem isCategoryO_of_injective (hW : IsCategoryO C q W) {f : V →ₗ[borel C q] W}
    (hf : Function.Injective f) : IsCategoryO C q V := by
  obtain ⟨htop, hfin, S, hS⟩ := hW
  refine ⟨iSup_weightSpace_of_injective htop hf, fun ω => ?_, S, fun ω hω => hS ω fun h => hω ?_⟩
  · have := hfin ω
    exact Module.Finite.of_injective ((f.restrictScalars ℂ).restrict
      (fun v (hv : v ∈ weightSpace C q V ω) => apply_mem_weightSpace f hv))
      fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  · refine eq_bot_iff.2 fun v hv => ?_
    have := apply_mem_weightSpace f hv
    rw [h, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2 (hf (this.trans (map_zero f).symm))

/-- **Category `O` is closed under quotients.** -/
theorem isCategoryO_of_surjective (hV : IsCategoryO C q V) {f : V →ₗ[borel C q] W}
    (hf : Function.Surjective f) : IsCategoryO C q W := by
  obtain ⟨htop, hfin, S, hS⟩ := hV
  refine ⟨?_, fun ω => ?_, S, fun ω hω => hS ω fun h => hω ?_⟩
  · simp only [← map_weightSpace_of_surjective htop hf, ← Submodule.map_iSup, htop,
      Submodule.map_top, LinearMap.range_eq_top.2 (show Function.Surjective (f.restrictScalars ℂ)
        from hf)]
  · have := hfin ω
    rw [← map_weightSpace_of_surjective htop hf]
    infer_instance
  · rw [← map_weightSpace_of_surjective htop hf, h, Submodule.map_bot]

/-- A subquotient of an object of `O` is one. -/
theorem isCategoryO_subquotient (hV : IsCategoryO C q V) (N P : Submodule (borel C q) V) :
    IsCategoryO C q (↥P ⧸ N.submoduleOf P) :=
  isCategoryO_of_surjective (isCategoryO_of_injective hV P.injective_subtype)
    (f := (N.submoduleOf P).mkQ) (Submodule.mkQ_surjective _)

/-- The weight spaces of a subquotient come from the upper submodule. -/
theorem mem_weightSpace_subquotient_iff (hV : (⨆ ω, weightSpace C q V ω) = ⊤)
    (N P : Submodule (borel C q) V) {ω : I → ℂˣ} {w : ↥P ⧸ N.submoduleOf P} :
    w ∈ weightSpace C q (↥P ⧸ N.submoduleOf P) ω ↔
      ∃ (v : V) (h : v ∈ P), v ∈ weightSpace C q V ω ∧ (N.submoduleOf P).mkQ ⟨v, h⟩ = w := by
  rw [← map_weightSpace_of_surjective (iSup_weightSpace_of_injective hV P.injective_subtype)
    (f := (N.submoduleOf P).mkQ) (Submodule.mkQ_surjective _)]
  constructor
  · rintro ⟨⟨v, h⟩, hv, rfl⟩
    exact ⟨v, h, apply_mem_weightSpace P.subtype hv, rfl⟩
  · rintro ⟨v, h, hv, rfl⟩
    refine ⟨⟨v, h⟩, mem_weightSpace.2 fun i => Subtype.ext ?_, rfl⟩
    exact mem_weightSpace.1 hv i

/-- A subquotient has no vectors of weight `ω` exactly when those of `P` lie in `N`. -/
theorem weightSpace_subquotient_eq_bot_iff (hV : (⨆ ω, weightSpace C q V ω) = ⊤)
    (N P : Submodule (borel C q) V) (ω : I → ℂˣ) :
    weightSpace C q (↥P ⧸ N.submoduleOf P) ω = ⊥ ↔
      ∀ v ∈ P, v ∈ weightSpace C q V ω → v ∈ N := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h v hP hv
    have h' := h _ ((mem_weightSpace_subquotient_iff hV N P).2 ⟨v, hP, hv, rfl⟩)
    exact (Submodule.Quotient.mk_eq_zero (N.submoduleOf P)).1 h'
  · intro h w hw
    obtain ⟨v, hP, hv, rfl⟩ := (mem_weightSpace_subquotient_iff hV N P).1 hw
    exact (Submodule.Quotient.mk_eq_zero _).2 (h v hP hv)

end GarsideBaxter.QChar
