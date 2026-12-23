/-
Full modules under direct sums and direct summands.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Contraction

/-!
# Operations on full modules

Full modules for a weight system are stable under finite products and direct summands, and the
ring `O` is a full module over itself if a self-dual family exists.

## Main results

* `WeightSystem.IsFull.of_comp_eq_id`, `WeightSystem.IsFull.pi`: direct summands and products.
* `SelfDualFamily.isFull_self`: the ring as a module over itself.
-/

noncomputable section

open TensorProduct

namespace FurtherTheory.GinzburgKazhdan

namespace WeightSystem

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [LinearOrder L]
  [LocallyFiniteOrderBot L] [IsDomain H] {S : WeightSystem R H O W L} {A B : Type*}
  [AddCommGroup A] [Module R A] [Module O A] [IsScalarTower R O A] [AddCommGroup B] [Module R B]
  [Module O B] [IsScalarTower R O B]

/-- A direct summand of a full module is full. -/
theorem IsFull.of_comp_eq_id (hB : S.IsFull B) (f : A →ₗ[O] B) (g : B →ₗ[O] A)
    (h : g ∘ₗ f = LinearMap.id) : S.IsFull A where
  exists_basis i := by
    obtain ⟨n, β, t, hβ, ht, hβt⟩ := hB.exists_basis i
    refine ⟨n, fun j ↦ pullForm f (β j), fun j ↦ (t j).sum fun b h ↦ Finsupp.single (g b) h,
      fun j ↦ (hβ j).pull f, fun j c ↦ ?_, fun α hα ↦ LinearMap.ext fun a ↦ ?_⟩
    · classical
      simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine isStable_sum _ fun b _ ↦ ?_
      split_ifs
      exacts [ht j b, S.isStable_zero i]
    · have := LinearMap.congr_fun (hβt _ (hα.pull g)) (f a)
      simp only [pullForm_apply, LinearMap.sum_apply, LinearMap.smul_apply] at this ⊢
      rw [← LinearMap.comp_apply, h] at this
      have h₃ (x : A →₀ H) : (x.sum fun c h ↦ h * α c) = Finsupp.linearCombination H α x := rfl
      simp only [h₃, map_finsuppSum, Finsupp.linearCombination_single]
      exact this
  exists_hasTop i α hα := by
    obtain ⟨z, hz⟩ := hB.exists_hasTop i _ (hα.pull g)
    refine ⟨pullForm f z, ?_⟩
    have h' : pullForm f (pullForm g α) = α := LinearMap.ext fun a ↦
      congrArg α (LinearMap.congr_fun h a)
    exact h' ▸ hz.pull f

/-- A finite product of full modules is full. -/
theorem IsFull.pi {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ j, AddCommGroup (M j)]
    [∀ j, Module R (M j)] [∀ j, Module O (M j)] [∀ j, IsScalarTower R O (M j)]
    (h : ∀ j, S.IsFull (M j)) : S.IsFull (∀ j, M j) := by
  classical
  have hα (α : (∀ j, M j) →ₗ[R] H) :
      ∑ j, pullForm (LinearMap.proj (R := O) j) (pullForm (LinearMap.single O M j) α) = α :=
    LinearMap.ext fun c ↦ by
      simp only [LinearMap.sum_apply, pullForm_apply, LinearMap.proj_apply, LinearMap.single_apply]
      rw [← map_sum, Finset.univ_sum_single]
  constructor
  · intro i
    choose n β t hβ ht hβt using fun j ↦ (h j).exists_basis i
    let e := Fintype.equivFin (Σ j, Fin (n j))
    refine ⟨_, fun l ↦ pullForm (LinearMap.proj (R := O) (e.symm l).1) (β _ (e.symm l).2),
      fun l ↦ (t _ (e.symm l).2).sum fun a h ↦ Finsupp.single (Pi.single (e.symm l).1 a) h,
      fun l ↦ (hβ _ _).pull _, fun l c ↦ ?_, fun α hα' ↦ ?_⟩
    · simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine isStable_sum _ fun b _ ↦ ?_
      split_ifs
      exacts [ht _ _ b, S.isStable_zero i]
    · have h₃ (x : (∀ j, M j) →₀ H) :
          (x.sum fun c h ↦ h * α c) = Finsupp.linearCombination H α x := rfl
      simp only [h₃, map_finsuppSum, Finsupp.linearCombination_single]
      rw [e.symm.sum_comp fun l : Σ j, Fin (n j) ↦ ((t l.1 l.2).sum fun a h ↦
        h • α (Pi.single l.1 a)) • pullForm (LinearMap.proj (R := O) l.1) (β l.1 l.2),
        Fintype.sum_sigma]
      conv_lhs => rw [← hα α]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hβt j _ (hα'.pull (LinearMap.single O M j))]
      exact LinearMap.ext fun c ↦ by simp [LinearMap.sum_apply]
  · intro i α hα'
    choose z hz using fun j ↦ (h j).exists_hasTop i _ (hα'.pull (LinearMap.single O M j))
    refine ⟨∑ j, pullForm (LinearMap.proj (R := O) j) (z j), ?_⟩
    rw [map_sum, ← hα α]
    exact hasTop_sum _ fun j _ ↦ (hz j).pull _

end WeightSystem

namespace SelfDualFamily

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [LinearOrder L]
  [LocallyFiniteOrderBot L] [IsDomain H] {S : WeightSystem R H O W L} {N : L → Type*}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module O (N i)]
  [∀ i, IsScalarTower R O (N i)] (D : SelfDualFamily S N)

include D

/-- The ring is a full module over itself. -/
theorem isFull_self : S.IsFull O := by
  have h {i : L} {α : O →ₗ[R] H} (hα : S.IsTopForm i α) (x : O) : α x = α 1 * S.char i x := by
    have := hα.1 x 1
    rwa [smul_eq_mul, mul_one, mul_comm] at this
  refine ⟨fun i ↦ ⟨1, fun _ ↦ (S.char i).toLinearMap, fun _ ↦ Finsupp.single 1 1,
    fun _ ↦ ⟨fun x c ↦ by simp, fun c w hw ↦ AlgHom.congr_fun hw c⟩, fun _ c ↦ ?_,
    fun α hα ↦ LinearMap.ext fun x ↦ by simp [h hα x]⟩, fun i α hα ↦ ?_⟩
  · classical
    rw [Finsupp.single_apply]
    split_ifs
    exacts [fun _ _ ↦ smul_one _, S.isStable_zero i]
  · obtain ⟨z, hz⟩ := (D.isFull i).exists_hasTop i _ ((D.isTopForm_extremal i).smul (hα.2 1))
    refine ⟨pullForm (LinearMap.toSpanSingleton O (N i) (D.vec i)) z, ?_⟩
    have hα' : pullForm (LinearMap.toSpanSingleton O (N i) (D.vec i)) (α 1 • D.extremal i) = α :=
      LinearMap.ext fun x ↦ by
        simp [h hα x, (D.isTopForm_extremal i).1 x (D.vec i), D.extremal_vec]
    exact hα' ▸ hz.pull (LinearMap.toSpanSingleton O (N i) (D.vec i))

end SelfDualFamily

end FurtherTheory.GinzburgKazhdan
