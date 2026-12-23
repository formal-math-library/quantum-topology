/-
Quasi-isomorphisms on families with compact support are quasi-isomorphisms on all families.
-/
import Canon.FieldTheory.WeissDescent
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing of families over a manifold

Families of elements of complexes, with a manifold as parameter, are cut into pieces with compact
support by a partition of unity.  So a map of complexes that is a quasi-isomorphism on the families
with support in each compact set is one on all families that are locally of the kind.

## Main definitions

* `FamilyGluing.IsLocal`: classes of families with support in given sets.
* `FamilyGluing.Glued`: the families that are locally in the class.

## Main results

* `FamilyGluing.isQuasiIsoOn_glued`: the quasi-isomorphism on all families.
-/

open Set Manifold
open scoped ContDiff

noncomputable section

namespace FamilyGluing

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {A B : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

variable (I) in
/-- The sets `C K` of families on `N` with values in `S` and support in `K` grow with `K`, and
smooth functions multiply them. -/
structure IsLocal (S : Submodule ℝ A) (C : Set N → Set (N → A)) : Prop where
  /-- The values lie in `S`. -/
  apply_mem : ∀ {K c}, c ∈ C K → ∀ t, c t ∈ S
  /-- The support lies in `K`. -/
  apply_eq_zero : ∀ {K c}, c ∈ C K → ∀ t ∉ K, c t = 0
  /-- They grow with `K`. -/
  mono : Monotone C
  /-- Multiples by smooth functions. -/
  smul_mem : ∀ {K c}, c ∈ C K → ∀ χ : N → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ →
    (fun t => χ t • c t) ∈ C (K ∩ tsupport χ)

variable (I) in
/-- The families that lie in a class after multiplication by each smooth function with compact
support. -/
def Glued (C : Set N → Set (N → A)) : Set (N → A) :=
  {c | ∀ χ : N → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
    (fun t => χ t • c t) ∈ C (tsupport χ)}

section Sum

variable {S : Submodule ℝ A} {C : Set N → Set (N → A)} (hC : IsLocal I S C)
  (h0 : ∀ K, IsCompact K → 0 ∈ C K)
  (hsub : ∀ K, IsCompact K → ∀ c ∈ C K, ∀ c' ∈ C K, c - c' ∈ C K)
include hC h0 hsub

/-- **Locally finite sums** of families with compact support. -/
theorem IsLocal.finsum_mem_glued {ι : Type*} {K : ι → Set N} (hK : LocallyFinite K) {c : ι → N → A}
    (hc : ∀ i, c i ∈ C (K i)) : (fun t => ∑ᶠ i, c i t) ∈ Glued I C := by
  classical
  intro χ hχ hχc
  have hfin := hK.finite_nonempty_inter_compact hχc
  have h : (fun t => χ t • ∑ᶠ i, c i t) = ∑ i ∈ hfin.toFinset, fun t => χ t • c i t := by
    funext t
    rw [Finset.sum_apply]
    by_cases ht : t ∈ tsupport χ
    · rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun i hi => ?_, Finset.smul_sum]
      exact hfin.mem_toFinset.2 ⟨t, by_contra fun h => hi (hC.apply_eq_zero (hc i) t h), ht⟩
    · simp [image_eq_zero_of_notMem_tsupport ht]
  rw [h]
  refine Finset.sum_induction _ (· ∈ C (tsupport χ)) (fun c c' hc hc' => ?_) (h0 _ hχc)
    fun i _ => hC.mono inter_subset_right (hC.smul_mem (hc i) χ hχ)
  simpa using hsub _ hχc c hc _ (hsub _ hχc 0 (h0 _ hχc) c' hc')

omit h0 hsub in
/-- Linear maps commute with locally finite sums. -/
theorem IsLocal.apply_finsum {ι : Type*} {K : ι → Set N} (hK : LocallyFinite K) {c : ι → N → A}
    (hc : ∀ i, c i ∈ C (K i)) {g : A → B} {L : A →ₗ[ℝ] B} (hL : ∀ a ∈ S, g a = L a) (t : N) :
    (Function.support fun i => c i t).Finite ∧ g (∑ᶠ i, c i t) = ∑ᶠ i, g (c i t) := by
  have hfin : (Function.support fun i => c i t).Finite := (hK.point_finite t).subset
    fun i hi => by_contra fun h => hi (hC.apply_eq_zero (hc i) t h)
  refine ⟨hfin, ?_⟩
  rw [hL _ (finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem)
    fun i => hC.apply_mem (hc i) t), map_finsum L hfin]
  exact finsum_congr fun i => (hL _ (hC.apply_mem (hc i) t)).symm

end Sum

/-- A map that is linear on a subspace agrees there with a linear map. -/
theorem exists_linear {S : Submodule ℝ A} {g : A → B}
    (hg : ∀ (r : ℝ), ∀ a ∈ S, ∀ a' ∈ S, g (r • a + a') = r • g a + g a') :
    ∃ L : A →ₗ[ℝ] B, ∀ a ∈ S, g a = L a := by
  have h0 : g 0 = 0 := by simpa using hg 1 0 S.zero_mem 0 S.zero_mem
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (
    { toFun := fun a => g a
      map_add' := fun a a' => by simpa using hg 1 a a.2 a' a'.2
      map_smul' := fun r a => by simpa [h0] using hg r a a.2 0 S.zero_mem } : S →ₗ[ℝ] B)
  exact ⟨L, fun a ha => (LinearMap.congr_fun hL ⟨a, ha⟩).symm⟩

variable [FiniteDimensional ℝ E] [T2Space N] [IsManifold I ∞ N]

/-- The values of a glued family. -/
theorem IsLocal.apply_mem_of_glued {S : Submodule ℝ A} {C : Set N → Set (N → A)}
    (hC : IsLocal I S C) {c : N → A} (hc : c ∈ Glued I C) (t : N) : c t ∈ S := by
  let χ : SmoothBumpFunction I t := Classical.arbitrary _
  simpa [χ.eq_one] using hC.apply_mem (hc χ χ.contMDiff χ.hasCompactSupport) t

section Complex

variable {S : ℤ → Submodule ℝ A} {C : ℤ → Set N → Set (N → A)} (hC : ∀ m, IsLocal I (S m) (C m))
  {dC : ℤ → A → A}
  (hdC : ∀ m (r : ℝ), ∀ a ∈ S m, ∀ a' ∈ S m, dC m (r • a + a') = r • dC m a + dC m a')
include hC hdC

/-- **Complexes of glued families.** -/
theorem isComplexOn_glued
    (h : ∀ K, IsCompact K → IsComplexOn (fun m => C m K) fun m c t => dC m (c t)) :
    IsComplexOn (fun m => Glued I (C m)) fun m c t => dC m (c t) := by
  choose L hL using fun m => exists_linear (hdC m)
  have hS {m} {c : N → A} (hc : c ∈ Glued I (C m)) (t : N) : dC m (c t) = L m (c t) :=
    hL m _ ((hC m).apply_mem_of_glued hc t)
  refine ⟨fun m χ hχ hχc => ?_, fun m a ha b hb χ hχ hχc => ?_, fun m a ha χ hχ hχc => ?_,
    fun m a ha b hb => funext fun t => ?_, fun m a ha => funext fun t => ?_⟩
  · convert (h _ hχc).zero_mem m using 2 with t
    exact smul_zero _
  · convert (h _ hχc).sub_mem m _ (ha χ hχ hχc) _ (hb χ hχ hχc) using 2 with t
    exact smul_sub _ _ _
  · convert (h _ hχc).d_mem m _ (ha χ hχ hχc) using 2 with t
    rw [hS ha, ← map_smul, hL m _ ((S m).smul_mem _ ((hC m).apply_mem_of_glued ha t))]
  · rw [Pi.sub_apply, Pi.sub_apply, hS ha, hS hb, ← map_sub, hL m _ ((S m).sub_mem
      ((hC m).apply_mem_of_glued ha t) ((hC m).apply_mem_of_glued hb t))]
  · let χ : SmoothBumpFunction I t := Classical.arbitrary _
    simpa [χ.eq_one] using
      congrFun ((h _ χ.hasCompactSupport).d_d m _ (ha χ χ.contMDiff χ.hasCompactSupport)) t

end Complex

variable [SigmaCompactSpace N]

variable (I) in
/-- **Partitions of unity with compact supports.** -/
theorem exists_partition : ∃ ρ : N → N → ℝ, (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
    (∀ i, HasCompactSupport (ρ i)) ∧ (LocallyFinite fun i => tsupport (ρ i)) ∧
      ∀ t, ∑ᶠ i, ρ i t = 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  choose K hK hKx using fun x : N => exists_compact_mem_nhds x
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun x => interior (K x)) (fun _ => isOpen_interior) fun x _ =>
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hKx x)⟩
  exact ⟨fun i => ρ i, fun i => (ρ i).contMDiff, fun i => (hK i).of_isClosed_subset
    (isClosed_tsupport _) ((hρ i).trans interior_subset), ρ.locallyFinite.closure,
      fun t => ρ.sum_eq_one (mem_univ t)⟩

/-- **Gluing of quasi-isomorphisms.**  A map of complexes that is a quasi-isomorphism on the
families with support in each compact set is one on the families that are locally of the kind. -/
theorem isQuasiIsoOn_glued {S : ℤ → Submodule ℝ A} {S' : ℤ → Submodule ℝ B}
    {C : ℤ → Set N → Set (N → A)} {D : ℤ → Set N → Set (N → B)}
    (hC : ∀ m, IsLocal I (S m) (C m)) (hD : ∀ m, IsLocal I (S' m) (D m)) {dC : ℤ → A → A}
    (hdC : ∀ m (r : ℝ), ∀ a ∈ S m, ∀ a' ∈ S m, dC m (r • a + a') = r • dC m a + dC m a')
    {dD : ℤ → B → B}
    (hdD : ∀ m (r : ℝ), ∀ b ∈ S' m, ∀ b' ∈ S' m, dD m (r • b + b') = r • dD m b + dD m b')
    {f : A → B} (hf : ∀ m (r : ℝ), ∀ a ∈ S m, ∀ a' ∈ S m, f (r • a + a') = r • f a + f a')
    (h : ∀ K, IsCompact K → IsQuasiIsoOn (fun m => C m K) (fun m c t => dC m (c t))
      (fun m => D m K) (fun m b t => dD m (b t)) fun c t => f (c t)) :
    IsQuasiIsoOn (fun m => Glued I (C m)) (fun m c t => dC m (c t)) (fun m => Glued I (D m))
      (fun m b t => dD m (b t)) fun c t => f (c t) := by
  choose L hL using fun m => exists_linear (hdC m)
  choose L' hL' using fun m => exists_linear (hdD m)
  choose F hF using fun m => exists_linear (hf m)
  obtain ⟨ρ, hρ, hρc, hρf, hρ1⟩ := exists_partition (N := N) I
  refine ⟨isComplexOn_glued hC hdC fun K hK => (h K hK).source,
    isComplexOn_glued hD hdD fun K hK => (h K hK).target, fun m c hc χ hχ hχc => ?_,
    fun m a ha b hb => funext fun t => ?_, fun m c hc => funext fun t => ?_,
    fun m x hx hx0 => ?_, fun m c hc hc0 y hy hcy => ?_⟩
  · convert (h _ hχc).map_mem m _ (hc χ hχ hχc) using 2 with t
    have ht := (hC m).apply_mem_of_glued hc t
    rw [hF m _ ht, ← map_smul, hF m _ ((S m).smul_mem _ ht)]
  · have ht := (hC m).apply_mem_of_glued ha t
    have ht' := (hC m).apply_mem_of_glued hb t
    simp only [Pi.sub_apply, hF m _ ht, hF m _ ht', hF m _ ((S m).sub_mem ht ht'), map_sub]
  · let χ : SmoothBumpFunction I t := Classical.arbitrary _
    simpa [χ.eq_one] using
      congrFun ((h _ χ.hasCompactSupport).map_d m _ (hc χ χ.contMDiff χ.hasCompactSupport)) t
  · have hx0' (i : N) : (fun t => dD m (ρ i t • x t)) = 0 := funext fun t => by
      have ht := (hD m).apply_mem_of_glued hx t
      rw [hL' m _ ((S' m).smul_mem _ ht), map_smul, ← hL' m _ ht]
      exact (congrArg _ (congrFun hx0 t)).trans (smul_zero _)
    choose c hc hc0 y hy hcy using fun i => (h _ (hρc i)).exists_cocycle m _ (hx _ (hρ i) (hρc i))
      (hx0' i)
    refine ⟨fun t => ∑ᶠ i, c i t, (hC m).finsum_mem_glued (fun K hK => (h K hK).source.zero_mem m)
      (fun K hK => (h K hK).source.sub_mem m) hρf hc, funext fun t => ?_, fun t => ∑ᶠ i, y i t,
      (hD (m - 1)).finsum_mem_glued (fun K hK => (h K hK).target.zero_mem (m - 1))
      (fun K hK => (h K hK).target.sub_mem (m - 1)) hρf hy, funext fun t => ?_⟩
    · rw [((hC m).apply_finsum hρf hc (hL m) t).2]
      exact finsum_eq_zero_of_forall_eq_zero fun i => congrFun (hc0 i) t
    · obtain ⟨hfin, hfc⟩ := (hC m).apply_finsum hρf hc (hF m) t
      rw [Pi.sub_apply, hfc, ((hD (m - 1)).apply_finsum hρf hy (hL' (m - 1)) t).2,
        ← one_smul ℝ (x t), ← hρ1 t, finsum_smul, ← finsum_sub_distrib]
      · exact finsum_congr fun i => congrFun (hcy i) t
      · refine hfin.subset fun i hi (hci : c i t = 0) => hi ?_
        show f (c i t) = 0
        rw [hci, hF m 0 (S m).zero_mem, map_zero]
      · refine (hρf.point_finite t).subset fun i hi => subset_tsupport _ fun h0 => hi ?_
        show ρ i t • x t = 0
        rw [h0, zero_smul]
  · have hc0' (i : N) : (fun t => dC m (ρ i t • c t)) = 0 := funext fun t => by
      have ht := (hC m).apply_mem_of_glued hc t
      rw [hL m _ ((S m).smul_mem _ ht), map_smul, ← hL m _ ht]
      exact (congrArg _ (congrFun hc0 t)).trans (smul_zero _)
    choose b hb hbc using fun i => (h _ (hρc i)).exists_primitive m _ (hc _ (hρ i) (hρc i))
      (hc0' i) _ (hy _ (hρ i) (hρc i)) (funext fun t => by
        have ht := (hC m).apply_mem_of_glued hc t
        have ht' := (hD (m - 1)).apply_mem_of_glued hy t
        rw [hF m _ ((S m).smul_mem _ ht), map_smul, ← hF m _ ht,
          hL' _ _ ((S' (m - 1)).smul_mem _ ht'), map_smul, ← hL' _ _ ht']
        exact congrArg _ (congrFun hcy t))
    refine ⟨fun t => ∑ᶠ i, b i t, (hC (m - 1)).finsum_mem_glued
      (fun K hK => (h K hK).source.zero_mem (m - 1)) (fun K hK => (h K hK).source.sub_mem (m - 1))
        hρf hb, funext fun t => ?_⟩
    rw [((hC (m - 1)).apply_finsum hρf hb (hL (m - 1)) t).2,
      finsum_congr fun i => congrFun (hbc i) t, ← finsum_smul, hρ1, one_smul]

end FamilyGluing
