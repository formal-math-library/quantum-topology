import Canon.GradedModule.Restriction
import Canon.Lemmas.FloerLinks.Homology.IdemResolution
import Canon.Lemmas.GradedModule.Abelian
import Mathlib.Algebra.Module.Projective

/-!
# Balancing a resolution by cut right ideals

A resolution of a right submodule `K` of `e z T` by right ideals `e s T` becomes on a graded left
module `M` a complex of the cuts `e s M`.  Exactness at a place descends along a short exact
sequence with projective middle: if the quotient is exact one place higher, so is the kernel.  At
the first place it says that `L/IL → P/IP` is injective on the cut `e z`, for an ideal `I` with
`e z I = K`: the vanishing that balances the resolution against one of `M`.

## Main definitions

* `FloerLinks.IdemResolution.IsExactAt`: exactness on a module in one degree.

## Main results

* `FloerLinks.IdemResolution.isExactAt_of_projective`
* `FloerLinks.IdemResolution.isExactAt_of_shortExact`
* `FloerLinks.IdemResolution.mem_smul_top_of_shortExact`
-/

noncomputable section

universe u v w

open CategoryTheory Matrix

namespace GradedModuleCatB

variable {A : Type v} [Ring A] {τ : Type w} [SetLike τ A] [AddSubgroupClass τ A]
  {𝒜 : ℤ → τ} [GradedRing 𝒜]

/-- Multiplying by an element of degree `i` raises the degree of components by `i`. -/
theorem component_homogeneous_smul (M : GradedModuleCatB 𝒜) {i j l : ℤ} {a : A} (ha : a ∈ 𝒜 i)
    (h : i + j = l) (x : M) :
    GradedModule.component M.isInternal l (a • x) =
      a • GradedModule.component M.isInternal j x := by
  subst h
  induction x using GradedModule.induction_of_isInternal M.isInternal with
  | zero => simp
  | homogeneous n x hx =>
    by_cases h : n = j
    · subst h
      rw [GradedModule.component_of_mem M.isInternal hx,
        GradedModule.component_of_mem M.isInternal (M.smul_mem ha hx)]
    · rw [GradedModule.component_of_mem_ne M.isInternal hx h, smul_zero,
        GradedModule.component_of_mem_ne M.isInternal (M.smul_mem ha hx) (by omega)]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

end GradedModuleCatB

namespace FloerLinks.IdemResolution

variable {k : Type u} {T : Type v} [CommRing k] [Ring T] [Algebra k T] {σ : Type w}
  {e : σ → T} {deg : ℤ → Submodule k T} [GradedRing deg] {z : σ} {K : Set T}
  (R : IdemResolution e deg z K)

/-- On the module, in degree `δ`, the cycles of place `n + 1` are boundaries. -/
def IsExactAt (n : ℕ) (δ : ℤ) (M : GradedModuleCatB deg) : Prop :=
  ∀ f : R.Term (n + 1) → M, (∀ a, e (R.seq (n + 1) a) • f a = f a) →
    (∀ a, f a ∈ M.deg (δ - R.shift (n + 1) a)) → (∀ a, ∑ b, R.d n a b • f b = 0) →
      ∃ g : R.Term (n + 1 + 1) → M, ∀ b, ∑ c, R.d (n + 1) b c • g c = f b

omit [GradedRing deg] in
/-- Two steps compose to zero on a module. -/
theorem sum_smul_sum {n : ℕ} {M : Type*} [AddCommGroup M] [Module T M]
    (g : R.Term (n + 1 + 1) → M) (a : R.Term n) :
    ∑ b, R.d n a b • ∑ c, R.d (n + 1) b c • g c = 0 := by
  classical
  simp only [Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  have h := congrFun (R.d_comp n (Pi.single c 1)) a
  rw [← Finset.sum_smul, show ∑ b, R.d n a b * R.d (n + 1) b c = 0 by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h, zero_smul]

/-- A homogeneous boundary is one of cut homogeneous elements. -/
theorem exists_homogeneous (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0) {n : ℕ} {δ : ℤ}
    {M : GradedModuleCatB deg} {f : R.Term n → M} (hf : ∀ a, f a ∈ M.deg (δ - R.shift n a))
    {g : R.Term (n + 1) → M} (h : ∀ a, ∑ b, R.d n a b • g b = f a) :
    ∃ g' : R.Term (n + 1) → M, (∀ b, e (R.seq (n + 1) b) • g' b = g' b) ∧
      (∀ b, g' b ∈ M.deg (δ - R.shift (n + 1) b)) ∧ ∀ a, ∑ b, R.d n a b • g' b = f a := by
  refine ⟨fun b => e (R.seq (n + 1) b) •
    GradedModule.component M.isInternal (δ - R.shift (n + 1) b) (g b), fun b => ?_, fun b => ?_,
    fun a => ?_⟩
  · rw [← mul_smul, he]
  · have := M.smul_mem (he0 (R.seq (n + 1) b))
      (GradedModule.component_mem M.isInternal (δ - R.shift (n + 1) b) (g b))
    rwa [zero_add] at this
  · conv_rhs => rw [← GradedModule.component_of_mem M.isInternal (hf a), ← h a, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_smul, R.d_right]
    exact (GradedModuleCatB.component_homogeneous_smul M (R.d_mem n a b) (by ring) (g b)).symm

/-- **Projective modules keep the resolution exact.** -/
theorem isExactAt_of_projective (M : GradedModuleCatB deg) [Module.Projective T M] (n : ℕ)
    (δ : ℤ) : R.IsExactAt n δ M := by
  classical
  intro f hid _ hcycle
  obtain ⟨s, hs⟩ := Module.projective_def.1 (inferInstance : Module.Projective T M)
  choose G _ hG using fun m : M => R.exact n (fun a => s (f a) m)
    (fun a => by rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, hid])
    (funext fun a => by
      have h := congrArg (fun x => s x m) (hcycle a)
      simpa [Matrix.mulVec, dotProduct, map_sum, map_smul, Finsupp.finsetSum_apply] using h)
  let S : Finset M := Finset.univ.biUnion fun a => (s (f a)).support
  refine ⟨fun c => ∑ m ∈ S, G m c • m, fun b => ?_⟩
  simp only [Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl (g := fun m => s (f b) m • m) fun m _ => ?_)
    (Eq.trans ?_ (hs (f b)))
  · exact (Finset.sum_smul (f := fun c => R.d (n + 1) b c * G m c) (x := m)
      (s := Finset.univ)).symm.trans (congrArg (fun v => v b • m) (hG m))
  · rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (show (s (f b)).support ⊆ S from
        fun m hm => Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hm⟩) _
      fun m _ => zero_smul T m]
    rfl

/-- A cycle on the middle of a short exact sequence over a cycle of the quotient differs from a
boundary by one of the kernel. -/
theorem exists_lift {n : ℕ} {δ : ℤ} {L P M : GradedModuleCatB deg} {ι : L ⟶ P} {π : P ⟶ M}
    (hex : ∀ x, π.1 x = 0 → ∃ y, ι.1 y = x) (hsurj : Function.Surjective π.1)
    (hM : R.IsExactAt n δ M) {g : R.Term (n + 1) → P}
    (hid : ∀ b, e (R.seq (n + 1) b) • g b = g b)
    (hdeg : ∀ b, g b ∈ P.deg (δ - R.shift (n + 1) b))
    (h0 : ∀ a, π.1 (∑ b, R.d n a b • g b) = 0) :
    ∃ h : R.Term (n + 1) → L, ∀ a, ι.1 (∑ b, R.d n a b • h b) = ∑ b, R.d n a b • g b := by
  obtain ⟨w, hw⟩ := hM (fun b => π.1 (g b)) (fun b => by rw [← map_smul, hid])
    (fun b => π.2 _ _ (hdeg b)) fun a => by
      simpa only [map_sum, map_smul] using h0 a
  choose w' hw' using fun c => hsurj (w c)
  choose h hh using fun b => hex (g b - ∑ c, R.d (n + 1) b c • w' c) (by
    simp only [map_sub, map_sum, map_smul, hw', hw, sub_self])
  refine ⟨h, fun a => ?_⟩
  simp only [map_sum, map_smul, hh, smul_sub, Finset.sum_sub_distrib]
  rw [R.sum_smul_sum w' a, sub_zero]

/-- **Exactness descends.** On a short exact sequence exactness on the middle at a place and on
the quotient one place higher give it on the kernel. -/
theorem isExactAt_of_shortExact (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0) {n : ℕ}
    {δ : ℤ} {L P M : GradedModuleCatB deg} {ι : L ⟶ P} {π : P ⟶ M}
    (hinj : Function.Injective ι.1) (hex : ∀ x, π.1 x = 0 → ∃ y, ι.1 y = x)
    (hzero : ∀ y, π.1 (ι.1 y) = 0) (hsurj : Function.Surjective π.1)
    (hP : R.IsExactAt n δ P) (hM : R.IsExactAt (n + 1) δ M) : R.IsExactAt n δ L := by
  intro f hid hdeg hcycle
  obtain ⟨g, hg⟩ := hP (fun a => ι.1 (f a)) (fun a => by rw [← map_smul, hid])
    (fun a => ι.2 _ _ (hdeg a)) fun a => by
      simpa only [map_sum, map_smul, map_zero] using congrArg ι.1 (hcycle a)
  obtain ⟨g, hgid, hgdeg, hg⟩ := R.exists_homogeneous he he0 (fun a => ι.2 _ _ (hdeg a)) hg
  obtain ⟨h, hh⟩ := R.exists_lift hex hsurj hM hgid hgdeg fun a => by rw [hg, hzero]
  exact ⟨h, fun b => hinj ((hh b).trans (hg b))⟩

/-- **The first place.** If `e z` cuts the ideal `I` to the resolved submodule, exactness of the
quotient at the first place makes `L/IL → P/IP` injective on that cut. -/
theorem mem_smul_top_of_shortExact (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0)
    {I : Ideal T} [I.IsTwoSided] (hKI : K ⊆ I) (hIK : ∀ r ∈ I, e z * r ∈ K) {δ : ℤ}
    {L P M : GradedModuleCatB deg} {ι : L ⟶ P} {π : P ⟶ M} (hinj : Function.Injective ι.1)
    (hex : ∀ x, π.1 x = 0 → ∃ y, ι.1 y = x) (hzero : ∀ y, π.1 (ι.1 y) = 0)
    (hsurj : Function.Surjective π.1) (hM : R.IsExactAt 0 δ M) {x : L} (hid : e z • x = x)
    (hdeg : x ∈ L.deg δ) (hx : ι.1 x ∈ I • (⊤ : Submodule T P)) :
    x ∈ I • (⊤ : Submodule T L) := by
  suffices H : ∀ y ∈ I • (⊤ : Submodule T P), ∃ g : R.Term 1 → P,
      ∑ b, R.d 0 R.root b • g b = e z • y by
    obtain ⟨g, hg⟩ := H _ hx
    rw [← map_smul, hid] at hg
    obtain ⟨g, hgid, hgdeg, hg⟩ := R.exists_homogeneous he he0 (f := fun _ => ι.1 x) (δ := δ)
      (fun a => by rw [R.root_eq a, R.shift_root, sub_zero]; exact ι.2 _ _ hdeg)
      (g := g) fun a => by rw [R.root_eq a]; exact hg
    obtain ⟨h, hh⟩ := R.exists_lift hex hsurj hM hgid hgdeg fun a => by rw [hg]; exact hzero x
    rw [← hinj ((hh R.root).trans (hg R.root))]
    exact sum_mem fun b _ => Submodule.smul_mem_smul (hKI (R.d_zero_mem he b)) Submodule.mem_top
  intro y hy
  refine Submodule.smul_induction_on hy (fun r hr y _ => ?_) fun y y' hy hy' => ?_
  · obtain ⟨v, -, hv⟩ := (R.mem_iff _).1 (hIK r hr)
    refine ⟨fun b => v b • y, ?_⟩
    simp only [← mul_smul, ← Finset.sum_smul]
    exact congrArg (· • y) hv
  · obtain ⟨g, hg⟩ := hy
    obtain ⟨g', hg'⟩ := hy'
    refine ⟨fun b => g b + g' b, ?_⟩
    simp only [smul_add, Finset.sum_add_distrib, hg, hg']

end FloerLinks.IdemResolution
