/-
The first Chern class of the Hodge bundle by Mumford's formula.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.NodeClass

/-!
# The first Chern class of the Hodge bundle

By Mumford's formula `12 λ₁` is `κ₁` less the cotangent line classes plus the class of the curves
with a node.  The class so defined is additive under separating gluing and pulls back to itself
under the other maps of the Deligne–Mumford spaces.

## Main definitions

* `FurtherTheory.hodgeClass M g n`: the class `λ₁`.

## Main results

* `pullback_relabel_hodgeClass`, `pullback_glueSep_hodgeClass`, `pullback_glueNonsep_hodgeClass`,
  `pullback_forget_hodgeClass`.
* `integral_hodgeClass_one_one`: its integral over the curves of genus one is `1/24`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory

variable (M : ModuliIntersectionData.{1}) {g n g₁ n₁ g₂ n₂ : ℕ}

/-- **The first Chern class of the Hodge bundle**, by Mumford's formula. -/
def hodgeClass (g n : ℕ) : ComplexCohomology (M.space g n) :=
  (1 / 12 : ℂ) • (kappaClass M 1 g n - ∑ i, M.psiClass i + nodeClass M g n)

variable {M} (hM : M.IsDeligneMumford)
include hM

/-- The class does not see the labels. -/
theorem pullback_relabel_hodgeClass (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (hodgeClass M g n) =
      hodgeClass M g n := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  rw [hodgeClass, map_smul, map_add, map_sub, map_sum, pullback_relabel_nodeClass hM h,
    pullback_relabel_kappaClass (fun _ _ h α => exists_isPushforward_space hM h _ _ α)
      (fun _ _ h _ => eq_zero_of_integral_mul hM h) hψ (relabelFacts_of_isDeligneMumford hM) 1 h,
    Finset.sum_congr rfl fun i _ => hψ.relabel g n h σ i, Equiv.sum_comp σ.symm]

/-- **The class is additive under separating gluing.** -/
theorem pullback_glueSep_hodgeClass (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ComplexCohomology.pullback (M.glueSep h h').hom (hodgeClass M g n) =
      ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (hodgeClass M g₁ (n₁ + 1)) +
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (hodgeClass M g₂ (n₂ + 1)) := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  subst h'
  have hs : ComplexCohomology.pullback (M.glueSep h (rfl : n₁ + n₂ = n₁ + n₂)).hom
      (∑ i, M.psiClass i) =
        ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (∑ i : Fin n₁, M.psiClass i.castSucc) +
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (∑ i : Fin n₂, M.psiClass i.castSucc) := by
    rw [Fin.sum_univ_add, map_add, map_sum, map_sum, map_sum, map_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => hψ.glueSep_left g _ g₁ n₁ g₂ n₂ h rfl h₁ h₂ i)
      (Finset.sum_congr rfl fun i _ => hψ.glueSep_right g _ g₁ n₁ g₂ n₂ h rfl h₁ h₂ i)
  rw [hodgeClass, map_smul, map_add, map_sub, pullback_glueSep_nodeClass hM h rfl h₁ h₂,
    pullback_glueSep_kappaClass (fun _ _ h α => exists_isPushforward_space hM h _ _ α) hψ
      (gluingBaseChange_of_isDeligneMumford hM) 1 h rfl h₁ h₂, hs, hodgeClass, hodgeClass,
    Fin.sum_univ_castSucc (n := n₁), Fin.sum_univ_castSucc (n := n₂)]
  simp only [map_smul, map_add, map_sub]
  have hf : ContinuousMap.fst = (⟨Prod.fst, continuous_fst⟩ :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1))) := rfl
  have hg : ContinuousMap.snd = (⟨Prod.snd, continuous_snd⟩ :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1))) := rfl
  simp only [hf, hg]
  module

/-- **The class pulls back to itself under forgetting a point.** -/
theorem pullback_forget_hodgeClass (h : 2 < 2 * g + n) :
    ComplexCohomology.pullback (M.forget h) (hodgeClass M g n) = hodgeClass M g (n + 1) := by
  have := subsingleton_space_zero_three hM
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  have e : ∀ a b c : ComplexCohomology (M.space g n), a - b + c = a + (c - b) :=
    fun a b c => by abel
  rw [hodgeClass, hodgeClass, map_smul, e, map_add, pullback_forget_nodeClass hM h,
    pullback_forget_kappaClass hM (psiGluingFacts_of_isDeligneMumford hM)
      (forgetFacts_of_isDeligneMumford hM) pt h
      (fun _ _ h α => exists_isPushforward_space hM h _ _ α)
      (fun _ _ h _ => eq_zero_of_integral_mul hM h) 1, Fin.sum_univ_castSucc, pow_one]
  congr 1
  abel

/-- **The class pulls back to itself under non-separating gluing.** -/
theorem pullback_glueNonsep_hodgeClass {g' : ℕ} (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2)) :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (hodgeClass M g n) =
      hodgeClass M g' (n + 2) := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have key : ∀ m, 1 ≤ m → 2 < 2 * g' + (m + 2) →
      ComplexCohomology.pullback (M.glueNonsep (n := m) h).hom (hodgeClass M g m) =
        hodgeClass M g' (m + 2) := fun m hm hs => by
    rw [hodgeClass, map_smul, map_add, map_sub, map_sum, pullback_glueNonsep_nodeClass hM h hm,
      pullback_glueNonsep_kappaClass (fun _ _ h α => exists_isPushforward_space hM h _ _ α)
        (fun _ _ h _ => eq_zero_of_integral_mul hM h) hψ (gluingBaseChange_of_isDeligneMumford hM)
        1 h hs, Finset.sum_congr rfl fun i _ => hψ.glueNonsep g g' m h hs i, hodgeClass,
      Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m)]
    module
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have := subsingleton_space_zero_three hM
    obtain ⟨pt⟩ := nonempty_space_zero_three hM
    have hg : 2 < 2 * g + 0 := by omega
    have e : ComplexCohomology.pullback (M.forget hs)
        (ComplexCohomology.pullback (M.glueNonsep (n := 0) h).hom (hodgeClass M g 0)) =
          ComplexCohomology.pullback (M.forget hs) (hodgeClass M g' 2) := by
      rw [singularCohomologyRingMap_map, pullback_forget_hodgeClass hM hs,
        ← (forgetGlueFacts_of_isDeligneMumford hM).glueNonsep g g' 0 h hg hs,
        ← singularCohomologyRingMap_map, pullback_forget_hodgeClass hM hg, glueNonsepNew,
        ← singularCohomologyRingMap_map, key 1 le_rfl (by omega),
        pullback_relabel_hodgeClass hM (by omega)]
    have hinj := exists_pullback_eq_of_leftInverse (forget_comp_sectionMap hM hs (Fin.last 1) pt)
    exact (hinj _).symm.trans ((congrArg _ e).trans (hinj _))
  · exact key n hn hs

/-- The class of the curves with a node has degree two. -/
theorem nodeClass_mem_range (h : 2 < 2 * g + n) :
    nodeClass M g n ∈ LinearMap.range (ComplexCohomology.of (X := M.space g n) 2) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := integralFacts_of_isDeligneMumford hM
  have hpair : ∀ x : ComplexCohomology (M.space g n), (∀ c, M.integral g n (x * c) = 0) → x = 0 :=
    fun x => eq_zero_of_integral_mul hM h
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sum_mem _ fun s _ => ?_)
    (Submodule.sum_mem _ fun z _ => ?_))
  · have h₁ := s.stable_fst
    have h₂ := s.stable_snd
    have hg := s.genus_eq
    have hn := s.card_add_card_compl
    obtain ⟨a, ha⟩ := isPureDegree_of_isPushforward (b := 2) (a := 0)
      (dX := 2 * (3 * s.genusFst + (s.legs.card + 1) - 3) +
        2 * (3 * s.genusSnd + (s.legsᶜ.card + 1) - 3)) (by omega)
      (fun k x hk => apply_eq_zero_of_isPureDegree
        (finiteDimensional_cohomology_space hM h₁) (pairIntegral_cross hM _ _ _ _)
        (fun k hk y hy => H.eq_zero h₁ hy hk) (fun k hk y hy => H.eq_zero h₂ hy hk) hk ⟨x, rfl⟩)
      (H.integral_of g n h) hpair isPureDegree_one
      (C.isPushforward_labelPush s.genus_eq (splitLabel s) h₁ h₂ 1)
    exact ⟨a, ha.symm⟩
  · have hs : 2 < 2 * (z.1 : ℕ) + (n + 2) := by have := z.2; omega
    have hz := z.2
    obtain ⟨a, ha⟩ := isPureDegree_of_isPushforward (b := 2) (a := 0) (by omega)
      (H.integral_of _ (n + 2) hs) (H.integral_of g n h) hpair isPureDegree_one
      (C.isPushforward_loopPush z.2 hs 1)
    exact ⟨a, ha.symm⟩

/-- The Hodge class has degree two. -/
theorem isPureDegree_hodgeClass (h : 2 < 2 * g + n) : IsPureDegree 2 (hodgeClass M g n) := by
  have H := integralFacts_of_isDeligneMumford hM
  obtain ⟨a, ha⟩ := isPureDegree_kappaClass H (fun _ _ h _ => eq_zero_of_integral_mul hM h) 1 g n
  obtain ⟨b, hb⟩ : hodgeClass M g n ∈ LinearMap.range (ComplexCohomology.of (X := M.space g n) 2) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ ⟨a, ha.symm⟩
      (Submodule.sum_mem _ fun i _ => ⟨_, rfl⟩)) (nodeClass_mem_range hM h))
  exact ⟨b, hb.symm⟩

/-- The Hodge class is nilpotent. -/
theorem isNilpotent_hodgeClass (h : 2 < 2 * g + n) : IsNilpotent (hodgeClass M g n) := by
  have H := intersectionFacts_of_isDeligneMumford hM
  exact ⟨3 * g + n - 2,
    H.eq_zero_of_isPureDegree h ((isPureDegree_hodgeClass hM h).pow _) (by omega)⟩

/-- `κ₁` and `ψ₁` have the same integral over `M̄_{1,1}`. -/
theorem integral_kappaClass_one_one :
    M.integral 1 1 (kappaClass M 1 1 1) = M.integral 1 1 (M.psiClass (Fin.last 0)) := by
  have := subsingleton_space_zero_three hM
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have hR := relabelFacts_of_isDeligneMumford hM
  have h : 2 < 2 * 1 + (0 + 1) := by norm_num
  obtain ⟨D, hD, -⟩ := exists_sectionClass hM h (Fin.last 0) pt
  have hκ := isPushforward_kappaClass (j := 1) M h (exists_isPushforward_space hM h _ _ _) 1
  have hz := (psiClass_mul_eq_zero hψ h (H.eq_zero_of_integral_mul 1 (0 + 2) (by norm_num))
    (Fin.last 0) pt hD).1
  have hp := (forgetFacts_of_isDeligneMumford hM).psiClass_castSucc 1 0 h (Fin.last 0) pt D hD
  have h2 : M.psiClass (g := 1) (Fin.last 0) ^ 2 = 0 :=
    H.eq_zero_of_isPureDegree h (IsPureDegree.pow ⟨_, rfl⟩ 2) (by norm_num)
  have hr := hR.integral_relabel 1 2 (by norm_num) (Equiv.swap 0 1)
    (M.psiClass (g := 1) (Fin.last 0).castSucc ^ 2)
  rw [map_pow, hψ.relabel 1 2 (by norm_num)] at hr
  rw [mul_one, map_one, mul_one] at hκ
  have hs := exists_pullback_eq_of_leftInverse (forget_comp_sectionMap hM h (Fin.last 0) pt)
    (M.psiClass (g := 1) (Fin.last 0))
  have hl : (Equiv.swap (0 : Fin 2) 1).symm (Fin.last 0).castSucc = Fin.last 1 := rfl
  rw [hl] at hr
  rw [hκ, hr, sq]
  nth_rewrite 2 [hp]
  rw [mul_add, hz, add_zero, hp, add_mul, ← map_mul, ← sq, h2, map_zero, zero_add, hD, one_mul, hs]

/-- **The Hodge class of the elliptic curves** has integral `1/24`. -/
theorem integral_hodgeClass_one_one : M.integral 1 1 (hodgeClass M 1 1) = 1 / 24 := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have : IsEmpty (Split 1 1) := ⟨fun s => by
    have h1 := s.stable_fst
    have h2 := s.stable_snd
    have h3 := s.genus_eq
    have h4 := s.card_add_card_compl
    omega⟩
  have h1 := C.isPushforward_loopPush (n := 1) (g := 1) (g' := 0) rfl (by norm_num) 1 1
  rw [mul_one, map_one (ComplexCohomology.pullback _), mul_one,
    (integralFacts_of_isDeligneMumford hM).integral_one] at h1
  have h2 := integral_kappaClass_one_one hM
  rw [hodgeClass, nodeClass, boundaryPush, Fin.sum_univ_one, Finset.univ_eq_empty (α := Split 1 1),
    Finset.sum_empty, zero_add, Fintype.sum_eq_single ⟨⟨0, by norm_num⟩, rfl⟩ fun x hx =>
      absurd (Subsingleton.elim _ _) hx]
  simp only [map_smul, map_add, map_sub, smul_eq_mul, h1, h2]
  rw [show (0 : Fin 1) = Fin.last 0 from rfl]
  ring

end FurtherTheory
