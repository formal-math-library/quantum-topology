/-
Classes on the Deligne–Mumford spaces which are additive under gluing.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.HodgeClass
import Canon.Lemmas.GromovWitten.Mumford.Gluing
import Canon.Lemmas.GromovWitten.PureDegree

/-!
# Additive classes

The Chern characters of a bundle on the Deligne–Mumford spaces which does not see the nodes are
additive under separating gluing and pull back to themselves under non-separating gluing.  So do
Mumford's classes.

## Main definitions

* `GromovWitten.IsAdditiveFamily M q x`: the classes `x g n` have degree `q` and these properties.

## Main results

* `GromovWitten.isAdditiveFamily_mumfordClass`: Mumford's classes are additive.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

/-- Classes of degree `q` which do not see the labels, are additive under separating gluing and
pull back to themselves under non-separating gluing, if there is a marked point. -/
structure IsAdditiveFamily (M : ModuliIntersectionData.{1}) (q : ℕ)
    (x : ∀ g n, ComplexCohomology (M.space g n)) : Prop where
  /-- The classes have degree `q`. -/
  isPureDegree : ∀ g n, 2 < 2 * g + n → IsPureDegree q (x g n)
  /-- They do not see the labels. -/
  relabel : ∀ g n, 2 < 2 * g + n → ∀ σ : Equiv.Perm (Fin n),
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (x g n) = x g n
  /-- They are additive under separating gluing. -/
  glueSep : ∀ g n g₁ n₁ g₂ n₂ (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ComplexCohomology.pullback (M.glueSep h h').hom (x g n) =
      pullFst (x g₁ (n₁ + 1)) + pullSnd (x g₂ (n₂ + 1))
  /-- They pull back to themselves under non-separating gluing. -/
  glueNonsep : ∀ g g' n (h : g' + 1 = g), 1 ≤ n →
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (x g n) = x g' (n + 2)

variable {M : ModuliIntersectionData.{1}} {k q g n : ℕ}

namespace IsAdditiveFamily

variable {x y : ∀ g n, ComplexCohomology (M.space g n)}

/-- Multiples of additive classes. -/
theorem smul (a : ℂ) (hx : IsAdditiveFamily M q x) :
    IsAdditiveFamily M q fun g n => a • x g n where
  isPureDegree g n h := (hx.isPureDegree g n h).smul a
  relabel g n h σ := by rw [map_smul, hx.relabel g n h σ]
  glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ := by
    rw [map_smul, hx.glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂, smul_add, map_smul, map_smul]
  glueNonsep g g' n h hn := by rw [map_smul, hx.glueNonsep g g' n h hn]

/-- Differences of additive classes. -/
theorem sub (hx : IsAdditiveFamily M q x) (hy : IsAdditiveFamily M q y) :
    IsAdditiveFamily M q fun g n => x g n - y g n where
  isPureDegree g n h := (hx.isPureDegree g n h).sub (hy.isPureDegree g n h)
  relabel g n h σ := by rw [map_sub, hx.relabel g n h σ, hy.relabel g n h σ]
  glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ := by
    rw [map_sub, hx.glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂, hy.glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂,
      map_sub, map_sub]
    abel
  glueNonsep g g' n h hn := by rw [map_sub, hx.glueNonsep g g' n h hn, hy.glueNonsep g g' n h hn]

end IsAdditiveFamily

/-- The sum at a node is homogeneous. -/
theorem isPureDegree_branchSum {X : Type 1} [TopologicalSpace X] {x y : ComplexCohomology X}
    (hx : IsPureDegree 2 x) (hy : IsPureDegree 2 y) (k : ℕ) :
    IsPureDegree (2 * (k - 1)) (branchSum k x y) :=
  .sum fun a ha => by
    have := (hx.neg.pow a).mul (hy.pow (k - 1 - a))
    rwa [← add_mul, mul_comm, show a + (k - 1 - a) = k - 1 by
      have := Finset.mem_range.1 ha; omega] at this

variable (hM : M.IsDeligneMumford) (hk : 0 < k) (h : 2 < 2 * g + n)
include hM hk h

/-- The part of Mumford's class carried by the curves with a node is homogeneous. -/
theorem isPureDegree_mumfordNode : IsPureDegree (2 * k) (mumfordNode M k g n) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := integralFacts_of_isDeligneMumford hM
  have hpair : ∀ x : ComplexCohomology (M.space g n), (∀ c, M.integral g n (x * c) = 0) → x = 0 :=
    fun x => eq_zero_of_integral_mul hM h
  refine .smul _ (.add (.sum fun s _ => ?_) (.sum fun z _ => ?_))
  · have h₁ := s.stable_fst
    have h₂ := s.stable_snd
    have hg := s.genus_eq
    have hn := s.card_add_card_compl
    exact isPureDegree_of_isPushforward
      (dX := 2 * (3 * s.genusFst + (s.legs.card + 1) - 3) +
        2 * (3 * s.genusSnd + (s.legsᶜ.card + 1) - 3)) (by omega)
      (fun k x hk => apply_eq_zero_of_isPureDegree
        (finiteDimensional_cohomology_space hM h₁) (pairIntegral_cross hM _ _ _ _)
        (fun k hk y hy => H.eq_zero h₁ hy hk) (fun k hk y hy => H.eq_zero h₂ hy hk) hk ⟨x, rfl⟩)
      (H.integral_of g n h) hpair (isPureDegree_branchSum (.pullback _ ⟨_, rfl⟩)
        (.pullback _ ⟨_, rfl⟩) k) (C.isPushforward_labelPush s.genus_eq (splitLabel s) h₁ h₂ _)
  · have hs : 2 < 2 * (z.1 : ℕ) + (n + 2) := by have := z.2; omega
    have hz := z.2
    exact isPureDegree_of_isPushforward (by omega) (H.integral_of _ (n + 2) hs)
      (H.integral_of g n h) hpair (isPureDegree_branchSum ⟨_, rfl⟩ ⟨_, rfl⟩ k)
      (C.isPushforward_loopPush z.2 hs _)

/-- **Mumford's class has degree `2k`.** -/
theorem isPureDegree_mumfordClass : IsPureDegree (2 * k) (mumfordClass M k g n) :=
  .add (.sub (isPureDegree_kappaClass (integralFacts_of_isDeligneMumford hM)
    (fun _ _ h _ => eq_zero_of_integral_mul hM h) k g n) (.sum fun _ _ =>
      mul_comm k 2 ▸ IsPureDegree.pow ⟨_, rfl⟩ k)) (isPureDegree_mumfordNode hM hk h)

omit hM hk h in
/-- **Mumford's classes are additive.** -/
theorem isAdditiveFamily_mumfordClass (hM : M.IsDeligneMumford) (hk : Odd k) :
    IsAdditiveFamily M (2 * k) (mumfordClass M k) where
  isPureDegree _ _ h := isPureDegree_mumfordClass hM hk.pos h
  relabel _ _ h σ := pullback_relabel_mumfordClass hM hk h σ
  glueSep _ _ _ _ _ _ h h' h₁ h₂ := pullback_glueSep_mumfordClass hM hk h h' h₁ h₂
  glueNonsep _ _ _ h hn := pullback_glueNonsep_mumfordClass hM hk h hn

end GromovWitten
