/-
Lemmas only: signed parts carrying loops are kept along families of cuts.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Carry
import Mathlib.Topology.Homotopy.Path

/-!
# Signed parts along families of cuts

Let two continuous maps carry the sublevel sets of two heights onto one another, inverse there,
the edge onto the edge, with the signs on it.  If in each component of the first sublevel set
either signed part of the edge is path connected and carries the loops, the same holds of the
second.  So this property passes along a family of cuts of space.

## Main results

* `FloerLinks.Detection.exists_part_of_inverse`
* `FloerLinks.Detection.IsCutFamily.exists_part`
-/

open Set Function Topology
open Canon (SphereThree toSphereThree ofSphereThree)
open scoped Manifold ContDiff unitInterval

namespace FloerLinks.Detection

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Signed parts that carry the loops go over to a homeomorphic sublevel set** with the same
edge and the same signs on it. -/
theorem exists_part_of_inverse {f s : X → ℝ} {f' s' : Y → ℝ} {g : X → Y} {g' : Y → X}
    (hg : ContinuousOn g {x | f x ≤ 0}) (hg' : ContinuousOn g' {y | f' y ≤ 0})
    (hgf : ∀ x, f x ≤ 0 → f' (g x) ≤ 0 ∧ g' (g x) = x ∧ (f' (g x) = 0 ↔ f x = 0) ∧
      (f x = 0 → (0 < s' (g x) ↔ 0 < s x) ∧ (s' (g x) = 0 ↔ s x = 0)))
    (hgf' : ∀ y, f' y ≤ 0 → f (g' y) ≤ 0 ∧ g (g' y) = y) (b : Bool)
    (h : ∀ a, f a ≤ 0 → ∃ A : Set X, A ⊆ {x | f x = 0 ∧ 0 ≤ (bif b then 1 else -1) * s x} ∧
      IsPathConnected A ∧
      (∀ x, f x = 0 → 0 ≤ (bif b then 1 else -1) * s x → JoinedIn {x | f x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | f x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | f x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ {x | f x ≤ 0}) :
    ∀ a, f' a ≤ 0 → ∃ A : Set Y, A ⊆ {x | f' x = 0 ∧ 0 ≤ (bif b then 1 else -1) * s' x} ∧
      IsPathConnected A ∧
      (∀ x, f' x = 0 → 0 ≤ (bif b then 1 else -1) * s' x →
        JoinedIn {x | f' x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | f' x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | f' x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ {x | f' x ≤ 0} := by
  have hsign : ∀ x, f x = 0 →
      (0 ≤ (bif b then 1 else -1) * s' (g x) ↔ 0 ≤ (bif b then 1 else -1) * s x) := fun x hx => by
    obtain ⟨h1, h2⟩ := (hgf x hx.le).2.2.2 hx
    cases b
    · simp only [cond_false, neg_one_mul, neg_nonneg]
      rw [← not_lt, ← not_lt, h1]
    · simp only [cond_true, one_mul]
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm, h2, eq_comm]
  intro a ha
  obtain ⟨A, hsub, hpc, hmax, hjoin, o, ho, hloop⟩ := h (g' a) (hgf' a ha).1
  have hA : A ⊆ {x | f x ≤ 0} := fun x hx => (hsub hx).1.le
  refine ⟨g '' A, ?_, hpc.image' (hg.mono hA), fun x hx hx' hj =>
    ⟨g' x, hmax _ ?_ ?_ ?_, (hgf' x hx.le).2⟩, ?_, g o, mem_image_of_mem _ ho, fun p hp => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hgf x (hA hx)).2.2.1.2 (hsub hx).1, (hsign x (hsub hx).1).2 (hsub hx).2⟩
  · exact (hgf _ (hgf' x hx.le).1).2.2.1.1 (by rwa [(hgf' x hx.le).2])
  · refine (hsign _ ((hgf _ (hgf' x hx.le).1).2.2.1.1 (by rwa [(hgf' x hx.le).2]))).1 ?_
    rwa [(hgf' x hx.le).2]
  · obtain ⟨γ, hγ⟩ := hj
    exact ⟨γ.map' (hg'.mono (range_subset_iff.2 hγ)), fun t => (hgf' _ (hγ t)).1⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨γ, hγ⟩ := hjoin x hx
    exact ⟨(γ.map' (hg.mono (range_subset_iff.2 hγ))).cast (hgf' a ha).2.symm rfl,
      fun t => (hgf _ (hγ t)).1⟩
  have hbase : g' (g o) = o := (hgf o (hA ho)).2.1
  obtain ⟨q, hq, F, hF⟩ := hloop ((p.map' (hg'.mono hp)).cast hbase.symm hbase.symm)
    (range_subset_iff.2 fun t => (hgf' _ (hp ⟨t, rfl⟩)).1)
  have hback : ∀ t, g (g' (p t)) = p t := fun t => (hgf' _ (hp ⟨t, rfl⟩)).2
  refine ⟨q.map' (hg.mono (hq.trans hA)), ?_,
    { toFun := fun z => g (F z)
      continuous_toFun := hg.comp_continuous F.continuous fun z => hF ⟨z, rfl⟩
      map_zero_left := fun t => (congrArg g (F.apply_zero t)).trans (hback t)
      map_one_left := fun t => congrArg g (F.apply_one t)
      prop' := fun r t ht => (congrArg g (F.eq_fst r ht)).trans (hback t) }, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨q t, hq ⟨t, rfl⟩, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact (hgf _ (hF ⟨z, rfl⟩)).1

/-- **Signed parts that carry the loops pass along a family of cuts.** -/
theorem IsCutFamily.exists_part {H S : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsCutFamily H S)
    (b : Bool)
    (h₀ : ∀ a, H 0 a ≤ 0 → ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      A ⊆ {x | H 0 x = 0 ∧ 0 ≤ (bif b then 1 else -1) * S 0 x} ∧ IsPathConnected A ∧
      (∀ x, H 0 x = 0 → 0 ≤ (bif b then 1 else -1) * S 0 x →
        JoinedIn {x | H 0 x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | H 0 x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | H 0 x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ {x | H 0 x ≤ 0}) :
    ∀ a, H 1 a ≤ 0 → ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      A ⊆ {x | H 1 x = 0 ∧ 0 ≤ (bif b then 1 else -1) * S 1 x} ∧ IsPathConnected A ∧
      (∀ x, H 1 x = 0 → 0 ≤ (bif b then 1 else -1) * S 1 x →
        JoinedIn {x | H 1 x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | H 1 x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | H 1 x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ {x | H 1 x ≤ 0} := by
  obtain ⟨E, hE, hfwd, hbwd⟩ := h.exists_diffeomorph
  refine exists_part_of_inverse (g := fun x => ofSphereThree (E (toSphereThree x)))
    (g' := fun y => ofSphereThree (E.symm (toSphereThree y)))
    (Canon.contMDiffOn_ofSphereThree.continuousOn.comp
      (E.continuous.comp Canon.isOpenEmbedding_toSphereThree.continuous).continuousOn
      fun x hx => hfwd x hx)
    (Canon.contMDiffOn_ofSphereThree.continuousOn.comp
      (E.symm.continuous.comp Canon.isOpenEmbedding_toSphereThree.continuous).continuousOn
      fun y hy => hbwd y hy)
    (fun x hx => ?_) (fun y hy => ?_) b h₀
  · have hto := Canon.toSphereThree_ofSphereThree (hfwd x hx)
    obtain ⟨h1, h2, h3⟩ := hE x _ hto.symm
    refine ⟨not_lt.1 fun hp => (h1.1 hp).not_ge hx, ?_, h2, h3⟩
    rw [hto, E.symm_apply_apply, Canon.ofSphereThree_toSphereThree]
  · have hto := Canon.toSphereThree_ofSphereThree (hbwd y hy)
    obtain ⟨h1, -⟩ := hE (ofSphereThree (E.symm (toSphereThree y))) y
      (by rw [hto, E.apply_symm_apply])
    refine ⟨not_lt.1 fun hp => (h1.2 hp).not_ge hy, ?_⟩
    rw [hto, E.apply_symm_apply, Canon.ofSphereThree_toSphereThree]

end FloerLinks.Detection
