/-
Third vertices of triangles are joined according to the turns of their middle edges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corners

/-!
# Turns of the middle edge and the third vertex

Two triangles at one first and one middle vertex have third vertices joined by a disc when the
turns by which their middle edges differ are, for all maps to the circle, a combination of whole
circles of the outer two families.  So if all middle circles but one are combinations of the last
family and `p` times that one is one of the outer families, the third vertex depends on these
turns round that circle modulo `p`: members with turns in every residue meet every class.

## Main results

* `FloerTheory.NegativeDefinite.nonempty_whitneyClass_of_middle_turns`: the disc.
* `FloerTheory.NegativeDefinite.exists_member_joined`: every class meets a member.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Orientation Manifold3 FarFloer.Signs
open scoped Real unitInterval

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x θ v v' : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- At every point of the torus of a family there is a loop with any turns. -/
theorem exists_loop_of_turns (hb : IsCurveFamily b) {y : SymmetricProductSpace S d}
    (hy : y ∈ torus (range ∘ b)) (N : Fin d → ℤ) :
    ∃ ℓ : Path y y, (∀ r, ℓ r ∈ torus (range ∘ b)) ∧ ∀ u : C(S, Circle),
      Circle.displacement (ClassExistence.productMap u) ℓ =
        ∑ k, N k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) := by
  obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus hy
  choose η hη using fun k => Circle.exp_surjective (τ k)
  set M : Fin d → C(I, ℝ) := fun k => ⟨fun r => η k + (r : ℝ) * (N k * (2 * π)), by fun_prop⟩
  have hM : ∀ r : I, r = 0 ∨ r = 1 →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (M k r))) = y := fun r hr => by
    rw [← hτ]
    refine congrArg _ (funext fun k => congrArg (b k) ?_)
    rw [← hη k]
    rcases hr with rfl | rfl
    · simp [M]
    · exact Circle.exp_eq_exp.2 ⟨N k, by simp [M]⟩
  refine ⟨⟨⟨fun r => SymmetricProductSpace.mk fun k => b k (Circle.exp (M k r)),
    SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
      (hb.continuous k).comp (Circle.exp.continuous.comp (M k).continuous))⟩,
    hM 0 (Or.inl rfl), hM 1 (Or.inr rfl)⟩, fun r => ⟨_, fun k => ⟨_, rfl⟩, rfl⟩, fun u => ?_⟩
  exact displacement_torus hb u _ M (fun r => rfl) (n := N) fun k => by simp [M]

/-- **A disc from the turns of middle edges.**  Three edges of either triangle have additive
displacements; if the middle edges differ by a combination of circles of the outer families, the
third vertices are joined. -/
theorem nonempty_whitneyClass_of_middle_turns {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (pa : Path x v) (pb : Path x θ) (pc : Path θ v) (hpa : ∀ r, pa r ∈ torus (range ∘ a))
    (hpc : ∀ r, pc r ∈ torus (range ∘ c))
    (pa' : Path x v') (pb' : Path x θ) (pc' : Path θ v') (hpa' : ∀ r, pa' r ∈ torus (range ∘ a))
    (hpc' : ∀ r, pc' r ∈ torus (range ∘ c))
    (hsum : ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap u) pa =
      Circle.displacement (ClassExistence.productMap u) pb +
        Circle.displacement (ClassExistence.productMap u) pc)
    (hsum' : ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap u) pa' =
      Circle.displacement (ClassExistence.productMap u) pb' +
        Circle.displacement (ClassExistence.productMap u) pc')
    {n μ ν : Fin d → ℤ}
    (hn : ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap u) pb' =
      Circle.displacement (ClassExistence.productMap u) pb +
        ∑ k, n k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩))
    (hnull : ∀ u : C(S, Circle), ∑ k, n k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) =
      ∑ k, μ k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
        ∑ k, ν k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩)) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') := by
  obtain ⟨La, hLa, hLau⟩ := exists_loop_of_turns ha (pa.source ▸ hpa 0) (-μ)
  obtain ⟨Lc, hLc, hLcu⟩ := exists_loop_of_turns hc (pc.source ▸ hpc 0) ν
  obtain ⟨w, hw, -⟩ := Surgery.exists_isWhitneyDisk_of_turns hS hd
    ((pa.symm.trans La).trans pa') ((pc.symm.trans Lc).trans pc')
    (Tα := torus (range ∘ a)) (Tβ := torus (range ∘ c))
    (mem_trans (mem_trans (mem_symm hpa) hLa) hpa')
    (mem_trans (mem_trans (mem_symm hpc) hLc) hpc') fun u => by
    have e : ((∑ k, n k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) : ℤ) : ℝ) =
        (∑ k, μ k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
          ∑ k, ν k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) : ℤ) := by rw [hnull u]
    push_cast at e
    simp only [Circle.displacement_trans, Circle.displacement_symm, hLau, hLcu, hsum u, hsum' u,
      hn u]
    push_cast
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    linarith
  exact ⟨Quot.mk _ ⟨w, hw⟩⟩

/-- **Every class meets a member.**  Members at one first and middle vertex are given by their
edges, the middle one gaining `turn j` turns round the circle `b l₀`; all other middle circles are
combinations of the last family, and `p` times `b l₀` of the outer two.  If the turns take every
residue modulo `p`, the third vertex of every class is joined to that of a member. -/
theorem exists_member_joined {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {l₀ : Fin d}
    (hspan : ∀ k, k ≠ l₀ → ∃ ν : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨b k, hb.continuous k⟩) =
        ∑ i, ν i * Circle.degree (u.comp ⟨c i, hc.continuous i⟩))
    {p : ℤ} (hper : ∃ μ ν : Fin d → ℤ, ∀ u : C(S, Circle),
      p * Circle.degree (u.comp ⟨b l₀, hb.continuous l₀⟩) =
        ∑ k, μ k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
          ∑ k, ν k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩))
    {ι : Type*} (q : ι → SymmetricProductSpace S d) (turn : ι → ℤ)
    (hall : ∀ r : ℤ, ∃ j, p ∣ turn j - r)
    (pb₀ : Path x θ) (hpb₀ : ∀ r, pb₀ r ∈ torus (range ∘ b))
    (pa : ∀ j, Path x (q j)) (pb : ∀ _j : ι, Path x θ) (pc : ∀ j, Path θ (q j))
    (hpa : ∀ j r, pa j r ∈ torus (range ∘ a)) (hpc : ∀ j r, pc j r ∈ torus (range ∘ c))
    (hsum : ∀ j (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (pa j) =
      Circle.displacement (ClassExistence.productMap u) (pb j) +
        Circle.displacement (ClassExistence.productMap u) (pc j))
    (hturn : ∀ j (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (pb j) =
      Circle.displacement (ClassExistence.productMap u) pb₀ +
        turn j * Circle.degree (u.comp ⟨b l₀, hb.continuous l₀⟩))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) :
    ∃ j, Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) (q j) v) := by
  classical
  obtain ⟨⟨t, ht⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨A, B, C, hA, hB, hC, h⟩ := exists_paths_of_triangle ht
  obtain ⟨N, hN⟩ := exists_turns_of_loop hb (pb₀.symm.trans B) (mem_trans (mem_symm hpb₀) hB)
  obtain ⟨j, w, hw⟩ := hall (N l₀)
  obtain ⟨μ, ν, hμν⟩ := hper
  choose ν₁ hν₁ using hspan
  let νs : Fin d → Fin d → ℤ := fun k => if hk : k = l₀ then 0 else ν₁ k hk
  refine ⟨j, nonempty_whitneyClass_of_middle_turns hS hd ha hb hc (pa j) (pb j) (pc j) (hpa j)
    (hpc j) A B C hA hC (hsum j) (fun u => ?_) (n := N - Pi.single l₀ (turn j))
    (μ := -w • μ) (ν := -w • ν + ∑ k, N k • νs k) (fun u => ?_) fun u => ?_⟩
  · rw [Circle.displacement_homotopic _ h, Circle.displacement_trans]
  · have e := hN u
    rw [Circle.displacement_trans, Circle.displacement_symm] at e
    rw [hturn j u]
    push_cast at e
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    linarith
  · have h₁ : ∀ k, k ≠ l₀ → N k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) =
        ∑ i, N k * νs k i * Circle.degree (u.comp ⟨c i, hc.continuous i⟩) := fun k hk => by
      simp only [νs, dif_neg hk, mul_assoc, ← Finset.mul_sum, ← hν₁ k hk u]
    have h₂ : ∀ i, N l₀ * νs l₀ i = 0 := fun i => by simp [νs]
    calc ∑ k, (N - Pi.single l₀ (turn j) : Fin d → ℤ) k *
          Circle.degree (u.comp ⟨b k, hb.continuous k⟩)
        = -w * (p * Circle.degree (u.comp ⟨b l₀, hb.continuous l₀⟩)) +
          ∑ k, ∑ i, N k * νs k i * Circle.degree (u.comp ⟨c i, hc.continuous i⟩) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
            ← Finset.add_sum_erase _ (fun k => ∑ i, N k * νs k i *
              Circle.degree (u.comp ⟨c i, hc.continuous i⟩)) (Finset.mem_univ l₀)]
          simp only [Pi.sub_apply, Pi.single_eq_same, h₂, zero_mul, Finset.sum_const_zero,
            zero_add]
          rw [Finset.sum_congr rfl fun k hk => by
            rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), sub_zero,
              h₁ k (Finset.ne_of_mem_erase hk)]]
          rw [show N l₀ - turn j = -(p * w) by rw [← hw]; ring]
          ring
      _ = _ := by
          rw [hμν u, Finset.sum_comm]
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Finset.sum_mul, mul_add, Finset.mul_sum, mul_assoc]
          ring

end FloerTheory.NegativeDefinite

end
