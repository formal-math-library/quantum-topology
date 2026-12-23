/-
Closed chains of rising steps through the points of a taut foliation.
-/
import Canon.Lemmas.Topology.Pseudogroup.TransverseDirection

/-!
# Closed chains of rising steps

Let a transitive relation hold, near each point of a taut foliation with transverse direction, from
every point to the points of higher leaves.  Then it holds from each point to itself: a closed
transversal runs through the point, and along it the relation can be put together.  An example is
the relation of being joined by a smooth curve that rises over the tangent planes.

## Main results

* `FurtherProofs.TautFoliation.rel_of_near`: a transitive relation between times that holds
  between near times holds between all.
* `FurtherProofs.TautFoliation.rel_self_of_isTopologicallyTaut`: the closed chains.
-/

namespace FurtherProofs.TautFoliation

open Set Topology.Pseudogroup
open scoped Topology

/-- A transitive relation between times that holds between near times holds between all. -/
theorem rel_of_near {R : ℝ → ℝ → Prop} (htr : ∀ a b c, R a b → R b c → R a c)
    (hR : ∀ t, ∃ δ > 0, ∀ a ∈ Ioo (t - δ) (t + δ), ∀ b ∈ Ioo (t - δ) (t + δ), a < b → R a b)
    {a b : ℝ} (hab : a < b) : R a b := by
  choose δ hδ hd using hR
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun t => Ioo (t - δ t) (t + δ t)) (fun t => isOpen_Ioo)
    fun t _ => mem_iUnion.2 ⟨t, by linarith [hδ t], by linarith [hδ t]⟩
  have hnear : ∀ x ∈ Icc a b, ∀ y, x < y → y - x < ε → R x y := fun x hx y hxy hy => by
    obtain ⟨t, ht⟩ := hball x hx
    exact hd t x (ht (Metric.mem_ball_self hε)) y
      (ht (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hxy)]; exact hy)) hxy
  have hall : ∀ n : ℕ, ∀ y, a < y → y ≤ b → y - a ≤ n * (ε / 2) → R a y := by
    intro n
    induction n with
    | zero => intro y h1 _ h3; simp at h3; linarith
    | succ n ih =>
      intro y h1 h2 h3
      rcases lt_or_ge (y - a) ε with h | h
      · exact hnear a ⟨le_rfl, hab.le⟩ y h1 h
      · push_cast at h3
        exact htr _ _ _ (ih (y - ε / 2) (by linarith) (by linarith) (by linarith))
          (hnear _ ⟨by linarith, by linarith⟩ y (by linarith) (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (ε / 2))
  exact hall n b hab le_rfl ((div_lt_iff₀ (by positivity)).1 hn).le

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {F : CodimensionFoliation n 1 M}

/-- **Closed chains.**  If near each point of a taut foliation with transverse direction a
transitive relation holds from every point to the points of higher leaves, then it holds from each
point to itself. -/
theorem rel_self_of_isTopologicallyTaut (htaut : IsTopologicallyTaut F)
    {S : Set (OpenPartialHomeomorph M
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)))} (hS : S ⊆ F.charts)
    (hcover : ∀ x, ∃ φ ∈ S, x ∈ φ.source)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ) {R : M → M → Prop}
    (htr : ∀ x y z, R x y → R y z → R x z)
    (hR : ∀ p, ∃ φ ∈ F.charts, p ∈ φ.source ∧ (∀ ψ ∈ S, PreservesTransverseDirection φ ψ) ∧
      ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, (φ x).2 0 < (φ y).2 0 → R x y) (p : M) : R p p := by
  obtain ⟨γ₀, hγ₀, t₀, ht₀⟩ := htaut p
  obtain ⟨γ₁, hγ₁, ⟨t₁, ht₁⟩, -⟩ := hγ₀.exists_through ht₀
  obtain ⟨γ, hγ, hup, t, ht⟩ : ∃ γ, IsClosedTransversal F γ ∧ CrossesUpward S γ ∧ ∃ t, γ t = p := by
    rcases hγ₁.crossesUpward_or hS hcover hdir with h | h
    · exact ⟨γ₁, hγ₁, h, t₁, ht₁⟩
    · refine ⟨fun t => γ₁ (-t), ?_, h, -t₁, (congrArg γ₁ (neg_neg t₁)).trans ht₁⟩
      simpa using hγ₁.comp_affine (Or.inr rfl) 0
  have h1 : R (γ t) (γ (t + 1)) := by
    refine rel_of_near (R := fun a b => R (γ a) (γ b)) (fun _ _ _ => htr _ _ _)
      (fun s => ?_) (lt_add_one t)
    obtain ⟨φ, hφ, hs, hφS, U, hU, h⟩ := hR (γ s)
    obtain ⟨δ, hδ, hm⟩ : ∃ δ > 0, StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (s - δ) (s + δ)) := by
      obtain ⟨δ, hδ, hm | hm⟩ := hγ.2.2 s φ hφ hs
      · exact ⟨δ, hδ, hm⟩
      · obtain ⟨ψ, hψ, hψs⟩ := hcover (γ s)
        obtain ⟨a, ha, hma⟩ := hup s ψ hψ hψs
        obtain ⟨b, hb, hmb⟩ := (exists_monotone_transition (hφS ψ hψ) hγ.1 hs hψs hδ).2 hm
        have h0 : 0 < min a b := lt_min ha hb
        have m1 := min_le_left a b
        have m2 := min_le_right a b
        exact (lt_asymm
          (hma (show s ∈ Ioo (s - a) (s + a) by constructor <;> linarith)
            (show s + min a b / 2 ∈ Ioo (s - a) (s + a) by constructor <;> linarith) (by linarith))
          (hmb (show s ∈ Ioo (s - b) (s + b) by constructor <;> linarith)
            (show s + min a b / 2 ∈ Ioo (s - b) (s + b) by constructor <;> linarith)
            (by linarith))).elim
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hγ.1.continuousAt.eventually hU)
    have hI : ∀ a ∈ Ioo (s - min δ ε) (s + min δ ε), a ∈ Ioo (s - δ) (s + δ) ∧ γ a ∈ U :=
      fun a ha => ⟨⟨by linarith [ha.1, min_le_left δ ε], by linarith [ha.2, min_le_left δ ε]⟩,
        hb (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ha.1, ha.2, min_le_right δ ε])⟩
    exact ⟨min δ ε, lt_min hδ hε, fun a ha b hb hab =>
      h _ (hI a ha).2 _ (hI b hb).2 (hm (hI a ha).1 (hI b hb).1 hab)⟩
  rwa [hγ.2.1 t, ht] at h1

end FurtherProofs.TautFoliation
