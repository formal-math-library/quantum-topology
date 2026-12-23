/-
Odd closed curves are moved until they cross each of several disjoint surfaces once.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SingleCrossing

/-!
# Closed curves that cross several surfaces once

A closed curve that is odd on several disjoint surfaces is moved in their collars until it crosses
each of them in one given point.  Off the collars it is then moved until it is transverse to one
more surface.

## Main result

* `FurtherProofs.InstantonKnot.exists_single_crossings`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N S : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] {w : Set N} {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- **Closed curves that cross several surfaces once.**  The fibre of `η` over `1` is one more
surface, off the collars of the others, which the new curve crosses transversely. -/
theorem exists_single_crossings (o : Manifold.Orientation (𝓡 3) N) {m : ℕ} {u : Fin m → S × ℝ → N}
    (hu : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (u i)) (hi : ∀ i, Injective (u i))
    (hd : Pairwise fun i j => Disjoint (range (u i)) (range (u j))) {E : Fin m → N → ℂ}
    (hE : ∀ i, IsCircleMap (E i)) (hEu : ∀ i, IsDual (E i) (u i)) {η : N → ℂ} (hη : IsCircleMap η)
    (hreg : ∀ y, η y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η y ≠ 0) (hconn : IsConnected {y | η y = 1})
    (hηu : ∀ i, ∀ y ∈ closure (range (u i)), η y ≠ 1) (hc : IsCircles w c) (hw : IsOdd w η)
    (hwE : ∀ i, IsOdd w (E i)) (r : S) :
    ∃ v, IsTransverseCurve (𝓡 3) η v ∧ Odd (v ∩ {y | η y = 1}).ncard ∧
      ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, u i (s, t) ∈ v ↔ s = r := by
  -- one surface after the other
  have key (J : Finset (Fin m)) :
      ∃ (v : Set N) (l : ℕ) (b : Fin l → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles v b ∧
        (∀ i ∈ J, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, u i (s, t) ∈ v ↔ s = r) ∧
          ∀ (ρ : PathTransport N ℤˣ) (ε : ℤˣ), HasSign ρ w ε → HasSign ρ v ε := by
    induction J using Finset.induction_on with
    | empty => exact ⟨w, n, c, hc, by simp, fun _ _ h => h⟩
    | insert a J ha ih =>
      obtain ⟨v, l, b, hb, hv, h1⟩ := ih
      obtain ⟨ρ, -, hρ⟩ := exists_isOdd_iff (hE a)
      obtain ⟨v', l', b', hb', hv', hx, h2⟩ := ((hρ hb).2 (h1 _ _ ((hρ hc).1
        (hwE a)))).exists_single_crossing o (hE a) (hEu a) (hu a) (hi a) r
      refine ⟨v', l', b', hb', fun i hiJ => ?_, fun ρ ε h => h2 ρ ε (h1 ρ ε h)⟩
      rcases Finset.mem_insert.1 hiJ with rfl | hiJ
      · exact hv'
      · have hai : a ≠ i := fun h => ha (h ▸ hiJ)
        filter_upwards [hv i hiJ] with t ht s
        rw [hx _ fun h => disjoint_left.1 (hd hai) h (mem_range_self _), ht]
  obtain ⟨v, l, b, hb, hv, h1⟩ := key Finset.univ
  -- the last surface
  have hK : ∀ y ∈ ⋃ i, closure (range (u i)), η y ≠ 1 := fun y hy => by
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    exact hηu i y hy
  obtain ⟨F, -, hF, hFK, hFv, -⟩ := exists_diffeomorph_isTransverseCurve o hη hreg hconn
    hb.isTransverseCurve_neg_one (isClosed_iUnion_of_finite fun i => isClosed_closure) hK
  obtain ⟨b', -, hb'⟩ := hb.exists_image (φ := F) (fun x _ => F.isLocalDiffeomorph x)
    F.injective.injOn
  obtain ⟨ρ, -, hρ⟩ := exists_isOdd_iff hη
  obtain ⟨_, b₁, _, hb₁, hdeg, hodd⟩ := (hρ hb').2 (HasSign.image_of_homotopic (f := .id N)
    (g := (F.toHomeomorph : C(N, N))) hF.symm hb.isCompact (injOn_id _) F.injective.injOn
      (by simpa using h1 _ _ ((hρ hc).1 hw)))
  refine ⟨F '' v, hFv, (hb₁.odd_ncard_iff hη hFv hdeg).2 hodd, fun i => ?_⟩
  filter_upwards [hv i (Finset.mem_univ i)] with t ht s
  rw [← ht]
  conv_lhs => rw [← hFK (u i (s, t)) (mem_iUnion.2 ⟨i, subset_closure (mem_range_self _)⟩)]
  exact F.injective.mem_set_image

end FurtherProofs.InstantonKnot

end
