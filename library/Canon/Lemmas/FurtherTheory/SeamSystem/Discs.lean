/-
Discs of one closed surface are carried onto those of another, parameter by parameter.
-/
import Canon.Lemmas.Surface.ClosedTypes.Gluing
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# The disc theorem with parameters

Finitely many disjoint discs of a closed surface go onto as many disjoint discs of a copy of the
surface by a homeomorphism that is, in the parameters of the discs, the identity or the complex
conjugation.

## Main results

* `FurtherTheory.SeamSystem.exists_homeomorph_discs`
-/

open Set Topology Metric Surface Function
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.SeamSystem

/-- A sign of the circle extends to the identity or the conjugation of the plane. -/
theorem exists_conj_or_id (ε : ℤˣ) :
    ∃ L : ℂ → ℂ, (L = id ∨ L = conj) ∧ ∀ z : Circle, L z = ((z ^ (ε : ℤ) : Circle) : ℂ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨id, Or.inl rfl, fun z => by simp⟩
  · exact ⟨conj, Or.inr rfl, fun z => by
      simp [← Circle.coe_inv_eq_conj]⟩

/-- The identity and the conjugation are continuous involutions that keep the norm. -/
theorem conj_or_id {L : ℂ → ℂ} (hL : L = id ∨ L = conj) :
    Continuous L ∧ (∀ v, L (L v) = v) ∧ ∀ v, ‖L v‖ = ‖v‖ := by
  rcases hL with rfl | rfl
  · exact ⟨continuous_id, fun v => rfl, fun v => rfl⟩
  · exact ⟨Complex.continuous_conj, fun v => by simp, fun v => by simp⟩

/-- Points of disjoint closed discs are equal only when all their parameters are. -/
theorem disc_eq_iff {X ι : Type*} {G : ι → ℂ → X} (hG : ∀ j, Injective (G j))
    (hGd : Pairwise fun i j => Disjoint (G i '' closedBall 0 1) (G j '' closedBall 0 1)) {i j : ι}
    {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) : G i v = G j w ↔ i = j ∧ v = w := by
  refine ⟨fun h => ?_, fun ⟨hij, hvw⟩ => by rw [hij, hvw]⟩
  obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hGd hij)
    ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩ ⟨w, mem_closedBall_zero_iff.2 hw, h.symm⟩
  exact ⟨rfl, hG i h⟩

/-- **The disc theorem with parameters.** -/
theorem exists_homeomorph_discs {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {g n : ℕ}
    (hM : Nonempty (M ≃ₜ standard g)) (hN : Nonempty (N ≃ₜ standard g)) {D : Fin n → ℂ → M}
    {E : Fin n → ℂ → N} (hD : ∀ j, IsOpenEmbedding (D j)) (hE : ∀ j, IsOpenEmbedding (E j))
    (hDd : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) :
    ∃ (F : M ≃ₜ N) (L : Fin n → ℂ → ℂ), (∀ j, L j = id ∨ L j = conj) ∧
      ∀ j v, ‖v‖ ≤ 1 → F (D j v) = E j (L j v) := by
  classical
  obtain ⟨Φ⟩ := hM
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have : T2Space M := Φ.symm.t2Space
  have : CompactSpace M := Φ.symm.compactSpace
  have : T2Space N := hN.some.symm.t2Space
  have hMp : ∀ x : M, IsPlanarAt x := fun x =>
    (isPlanarAt_homeomorph_iff Φ).1 (StandardModel.exists_chart g (Φ x))
  set R := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hR : ∀ z : Circle, circlePlane z = R z := fun z => by
    ext i
    fin_cases i <;> simp [R, circlePlane, Complex.orthonormalBasisOneI_repr_apply]
  have hRc : R.symm '' closedBall 0 1 = closedBall 0 1 := by simp [R]
  have hRb : R.symm '' ball 0 1 = ball 0 1 := by simp [R]
  have hRs : R.symm '' sphere 0 1 = sphere 0 1 := by simp [R]
  set D' : Fin n → EuclideanSpace ℝ (Fin 2) → M := fun j => D j ∘ R.symm
  set E' : Fin (n + 0) → EuclideanSpace ℝ (Fin 2) → N := fun j => E j ∘ R.symm
  have hD' : ∀ j, IsOpenEmbedding (D' j) := fun j => (hD j).comp R.symm.isOpenEmbedding
  -- the outside of the discs, with the boundary circles marked
  set S : Set M := (⋃ j, D' j '' ball 0 1)ᶜ
  have hSD : S = (⋃ j, D j '' ball 0 1)ᶜ := by
    simp only [S, D', image_comp, hRb]
  have hmemS : ∀ {x}, x ∈ S ↔ ∀ j, ∀ v, ‖v‖ < 1 → D j v ≠ x := fun {x} => by
    simp [hSD]
  have hS : IsOfType S g (n + 0) 0 := by
    refine ⟨fun j => Φ ∘ D' j, ∅, fun j => Φ.isOpenEmbedding.comp (hD' j), fun i j hij => ?_,
      fun j => by simp, rfl, ⟨Φ.subtype fun x => ?_⟩⟩
    · simp only [image_comp, D', hRc]
      exact disjoint_image_of_injective Φ.injective (hDd hij)
    · simp only [S, Finset.coe_empty, union_empty, image_comp Φ, ← image_iUnion, mem_compl_iff,
        Φ.injective.mem_set_image]
      exact Iff.rfl
  have hc1 : ∀ z : Circle, (z : ℂ) ∈ sphere 0 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hcS : ∀ j (z : Circle), D j z ∈ S := fun j z => hmemS.2 fun i v hv h => by
    rw [((disc_eq_iff (fun j => (hD j).injective) hDd hv.le (Circle.norm_coe z).le).1 h).2,
      Circle.norm_coe] at hv
    exact lt_irrefl _ hv
  obtain ⟨H, ε, hH⟩ := hS.exists_homeomorph_compl_discs_of_circles (k := n) (m := 0)
    (γ := fun j z => (⟨D j z, hcS j z⟩ : S))
    (fun j => ((hD j).continuous.comp continuous_subtype_val).subtype_mk _)
    (fun j z w h => Circle.ext ((hD j).injective (congrArg Subtype.val h)))
    (fun j z => (not_isPlanarAt_compl_iUnion_iff hMp (fun j => (hD' j).continuous) _).2
      (mem_iUnion.2 ⟨j, by
        simp only [D', image_comp, hRs]
        exact mem_image_of_mem _ (hc1 z)⟩))
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact disjoint_left.1 (hDd hij) (mem_image_of_mem _ (sphere_subset_closedBall (hc1 z)))
        ⟨w, sphere_subset_closedBall (hc1 w), congrArg Subtype.val hw⟩))
    hN (E := E') (fun j => (hE j).comp R.symm.isOpenEmbedding)
    (fun i j hij => by simpa only [E', image_comp, hRc] using hEd hij)
  choose L hL hLz using fun j => exists_conj_or_id (ε j)
  have hHz : ∀ j (z : Circle), (H ⟨D j z, hcS j z⟩ : N) = E j (L j z) := fun j z => by
    rw [hH, hLz, Fin.castAdd_zero]
    simp only [E', comp_apply, hR, Homeomorph.symm_apply_apply]
    rfl
  -- both surfaces are glued from the outside and the closed discs
  have : CompactSpace S := hS.compactSpace
  let π₁ : S ⊕ Fin n × closedBall (0 : ℂ) 1 → M := Sum.elim Subtype.val fun a => D a.1 a.2
  let π₂ : S ⊕ Fin n × closedBall (0 : ℂ) 1 → N :=
    Sum.elim (fun x => H x) fun a => E a.1 (L a.1 a.2)
  have hπ₁ : Continuous π₁ := continuous_subtype_val.sumElim
    (continuous_prod_of_discrete_left.2 fun j => (hD j).continuous.comp continuous_subtype_val)
  have hπ₂ : Continuous π₂ := (continuous_subtype_val.comp H.continuous).sumElim
    (continuous_prod_of_discrete_left.2 fun j =>
      (hE j).continuous.comp ((conj_or_id (hL j)).1.comp continuous_subtype_val))
  have hs₁ : Surjective π₁ := fun x => by
    by_cases hx : x ∈ S
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · rw [hSD, mem_compl_iff, not_not] at hx
      obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hx
      exact ⟨Sum.inr (j, ⟨v, ball_subset_closedBall hv⟩), rfl⟩
  have hs₂ : Surjective π₂ := fun y => by
    by_cases hy : y ∈ ⋃ j, E' j '' ball 0 1
    · obtain ⟨j, hy⟩ := mem_iUnion.1 hy
      simp only [E', image_comp, hRb] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      refine ⟨Sum.inr (j, ⟨L j v, ?_⟩), ?_⟩
      · rw [mem_closedBall_zero_iff, (conj_or_id (hL j)).2.2]
        exact (mem_ball_zero_iff.1 hv).le
      · exact congrArg (E j) ((conj_or_id (hL j)).2.1 v)
    · exact ⟨Sum.inl (H.symm ⟨y, hy⟩), by simp [π₂]⟩
  have hrim : ∀ (x : S) j (v : closedBall (0 : ℂ) 1),
      (x : M) = D j v ↔ (H x : N) = E j (L j v) := fun x j v => by
    rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv | hv
    · refine iff_of_false (fun h => hmemS.1 x.2 j v hv h.symm) fun h => (H x).2 ?_
      refine mem_iUnion.2 ⟨j, ?_⟩
      simp only [E', image_comp, hRb]
      exact ⟨_, mem_ball_zero_iff.2 (((conj_or_id (hL j)).2.2 _).trans_lt hv), h.symm⟩
    · obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = v := ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩
      rw [← hz, ← hHz, Subtype.coe_inj, H.injective.eq_iff, Subtype.ext_iff]
  have hfib : ∀ a b, π₁ a = π₁ b ↔ π₂ a = π₂ b := by
    rintro (x | ⟨i, v⟩) (y | ⟨j, w⟩)
    · simp only [π₁, π₂, Sum.elim_inl, Subtype.coe_inj, H.injective.eq_iff]
    · exact hrim x j w
    · exact eq_comm.trans ((hrim y i v).trans eq_comm)
    · have hv := mem_closedBall_zero_iff.1 v.2
      have hw := mem_closedBall_zero_iff.1 w.2
      refine (disc_eq_iff (fun j => (hD j).injective) hDd hv hw).trans ?_
      refine Iff.trans ?_ (disc_eq_iff (fun j => (hE j).injective) hEd
        (((conj_or_id (hL i)).2.2 _).trans_le hv) (((conj_or_id (hL j)).2.2 _).trans_le hw)).symm
      refine and_congr_right fun hij => ?_
      subst hij
      exact (LeftInverse.injective (conj_or_id (hL i)).2.1).eq_iff.symm
  obtain ⟨F, hF⟩ := exists_homeomorph_of_fibres_eq hπ₁ hs₁ hπ₂ hs₂ hfib
  exact ⟨F, L, hL, fun j v hv => hF (Sum.inr (j, ⟨v, mem_closedBall_zero_iff.2 hv⟩))⟩

end FurtherTheory.SeamSystem
