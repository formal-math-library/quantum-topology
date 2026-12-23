import Canon.Lemmas.Links2.Proofs.Hierarchy.StageChain
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic

/-!
# The number of classes of a sutured piece

A proof about sutured pieces counts maps to the circle that have a real lift on a subset `S` of the
piece and no relations up to maps with a real lift. In terms of the Bruschlinsky groups this is the
rank of the kernel of the restriction from the piece to `S`.

## Main results

* `Published2.Links.Sutured.classRank_eq`: the number of classes is the rank of the kernel.
-/

open Function Published2.Bruschlinsky Published2.Links.Hierarchy
open scoped Manifold

noncomputable section

namespace Published2.Links.Sutured

/-- The rank of an abelian group is the greatest length of an independent family, and zero if there
are independent families of every length. -/
theorem sSup_linearIndependent_eq_finrank (V : Type*) [AddCommGroup V] :
    sSup {n | ∃ v : Fin n → V, LinearIndependent ℤ v} = Module.finrank ℤ V := by
  simp only [← Module.le_rank_iff]
  rcases lt_or_ge (Module.rank ℤ V) Cardinal.aleph0 with h | h
  · obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.1 h
    rw [Module.finrank, hk, Cardinal.toNat_natCast]
    simp only [Nat.cast_le]
    exact csSup_Iic
  · rw [Module.finrank, Cardinal.toNat_apply_of_aleph0_le h, csSup_of_not_bddAbove, csSup_empty]
    · rfl
    · exact fun ⟨b, hb⟩ => b.not_succ_le_self (hb ((Cardinal.natCast_le_aleph0).trans h))

variable {N : Type} [TopologicalSpace N] {A : Set N}

/-- The class of a product of powers of maps to the circle. -/
theorem classOn_prod_zpow {n : ℕ} {g : Fin n → N → Circle} (hg : ∀ i, ContinuousOn (g i) A)
    (m : Fin n → ℤ) (h : ContinuousOn (fun x => ∏ i, g i x ^ m i) A) :
    classOn h = ∑ i, m i • classOn (hg i) := by
  let u (i : Fin n) : C(A, Circle) := ⟨A.domRestrict (g i), (hg i).domRestrict⟩
  have hu : (⟨A.domRestrict fun x => ∏ i, g i x ^ m i, h.domRestrict⟩ : C(A, Circle)) =
      ∏ i, u i ^ m i := by
    ext x
    simp [u]
  refine (congrArg homotopyClass hu).trans ?_
  have := map_sum (Topology.homotopyClassHom A) (fun i => m i • Additive.ofMul (u i)) Finset.univ
  simp only [map_zsmul] at this
  exact this

/-- **The number of classes of a sutured piece is a rank.** For every subset `S` of the piece, the
greatest number of classes of the piece without relations that vanish on `S` is the rank of the
kernel of the restriction from the Bruschlinsky group of the piece to that of `S`. -/
theorem classRank_eq [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (P : Canon.Sutured.Piece N)
    {S : Set N} (hS : S ⊆ P.side) :
    P.classRank S = Module.finrank ℤ (pullback (ContinuousMap.inclusion hS)).ker := by
  have hprod {n : ℕ} {g : Fin n → N → Circle} (hg : ∀ i, ContinuousOn (g i) P.side)
      (m : Fin n → ℤ) : ContinuousOn (fun x => ∏ i, g i x ^ m i) P.side :=
    continuousOn_finsetProd _ fun i _ => (hg i).zpow (m i)
  rw [← sSup_linearIndependent_eq_finrank]
  refine congrArg sSup (Set.ext fun n => ⟨?_, ?_⟩)
  · rintro ⟨g, hg, h⟩
    refine ⟨fun i => ⟨classOn (hg i).1, (classOn_eq_zero_iff ((hg i).1.mono hS)).2 (hg i).2⟩,
      Fintype.linearIndependent_iff.2 fun m hm => congrFun (h m ?_)⟩
    refine (classOn_eq_zero_iff (hprod (fun i => (hg i).1) m)).1 ?_
    rw [classOn_prod_zpow fun i => (hg i).1]
    simpa using congrArg Subtype.val hm
  · rintro ⟨v, hv⟩
    choose u hu using fun i => (homotopyCon P.side).mk'_surjective (v i).1.toMul
    have hc (i : Fin n) : ContinuousOn (extend Subtype.val (u i) 1) P.side :=
      continuousOn_extend (u i).continuous 1
    have hcv (i : Fin n) : classOn (hc i) = (v i).1 := by
      refine Eq.trans (congrArg homotopyClass (ContinuousMap.ext fun x => ?_)) (hu i)
      exact extend_apply (u i) 1 x.2
    refine ⟨fun i => extend Subtype.val (u i) 1, fun i => ⟨hc i,
      (classOn_eq_zero_iff ((hc i).mono hS)).1 ?_⟩, fun m hm => ?_⟩
    · exact (congrArg (pullback (ContinuousMap.inclusion hS)) (hcv i)).trans (v i).2
    · refine funext (Fintype.linearIndependent_iff.1 hv m (Subtype.ext ?_))
      have := (classOn_eq_zero_iff (hprod hc m)).2 hm
      rw [classOn_prod_zpow hc] at this
      simpa [hcv] using this

end Published2.Links.Sutured
