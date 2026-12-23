import Canon.BlobComplex.Manifold
import Canon.Lemmas.FurtherTheory.TwoHandle.Regions

/-!
# Removing an open ball from a manifold and gluing a ball in

Let `ℝⁿ` be embedded in a compact topological manifold.  The complement of the image of the open
unit ball is a manifold, and gluing any ball to it gives the old manifold back.

## Main results

* `Published.Links.BlobSkein.exists_gluingSequence_ball`: the gluing decomposition.
-/

open Set Topology Metric TopManifold

noncomputable section

namespace Published.Links.BlobSkein

variable {n : ℕ}

/-- The unit sphere is the boundary of the complement of the open unit ball. -/
theorem mem_boundary_compl_ball [NeZero n] {p : ((ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ : Set _)}
    (hp : ‖p.1‖ = 1) : p ∈ boundary n ((ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ : Set _) := by
  have hp0 : p.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  refine exists_halfSpaceChart_of_increasing (by simp) hp0 (h := fun q => ‖q‖ ^ 2 - 1) (by fun_prop)
    (U := {q | 0 < inner ℝ q p.1}) (isOpen_lt continuous_const (by fun_prop))
    (real_inner_self_pos.2 hp0) (fun q hq t ht _ => ?_) (fun q _ => ?_) (by simp [hp])
  · have h4 : ‖q + t • p.1‖ ^ 2 = ‖q‖ ^ 2 + 2 * (t * inner ℝ q p.1) + t ^ 2 * ‖p.1‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h5 := mul_pos ht hq
    rw [h4, hp]
    nlinarith
  · rw [mem_compl_iff, mem_ball_zero_iff, not_lt, sub_nonneg, one_le_sq_iff₀ (norm_nonneg q)]

variable {P N : BlobComplex.Manifold (n + 1)} {D : EuclideanSpace ℝ (Fin (n + 1)) → N}

/-- **A ball is glued back in**: let `ℝⁿ` be embedded in a manifold `N`.  A ball `P` can be glued to
the complement of the open unit ball such that the result is `N` and the ball `P` becomes the closed
unit ball. -/
theorem exists_gluingSequence_ball (ψ : P ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hD : Continuous D) (hi : Function.Injective D) :
    ∃ (R : BlobComplex.Manifold (n + 1)) (h : BlobComplex.GluingSequence (P.sum R) N),
      (∀ q, h.proj (.inl q) = D (ψ q)) ∧ ∀ r, h.proj (.inr r) ∉ D '' ball 0 1 := by
  have hN := N.isTopologicalManifold
  have hopen : IsOpen (D '' ball 0 1) := FurtherTheory.TwoHandle.isOpen_image_ball hN hD hi 1
  let R : BlobComplex.Manifold (n + 1) :=
    { carrier := ((D '' ball 0 1)ᶜ : Set N)
      compactSpace := isCompact_iff_compactSpace.1 hopen.isClosed_compl.isCompact
      isTopologicalManifold := FurtherTheory.TwoHandle.isTopologicalManifold_compl_disc hN hD hi }
  have hDo : IsOpenEmbedding D := .of_continuous_injective_isOpenMap hD hi fun U hU =>
    (isOpen_image_and_exists_chart_of_injOn hN hU hD.continuousOn hi.injOn).1
  -- the complement of the open unit ball in `ℝⁿ` is a part of `R`
  let f : ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)ᶜ : Set _) → R := fun v =>
    (⟨D v, fun ⟨u, hu, huv⟩ => v.2 (hi huv ▸ hu)⟩ : ((D '' ball 0 1)ᶜ : Set N))
  have hf : IsOpenEmbedding f := by
    refine ⟨(hDo.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict ((D '' ball 0 1)ᶜ)
      fun v => (f v).2, ?_⟩
    have h1 : range f = Subtype.val ⁻¹' range D := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨v, rfl⟩
      · rintro ⟨v, hv⟩
        exact ⟨⟨v, fun hv' => y.2 ⟨v, hv', hv⟩⟩, Subtype.ext hv⟩
    rw [h1]
    exact hDo.isOpen_range.preimage continuous_subtype_val
  have hψ (p : P.boundary) : ‖(ψ p.1).1‖ = 1 := by
    have h := (mem_boundary_iff_of_isOpenEmbedding (n := n + 1) ψ.isOpenEmbedding p.1).2 p.2
    rw [boundary_closedBall] at h
    simpa using h
  have hψ' (q : P) (hq : ‖(ψ q).1‖ = 1) : q ∈ P.boundarySet := by
    refine (mem_boundary_iff_of_isOpenEmbedding (n := n + 1) ψ.isOpenEmbedding q).1 ?_
    rw [boundary_closedBall]
    simpa using hq
  have hball (p : P.boundary) : (ψ p.1).1 ∈ (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)ᶜ := by
    rw [mem_compl_iff, mem_ball_zero_iff, hψ]
    exact lt_irrefl _
  let g : BlobComplex.Gluing (P.sum R) N :=
    { seam := P.boundary
      fst := ⟨fun p => ⟨Sum.inl p.1, (BlobComplex.Manifold.inl_mem_boundarySet _).2 p.2⟩,
        (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
      snd := ⟨fun p => ⟨Sum.inr (f ⟨(ψ p.1).1, hball p⟩),
          (BlobComplex.Manifold.inr_mem_boundarySet _).2
            ((mem_boundary_iff_of_isOpenEmbedding hf _).2 (mem_boundary_compl_ball (hψ p)))⟩,
        (continuous_inr.comp (hf.continuous.comp ((continuous_subtype_val.comp (ψ.continuous.comp
          continuous_subtype_val)).subtype_mk _))).subtype_mk _⟩
      fst_injective := fun p q h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
      snd_injective := fun p q h => Subtype.ext (ψ.injective (Subtype.ext
        (Subtype.mk.inj (hf.injective (Sum.inr.inj (congrArg Subtype.val h))))))
      disjoint_range := by
        refine disjoint_left.2 ?_
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact Sum.inr_ne_inl (congrArg Subtype.val hq)
      proj := ⟨Sum.elim (fun q => D (ψ q)) Subtype.val, continuous_sumElim.2
        ⟨hD.comp (continuous_subtype_val.comp ψ.continuous), continuous_subtype_val⟩⟩
      proj_surjective := fun m => by
        by_cases hm : m ∈ D '' ball 0 1
        · obtain ⟨v, hv, rfl⟩ := hm
          exact ⟨.inl (ψ.symm ⟨v, ball_subset_closedBall hv⟩),
            congrArg (fun w : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => D w)
              (ψ.apply_symm_apply _)⟩
        · exact ⟨.inr ⟨m, hm⟩, rfl⟩
      proj_eq_iff := fun x y => by
        have key (q : P) (r : ((D '' ball 0 1)ᶜ : Set N)) : D (ψ q) = r.1 ↔
            ∃ p : P.boundary, q = p.1 ∧ r = f ⟨(ψ p.1).1, hball p⟩ := by
          constructor
          · intro h
            have hq : ‖(ψ q).1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 (ψ q).2) <|
              not_lt.1 fun hq => r.2 ⟨_, mem_ball_zero_iff.2 hq, h⟩
            exact ⟨⟨q, hψ' q hq⟩, rfl, Subtype.ext h.symm⟩
          · rintro ⟨p, rfl, rfl⟩
            rfl
        rcases x with q | r <;> rcases y with q' | r'
        · constructor
          · exact fun h => .inl (congrArg _ (ψ.injective (Subtype.ext (hi h))))
          · rintro (h | ⟨p, ⟨-, h⟩ | ⟨h, -⟩⟩)
            · rw [h]
            · exact absurd h Sum.inl_ne_inr
            · exact absurd h Sum.inl_ne_inr
        · refine (key q r').trans
            ⟨fun ⟨p, hq, hr⟩ => .inr ⟨p, .inl ⟨congrArg _ hq, congrArg _ hr⟩⟩, ?_⟩
          rintro (h | ⟨p, ⟨h, h'⟩ | ⟨h, -⟩⟩)
          · exact absurd h Sum.inl_ne_inr
          · exact ⟨p, Sum.inl.inj h, Sum.inr.inj h'⟩
          · exact absurd h Sum.inl_ne_inr
        · refine (eq_comm.trans (key q' r)).trans
            ⟨fun ⟨p, hq, hr⟩ => .inr ⟨p, .inr ⟨congrArg _ hr, congrArg _ hq⟩⟩, ?_⟩
          rintro (h | ⟨p, ⟨h, -⟩ | ⟨h, h'⟩⟩)
          · exact absurd h Sum.inr_ne_inl
          · exact absurd h Sum.inr_ne_inl
          · exact ⟨p, Sum.inl.inj h', Sum.inr.inj h⟩
        · constructor
          · exact fun h => .inl (congrArg _ (Subtype.ext h))
          · rintro (h | ⟨p, ⟨h, -⟩ | ⟨-, h⟩⟩)
            · rw [h]
            · exact absurd h Sum.inr_ne_inl
            · exact absurd h Sum.inr_ne_inl }
  exact ⟨R, .glue g (.homeo (.refl _)), fun _ => rfl, fun r => r.2⟩

end Published.Links.BlobSkein

end
