import Canon.Lemmas.Clasper.CurveSystem
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.General
import Canon.Published2.FiniteType.GenericHomotopy

/-!
# Moving curves in general position

The proofs on string links take finitely many smooth curves in space that move in time and call them
generic when they stay immersed, meet at finitely many times only, once at each of them, and pass
through one another transversally.  These are the official generic homotopies of systems of arcs.

## Main results

* `isGenericFamily_iff`: the two notions agree.
-/

open Clasper Function Set
open scoped Manifold ContDiff

namespace Published2.Links.FiniteType

/-- A linear map from a space of dimension three to three-space is onto exactly if the images of the
vectors of a basis, one of them with the opposite sign, are linearly independent. -/
private theorem surjective_iff {L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {u v w : EuclideanSpace ℝ (Fin 3)} (hu : L (0, 1, 0) = u) (hv : L (0, 0, 1) = -v)
    (hw : L (1, 0, 0) = w) : Surjective L ↔ LinearIndependent ℝ ![u, v, w] := by
  have hL : ∀ a b c : ℝ, L (a, b, c) = b • u + -c • v + a • w := fun a b c => by
    have h : (a, b, c) = b • ((0, 1, 0) : ℝ × ℝ × ℝ) + c • ((0, 0, 1) : ℝ × ℝ × ℝ) +
        a • ((1, 0, 0) : ℝ × ℝ × ℝ) := by simp
    rw [h, map_add, map_add, map_smul, map_smul, map_smul, hu, hv, hw, smul_neg, neg_smul]
  have hd : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  have h₀ : Injective L ↔ Surjective L :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hd
  rw [← h₀, injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    have h₁ := h (g 2, g 0, -g 1) <| by
      simpa [Fin.sum_univ_three, hL] using hg
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h₁
    intro i
    fin_cases i
    exacts [h₁.2.1, h₁.2.2, h₁.1]
  · rintro h ⟨a, b, c⟩ habc
    have h₁ := h ![b, -c, a] <| by
      simpa [Fin.sum_univ_three, hL] using habc
    have h₂ := h₁ 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero] at h₂
    exact Prod.ext (h₁ 2) (Prod.ext (h₁ 0) h₂)

variable {ι : Type*} {a : ℕ}

/-- Let `F` be finitely many smooth curves in three-space that move in time, indexed by `ι` and
numbered by `e`.  They are generic in the sense of the proofs exactly if the arcs over the unit
interval form an official generic homotopy during the unit interval of time. -/
theorem isGenericFamily_iff (e : Fin a ≃ ι) {F : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    Canon.IsGenericFamily F ↔ Published2.FiniteType.IsGenericHomotopy (𝓡 3) (Icc 0 1)
      fun t => Sum.elim (fun p : Fin a × Icc (0 : ℝ) 1 => F (e p.1) (t, p.2))
        fun p : Fin 0 × ℝ => p.1.elim0 := by
  set G : ℝ → CurveParam a 0 → EuclideanSpace ℝ (Fin 3) := fun t =>
    Sum.elim (fun p : Fin a × Icc (0 : ℝ) 1 => F (e p.1) (t, p.2)) fun p : Fin 0 × ℝ => p.1.elim0
  have hd : ∀ i x, DifferentiableAt ℝ (F i) x := fun i x => (hF i).differentiable (by simp) x
  have hv : ∀ t i (s : Icc (0 : ℝ) 1), Clasper.velocity (𝓡 3) (G t) (Sum.inl (i, s)) =
      fderiv ℝ (F (e i)) (t, s) (0, 1) := by
    intro t i s
    have h₀ : HasDerivAt (fun s : ℝ => F (e i) (t, s)) (fderiv ℝ (F (e i)) (t, s) (0, 1)) s := by
      have := (hd (e i) (t, s)).hasFDerivAt.comp_hasDerivAt (s : ℝ)
        ((hasDerivAt_const (s : ℝ) t).prodMk (hasDerivAt_id (s : ℝ)))
      exact this
    have h := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 3) s
      (f := fun t : Icc (0 : ℝ) 1 => (t : ℝ)) (g := fun s : ℝ => F (e i) (t, s))
      h₀.differentiableAt.mdifferentiableAt
      (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero _)
    refine (congrArg (fun l => l (1 : TangentSpace (𝓡∂ 1) s)) h).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => F (e i) (t, s)) s)
      (mfderiv_subtypeVal_Icc_one s)).trans ?_
    exact (congrArg (fun l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => l 1) mfderiv_eq_fderiv).trans
      (fderiv_apply_one_eq_deriv.trans h₀.deriv)
  have hw : ∀ t i (s : Icc (0 : ℝ) 1), Knot.velocity (𝓡 3) (fun t => G t (Sum.inl (i, s))) t =
      fderiv ℝ (F (e i)) (t, s) (1, 0) := by
    intro t i s
    have h₀ : HasDerivAt (fun t : ℝ => F (e i) (t, s)) (fderiv ℝ (F (e i)) (t, s) (1, 0)) t := by
      have := (hd (e i) (t, s)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (s : ℝ)))
      exact this
    exact (congrArg (fun l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => l 1) mfderiv_eq_fderiv).trans
      (fderiv_apply_one_eq_deriv.trans h₀.deriv)
  have hsame : ∀ x y : CurveParam a 0, SameParam x y ↔ x = y := by
    rintro (x | x) (y | y)
    · simp [SameParam]
    · exact y.1.elim0
    · exact x.1.elim0
    · exact x.1.elim0
  have hmem : ∀ t (i j : Fin a) (s s' : Icc (0 : ℝ) 1),
      (t, (e i, (s : ℝ)), (e j, (s' : ℝ))) ∈ Canon.meetings F ↔ t ∈ Icc (0 : ℝ) 1 ∧
        ¬ SameParam (Sum.inl (i, s) : CurveParam a 0) (Sum.inl (j, s')) ∧
        G t (Sum.inl (i, s)) = G t (Sum.inl (j, s')) := by
    intro t i j s s'
    rw [hsame]
    simp only [Canon.meetings, mem_ofPred_eq, s.2, s'.2, true_and, ne_eq, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Subtype.ext_iff]
    exact Iff.rfl
  have hind : ∀ t (i j : Fin a) (s s' : Icc (0 : ℝ) 1),
      Surjective (fderiv ℝ (Canon.meetingGap F (e i) (e j)) (t, (s : ℝ), (s' : ℝ))) ↔
        LinearIndependent ℝ ![Clasper.velocity (𝓡 3) (G t) (Sum.inl (i, s)),
          Clasper.velocity (𝓡 3) (G t) (Sum.inl (j, s')),
          Knot.velocity (𝓡 3) (fun t => G t (Sum.inl (i, s))) t -
            Knot.velocity (𝓡 3) (fun t => G t (Sum.inl (j, s'))) t] := by
    intro t i j s s'
    have h₁ : HasFDerivAt (Canon.meetingGap F (e i) (e j))
        ((fderiv ℝ (F (e i)) (t, s)).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) -
        (fderiv ℝ (F (e j)) (t, s')).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        (t, (s : ℝ), (s' : ℝ)) :=
      ((hd _ _).hasFDerivAt.comp (t, (s : ℝ), (s' : ℝ))
        (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_snd))).sub
      ((hd _ _).hasFDerivAt.comp (t, (s : ℝ), (s' : ℝ))
        (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp _ hasFDerivAt_snd)))
    rw [h₁.fderiv]
    refine surjective_iff ?_ ?_ ?_
    · simp [hv, Prod.mk_zero_zero]
    · simp [hv, Prod.mk_zero_zero]
    · simp [hw]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => j.elim0, fun t x y hxy => by rw [(hsame x y).1 hxy],
      fun t ht x => ?_, (h.finite.image Prod.fst).subset ?_, ?_, ?_⟩
    · have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (F (e i)) := by
        have h := (hF (e i)).contMDiff
        rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h₁.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
    · rcases x with ⟨i, s⟩ | x
      · rw [hv]
        exact h.immersed _ _ ⟨ht, s.2⟩
      · exact x.1.elim0
    · rintro t ⟨ht, ⟨i, s⟩ | x, ⟨j, s'⟩ | y, hxy, h'⟩
      · exact ⟨_, (hmem t i j s s').2 ⟨ht, hxy, h'⟩, rfl⟩
      · exact y.1.elim0
      · exact x.1.elim0
      · exact x.1.elim0
    · rintro t ht (⟨i, s⟩ | x) (⟨j, s'⟩ | y) (⟨i₁, s₁⟩ | x') (⟨j₁, s₁'⟩ | y') h₁ h₂ h₃ h₄
      all_goals first | exact Fin.elim0 (Prod.fst ‹Fin 0 × ℝ›) | skip
      have h₅ := h.unique _ ((hmem t i j s s').2 ⟨ht, h₁, h₂⟩) _
        ((hmem t i₁ j₁ s₁ s₁').2 ⟨ht, h₃, h₄⟩) rfl
      simpa only [hsame, Prod.swap_prod_mk, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
        Sum.inl.injEq, Subtype.ext_iff] using h₅
    · rintro t ht (⟨i, s⟩ | x) (⟨j, s'⟩ | y) h₁ h₂
      all_goals first | exact Fin.elim0 (Prod.fst ‹Fin 0 × ℝ›) | skip
      exact (hind t i j s s').1 (h.transverse _ ((hmem t i j s s').2 ⟨ht, h₁, h₂⟩))
  · intro h
    have hex : ∀ m ∈ Canon.meetings F, ∃ (t : ℝ) (i j : Fin a) (s s' : Icc (0 : ℝ) 1),
        m = (t, (e i, (s : ℝ)), (e j, (s' : ℝ))) := by
      rintro ⟨t, ⟨i, s⟩, j, s'⟩ hm
      exact ⟨t, e.symm i, e.symm j, ⟨s, hm.2.1⟩, ⟨s', hm.2.2.1⟩, by simp⟩
    have huniq : ∀ m ∈ Canon.meetings F, ∀ m' ∈ Canon.meetings F, m.1 = m'.1 →
        m.2 = m'.2 ∨ m.2 = m'.2.swap := by
      intro m hm m' hm' h₁
      obtain ⟨t, i, j, s, s', rfl⟩ := hex m hm
      obtain ⟨t', i₁, j₁, s₁, s₁', rfl⟩ := hex m' hm'
      obtain rfl : t = t' := h₁
      obtain ⟨ht, h₁, h₂⟩ := (hmem ..).1 hm
      obtain ⟨-, h₃, h₄⟩ := (hmem ..).1 hm'
      simpa only [hsame, Prod.swap_prod_mk, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
        Sum.inl.injEq, Subtype.ext_iff] using h.pair_unique t ht _ _ _ _ h₁ h₂ h₃ h₄
    refine ⟨fun i x hx => ?_, ?_, fun m hm => ?_, huniq⟩
    · have h₁ := h.velocity_ne_zero x.1 hx.1 (Sum.inl (e.symm i, ⟨x.2, hx.2⟩))
      rwa [hv, e.apply_symm_apply] at h₁
    · refine (h.finite_crossings.biUnion (t := fun t => {m | m ∈ Canon.meetings F ∧ m.1 = t})
        fun t _ => ?_).subset fun m hm => ?_
      · by_cases h₁ : ∃ m, m ∈ Canon.meetings F ∧ m.1 = t
        · obtain ⟨m, hm, rfl⟩ := h₁
          refine (Set.toFinite {m, (m.1, m.2.swap)}).subset fun m' ⟨hm', h₂⟩ => ?_
          rcases huniq m' hm' m hm h₂ with h₃ | h₃
          · exact .inl (Prod.ext h₂ h₃)
          · exact .inr (Prod.ext h₂ h₃)
        · exact Set.finite_empty.subset fun m hm => h₁ ⟨m, hm⟩
      · obtain ⟨t, i, j, s, s', rfl⟩ := hex m hm
        obtain ⟨ht, h₁, h₂⟩ := (hmem ..).1 hm
        exact mem_biUnion (x := t) ⟨ht, _, _, h₁, h₂⟩ ⟨hm, rfl⟩
    · obtain ⟨t, i, j, s, s', rfl⟩ := hex m hm
      obtain ⟨ht, h₁, h₂⟩ := (hmem ..).1 hm
      exact (hind t i j s s').2 (h.linearIndependent t ht _ _ h₁ h₂)

end Published2.Links.FiniteType
