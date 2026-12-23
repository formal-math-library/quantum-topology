import Canon.Lemmas.Kontsevich.Milnor.AlgebraMainDiagrams

/-!
# The relation of the Kontsevich side determines the integral modulo cycles

Let two tangles on `m` strings satisfy the relation of the Kontsevich side, each with a series of
noncommutative polynomials that begins with the generator. Their integrals without framing agree
modulo cycles up to degree `k` exactly when the two series agree up to degree `k + 1`: the
difference of the first terms that differ satisfies the linearised relation, whose only solutions
are combinations of diagrams with a cycle, and the constant term `1` of the integral reads the
series off the relation.

## Main results

* `Kontsevich.Milnor.forall_sub_mem_cyclePart_iff`: the equivalence.
-/

noncomputable section

open TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Kontsevich

namespace Milnor

open Jacobi Jacobi.TangleSpace Jacobi.Forest FreeLieAlgebra SmallDiagram stringLinkIntegral

variable {m : ℕ}

/-- Reading diagrams on the strands beside `*` takes combinations of diagrams with a cycle into
`starPart`. -/
theorem emb_mem_starPart {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hx : x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval)) :
    emb ℂ m x ∈ starPart ℂ (starKinds m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    rw [emb_of]
    exact of_mem_starPart _ (Or.inl hD)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- A combination of diagrams with a cycle stacked before any combination of diagrams on the
strands and `*` lies in `starPart`. -/
theorem stack_emb_mem_starPart {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hx : x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval))
    (y : TangleSpace ℂ (starKinds m)) :
    stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m x) y ∈ starPart ℂ (starKinds m) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    induction y using TangleSpace.induction_on with
    | h0 => rw [map_zero]; exact Submodule.zero_mem _
    | hof E =>
      rw [emb_of, stack_of_of]
      exact of_mem_starPart _
        (Or.inl ((Diagram.isReadingMap_sum_inl D.addStar.graph E.graph).hasCycle hD))
    | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | hsmul c a ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [map_smul, map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha

/-- An element of degree `n ≥ 1` of the diagrams on the strands that is fixed by the deframing and
whose commutators with the chords to `*` have value zero is a combination of diagrams with a
cycle. -/
theorem mem_cyclePart_of_commutators {n : ℕ} (hn : 1 ≤ n)
    {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hx : x ∈ degreePart ℂ (fun _ : Fin m => SiteKind.interval) n)
    (hP : deframe ℂ Set.univ x = x)
    (h : ∀ j, xi (Phi ℂ m)
      (stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m x) (strutClass ℂ m j) -
        stack ℂ (starKinds m) (starKinds_free m) (strutClass ℂ m j) (emb ℂ m x)) = 0) :
    x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  obtain ⟨b, rfl⟩ := (strandSymm ℂ m).surjective x
  have hb : b ∈ degreePart ℂ (fun _ : Fin m => SiteKind.asterisk) n :=
    mem_degreePart_of_map_mem (strandSymm ℂ m).toLinearMap
      (fun d y hy => symmetrization_mem_degreePart (List.nodup_finRange m)
        (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) hy)
      (strandSymm ℂ m).injective hx
  refine symmetrization_mem_cyclePart (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) ?_
  refine mem_cyclePart_of_polarised_eq_of_tmul (P := deframeFree ℂ m)
    (SS := fun D => ∃ (j : Fin m) (E : TangleDiagram (Fin m)), D = (strandChord j j).stack E)
    (dd := polarTreeMap ℂ m) (glue := glue ℂ (Fin m))
    (fun y hy => deframeFree_mem_cyclePart hy)
    (fun D hD => by
      obtain ⟨j, E, rfl⟩ := hD
      exact Submodule.mem_sup_right (deframeFree_of_stack_strandChord j E))
    sum_glue_polarTreeMap
    (fun j y => by
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      induction z using TangleSpace.induction_on with
      | h0 =>
        rw [map_zero, tmul_zero, map_zero]
        exact Submodule.zero_mem _
      | hof E =>
        rw [glue_of_tmul_mk_of]
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, ⟨j, E, rfl⟩, rfl⟩)
      | hadd y z hy hz =>
        rw [map_add, tmul_add, map_add]
        exact Submodule.add_mem _ hy hz
      | hsmul r y hy =>
        rw [map_smul, tmul_smul, map_smul]
        exact Submodule.smul_mem _ r hy)
    hn hb ?_ fun j => ?_
  · rw [deframeFree_eq_self_of_deframe_strandSymm hP, sub_self]
    exact Submodule.zero_mem _
  · refine exists_eq_of_tmul_of_rTensor_toFreeAlgebra_comp_ad_eq_zero j ?_
    exact ((xi_strut_sub (F := (adGen ℂ j).rTensor _ ∘ₗ polarTreeMap ℂ m j)
      (fun D => Phi_sum_attachStar ℂ D j) b).symm.trans (h j))

variable {T T' : TangleB m 0} {a a' : Fin m → ℕ → FreeAlgebra ℂ (Fin m)}

/-- The difference of the relations of two tangles: the difference of the integrals satisfies the
relation of the first series up to the terms of the difference of the series. -/
theorem xi_stack_sub_eq_sum {d : ℕ} {j : Fin m}
    (hT : stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (unframedTerm T d))
        (strutClass ℂ m j) -
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
        stack ℂ (starKinds m) (starKinds_free m) (top ℂ m (a j q.1))
          (emb ℂ m (unframedTerm T q.2)) ∈ starPart ℂ (starKinds m))
    (hT' : stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (unframedTerm T' d))
        (strutClass ℂ m j) -
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
        stack ℂ (starKinds m) (starKinds_free m) (top ℂ m (a' j q.1))
          (emb ℂ m (unframedTerm T' q.2)) ∈ starPart ℂ (starKinds m)) :
    xi (Phi ℂ m) (stack ℂ (starKinds m) (starKinds_free m)
        (emb ℂ m (unframedTerm T d - unframedTerm T' d)) (strutClass ℂ m j)) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
        (xi (Phi ℂ m) (stack ℂ (starKinds m) (starKinds_free m) (top ℂ m (a j q.1))
            (emb ℂ m (unframedTerm T q.2 - unframedTerm T' q.2))) +
          xi (Phi ℂ m) (stack ℂ (starKinds m) (starKinds_free m)
            (top ℂ m (a j q.1 - a' j q.1)) (emb ℂ m (unframedTerm T' q.2)))) := by
  have hΦ : ∀ x ∈ starPart ℂ (starMixedKinds m), Phi ℂ m x = 0 :=
    fun x hx => Phi_eq_zero_of_mem_starPart ℂ hx
  have h := xi_eq_zero_of_mem_starPart hΦ hT
  have h' := xi_eq_zero_of_mem_starPart hΦ hT'
  rw [map_sub, sub_eq_zero, map_sum] at h h'
  rw [map_sub, map_sub, LinearMap.sub_apply, map_sub, h, h', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [map_sub, LinearMap.sub_apply]
  abel

/-- **The relation of the Kontsevich side determines the integral modulo cycles, and conversely.**
Let two tangles on `m` strings satisfy the relation of the Kontsevich side with the series `a`
and `a'`, whose terms of degree `0` are `0` and of degree `1` the generators. The terms of their
integrals without framing are congruent modulo cycles up to degree `k` if and only if the series
agree up to degree `k + 1`. -/
theorem forall_sub_mem_cyclePart_iff {k : ℕ} (ha0 : ∀ j, a j 0 = 0) (ha0' : ∀ j, a' j 0 = 0)
    (ha1 : ∀ j, a j 1 = FreeAlgebra.ι ℂ j)
    (hT : ∀ (d : ℕ) (j : Fin m),
      stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (unframedTerm T d)) (strutClass ℂ m j) -
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
          stack ℂ (starKinds m) (starKinds_free m) (top ℂ m (a j q.1))
            (emb ℂ m (unframedTerm T q.2)) ∈ starPart ℂ (starKinds m))
    (hT' : ∀ (d : ℕ) (j : Fin m),
      stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (unframedTerm T' d)) (strutClass ℂ m j) -
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
          stack ℂ (starKinds m) (starKinds_free m) (top ℂ m (a' j q.1))
            (emb ℂ m (unframedTerm T' q.2)) ∈ starPart ℂ (starKinds m)) :
    (∀ d ≤ k, unframedTerm T d - unframedTerm T' d ∈
        cyclePart ℂ (fun _ : Fin m => SiteKind.interval)) ↔
      ∀ j, ∀ d ≤ k + 1, a j d = a' j d := by
  have hΦ : ∀ x ∈ starPart ℂ (starMixedKinds m), Phi ℂ m x = 0 :=
    fun x hx => Phi_eq_zero_of_mem_starPart ℂ hx
  constructor
  · intro h j d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · rw [ha0, ha0']
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have key := xi_stack_sub_eq_sum (hT d j) (hT' d j)
      rw [xi_eq_zero_of_mem_starPart hΦ (stack_emb_mem_starPart (h d (by omega)) _),
        Finset.sum_eq_single (d + 1, 0)] at key
      · rw [xi_eq_zero_of_mem_starPart hΦ (stack_mem_starPart_right (starKinds_free m) _
          (emb_mem_starPart (h 0 (Nat.zero_le k)))), zero_add, unframedTerm_zero] at key
        have e1 : emb ℂ m 1 = of ℂ (starKinds m) (TangleDiagram.empty _) := emb_one ℂ m
        rw [e1, stack_empty_right, xi_top hΦ (f := (TensorProduct.mk ℂ _ _).flip _)
          (fun w => Phi_of_topDiagram ℂ w), LinearMap.flip_apply, TensorProduct.mk_apply] at key
        have h2 := congrArg (fun z => TensorProduct.rid ℂ (FreeAlgebra ℂ (Fin m))
          ((vertexFreeQuot ℂ (fun _ : Fin m => SiteKind.asterisk)).lTensor
            (FreeAlgebra ℂ (Fin m)) z)) key
        simp only [map_zero, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          vertexFreeQuot_mkQ_of_empty, one_smul] at h2
        exact sub_eq_zero.mp h2.symm
      · intro q hq hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        rcases Nat.eq_zero_or_pos q.1 with h0 | h0
        · rw [h0, ha0, ha0', sub_zero]
          simp
        have hlt : q.1 < d + 1 := by
          by_contra hc
          exact hne (Prod.ext (by omega) (by omega))
        rw [xi_eq_zero_of_mem_starPart hΦ (stack_mem_starPart_right (starKinds_free m) _
          (emb_mem_starPart (h q.2 (by omega)))), ih q.1 hlt (by omega), sub_self]
        simp
      · intro hne
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero (d + 1))) hne
  · intro h d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · rw [unframedTerm_zero, unframedTerm_zero, sub_self]
        exact Submodule.zero_mem _
      refine mem_cyclePart_of_commutators hd0 (Submodule.sub_mem _
        (unframedTerm_mem_degreePart T d) (unframedTerm_mem_degreePart T' d))
        (by rw [map_sub, deframe_unframedTerm, deframe_unframedTerm]) fun j => ?_
      rw [map_sub, xi_stack_sub_eq_sum (hT d j) (hT' d j), Finset.sum_eq_single (1, d)]
      · rw [← h j 1 (by omega), sub_self, ha1, top_ι]
        simp
      · intro q hq hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        rcases Nat.eq_zero_or_pos q.1 with h0 | h0
        · rw [h0, ha0, ha0', sub_zero]
          simp
        have hlt : q.2 < d := by
          by_contra hc
          exact hne (Prod.ext (by omega) (by omega))
        rw [xi_eq_zero_of_mem_starPart hΦ (stack_mem_starPart_right (starKinds_free m) _
          (emb_mem_starPart (ih q.2 hlt (by omega)))), h j q.1 (by omega), sub_self]
        simp
      · intro hne
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm 1 d)) hne

end Milnor

end Kontsevich

end
