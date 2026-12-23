/-
The tree part of the Kontsevich integral in the degrees below the first non-vanishing Milnor
invariants.
-/
import Canon.Kontsevich.IntegralTreePart
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelCompare
import Canon.Lemmas.Kontsevich.StringLinkTerms
import Canon.Lemmas.Tangle.LongitudeLoop
import Canon.Lemmas.Tangle.Morse

/-!
# Vanishing of the tree part in low degrees

The vertical strands have all chord forms zero and the trivial word for each longitude.  Compared
with them, a Morse string link whose Milnor invariants of length at most `K + 1` vanish has, in
the degrees `1, …, K`, terms of the integral without framing that are combinations of diagrams
with a cycle; hence so are the terms of the logarithm, for disjoint union, of the series in `B(m)`
that represent `Z^t`.

## Main results

* `Kontsevich.Milnor.unframedTerm_mem_cyclePart_of_magnus`: the terms without framing.
* `Kontsevich.exists_isIntegralTreePart`: representatives of the terms of `Z^t`.
* `Kontsevich.component_log_mem_cyclePart_of_unframedTerm`: the logarithm for disjoint union.
-/

open GradedCompletion Jacobi Jacobi.TangleSpace

noncomputable section

namespace Kontsevich

open stringLinkIntegral

variable {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}

/-- Let words of level `K` represent the zero-framed longitudes of a Morse string link and have
no Magnus coefficient on the words of length `1, …, K`.  Then the terms of degree `1, …, K` of
the integral without framing are combinations of diagrams with a cycle. -/
theorem Milnor.unframedTerm_mem_cyclePart_of_magnus {K : ℕ} (hT : T.IsStringLink p)
    (hM : T.IsMorse) (w : Fin m → FreeGroup (Fin m))
    (hw : ∀ j, hT.IsZeroFramedLongitudeWord K j (w j))
    (h : ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ K →
      FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I) (FreeGroup.magnus ℤ (Fin m) (w j) :
        GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) = 0)
    {d : ℕ} (hd : 0 < d) (hdK : d ≤ K) :
    unframedTerm T d ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  classical
  set V := TangleB.verticalStrands 1 T.height one_pos T.height_pos p hT.point_injective
    hT.point_mem with hV
  have hVs : V.IsStringLink p :=
    ⟨rfl, fun i => by constructor <;> simp [hV, TangleB.verticalStrands_arc]⟩
  have hVw : ∀ j, hVs.IsZeroFramedLongitudeWord K j 1 := fun j =>
    ⟨map_one _, 1, _, TangleB.isParallel_verticalStrands T.height T.height_pos p
      hT.point_injective hT.point_mem j one_pos le_rfl, by
        rw [hVs.fromPath_longitudeLoop_eq_one _ (fun _ => neg_neg_of_pos one_pos)
          fun _ hq => (TangleB.verticalStrands_carrier_snd T.height T.height_pos p
            hT.point_injective hT.point_mem hq).ge, map_one, inv_one, one_mul, MulOpposite.op_one]
        exact Subgroup.one_mem _⟩
  have key := (Milnor.forall_unframedTerm_sub_mem_cyclePart_iff_magnus hT hVs hM
    (TangleB.isMorse_verticalStrands 1 T.height one_pos T.height_pos p hT.point_injective
      hT.point_mem) w (fun _ => 1) hw hVw).2 (fun j => by
      rw [Milnor.magnus_sub_mem_degreeGE_iff_int]
      intro I hI
      rw [_root_.map_one, Units.val_one, FreeAlgebra.wordCoeffL_one]
      rcases eq_or_ne I [] with rfl | hne
      · rw [if_pos FreeMonoid.ofList_nil]
        have e := FreeGroup.component_zero_eq_one (φ := FreeGroup.magnus ℤ (Fin m))
          (fun x => by rw [FreeGroup.component_magnus_of, if_pos rfl]) (w j)
        rw [FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList []) rfl]
        rw [show (FreeMonoid.ofList ([] : List (Fin m))).length = 0 from rfl, e]
        exact FreeAlgebra.repr_one_nil ℤ
      · rw [h I j hne hI, if_neg]
        exact fun e => hne (by simpa using congrArg FreeMonoid.toList e)) d hdK
  rwa [unframedTerm_eq_zero (T := V) (coefficient_eq_zero_of_chordForm
    (chordForm_verticalStrands 1 T.height one_pos T.height_pos p hT.point_injective hT.point_mem)
    hd.ne'), sub_zero] at key

/-- The terms of `Z^t` of a tangle are represented by a series of `B(m)`. -/
theorem exists_isIntegralTreePart (T : TangleB m 0) :
    ∃ z : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)),
      ∀ n, IsIntegralTreePart T n (component _ n z) := by
  set e := symmetrizationEquiv ℂ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
    (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ h => by cases h) with he
  have hdeg : ∀ n, e.symm (component _ n (stringLinkIntegral T 0)) ∈
      degreePart ℂ (fun _ : Fin m => SiteKind.asterisk) n := fun n => by
    refine mem_degreePart_of_map_mem
      (symmetrization ℂ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
        (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht))
      (fun d x hx => symmetrization_mem_degreePart _ _ _ hx) e.injective ?_
    have h1 := e.apply_symm_apply (component _ n (stringLinkIntegral T 0))
    exact h1.symm ▸ GradedCompletion.component_mem _ _
  refine ⟨⟨PowerSeries.mk fun n => e.symm (component _ n (stringLinkIntegral T 0)),
    fun n => by rw [PowerSeries.coeff_mk]; exact hdeg n⟩, fun n => ?_⟩
  refine ⟨_, hdeg n, e.apply_symm_apply _, ?_⟩
  rw [component_apply, PowerSeries.coeff_mk, sub_self]
  exact Submodule.zero_mem _

/-- If the terms of degree `0 < n < k` of the integral without framing are combinations of
diagrams with a cycle, then for every series of `B(m)` that represents `Z^t` the logarithm for
disjoint union has only such combinations in the degrees below `k`. -/
theorem component_log_mem_cyclePart_of_unframedTerm {k : ℕ}
    (hlow : ∀ n, 0 < n → n < k →
      unframedTerm T n ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval))
    {z : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hz : ∀ n, IsIntegralTreePart T n (component _ n z)) {d : ℕ} (hd : d < k) :
    component _ d (log z) ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) := by
  refine component_log_mem (fun y x hx =>
    stack_mem_cyclePart_right (forall_asterisk_free m) y hx) ?_ (fun n hn0 hn => ?_) hd
  · obtain ⟨b, -, hb, hbc⟩ := hz 0
    have h1 := congrArg (legCount ℂ (fun _ : Fin m => SiteKind.interval) fun _ => 1) hb
    rw [legCount_symmetrization, component_stringLinkIntegral, term_zero] at h1
    have h2 : legCount ℂ (fun _ : Fin m => SiteKind.interval) (fun _ => 1)
        (1 : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) = 1 := by
      change legCount ℂ _ _ (of ℂ _ (TangleDiagram.empty (Fin m))) = 1
      rw [legCount_of, if_pos]
      exact Fintype.card_empty
    have h3 := legCount_eq_zero_of_mem_cyclePart ℂ _ (fun _ => (1 : ℂ)) hbc
    rw [map_sub, h1, h2, sub_eq_zero] at h3
    rw [eq_smul_of_empty_of_mem_degreePart_zero ℂ _ (GradedCompletion.component_mem 0 z), h3,
      one_smul]
    rfl
  · obtain ⟨b, -, hb, hbc⟩ := hz n
    have h1 := component_stringLinkIntegral_mem_cyclePart hlow hn0 hn
    rw [← hb, symmetrization_mem_cyclePart_iff _ _ _ (fun _ h => by cases h)] at h1
    have h2 := Submodule.add_mem _ hbc h1
    rwa [sub_add_cancel] at h2

end Kontsevich

end
