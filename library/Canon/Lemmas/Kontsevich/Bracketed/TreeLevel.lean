import Canon.Lemmas.Jacobi.Forest.DeframeStar
import Canon.Lemmas.Jacobi.Forest.PhiAttachStar
import Canon.Lemmas.Jacobi.Forest.PhiTop
import Canon.Lemmas.Jacobi.Forest.TreeMapPolar
import Canon.Lemmas.Jacobi.Forest.Xi
import Canon.Lemmas.Kontsevich.Bracketed.OpenLogarithm
import Canon.Lemmas.Kontsevich.Bracketed.ProperPart

/-!
# The tree part of a series from chords to one more strand

Let `Z` be a group-like series of diagrams on `m` strands.  A chord from a strand to one more strand
`*` that lies below `Z` is a series of such chords above `Z`, modulo diagrams with a cycle or a
component with two legs on `*`.  These series determine `Z` modulo diagrams with a cycle.

## Main definitions

* `FurtherNotions.BracketedIntegral.IsMarked`: the relation.

## Main results

* `FurtherNotions.BracketedIntegral.forall_sub_mem_cyclePart_iff`: two series agree modulo diagrams with
  a cycle exactly when the series of chords above them do.
* `FurtherNotions.BracketedIntegral.treeMap_eq_of_isMarked`: the tree part of the first term.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherNotions.BracketedIntegral

open GradedCompletion Jacobi Jacobi.TangleSpace Jacobi.Forest Jacobi.Strands
open PowerSeries (coeff)

section

variable {K : Type*} [CommRing K] {m : ℕ}

/-- Diagrams with a cycle on the strands still have one beside `*`. -/
theorem emb_mem_cyclePart {x : TangleSpace K (fun _ : Fin m => SiteKind.interval)}
    (hx : x ∈ cyclePart K _) : emb K m x ∈ cyclePart K (starKinds m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    rw [emb_of]
    exact Submodule.subset_span ⟨_, hD, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Diagrams with a cycle are among the diagrams that the relation neglects. -/
theorem cyclePart_le_starPart : cyclePart K (starKinds m) ≤ starPart K (starKinds m) :=
  Submodule.span_mono fun _ ⟨D, hD, e⟩ => ⟨D, Or.inl hD, e⟩

/-- The series `v` of chords to `*` below the series `Z` is the series `u` above it. -/
def IsMarked (Z : ℕ → TangleSpace K (fun _ : Fin m => SiteKind.interval))
    (u v : PowerSeries (FreeAlgebra K (Fin m))) : Prop :=
  ∀ d, ∑ p ∈ Finset.antidiagonal d, stack K (starKinds m) (starKinds_free m) (emb K m (Z p.2))
        (top K m (coeff p.1 v)) -
      ∑ p ∈ Finset.antidiagonal d, stack K (starKinds m) (starKinds_free m)
        (top K m (coeff p.1 u)) (emb K m (Z p.2)) ∈ starPart K (starKinds m)

/-- The trivial series keeps the series of chords. -/
theorem isMarked_one (v : PowerSeries (FreeAlgebra K (Fin m))) :
    IsMarked (fun d => component _ d (1 : GradedCompletion (degreePart K fun _ : Fin m =>
      SiteKind.interval))) v v := fun d => by
  have e1 : emb K m 1 = of K (starKinds m) (TangleDiagram.empty _) := emb_one K m
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_zero fun p _ => ?_]
  · exact zero_mem _
  · beta_reduce
    rw [component_one]
    split_ifs
    · rw [e1, stack_empty_left, stack_empty_right, sub_self]
    · rw [map_zero, map_zero, LinearMap.zero_apply, map_zero, sub_self]

end

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}
  {Z Z' : ℕ → TangleSpace K (fun _ : Fin m => SiteKind.interval)}
  {u u' v : PowerSeries (FreeAlgebra K (Fin m))} {j : Fin m}

/-- The commutator of the first difference of two series with a chord to `*`. -/
theorem xi_commutator_eq (h : IsMarked Z u v) (h' : IsMarked Z' u' v) (hu0 : coeff 0 u = 1)
    (hv0 : coeff 0 v = 1) (hu1 : coeff 1 u = FreeAlgebra.ι K j)
    (hv1 : coeff 1 v = FreeAlgebra.ι K j) {d : ℕ} (hc : ∀ i < d, Z i - Z' i ∈ cyclePart K _) :
    xi (Phi K m) (stack K (starKinds m) (starKinds_free m) (emb K m (Z d - Z' d))
          (strutClass K m j) -
        stack K (starKinds m) (starKinds_free m) (strutClass K m j) (emb K m (Z d - Z' d))) =
      ∑ p ∈ Finset.antidiagonal (d + 1), xi (Phi K m) (stack K (starKinds m) (starKinds_free m)
        (top K m (coeff p.1 u - coeff p.1 u')) (emb K m (Z' p.2))) := by
  have hΦ : ∀ x ∈ starPart K (starMixedKinds m), Phi K m x = 0 :=
    fun x hx => Phi_eq_zero_of_mem_starPart K hx
  set S := stack K (starKinds m) (starKinds_free m)
  have h1 := xi_eq_zero_of_mem_starPart hΦ (sub_mem (h (d + 1)) (h' (d + 1)))
  have e : ∑ p ∈ Finset.antidiagonal (d + 1), S (emb K m (Z p.2)) (top K m (coeff p.1 v)) -
        ∑ p ∈ Finset.antidiagonal (d + 1), S (top K m (coeff p.1 u)) (emb K m (Z p.2)) -
      (∑ p ∈ Finset.antidiagonal (d + 1), S (emb K m (Z' p.2)) (top K m (coeff p.1 v)) -
        ∑ p ∈ Finset.antidiagonal (d + 1), S (top K m (coeff p.1 u')) (emb K m (Z' p.2))) =
      ∑ p ∈ Finset.antidiagonal (d + 1), (S (emb K m (Z p.2 - Z' p.2)) (top K m (coeff p.1 v)) -
        S (top K m (coeff p.1 u)) (emb K m (Z p.2 - Z' p.2))) -
      ∑ p ∈ Finset.antidiagonal (d + 1),
        S (top K m (coeff p.1 u - coeff p.1 u')) (emb K m (Z' p.2)) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [e, map_sub, sub_eq_zero, map_sum, map_sum, Finset.sum_eq_single (1, d)] at h1
  · rw [← h1, hv1, hu1, top_ι]
  · intro p hp hne
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0, hu0, hv0, top_one, stack_empty_right, stack_empty_left, sub_self, map_zero]
    · have hq : p.2 < d := by
        by_contra hc
        exact hne (Prod.ext (by omega) (by omega))
      have hm := emb_mem_cyclePart (hc _ hq)
      exact xi_eq_zero_of_mem_starPart hΦ (cyclePart_le_starPart
        (sub_mem (stack_mem_cyclePart_left _ hm _) (stack_mem_cyclePart_right _ _ hm)))
  · exact fun hne => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.add_comm 1 d)) hne

section

variable {G G' : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval))}

/-- The symmetrization map keeps the coefficient of a single chord. -/
theorem chordCount_strandSymm_symm {x : TangleSpace K (fun _ : Fin m => SiteKind.interval)}
    (i j : Fin m) : chordCount K _ i j ((strandSymm K m).symm x) = chordCount K _ i j x := by
  obtain ⟨b, rfl⟩ := (strandSymm K m).surjective x
  rw [LinearEquiv.symm_apply_apply]
  exact (legCount_symmetrization K (List.finRange m) _ (fun _ : Fin m => SiteKind.interval)
    (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
    _ b).symm

/-- Where two group-like series without framing begin to differ modulo diagrams with a cycle, some
commutator of the difference with a chord to `*` does not vanish. -/
theorem sub_mem_cyclePart_of_xi (hG : G ∈ groupLikeSeries K (Fin m))
    (hG' : G' ∈ groupLikeSeries K (Fin m)) (h0 : component _ 0 G = 1) (h0' : component _ 0 G' = 1)
    (h1 : ∀ j, chordCount K _ j j (component _ 1 G) = 0)
    (h1' : ∀ j, chordCount K _ j j (component _ 1 G') = 0) {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ i < d, component _ i G - component _ i G' ∈ cyclePart K _)
    (hx : ∀ j, xi (Phi K m) (stack K (starKinds m) (starKinds_free m)
          (emb K m (component _ d G - component _ d G')) (strutClass K m j) -
        stack K (starKinds m) (starKinds_free m) (strutClass K m j)
          (emb K m (component _ d G - component _ d G'))) = 0) :
    component _ d G - component _ d G' ∈ cyclePart K _ := by
  have hdeg := strandSymm_symm_mem_degreePart (sub_mem (component_mem d G) (component_mem d G'))
  refine strandSymm_symm_mem_cyclePart_iff.1 (mem_cyclePart_of_polarTreeMap hd hdeg ?_ fun j => ?_)
  · rcases hd.eq_or_lt with rfl | hd
    · exact keepProper_sub_mem_cyclePart hdeg fun j => by
        rw [chordCount_strandSymm_symm, map_sub, h1, h1', sub_self]
    · obtain ⟨c, hc, hbc⟩ := exists_connected_sub_mem_cyclePart hG hG' h0 h0' h
      have h2 := sub_mem (keepProper_mem_cyclePart hbc) hbc
      rw [map_sub, keepProper_eq_self hd hc] at h2
      convert h2 using 1
      abel
  · rw [← hx j]
    have h2 := xi_strut_sub (F := (Kontsevich.Milnor.adGen K j).rTensor _ ∘ₗ polarTreeMap K m j)
      (fun D => Phi_sum_attachStar K D j)
      ((strandSymm K m).symm (component _ d G - component _ d G'))
    rw [LinearEquiv.apply_symm_apply] at h2
    exact h2.symm

/-- The value on chords to `*` alone. -/
theorem xi_top_eq (a : FreeAlgebra K (Fin m)) : xi (Phi K m) (top K m a) =
    a ⊗ₜ (cyclePart K (fun _ : Fin m => SiteKind.asterisk)).mkQ (of K _ (TangleDiagram.empty _)) :=
  xi_top (fun _ hx => Phi_eq_zero_of_mem_starPart K hx) (f := (TensorProduct.mk K _ _).flip _)
    (fun w => Phi_of_topDiagram K w) a

/-- **The series of chords determine a series modulo diagrams with a cycle.** Let two group-like
series without framing be marked by series of chords with the linear terms `A_j` for the same series
of chords below them.  They agree modulo diagrams with a cycle up to the degree `k` exactly when the
series of chords above them agree up to the degree `k + 1`. -/
theorem forall_sub_mem_cyclePart_iff (hG : G ∈ groupLikeSeries K (Fin m))
    (hG' : G' ∈ groupLikeSeries K (Fin m)) (h0 : component _ 0 G = 1) (h0' : component _ 0 G' = 1)
    (h1 : ∀ j, chordCount K _ j j (component _ 1 G) = 0)
    (h1' : ∀ j, chordCount K _ j j (component _ 1 G') = 0)
    {u u' v : Fin m → PowerSeries (FreeAlgebra K (Fin m))} (hu0 : ∀ j, coeff 0 (u j) = 1)
    (hu0' : ∀ j, coeff 0 (u' j) = 1) (hv0 : ∀ j, coeff 0 (v j) = 1)
    (hu1 : ∀ j, coeff 1 (u j) = FreeAlgebra.ι K j) (hv1 : ∀ j, coeff 1 (v j) = FreeAlgebra.ι K j)
    (h : ∀ j, IsMarked (fun d => component _ d G) (u j) (v j))
    (h' : ∀ j, IsMarked (fun d => component _ d G') (u' j) (v j)) {k : ℕ} :
    (∀ d ≤ k, component _ d G - component _ d G' ∈ cyclePart K _) ↔
      ∀ j, ∀ d ≤ k + 1, coeff d (u j) = coeff d (u' j) := by
  constructor
  · intro hc j d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases d with _ | d
      · rw [hu0, hu0']
      have key := xi_commutator_eq (h j) (h' j) (hu0 j) (hv0 j) (hu1 j) (hv1 j) (d := d)
        fun i hi => hc i (by omega)
      have hm := emb_mem_cyclePart (hc d (by omega))
      rw [xi_eq_zero_of_mem_starPart (fun _ hx => Phi_eq_zero_of_mem_starPart K hx)
        (cyclePart_le_starPart (sub_mem (stack_mem_cyclePart_left _ hm _)
          (stack_mem_cyclePart_right _ _ hm))), Finset.sum_eq_single (d + 1, 0)] at key
      · have e1 : emb K m 1 = of K (starKinds m) (TangleDiagram.empty _) := emb_one K m
        rw [h0', e1, stack_empty_right, xi_top_eq] at key
        have h2 := congrArg (fun z => TensorProduct.rid K (FreeAlgebra K (Fin m))
          ((vertexFreeQuot K (fun _ : Fin m => SiteKind.asterisk)).lTensor
            (FreeAlgebra K (Fin m)) z)) key
        simp only [map_zero, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          vertexFreeQuot_mkQ_of_empty, one_smul] at h2
        exact sub_eq_zero.1 h2.symm
      · intro p hp hne
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have hlt : p.1 < d + 1 := by
          by_contra hc
          exact hne (Prod.ext (by omega) (by omega))
        rw [ih p.1 hlt (by omega), sub_self, map_zero, map_zero, LinearMap.zero_apply, map_zero]
      · exact fun hne => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.add_zero _)) hne
  · intro hu d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · rw [h0, h0', sub_self]
        exact zero_mem _
      refine sub_mem_cyclePart_of_xi hG hG' h0 h0' h1 h1' hd0 (fun i hi => ih i hi (by omega))
        fun j => ?_
      refine (xi_commutator_eq (h j) (h' j) (hu0 j) (hv0 j) (hu1 j) (hv1 j)
        fun i hi => ih i hi (by omega)).trans (Finset.sum_eq_zero fun p hp => ?_)
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [hu j p.1 (by omega), sub_self, map_zero, map_zero, LinearMap.zero_apply, map_zero]

open FreeLieAlgebra Kontsevich.Milnor in
/-- **The tree part of the first term.** Let a group-like series without framing be marked by series
`u` of chords above it and `v` below it that agree up to the degree `n` and differ in the degree
`n + 1` by the commutators of `A_j` with Lie elements `ℓ_j`.  Then its terms of the degrees between
`0` and `n` are combinations of diagrams with a cycle, and the tree map of its term of degree `n` is
`∑ a_j ⊗ ℓ_j`. -/
theorem treeMap_eq_of_isMarked (hG : G ∈ groupLikeSeries K (Fin m)) (h0 : component _ 0 G = 1)
    (h1 : ∀ j, chordCount K _ j j (component _ 1 G) = 0)
    {u v : Fin m → PowerSeries (FreeAlgebra K (Fin m))} (hv0 : ∀ j, coeff 0 (v j) = 1)
    (hv1 : ∀ j, coeff 1 (v j) = FreeAlgebra.ι K j)
    (h : ∀ j, IsMarked (fun d => component _ d G) (u j) (v j)) {n : ℕ} (hn : 1 ≤ n)
    (hu : ∀ j, ∀ d ≤ n, coeff d (u j) = coeff d (v j)) {ℓ : Fin m → FreeLieAlgebra K (Fin m)}
    (hℓ : ∀ j, genCoeff K j (ℓ j) = 0)
    (huℓ : ∀ j, coeff (n + 1) (u j) - coeff (n + 1) (v j) =
      FreeAlgebra.ι K j * toFreeAlgebra K (Fin m) (ℓ j) -
        toFreeAlgebra K (Fin m) (ℓ j) * FreeAlgebra.ι K j) :
    (∀ d, 1 ≤ d → d < n → component _ d G ∈ cyclePart K _) ∧
      treeMap K m ((strandSymm K m).symm (component _ n G)) =
        ∑ j, Finsupp.single j (1 : K) ⊗ₜ[K] ℓ j := by
  have hu0 : ∀ j, coeff 0 (u j) = 1 := fun j => (hu j 0 (by omega)).trans (hv0 j)
  have hu1 : ∀ j, coeff 1 (u j) = FreeAlgebra.ι K j := fun j => (hu j 1 hn).trans (hv1 j)
  have hlow := (forall_sub_mem_cyclePart_iff hG (one_mem _) h0 component_zero_one h1
    (fun j => by rw [component_one, if_neg one_ne_zero, map_zero]) hu0 hv0 hv0 hu1 hv1 h
    (fun j => isMarked_one (v j)) (k := n - 1)).2 fun j d hd => hu j d (by omega)
  have hlow' : ∀ i < n, component _ i G - component _ i (1 : GradedCompletion (degreePart K
      fun _ : Fin m => SiteKind.interval)) ∈ cyclePart K _ := fun i hi => hlow i (by omega)
  refine ⟨fun d hd hdn => ?_, ?_⟩
  · have h2 := hlow' d hdn
    rwa [component_one, if_neg (by omega), sub_zero] at h2
  have hdeg := strandSymm_symm_mem_degreePart (component_mem n G)
  refine treeMap_eq_of_polarised_eq (dd := polarTreeMap K m)
    (ε := vertexFreeQuot K (fun _ : Fin m => SiteKind.asterisk))
    (one := (cyclePart K (fun _ : Fin m => SiteKind.asterisk)).mkQ
      (of K _ (TangleDiagram.empty (Fin m)))) (vertexFreeQuot_mkQ_of_empty K _)
    treeMap_eq_sum_polarTreeMap hℓ (fun j => ?_) fun j => ?_
  · rcases hn.eq_or_lt with rfl | hn
    · exact diagCoeff_treeMap_eq_zero hdeg (fun j => by rw [chordCount_strandSymm_symm, h1]) j
    · exact diagCoeff_treeMap_eq_zero_of_mem_degreePart j hn hdeg
  · have key := xi_commutator_eq (h j) (isMarked_one (v j)) (hu0 j) (hv0 j) (hu1 j) (hv1 j) hlow'
    have h2 := xi_strut_sub (F := (adGen K j).rTensor _ ∘ₗ polarTreeMap K m j)
      (fun D => Phi_sum_attachStar K D j) ((strandSymm K m).symm (component _ n G))
    have e1 : emb K m 1 = of K (starKinds m) (TangleDiagram.empty _) := emb_one K m
    rw [LinearEquiv.apply_symm_apply] at h2
    rw [component_one, if_neg (by omega), sub_zero, h2, Finset.sum_eq_single (n + 1, 0)] at key
    · rw [component_zero_one, e1, stack_empty_right, xi_top_eq, huℓ, ← adGen_apply,
        ← LinearMap.rTensor_tmul, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub] at key
      obtain ⟨y, hy⟩ := exists_eq_of_tmul_of_rTensor_toFreeAlgebra_comp_ad_eq_zero j key
      exact ⟨y, by rw [← hy]; abel⟩
    · intro p hp hne
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have hlt : p.1 ≤ n := by
        by_contra hc
        exact hne (Prod.ext (by omega) (by omega))
      rw [hu j p.1 hlt, sub_self, map_zero, map_zero, LinearMap.zero_apply, map_zero]
    · exact fun hne => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.add_zero _)) hne

end

end FurtherNotions.BracketedIntegral
