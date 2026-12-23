/-
The integer laminations of the torus and their bracelets.
-/
import Canon.Lemmas.MarkedSurface.Basis.Assembly
import Canon.Lemmas.MarkedSurface.Basis.Bangle
import Canon.Lemmas.MarkedSurface.DiskTangle.Main
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.MarkedSurface.Moves.Invariance
import Canon.Lemmas.MarkedSurface.Parallel.Main
import Canon.Lemmas.MarkedSurface.StateSum.Exists
import Canon.Lemmas.MarkedSurface.StateSum.SimpleReduction
import Canon.Lemmas.FurtherNotions.Bracelet.Class
import Canon.Lemmas.FurtherNotions.TorusBracket.Taut
import Canon.Lemmas.Skein.Punctured.Intersect
import Canon.Surface.Torus

/-!
# The bracelets basis of the torus

An integer lamination of the torus without marked points is empty or a multiple of a single curve,
which is isotopic to the straight curve `ζ ↦ (ζ ^ p, ζ ^ q)` of a pair of coprime integers.  So the
bracelets of the torus are `1` and the elements `t_v` for `v ≠ 0`.

* `FurtherNotions.TorusBracket.exists_of_isIntegerLamination`: the integer laminations.
* `FurtherNotions.TorusBracket.image_bracelet`: their bracelets.
* `FurtherNotions.TorusBracket.basis`: the bracelets are a basis of the skein algebra, in which only
  opposite pairs give the same element.
-/

open Set MarkedSurface FurtherNotions.LoopClass Skein.TorusProductToSum Topology
open scoped Manifold ContDiff Real

namespace FurtherNotions.TorusBracket

variable {v w : ℤ × ℤ} {C C' : Set (Circle × Circle)}

/-- The straight curve of a pair of coprime integers is irreducible. -/
theorem isIrreducible_range (hv : IsCoprime v.1 v.2) :
    IsIrreducible ∅ (range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2)) := by
  obtain ⟨a, b, hab⟩ := hv
  obtain ⟨A, hA⟩ := Circle.exists_homeomorph_torus_of_det_eq_one v.1 (-b) v.2 a (by linarith)
  have h := isIrreducible_torus_loop.image A
  have hr : A '' {q | q.2 = 1} = range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, by simp [hA, show q.2 = 1 from hq]⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨(ζ, 1), rfl, by simp [hA]⟩
  rwa [image_empty, hr] at h

/-- A connected irreducible diagram of the torus is a simple closed curve, isotopic to a straight
curve. -/
theorem exists_isEmbedding_of_isIrreducible (hC : IsIrreducible ∅ C) (hc : IsConnected (C \ ∅)) :
    ∃ (γ : C(Circle, Circle × Circle)) (v : ℤ × ℤ), IsEmbedding γ ∧ range γ = C ∧
      Torus.loopClass γ = ![v.1, v.2] ∧ IsCoprime v.1 v.2 ∧
      AmbientIsotopic ∅ C (range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2)) := by
  rw [sdiff_empty] at hc
  have hX : ∀ p, ¬ IsCrossing ∅ C p := fun p hp =>
    not_isCrossing_of_planarAt_line (hC.2.1 p hp.1 (notMem_empty p)) hp
  obtain ⟨γ, hγ, rfl⟩ := Bracelet.exists_isEmbedding_circle (M := ∅) (L := C)
    ⟨hC.1, hc, inter_empty _, hX, fun ⟨B, hB, hBM⟩ => hC.2.2.1 ∅
      ⟨B, C, hB, (empty_union _).symm, inter_empty _, hBM, empty_inter _⟩⟩
  lift γ to C(Circle, Circle × Circle) using hγ.continuous
  have hv : Torus.loopClass γ = ![(Torus.loopClass γ 0, Torus.loopClass γ 1).1,
      (Torus.loopClass γ 0, Torus.loopClass γ 1).2] := by
    ext i; fin_cases i <;> rfl
  have h0 : (Torus.loopClass γ 0, Torus.loopClass γ 1) ≠ 0 := fun h0 => by
    rw [h0] at hv
    obtain ⟨B, hB, -⟩ := exists_isDisk hγ (hv.trans (by ext i; fin_cases i <;> rfl))
    exact hC.2.2.1 ∅ ⟨B, _, hB, (empty_union _).symm, inter_empty _, inter_empty _, empty_inter _⟩
  obtain ⟨hco, f, hf, hf0, hf1⟩ := exists_isotopy hγ hv h0
  exact ⟨γ, _, hγ, rfl, hv, hco, f, hf, hf0, fun _ _ hx => hx.elim, hf1⟩

/-- Two disjoint connected irreducible diagrams of the torus are isotopic. -/
theorem ambientIsotopic_of_disjoint (hC : IsIrreducible ∅ C) (hc : IsConnected (C \ ∅))
    (hC' : IsIrreducible ∅ C') (hc' : IsConnected (C' \ ∅)) (hd : Disjoint C C') :
    AmbientIsotopic ∅ C C' := by
  obtain ⟨γ, v, hγ, rfl, hγv, hv, h⟩ := exists_isEmbedding_of_isIrreducible hC hc
  obtain ⟨γ', v', hγ', rfl, hγv', hv', h'⟩ := exists_isEmbedding_of_isIrreducible hC' hc'
  have key : ∀ {γ : C(Circle, Circle × Circle)}, IsEmbedding γ → IsIrreducible ∅ (range γ) →
      IsGenericLoop (fun u : ℝ => γ (Circle.exp u)) (2 * π) ∧
        range (fun u : ℝ => γ (Circle.exp u)) = range γ := fun {γ} hγ hi =>
    ⟨isGenericLoop_of_isLoopDiagram ⟨hi.1, rfl, fun ζ ζ' h => Or.inl (hγ.injective h),
      fun ζ hζ => absurd hζ (not_isCrossing_of_planarAt_line (hi.2.1 _ hζ.1 hζ.2.1))⟩,
      Circle.exp_surjective.range_comp γ⟩
  obtain ⟨hg, hr⟩ := key hγ hC
  obtain ⟨hg', hr'⟩ := key hγ' hC'
  have hdet := (even_ncard_inter hg (hasClass_of_loopClass hγv)
    (fun u u' huu' => Circle.exp_eq_exp.1 (hγ.injective huu')) hg' (hasClass_of_loopClass hγv') (by
      rw [hr, hr']
      exact ⟨fun p hp => (disjoint_left.1 hd hp.1 hp.2).elim, fun p _ hp => hp.elim⟩)).2
  rw [hr, hr', hd.inter_eq, ncard_empty, Nat.le_zero, Int.natAbs_eq_zero] at hdet
  rcases Skein.Punctured.eq_or_eq_neg_of_det_eq_zero hv hv' (by linarith) with rfl | rfl
  · exact exists_isotopy_trans h (exists_isotopy_symm h')
  · rw [range_zpow_neg] at h
    exact exists_isotopy_trans h (exists_isotopy_symm h')

/-- A multiple of a straight curve is an integer lamination. -/
theorem isIntegerLamination_single (hv : IsCoprime v.1 v.2) (n : ℕ) :
    IsIntegerLamination ∅ (Finsupp.single (range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2)) n) := by
  have hs := Finsupp.support_single_subset (b := n)
    (a := range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2))
  refine ⟨fun C hC => ?_, fun C hC C' hC' hne => absurd ((Finset.mem_singleton.1 (hs hC)).trans
    (Finset.mem_singleton.1 (hs hC')).symm) hne⟩
  obtain rfl := Finset.mem_singleton.1 (hs hC)
  refine ⟨isIrreducible_range hv, ?_⟩
  rw [sdiff_empty]
  exact isConnected_range (by fun_prop)

/-- **The integer laminations of the torus** are the empty one and the multiples of a single curve,
which is isotopic to a straight curve. -/
theorem exists_of_isIntegerLamination {μ : Set (Circle × Circle) →₀ ℕ}
    (h : IsIntegerLamination ∅ μ) (h0 : μ ≠ 0) :
    ∃ (C : Set (Circle × Circle)) (n : ℕ) (v : ℤ × ℤ), n ≠ 0 ∧ μ = Finsupp.single C n ∧
      IsCurveDiagram ∅ C ∧ IsCoprime v.1 v.2 ∧
      AmbientIsotopic ∅ C (range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2)) := by
  obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.2 h0
  obtain ⟨-, v, -, -, -, hv, hCv⟩ :=
    exists_isEmbedding_of_isIrreducible (h.1 C hC).1 (h.1 C hC).2
  refine ⟨C, μ C, v, Finsupp.mem_support_iff.1 hC, ?_, (h.1 C hC).1.1, hv, hCv⟩
  refine Finsupp.support_subset_singleton.1 fun C' hC' => Finset.mem_singleton.2 ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := h.2 C hC C' hC' (Ne.symm hne)
  exact h2 (ambientIsotopic_of_disjoint (h.1 C hC).1 (h.1 C hC).2 (h.1 C' hC').1 (h.1 C' hC').2
    (disjoint_iff_inter_eq_empty.2 (subset_empty_iff.1 h1)))

/-- The bracelet of a multiple of a loop. -/
theorem bracelet_single {n : ℕ} (hn : n ≠ 0) (C : Set (Circle × Circle)) :
    bracelet ∅ (Finsupp.single C n) =
      Polynomial.aeval (SkeinAlgebra.mk ∅ C) (Polynomial.Chebyshev.C ℤ n) := by
  classical
  rw [bracelet, Finsupp.prod, Finsupp.support_single _ hn, Finset.prod_singleton,
    Finsupp.single_eq_same, if_pos (inter_empty C)]

/-- The bracelet of a multiple of a straight curve. -/
theorem bracelet_range {n : ℕ} (hn : n ≠ 0) (hv : IsCoprime v.1 v.2) :
    bracelet ∅ (Finsupp.single (range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2)) n) =
      thr ℤ straight ((n : ℤ) • v) :=
  (bracelet_single hn _).trans (thr_zsmul (fun v _ => straight_neg v) hv n).symm

/-- **The bracelets of the torus** are `1` and the elements `t_v` for `v ≠ 0`. -/
theorem image_bracelet : bracelet ∅ '' {μ | IsIntegerLamination (∅ : Set (Circle × Circle)) μ} =
    insert 1 (thr ℤ straight '' {0}ᶜ) := by
  have hz : bracelet (∅ : Set (Circle × Circle)) 0 = 1 := Finsupp.prod_zero_index
  refine Subset.antisymm ?_ (insert_subset ⟨0, ⟨by simp, by simp⟩, hz⟩ ?_)
  · rintro _ ⟨μ, hμ, rfl⟩
    by_cases h0 : μ = 0
    · exact Or.inl (h0 ▸ hz)
    · obtain ⟨C, n, v, hn, rfl, hC, hv, h⟩ := exists_of_isIntegerLamination hμ h0
      refine Or.inr ⟨(n : ℤ) • v, ?_, ?_⟩
      · rw [mem_compl_singleton_iff, smul_ne_zero_iff]
        exact ⟨mod_cast hn, by rintro rfl; exact not_isCoprime_zero_zero hv⟩
      · rw [← bracelet_range hn hv, bracelet_single hn, bracelet_single hn,
          SkeinAlgebra.mk_eq_of_ambientIsotopic hC (isIrreducible_range hv).1 h]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨n, v, hv, rfl⟩ := exists_eq_smul_primitive w
    have hn : n ≠ 0 := fun h => hw (by simp [h])
    exact ⟨_, isIntegerLamination_single hv n, bracelet_range hn hv⟩

/-- **The bracelets basis of the torus.** The elements `1` and `t_v` for `v ≠ 0` are a basis of the
skein algebra over the integers, in which only opposite pairs give the same element. -/
theorem basis : LinearIndepOn ℤ id (insert 1 (thr ℤ straight '' {0}ᶜ)) ∧
    Submodule.span ℤ (insert 1 (thr ℤ straight '' {0}ᶜ)) = ⊤ ∧
    ∀ v w, v ≠ 0 → w ≠ 0 → thr ℤ straight v = thr ℤ straight w → v = w ∨ v = -w := by
  have hSM : IsMarkedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅ :=
    ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin], finite_empty⟩
  obtain ⟨N, hN⟩ := exists_isStateSum hSM fun x _ => by simp
  obtain ⟨D, hD, hDiso⟩ := exists_parallelDiagram Surface.torusOrientation hSM
  have hM : (∅ : Set (Circle × Circle)).Finite := finite_empty
  obtain ⟨h1, h2, h3⟩ := hN.bangles_bands_bracelets_basis hM.isClosed
    (fun K L hK hL => by
      obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hM hK hL
      exact ⟨L', hLL', hKL'.1, hKL'.2⟩)
    (fun K L L' hK hL hLL' hKL hKL' hu hu' => hN.union_eq_of_forall_simple hM
      (fun K L L' hK hL hLL' hKL hKL' => hN.union_eq_of_simple hM hK hL hLL' hKL hKL')
      hK hL hLL' ⟨hKL, hu⟩ ⟨hKL', hu'⟩)
    (fun K L L' hK _ hL' hKL hu h => hN.union_loop hSM hK hL' hKL hu h)
    (fun K L L' p hK _ hL' hKL hu h => hN.union_puncture hSM hK hL' hKL hu h)
    (fun K L hK _ hKL hu h => hN.union_monogon hSM hK hKL hu h)
    (fun K hK => hK.exists_isIntegerLamination_bangle_eq hSM) hD hDiso (bracelet ∅) (by simp)
  rw [image_bracelet] at h1 h2
  refine ⟨h1, h2, fun v w hv hw h => ?_⟩
  obtain ⟨n, v, hv', rfl⟩ := exists_eq_smul_primitive v
  obtain ⟨m, w, hw', rfl⟩ := exists_eq_smul_primitive w
  have hn : n ≠ 0 := fun h => hv (by simp [h])
  have hm : m ≠ 0 := fun h => hw (by simp [h])
  rw [← bracelet_range hn hv', ← bracelet_range hm hw', h3 _ _ (isIntegerLamination_single hv' n)
    (isIntegerLamination_single hw' m)] at h
  obtain ⟨f, hf, hf0, -, h⟩ := h
  have h4 := h (range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2))
  rw [Finsupp.single_eq_same] at h4
  have h5 := (Finsupp.single_apply_ne_zero.1 (h4.trans_ne hn)).1
  rw [h5, Finsupp.single_eq_same] at h4
  subst h4
  rcases eq_or_eq_neg_of_isotopy (γ := Torus.powerLoop v.1 v.2)
    (Torus.isEmbedding_slopeMap hv').injective (Torus.loopClass_powerLoop _ _) hw' hf hf0 h5 with
    rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by rw [smul_neg, neg_neg])

end FurtherNotions.TorusBracket
