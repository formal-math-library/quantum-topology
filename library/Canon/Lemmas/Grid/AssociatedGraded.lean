/-
Grid homology and the Alexander filtration.
-/
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The associated graded object of the grid complex

Manolescu, Ozsváth, Szabó and Thurston, *On combinatorial link Floer homology*, define `HL⁻(G)` as
the homology of the associated graded object `CL⁻(G)` of the grid complex `C⁻(G)` for its Alexander
filtration.  For the hat and tilde versions some of the variables are first set to zero.

## Main results

* `Grid.Diagram.exists_minusHomology_eq`: `Grid.Diagram.minusHomology` is this homology.
* `Grid.Diagram.exists_gridHomology_linearEquiv`: `Grid.Diagram.gridHomology` is it in one bidegree,
  with a set of variables set to zero.
-/

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- **`HL⁻(G)` is the homology of the associated graded object** of the grid complex.  Exactly one
endomorphism `D` of the complex lowers the Maslov grading by one, keeps the Alexander multi-grading,
and differs from the differential by elements of lower levels of the Alexander filtration.  So `D`
is the differential of the associated graded object.  `HL⁻(G)` is the homology of `D`, and its
elements of a given bidegree are the classes of the cycles of this bidegree. -/
theorem exists_minusHomology_eq (S : EmptyRectB n → ℤˣ) :
    ∃ D : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      (∀ D' : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
          (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
        (∀ d s, ∀ c ∈ G.bigradedPiece k (d + 1) s, D' c ∈ G.bigradedPiece k d s) ∧
          (∀ s, ∀ c ∈ G.alexanderFiltration k s, G.gridDifferential k S c - D' c ∈
            ⨆ i, G.alexanderFiltration k (s - Pi.single i 1)) ↔ D' = D) ∧
      G.minusHomology k S = ⟨ModuleCat.of (MvPolynomial (Fin n) k) (endHomology D), fun d s =>
        endHomologyClasses D (G.bigradedPiece k d s).toAddSubgroup⟩ := by
  refine ⟨G.minusDifferential k S, fun D => ?_, rfl⟩
  have h1 {d s c} (hc : c ∈ G.bigradedPiece k (d + 1) s) :=
    G.gradedDifferential_mem_bigradedPiece k S hc
  have h2 {s c} (hc : c ∈ G.alexanderFiltration k s) :=
    G.differential_sub_gradedDifferential_mem k S hc
  by_cases hS : IsSignFunction k S
  · rw [G.gridDifferential_eq k S hS, G.minusDifferential_eq k S hS]
    constructor
    · exact fun h => G.eq_gradedDifferential_of_sub_mem k S D h.1 h.2
    · rintro rfl
      exact ⟨fun _ _ _ => h1, fun _ _ => h2⟩
  · rw [G.gridDifferential_eq_zero k S hS, G.minusDifferential_eq_zero k S hS]
    constructor
    · intro h
      have h3 := G.eq_gradedDifferential_of_sub_mem k S (D + G.gradedDifferential k S)
        (fun d s c hc => Submodule.add_mem _ (h.1 d s c hc) (h1 hc)) fun s c hc => by
          have h3 := Submodule.add_mem _ (h2 hc) (h.2 s c hc)
          rwa [LinearMap.zero_apply, zero_sub, ← sub_eq_add_neg, sub_sub, add_comm] at h3
      exact (add_sub_cancel_right D _).symm.trans (sub_eq_zero.2 h3)
    · rintro rfl
      exact ⟨fun _ _ _ _ => Submodule.zero_mem _, fun _ _ _ => by simp⟩

/-- The multiples of the variables of a set of columns are the elements all of whose terms contain
one of these variables. -/
theorem mem_span_X_smul_top_iff {Z : Set (Fin n)}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} :
    c ∈ (Ideal.span (MvPolynomial.X '' Z) : Ideal (MvPolynomial (Fin n) k)) •
      (⊤ : Submodule (MvPolynomial (Fin n) k) _) ↔
      ∀ x, ∀ m ∈ (c x).support, ∃ i ∈ Z, m i ≠ 0 := by
  simp_rw [← MvPolynomial.mem_ideal_span_X_image]
  constructor
  · intro hc x
    refine Submodule.smul_induction_on hc (fun r hr v _ => ?_) fun u v hu hv => ?_
    · exact Ideal.mul_mem_right _ _ hr
    · exact Ideal.add_mem _ hu hv
  · intro hc
    rw [← c.sum_single]
    refine Submodule.sum_mem _ fun x _ => ?_
    have h := Submodule.smul_mem_smul (hc x) (Submodule.mem_top (R := MvPolynomial (Fin n) k)
      (x := Finsupp.single x (1 : MvPolynomial (Fin n) k)))
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h

/-- **Grid homology is the homology of the associated graded object**, also where variables are set
to zero.  Let `N` be the multiples of the variables `U_i` of the columns `i` in `Z` in the grid
complex.  Exactly one endomorphism `D` of the quotient by `N` lowers the Maslov grading by one,
keeps the Alexander multi-grading, and differs from the differential by elements of lower levels of
the Alexander filtration.  So `D` is the differential of the associated graded object of the
quotient.  Grid homology is its homology in one bidegree. -/
theorem exists_gridHomology_linearEquiv {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (Z : Finset (Fin n))
    {N : Submodule (MvPolynomial (Fin n) k) (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)}
    (hN : N = (Ideal.span (MvPolynomial.X '' Z) : Ideal (MvPolynomial (Fin n) k)) • ⊤) :
    ∃ D : (_ ⧸ N) →ₗ[MvPolynomial (Fin n) k] (_ ⧸ N),
      (∀ D' : (_ ⧸ N) →ₗ[MvPolynomial (Fin n) k] (_ ⧸ N),
        (∀ d s, ∀ c ∈ (G.bigradedPiece k (d + 1) s).map (N.mkQ.restrictScalars k),
          D' c ∈ (G.bigradedPiece k d s).map (N.mkQ.restrictScalars k)) ∧
        (∀ s, ∀ c ∈ G.alexanderFiltration k s, N.mkQ (G.gridDifferential k S c) - D' (N.mkQ c) ∈
          (⨆ i, G.alexanderFiltration k (s - Pi.single i 1)).map N.mkQ) ↔ D' = D) ∧
      ∀ d s, Nonempty (G.gridHomology k S Z d s ≃ₗ[k] cyclesModBoundaries (D.restrictScalars k)
        ((G.bigradedPiece k d s).map (N.mkQ.restrictScalars k))
        ((G.bigradedPiece k (d + 1) s).map (N.mkQ.restrictScalars k))) := by
  have hN' : ∀ {c}, c ∈ N ↔ ∀ x, ∀ m ∈ (c x).support, ∃ i ∈ Z, m i ≠ 0 := fun {c} => by
    rw [hN, mem_span_X_smul_top_iff]
    rfl
  have hle : N ≤ N.comap (G.gradedDifferential k S) := by
    rw [hN]
    exact Submodule.smul_top_le_comap_smul_top _ _
  have key : ∀ {d s}, ∀ u ∈ G.bigradedPiece k d s,
      ∀ v ∈ ⨆ i, G.alexanderFiltration k (s - Pi.single i 1), u - v ∈ N → u ∈ N := by
    intro d s u hu v hv h
    refine hN'.2 fun x m hm => ?_
    by_contra h0
    have h1 : (u x).coeff m = (v x).coeff m := by
      by_contra h1
      refine h0 (hN'.1 h x m (MvPolynomial.mem_support_iff.2 ?_))
      rw [Finsupp.sub_apply, MvPolynomial.coeff_sub]
      exact sub_ne_zero.2 h1
    obtain ⟨i, hi⟩ := G.exists_le_of_mem_iSup_alexanderFiltration k hv x m
      (MvPolynomial.mem_support_iff.2 (h1 ▸ MvPolynomial.mem_support_iff.1 hm))
    have h2 : G.alexander x i - ∑ j ∈ G.columns i, (m j : ℚ) = s i :=
      congrFun (congrArg Prod.snd (G.generatorDegree_eq_of_mem_bigradedPiece k hu x m hm)) i
    linarith
  rw [G.gridDifferential_eq k S hS]
  refine ⟨N.mapQ N (G.gradedDifferential k S) hle, fun D => ⟨fun h => ?_, ?_⟩, fun d s => ?_⟩
  · refine Submodule.linearMap_qext N (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_)
    have hx : (Finsupp.single x 1 : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ∈
        G.bigradedPiece k (G.maslov x - 1 + 1) (G.alexander x) :=
      Submodule.subset_span ⟨x, 0, by simp [generatorDegree], by simp⟩
    have hxF : (Finsupp.single x 1 : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ∈
        G.alexanderFiltration k (G.alexander x) :=
      Submodule.subset_span ⟨x, 0, by simp, by simp⟩
    obtain ⟨p, hp, hpD⟩ := h.1 _ _ _ (Submodule.mem_map_of_mem hx)
    obtain ⟨q, hq, hqD⟩ := h.2 _ _ hxF
    have h0 := key _ (sub_mem hp (G.gradedDifferential_mem_bigradedPiece k S hx)) _
      (sub_mem (G.differential_sub_gradedDifferential_mem k S hxF) hq)
        ((Submodule.Quotient.mk_eq_zero N).1 ?_)
    · exact hpD.symm.trans ((Submodule.Quotient.eq N).2 h0)
    · change N.mkQ p = D (N.mkQ _) at hpD
      change N.mkQ _ = 0
      simp only [map_sub, hpD, hqD]
      abel
  · rintro rfl
    refine ⟨?_, fun s c hc => ?_⟩
    · rintro d s _ ⟨c, hc, rfl⟩
      exact ⟨_, G.gradedDifferential_mem_bigradedPiece k S hc, rfl⟩
    · exact ⟨_, G.differential_sub_gradedDifferential_mem k S hc, rfl⟩
  · have hcoeff : ∀ v x m, (monomialEquiv n k v x).coeff m = v (x, fun i => m i) := by
      intro v x m
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw => simp [hv, hw]
      | single g a =>
        obtain ⟨y, m'⟩ := g
        rw [monomialEquiv_single, Finsupp.single_apply, Finsupp.single_apply]
        by_cases h : y = x <;>
          simp [h, MvPolynomial.coeff_monomial, Finsupp.ext_iff, funext_iff]
    have hT : ∀ v, monomialEquiv n k v ∈ N ↔ v ∈ Finsupp.supported k k
        {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∃ i ∈ Z, g.2 i ≠ 0} := by
      intro v
      rw [hN']
      constructor
      · intro h g hg
        refine h g.1 (Finsupp.equivFunOnFinite.symm g.2) (MvPolynomial.mem_support_iff.2 ?_)
        rw [hcoeff]
        exact Finsupp.mem_support_iff.1 hg
      · intro h x m hm
        refine h (a := (x, fun i => m i)) (Finsupp.mem_support_iff.2 ?_)
        rw [← hcoeff]
        exact MvPolynomial.mem_support_iff.1 hm
    let f := Submodule.liftQ (Finsupp.supported k k
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∃ i ∈ Z, g.2 i ≠ 0})
      (N.mkQ.restrictScalars k ∘ₗ (monomialEquiv n k).toLinearMap)
      fun v hv => (Submodule.Quotient.mk_eq_zero N).2 ((hT v).2 hv)
    have hfm : f ∘ₗ Submodule.mkQ _ = N.mkQ.restrictScalars k ∘ₗ (monomialEquiv n k).toLinearMap :=
      Submodule.liftQ_mkQ _ _ _
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨v⟩ hv
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((hT v).1 ((Submodule.Quotient.mk_eq_zero N).1 hv))
    have hc : ∀ v, N.mapQ N (G.gradedDifferential k S) hle (f v) = f (Submodule.mapQ _ _
        (G.blockedBoundary k S ∅) (G.supported_variable_le_comap k S Z ∅) v) := by
      rintro ⟨v⟩
      exact congrArg N.mkQ (G.monomialEquiv_blockedBoundary k S v).symm
    have hm : ∀ d, ((G.gradedPiece k ∅ d s).map (Submodule.mkQ _)).map f =
        (G.bigradedPiece k d s).map (N.mkQ.restrictScalars k) := fun d => by
      rw [← Submodule.map_comp, hfm, Submodule.map_comp, map_monomialEquiv_gradedPiece]
    obtain ⟨e⟩ := G.nonempty_blockedHomology_linearEquiv_mapQ k S Z d s
    obtain ⟨e'⟩ := nonempty_cyclesModBoundaries_map_equiv _
      ((N.mapQ N (G.gradedDifferential k S) hle).restrictScalars k) f hf hc
        ((G.gradedPiece k ∅ d s).map (Submodule.mkQ _))
          ((G.gradedPiece k ∅ (d + 1) s).map (Submodule.mkQ _))
    rw [hm, hm] at e'
    rw [G.gridHomology_eq k S Z hS]
    exact ⟨e.trans e'⟩

end Grid.Diagram
