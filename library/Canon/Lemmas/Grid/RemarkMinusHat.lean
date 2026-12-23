/-
The minus and hat grid homology do not depend on the marked columns of the components.
-/
import Canon.Lemmas.Grid.MinusHatEquiv
import Canon.Lemmas.Grid.SignedVariableHomotopy
import Canon.Lemmas.Homology.HomotopicQuotient

/-!
# Another marked column on the same component

Let `G` be a grid diagram, `k` a commutative ring and `S` signs that can serve over `k`.  The hat
version of grid homology sets to zero the variable of one marked column on every component of
the link.  By Lemma 2.11 of Manolescu, Ozsváth, Szabó and Thurston with the signs of their
Section 4, the variables of two columns `a` and `b` of one component are homotopic on the
associated graded complex in which the variables of a set `Z` of other columns are set to zero
(`Grid.Diagram.signedCountOp_homotopy_sum`).  Hence setting `U_a` or `U_b` to zero gives the
same homology (`SubquotientHomology.swapEquiv`), and, one component at a time, the hat homology
does not depend on the marked columns.  The minus homology is not changed at all, and the
polynomial ring in the components acts on it in the same way through either marking.

## Main results

* `Grid.Diagram.nonempty_blockedHomology_insert_equiv_insert`: the homology with the variables
  of `insert a Z` set to zero is that with the variables of `insert b Z` set to zero, for two
  columns `a`, `b` outside `Z` on one component.
* `Grid.Diagram.nonempty_blockedHomology_image_equiv_image`: two markings with one column on
  each of several components, on the same components, give the same homology.
* `Grid.Diagram.minusHatEquiv_of_comp_eq`: re-marking gives the same minus and hat homology.
-/

open MonomialGenerators SubquotientHomology

namespace Grid

namespace Diagram

variable {n l : ℕ} (G : Diagram n) (k : Type*) [CommRing k] {S : EmptyRectB n → ℤˣ}

/-- **The homotopy between two variables of one component, with some variables set to zero.**
For signs that can serve over `k` and two columns `a`, `b` of one component outside the set `Z`
of the variables set to zero, the multiplications by `U_a` and by `U_b` are homotopic on the
associated graded complex, by a homotopy that lowers the Maslov grading by one and the Alexander
grading of that component by one. -/
theorem exists_homotopy_blockedBoundary_sub (hS : IsSignFunction k S) (Z : Finset (Fin n))
    {a b : Fin n} (ha : a ∉ Z) (hb : b ∉ Z) (hcomp : G.comp a = G.comp b) :
    ∃ H : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      G.blockedBoundary k S Z ∘ₗ H + H ∘ₗ G.blockedBoundary k S Z =
          mulVar k (Equiv.Perm (Fin n)) a - mulVar k (Equiv.Perm (Fin n)) b ∧
        ∀ g, ∀ c ∈ piece k G.generatorDegree Z g,
          H c ∈ piece k G.generatorDegree Z (g + (-1, -Pi.single (G.comp a) 1)) := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 hcomp).exists_nat_pow_eq
  refine ⟨∑ s ∈ Finset.range t, G.signedCountOp k S Z (Pi.single ((G.next ^ (s + 1)) a) 1),
    ?_, ?_⟩
  · rw [blockedBoundary_eq_signedCountOp, signedCountOp_homotopy_sum G hS, ht]
    unfold blockedMulVar
    rw [if_neg ha, if_neg hb]
  · intro g c hc
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    have h1 := G.signedCountOp_mem_piece S Z (Pi.single ((G.next ^ (s + 1)) a) 1) g c hc
    rwa [sum_columns_single, comp_pow_next] at h1

/-- **Setting the variable of another column of the same component to zero.**  For signs that
can serve over `k` and two columns `a`, `b` of one component outside `Z`, the homology with the
variables of `insert a Z` set to zero and the homology with the variables of `insert b Z` set
to zero are linearly equivalent in every bidegree. -/
theorem nonempty_blockedHomology_insert_equiv_insert (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) {a b : Fin n} (ha : a ∉ Z) (hb : b ∉ Z) (hcomp : G.comp a = G.comp b)
    (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.blockedHomology k S (insert a Z) d s ≃ₗ[k]
      G.blockedHomology k S (insert b Z) d s) := by
  obtain ⟨H, hH, hHdeg⟩ := G.exists_homotopy_blockedBoundary_sub k hS Z ha hb hcomp
  have hHdeg' : ∀ g, ∀ c ∈ piece k G.generatorDegree Z g,
      H c ∈ piece k G.generatorDegree Z
        (g + (((-2, -Pi.single (G.comp a) 1) : ℤ × (G.Component → ℚ)) - (-1, 0))) := by
    intro g c hc
    have h1 := hHdeg g c hc
    have h2 : ((-2, -Pi.single (G.comp a) 1) : ℤ × (G.Component → ℚ)) - (-1, 0) =
        (-1, -Pi.single (G.comp a) 1) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp
    rwa [h2]
  have hU : ∀ j, mulVar k (Equiv.Perm (Fin n)) j ∘ₗ G.blockedBoundary k S Z =
      G.blockedBoundary k S Z ∘ₗ mulVar k (Equiv.Perm (Fin n)) j := fun j => by
    rw [blockedBoundary_eq_signedCountOp]
    exact G.mulVar_comp_signedCountOp S Z 0 j
  have hπ : ∀ j, killVar k (Equiv.Perm (Fin n)) j ∘ₗ G.blockedBoundary k S Z =
      G.blockedBoundary k S (insert j Z) ∘ₗ killVar k (Equiv.Perm (Fin n)) j := fun j => by
    rw [blockedBoundary_eq_signedCountOp, blockedBoundary_eq_signedCountOp]
    exact G.killVar_comp_signedCountOp S Z 0 j
  obtain ⟨e⟩ := nonempty_pieceHomology_insert_equiv_insert (k := k) (deg := G.generatorDegree)
    (fun p => G.generatorDegree_add_single a p)
    (fun p => by rw [hcomp]; exact G.generatorDegree_add_single b p)
    (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction k hS Z) (hU a) (hU b) hH
    (hπ a) (hπ b) (G.blockedBoundary_mem_piece k S Z) hHdeg' (d, s)
  obtain ⟨e₁⟩ := G.nonempty_blockedHomology_equiv_pieceHomology k S (insert a Z) d s
  obtain ⟨e₂⟩ := G.nonempty_blockedHomology_equiv_pieceHomology k S (insert b Z) d s
  exact ⟨(e₁.trans e).trans e₂.symm⟩

/-- **The homology with one variable of each of several components set to zero does not depend
on the columns chosen.**  For signs that can serve over `k`, let `m` and `m₂` choose columns of
the grid, those of `m` on different components and the columns `m i`, `m₂ i` on the same
component for every `i`.  Then the homology with the variables of the columns `m i` set to zero
and the homology with the variables of the columns `m₂ i` set to zero are linearly equivalent in
every bidegree. -/
theorem nonempty_blockedHomology_image_equiv_image (hS : IsSignFunction k S) {κ : Type*}
    [Fintype κ] [DecidableEq κ] {m m₂ : κ → Fin n} (hm : Function.Injective (G.comp ∘ m))
    (hmm : ∀ i, G.comp (m i) = G.comp (m₂ i)) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.blockedHomology k S (Finset.univ.image m) d s ≃ₗ[k]
      G.blockedHomology k S (Finset.univ.image m₂) d s) := by
  have himage : ∀ (f : κ → Fin n) (i₀ : κ),
      Finset.univ.image f = insert (f i₀) ((Finset.univ.erase i₀).image f) := fun f i₀ => by
    rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ i₀)]
  have key : ∀ T : Finset κ, Nonempty (G.blockedHomology k S (Finset.univ.image m) d s ≃ₗ[k]
      G.blockedHomology k S (Finset.univ.image (T.piecewise m₂ m)) d s) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty]
      exact ⟨LinearEquiv.refl k _⟩
    | insert i₀ T hi₀ ih =>
      obtain ⟨e₁⟩ := ih
      have hcompf : ∀ i, G.comp (T.piecewise m₂ m i) = G.comp (m i) := fun i => by
        by_cases hi : i ∈ T
        · rw [Finset.piecewise_eq_of_mem _ _ _ hi, hmm]
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      have hnot : ∀ c : Fin n, G.comp c = G.comp (m i₀) →
          c ∉ (Finset.univ.erase i₀).image (T.piecewise m₂ m) := by
        intro c hc hmem
        obtain ⟨i, hi, hfi⟩ := Finset.mem_image.1 hmem
        have h1 : G.comp (m i) = G.comp (m i₀) := by rw [← hcompf i, hfi, hc]
        exact (Finset.mem_erase.1 hi).1 (hm h1)
      have h1 : Finset.univ.image (T.piecewise m₂ m) =
          insert (m i₀) ((Finset.univ.erase i₀).image (T.piecewise m₂ m)) := by
        rw [himage (T.piecewise m₂ m) i₀, Finset.piecewise_eq_of_notMem _ _ _ hi₀]
      have h2 : Finset.univ.image ((insert i₀ T).piecewise m₂ m) =
          insert (m₂ i₀) ((Finset.univ.erase i₀).image (T.piecewise m₂ m)) := by
        rw [himage ((insert i₀ T).piecewise m₂ m) i₀,
          Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self i₀ T)]
        congr 1
        refine Finset.image_congr fun i hi => ?_
        exact Finset.piecewise_insert_of_ne _ _ _ (Finset.mem_erase.1 hi).1
      obtain ⟨e₂⟩ := G.nonempty_blockedHomology_insert_equiv_insert k hS
        ((Finset.univ.erase i₀).image (T.piecewise m₂ m)) (hnot (m i₀) rfl)
        (hnot (m₂ i₀) (hmm i₀).symm) (hmm i₀) d s
      rw [h1] at e₁
      rw [h2]
      exact ⟨e₁.trans e₂⟩
  have h := key Finset.univ
  rwa [Finset.piecewise_univ] at h

variable {k}

/-- **Re-marking.**  Two markings of one diagram whose marked columns lie on the same
components give the same minus and hat homology. -/
theorem minusHatEquiv_of_comp_eq (G : Diagram n) {m m₂ : Fin l → Fin n}
    (hm : Function.Injective (G.comp ∘ m)) (hmm : ∀ i, G.comp (m i) = G.comp (m₂ i))
    (e : G.Component ≃ Fin l) {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    G.MinusHatEquiv k G m m₂ e e S S := by
  refine ⟨⟨AddEquiv.refl _, fun p h => ?_, fun d s => ?_⟩, fun d s => ?_⟩
  · exact G.rename_smul_eq_rename_smul k hS m m₂ hmm p h
  · ext x
    simp
  · obtain ⟨f⟩ := G.nonempty_blockedHomology_image_equiv_image k hS hm hmm d fun c => s (e c)
    rw [G.gridHomology_eq k S _ hS, G.gridHomology_eq k S _ hS]
    exact ⟨f.toAddEquiv⟩

end Diagram

end Grid
