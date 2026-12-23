/-
Invariance of the minus and hat grid homology under a commutation of two adjacent columns.
-/
import Canon.Lemmas.Grid.CommutationDegree
import Canon.Lemmas.Grid.CommutationSignedMaps
import Canon.Lemmas.Grid.MinusHatEquivCore
import Canon.Lemmas.Grid.SymmetryMinusHat

/-!
# Commutations of columns and the minus and hat homology

If the grid diagram `G'` arises from `G` by a commutation of two adjacent columns, the two
diagrams, marked compatibly, have the same minus and hat homology
(`Grid.Diagram.minusHatEquiv_of_swap`).

The two circles exchanged by the commutation meet in two points, at the bottoms of two rows that
separate the decorations of the two columns.  The signed count of the pentagons through the first
point is a map from the complex of `G` to that of `G'` which anticommutes with the differentials,
commutes with the variables and preserves the bidegrees
(`Grid.Diagram.commPent_mem_gradedPiece`); the pentagons through the second point give a map
back, and the two composites are homotopic to the identity through the counts of hexagons.
-/

namespace Grid

namespace Diagram

open MonomialGenerators

variable {n l : ℕ} {k : Type*} [CommRing k] {G G' : Diagram n} {i j : Fin n}

/-- **The signed pentagon map preserves the bidegrees.**  Let `t` be a function on the
components of `G` and `t'` the matching function on the components of the commuted diagram `G'`.
The signed pentagon map carries the generators of `G` of Maslov grading `d` and Alexander
multi-grading `t` into the span of the generators of `G'` of Maslov grading `d` and Alexander
multi-grading `t'`. -/
theorem commPent_mem_gradedPiece (hij : (i : ℕ) + 1 = j) (hO : G'.O = G.O * Equiv.swap i j)
    (hX : G'.X = G.X * Equiv.swap i j) {ra rb : Fin n} (hOj : InArc ra rb (G.O j))
    (hXj : InArc ra rb (G.X j)) (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i))
    (S : EmptyRectB n → ℤˣ) (d : ℤ) (t : G.Component → ℚ) (t' : G'.Component → ℚ)
    (ht : ∀ c, t' (G'.comp (Equiv.swap i j c)) = t (G.comp c))
    {c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k} (hc : c ∈ G.gradedPiece k ∅ d t) :
    G.commPent k S Finset.univ i j ra c ∈ G'.gradedPiece k ∅ d t' := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun g hg => ?_
  have hg' := hc (Finset.mem_coe.2 hg)
  obtain ⟨x, m⟩ := g
  rw [← mul_one (c (x, m)), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [commPent_single]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hsrc : r.src = x := (Finset.mem_filter.1 hr).2
  split_ifs with hcond
  · refine Finsupp.single_mem_supported _ _
      ⟨fun a ha => absurd ha (Finset.notMem_empty a), ?_⟩
    exact generatorDegree_pentChain_of_forall_comp hij G G' hO hX hOj hXj hOi hXi r hcond.1
      (fun c => hcond.2 c (Finset.mem_univ c)) m d t t' ht (hsrc ▸ hg'.2)
  · exact zero_mem _

/-- **Commutation of two adjacent columns** `i` and `j = i + 1`: the column `c` of `G` is the
column `Equiv.swap i j c` of `G'`, and with the markings and the numberings of the components
matched accordingly the two diagrams have the same minus and hat homology. -/
theorem minusHatEquiv_of_swap (hij : (i : ℕ) + 1 = j)
    (harc : OnOneArc (G.O i) (G.X i) (G.O j) (G.X j))
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j)
    {m : Fin l → Fin n} (hm : Function.Injective m)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (Equiv.swap i j c)) = e (G.comp c))
    {S S' : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.MinusHatEquiv k G' m (Equiv.swap i j ∘ m) e e' S S' := by
  obtain ⟨ra, rb, hab, hOj, hXj, hOi, hXi⟩ := harc.exists_cut
  have hone : (((1 : ℤˣ) : ℤ) : k) = 1 := by rw [Units.val_one, Int.cast_one]
  have hneg : (((-1 : ℤˣ) : ℤ) : k) = -1 := by
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  have hd : G.blockedBoundary k S ∅ = G.rectOp k S Finset.univ :=
    G.blockedBoundary_empty_eq_rectOp S
  have hd' : G'.blockedBoundary k S ∅ =
      G'.rectOp k S (Finset.univ.map (Equiv.swap i j).toEmbedding) := by
    rw [Finset.map_univ_equiv]
    exact G'.blockedBoundary_empty_eq_rectOp S
  have h1 : G.MinusHatEquiv k G' m (Equiv.swap i j ∘ m) e e' S S := by
    refine minusHatEquiv_of_homotopyEquiv hm ((Equiv.swap i j).injective.comp hm) e e' hS hS
      (G.commPent k S Finset.univ i j ra) (G.commPent' k S Finset.univ i j rb)
      (G.hexOp k S Finset.univ i j ra rb)
      (G'.hexOp k S (Finset.univ.map (Equiv.swap i j).toEmbedding) i j rb ra) (-1) ?_ ?_
      (fun a => ?_) (fun d s c hc => ?_) 1 1 ?_ ?_
    · refine LinearMap.ext fun v => ?_
      have h := LinearMap.congr_fun
        (rectOp_comp_commPent (B := Finset.univ) hS hij hO hX ra) v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hneg, neg_smul,
        one_smul, hd, hd']
      exact eq_neg_of_add_eq_zero_right h
    · refine LinearMap.ext fun v => ?_
      have h := LinearMap.congr_fun
        (rectOp_comp_commPent' (B := Finset.univ) hS hij hO hX rb) v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hneg, neg_smul,
        one_smul, hd, hd']
      exact eq_neg_of_add_eq_zero_right h
    · have h := commPent_comp_mulVar (G := G) (k := k) (i := i) (j := j) S Finset.univ ra
        (Equiv.swap i j (m a))
      rwa [Equiv.swap_apply_self] at h
    · exact commPent_mem_gradedPiece hij hO hX hOj hXj hOi hXi S d _ _
        (fun c => congrArg s (hee' c)) hc
    · refine LinearMap.ext fun v => ?_
      have h := LinearMap.congr_fun
        (commPent'_comp_commPent (B := Finset.univ) hS hij hab hOj hXj hOi hXi) v
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hone, one_smul, h, hd]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
      abel
    · refine LinearMap.ext fun v => ?_
      have h := LinearMap.congr_fun
        (commPent_comp_commPent' (B := Finset.univ) hS hij hO hX hab hOj hXj hOi hXi) v
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hone, one_smul, h, hd']
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
      abel
  exact h1.trans (minusHatEquiv_of_isSignFunction G' _ e' hS hS')

end Diagram

end Grid
