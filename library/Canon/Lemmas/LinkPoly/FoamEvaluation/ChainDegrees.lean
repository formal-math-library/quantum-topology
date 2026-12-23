/-
The degrees of chains read off a homogeneous basis.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal

/-!
# Degrees of chains in a homogeneous basis

The chains in one homological degree are a graded module over the symmetric polynomials with the
variables in degree two.  So in a basis of homogeneous chains a chain has degree `j` exactly when
every monomial of its coordinates has the degree that takes the basis element to `j`.

* `GlFoam.DrawnDiagram.mem_chainPart_iff_repr`: the criterion.
* `GlFoam.DrawnDiagram.mem_chainPart_of_repr`: conversely, such a basis is homogeneous.
-/

set_option maxSynthPendingDepth 3

namespace GlFoam.DrawnDiagram

variable (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
open MvPolynomial in
/-- In a basis of homogeneous chains a chain has degree `j` exactly when every monomial of its
coordinates has the degree that takes the basis element to `j`, the variables having degree
two. -/
theorem mem_chainPart_iff_repr {i : ℤ} {n : ℕ}
    (b : Module.Basis (Fin n) (SymPoly N k) (D.Chain N k i)) (deg : Fin n → ℤ)
    (hb : ∀ l, b l ∈ D.chainPart N k i (deg l)) (j : ℤ) (x : D.Chain N k i) :
    x ∈ D.chainPart N k i j ↔
      ∀ l, ∀ m ∈ (b.repr x l).1.support, deg l + 2 * (m.degree : ℤ) = j := by
  classical
  have hsmul : ∀ (p : SymPoly N k) (e : ℕ), p.1.IsHomogeneous e → ∀ l,
      p • b l ∈ D.chainPart N k i (deg l + 2 * (e : ℤ)) := by
    intro p e hp l r hr
    have h := StateSpace.smul_mem_part N k hp (hb l r hr)
    rwa [show deg l - D.stateShift N r.1 + 2 * (e : ℤ) =
      deg l + 2 * (e : ℤ) - D.stateShift N r.1 from sub_add_eq_add_sub _ _ _] at h
  constructor
  · intro hx l m hm
    let c := fun a => b.repr x a
    let ι := Σ a : Fin n, Fin ((c a).1.totalDegree + 1)
    let g : ι → SymPoly N k := fun u => symmetricComponent (u.2 : ℕ) (c u.1)
    let e : ι → ℤ := fun u => deg u.1 + 2 * ((u.2 : ℕ) : ℤ)
    have hg : ∀ u : ι, (g u).1.IsHomogeneous (u.2 : ℕ) := fun u =>
      homogeneousComponent_isHomogeneous _ _
    have hsum : x = ∑ u : ι, g u • b u.1 := by
      rw [Fintype.sum_sigma]
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun a _ => ?_
      show b.repr x a • b a = ∑ m, g ⟨a, m⟩ • b a
      rw [← Finset.sum_smul]
      congr 1
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact ((Fin.sum_univ_eq_sum_range
        (fun m => homogeneousComponent m (c a).1) _).trans (sum_homogeneousComponent _)).symm
    let y : ℤ → D.Chain N k i := fun t =>
      ∑ u ∈ Finset.univ.filter (fun u => e u = t), g u • b u.1
    have hz : ∀ t, y t - (if t = j then x else 0) ∈ D.chainPart N k i t := fun t => by
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun u hu => ?_) ?_
      · exact (Finset.mem_filter.1 hu).2 ▸ hsmul _ _ (hg u) u.1
      · split_ifs with h
        · exact h ▸ hx
        · exact Submodule.zero_mem _
    let s : Finset ℤ := insert j (Finset.univ.image e)
    have h0 : ∑ t ∈ s, (y t - if t = j then x else 0) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to
        (fun u _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ u))),
        Finset.sum_ite_eq' s j, if_pos (Finset.mem_insert_self j _), ← hsum, sub_self]
    have hy := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (D.iSupIndep_chainPart N k i) s
      (fun t => y t - if t = j then x else 0) (fun t _ => hz t) h0 j (Finset.mem_insert_self j _)
    rw [if_pos rfl, sub_eq_zero] at hy
    rw [← hy, map_sum, Finset.sum_apply', AddSubmonoidClass.coe_finsetSum] at hm
    obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.1 (support_sum hm)
    rw [LinearEquiv.map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply] at hmu
    split_ifs at hmu with h
    · rw [smul_eq_mul, mul_one] at hmu
      have h' := hg u (mem_support_iff.1 hmu)
      rw [show Finsupp.weight (1 : Fin N → ℕ) m = m.degree from
        (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).symm] at h'
      rw [← (Finset.mem_filter.1 hu).2]
      simp only [e, h]
      rw [h']
    · simp at hmu
  · intro h
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun l _ => ?_
    rcases eq_or_ne (b.repr x l).1 0 with hl | hl
    · rw [show b.repr x l = 0 from Subtype.ext hl, zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨m₀, hm₀⟩ := support_nonempty.2 hl
      have hp : (b.repr x l).1.IsHomogeneous m₀.degree := fun m hm => by
        rw [show Finsupp.weight (1 : Fin N → ℕ) m = m.degree from
          (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).symm]
        have := h l m (mem_support_iff.2 hm)
        have := h l m₀ hm₀
        omega
      exact h l m₀ hm₀ ▸ hsmul _ _ hp l

/-- A basis in which the degrees of chains are read off the coordinates is homogeneous. -/
theorem mem_chainPart_of_repr {i : ℤ} {n : ℕ}
    (b : Module.Basis (Fin n) (SymPoly N k) (D.Chain N k i)) (deg : Fin n → ℤ)
    (hb : ∀ (j : ℤ) (x : D.Chain N k i), x ∈ D.chainPart N k i j ↔
      ∀ l, ∀ m ∈ (b.repr x l).1.support, deg l + 2 * (m.degree : ℤ) = j) (l : Fin n) :
    b l ∈ D.chainPart N k i (deg l) := by
  classical
  refine (hb _ _).2 fun a m hm => ?_
  rw [b.repr_self, Finsupp.single_apply] at hm
  split_ifs at hm with h
  · subst h
    simp only [OneMemClass.coe_one, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    split_ifs at hm with h₀
    · simp [← h₀]
    · exact absurd rfl hm
  · simp at hm

end GlFoam.DrawnDiagram
