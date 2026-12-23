import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Skein.LinkingSign
import Canon.Lemmas.Skein.Stack

/-!
# The linking sign of a disjoint union

The linking sign of a framed link of `ℝ³` is `-1` to the power of its total self-linking number, the
sum of the framings of its components and of twice the linking numbers of the pairs of components.
So it is multiplicative for disjoint unions.

## Main results

* `Published2.Links.SkeinSign.linkingSign_union`
-/

open scoped Manifold ContDiff

namespace Published2.Links.SkeinSign

open GaussLinking Skein

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The total linking integral of the union of two disjoint families of bands is the sum of those of
the two families, up to an even multiple of `4π`. -/
theorem exists_int_totalLinkingIntegral_append
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hd : Disjoint (bandSet b) (bandSet b')) :
    ∃ z : ℤ, totalLinkingIntegral (Fin.append b b') =
      totalLinkingIntegral b + totalLinkingIntegral b' + 8 * Real.pi * z := by
  have ha := hb.append hb' hd
  choose z hz using fun i j =>
    ha.exists_int_gaussLinking_edgeCurve (Fin.castAdd n' i) (Fin.natAdd n j)
  refine ⟨∑ i, ∑ j, z i j, ?_⟩
  have e (t : ℝ) (i : Fin n) :
      edgeCurve (Fin.append b b') (Fin.castAdd n' i) t = edgeCurve b i t := by
    funext s
    simp [edgeCurve]
  have e' (t : ℝ) (i : Fin n') :
      edgeCurve (Fin.append b b') (Fin.natAdd n i) t = edgeCurve b' i t := by
    funext s
    simp [edgeCurve]
  have h₀ (i : Fin n) (j : Fin n') : Fin.castAdd n' i ≠ Fin.natAdd n j := by
    simp [Fin.ext_iff]
    omega
  have hs (i : Fin n) (j : Fin n') :
      gaussLinking 1 (edgeCurve b' j 1) (edgeCurve b i (-1)) = 4 * Real.pi * z i j := by
    rw [← hz i j, ← e, ← e', gaussLinking_symm zero_le_one
      (ha.contDiff_edgeCurve_apply _ _ (by simp)) (ha.contDiff_edgeCurve_apply _ _ (by simp))
      fun s t => ha.edgeCurve_ne (by simp) (by simp) (.inl (h₀ i j).symm) s t]
    exact (ha.gaussLinking_edgeCurve_eq (h₀ i j) (by simp) (by simp)).trans
      (ha.gaussLinking_edgeCurve_eq (h₀ i j) (by simp) (by simp)).symm
  have hz' (i : Fin n) (j : Fin n') :
      gaussLinking 1 (edgeCurve b i 1) (edgeCurve b' j (-1)) = 4 * Real.pi * z i j := by
    rw [← hz i j, e, e']
  simp only [totalLinkingIntegral, Fin.sum_univ_add, e, e', Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n')) (t := Finset.univ (α := Fin n))]
  simp only [hs, hz']
  push_cast
  simp only [Finset.mul_sum]
  have h8 : ∑ i, ∑ j, 8 * Real.pi * (z i j : ℝ) =
      ∑ i, ∑ j, 4 * Real.pi * (z i j : ℝ) + ∑ i, ∑ j, 4 * Real.pi * (z i j : ℝ) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h8]
  ring

/-- **The linking sign is multiplicative** for disjoint unions. -/
theorem linkingSign_union
    {L L' L'' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hd : Disjoint (L : Set (EuclideanSpace ℝ (Fin 3))) L')
    (hL : (L'' : Set (EuclideanSpace ℝ (Fin 3))) = ↑L ∪ ↑L') :
    L''.linkingSign = L.linkingSign * L'.linkingSign := by
  obtain ⟨n, b, hb, h⟩ := L.exists_bands
  obtain ⟨n', b', hb', h'⟩ := L'.exists_bands
  replace h : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b := h
  replace h' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b' := h'
  rw [h, h'] at hd hL
  obtain ⟨x, hx⟩ := hb.exists_int_totalLinkingIntegral
  obtain ⟨y, hy⟩ := hb'.exists_int_totalLinkingIntegral
  obtain ⟨z, hz⟩ := exists_int_totalLinkingIntegral_append hb hb' hd
  have h'' := L''.selfLinking_eq (hb.append hb' hd) (hL.trans (bandSet_append b b').symm)
    (z := x + y + 2 * z) (by rw [hz, hx, hy]; push_cast; ring)
  rw [FramedLink.linkingSign, FramedLink.linkingSign, FramedLink.linkingSign, h'',
    L.selfLinking_eq hb h hx, L'.selfLinking_eq hb' h' hy]
  have key : ∀ x y z : ZMod 4, (-1 : ℤˣ) ^ (x + y + 2 * z).val = (-1) ^ x.val * (-1) ^ y.val := by
    decide
  rw [← key x y z]
  push_cast
  rfl

end Published2.Links.SkeinSign
