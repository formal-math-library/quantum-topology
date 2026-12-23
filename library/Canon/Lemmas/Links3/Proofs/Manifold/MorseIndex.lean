import Canon.Bridge.Proofs.Morse.HalfRate
import Canon.Lemmas.Bordism.Torus.SymmetricFormSigns
import Canon.Lemmas.Links3.MorseLemma
import Canon.Lemmas.Manifold.FiniteSetChart
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Morse index of a critical point

`Canon.HasMorseIndex n f p i` asks for a smooth chart centred at `p` in which `f` is its value there
minus `i` squares plus `n - i` squares; `Manifold.morseIndexB` is the number of negative eigenvalues
of the Hessian.  By the Morse lemma the first says that `f` is smooth near `p`, with a
non-degenerate critical point at `p` of index `i` in the second sense.

## Main results

* `hasMorseIndex_iff`: the two notions agree.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Published3.Links.MorseIndex

variable {n : ℕ}

/-- Signs can be put in order: the negative ones first. -/
theorem exists_perm_morseSign {w : Fin n → ℝ} (hw : ∀ l, w l = 1 ∨ w l = -1) :
    ∃ σ : Equiv.Perm (Fin n), ∃ i ≤ n, ∀ l, w (σ l) = Canon.morseSign i l := by
  classical
  have hm : Monotone (w ∘ Tuple.sort w) := Tuple.monotone_sort w
  have hex : ∃ k, n ≤ k ∨ ∃ h : k < n, w (Tuple.sort w ⟨k, h⟩) = 1 := ⟨n, Or.inl le_rfl⟩
  refine ⟨Tuple.sort w, Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun l => ?_⟩
  rcases lt_or_ge (l : ℕ) (Nat.find hex) with hl | hl
  · rw [Canon.morseSign, if_pos hl]
    exact (hw _).resolve_left fun h => Nat.find_min hex hl (Or.inr ⟨l.2, h⟩)
  · rw [Canon.morseSign, if_neg hl.not_gt]
    obtain ⟨h, h1⟩ := (Nat.find_spec hex).resolve_left (hl.trans_lt l.2).not_ge
    refine (hw _).resolve_right fun h2 => ?_
    have h3 : w (Tuple.sort w ⟨Nat.find hex, h⟩) ≤ w (Tuple.sort w l) := hm (Fin.le_def.2 hl)
    rw [h1, h2] at h3
    norm_num at h3

/-- Half of a non-degenerate symmetric bilinear form is, in linear coordinates, a sum of squares of
which the first have the sign `-1` and the others the sign `1`. -/
theorem exists_equiv_morseSign {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hs : ∀ a b, H a b = H b a) (hn : ∀ u, u ≠ 0 → ∃ v, H u v ≠ 0) :
    ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∃ i ≤ n,
      ∀ u, 1 / 2 * H u u = ∑ l, Canon.morseSign i l * B u l ^ 2 := by
  obtain ⟨A, w, hw, hA⟩ := HigherBord.exists_equiv_apply_eq_sum H hs <|
    (injective_iff_map_eq_zero H).2 fun u hu => by
      by_contra h0
      obtain ⟨v, hv⟩ := hn u h0
      exact hv (by rw [hu]; rfl)
  obtain ⟨σ, i, hi, hσ⟩ := exists_perm_morseSign hw
  refine ⟨A.symm.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv, i,
    hi, fun u => ?_⟩
  have h := hA (A.symm u)
  rw [A.apply_symm_apply, ← Equiv.sum_comp σ] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hσ]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M}

/-- **The Morse lemma on a manifold.** -/
theorem exists_hasMorseIndex (hf : ∀ᶠ x in 𝓝 p, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hp : Manifold.IsNondegenerateCriticalPointB (𝓡 n) f p) : ∃ i, Canon.HasMorseIndex n f p i := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) p
  let g : EuclideanSpace ℝ (Fin n) → ℝ := f ∘ c.symm
  have hcp : c p ∈ c.target := c.map_source (mem_chart_source _ p)
  have hg : ∀ᶠ y in 𝓝 (c p), ContDiffAt ℝ ∞ g y := by
    have hc : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
      simpa only [c.left_inv (mem_chart_source _ p)] using (c.continuousAt_symm hcp).tendsto
    filter_upwards [hc hf, c.open_target.mem_nhds hcp] with y hy hyt
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp y hy (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := ∞) p) hyt))
  obtain ⟨hg1, hg2⟩ := (Manifold.isNondegenerateCriticalPoint_iff_of_eventuallyEq
    BoundarylessManifold.isInteriorPoint (hg.self_of_nhds.of_le (by norm_cast)) .rfl).1 hp
  obtain ⟨ψ, hψp, hψ0, hψs, hψt, hψ⟩ := MorseLemma.exists_chart hg hg1 hg2
  have hs : IsSymmSndFDerivAt ℝ g (c p) := hg.self_of_nhds.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)
  obtain ⟨B, i, hi, hB⟩ := exists_equiv_morseSign (fun a b => hs.eq a b) hg2
  let χ := c ≫ₕ (ψ ≫ₕ B.toHomeomorph.toOpenPartialHomeomorph)
  refine ⟨i, hi, χ, ?_, ?_, ?_, fun x hx => ?_⟩
  · refine StructureGroupoid.trans_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := ∞) p) ?_
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨(B.contDiff.comp_contDiffOn hψs).mono fun y hy => hy.1.1,
      (hψt.comp B.symm.contDiff.contDiffOn fun y hy => hy).mono fun y hy => hy.1.2⟩
  · exact ⟨mem_chart_source _ p, hψp, mem_univ _⟩
  · exact (congrArg B hψ0).trans (map_zero B)
  · have h := hψ (c x) hx.2.1
    rw [hB, show g (c x) = f x from congrArg f (c.left_inv hx.1),
      show g (c p) = f p from congrArg f (c.left_inv (mem_chart_source _ p))] at h
    exact h

/-- A function has the Morse index `i` at `p` in the sense of `Canon.HasMorseIndex` exactly when it
is smooth near `p` and has there a non-degenerate critical point, of index `i` in the sense of
`Manifold.morseIndexB`. -/
theorem hasMorseIndex_iff (i : ℕ) : Canon.HasMorseIndex n f p i ↔
    (∀ᶠ x in 𝓝 p, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) ∧
      Manifold.IsNondegenerateCriticalPointB (𝓡 n) f p ∧ Manifold.morseIndexB (𝓡 n) f p = i := by
  constructor
  · rintro ⟨hi, χ, hχ⟩
    have hi' := Manifold.morseIndexB_eq_of_isMorseChart hi hχ
    obtain ⟨hmem, hp, h0, hf⟩ := hχ
    let w : Fin n → ℝ := fun l => Canon.morseSign i l
    have hw : ∀ l, w l ≠ 0 := fun l => by
      rcases Canon.morseSign_eq_or i l with h | h <;> simp [w, h]
    let q := Export.Manifold.DiagQuadratic.quad w
    have hq : ContDiff ℝ ∞ fun y => f p + q y :=
      contDiff_const.add (Export.Manifold.DiagQuadratic.contDiff_quad w)
    have hfq : ∀ x ∈ χ.source, f x = f p + q (χ x) := fun x hx => by
      simp [q, w, hf x hx, Export.Manifold.DiagQuadratic.quad_apply]
    have hd := Manifold.isLocalDiffeomorphAt_chart hmem hp
    have hnd := Export.Manifold.DiagQuadratic.isNondegenerateCriticalPointB_quad w hw
    rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv] at hnd
    refine ⟨?_, ?_, hi'⟩
    · filter_upwards [χ.open_source.mem_nhds hp] with x hx
      refine ((hq.contMDiff.contMDiffAt (x := χ x)).comp x
        (contMDiffAt_of_mem_maximalAtlas hmem hx)).congr_of_eventuallyEq ?_
      filter_upwards [χ.open_source.mem_nhds hx] with y hy
      exact hfq y hy
    · refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp
        (g := fun y => f p + q y) (ι := χ) BoundarylessManifold.isInteriorPoint
        (hd.contMDiffAt.of_le (by norm_cast))
        (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
        (hq.contDiffAt.of_le (by norm_cast)) ?_ ?_ ?_
      · rw [h0, fderiv_const_add]
        exact hnd.1.2
      · rw [show fderiv ℝ (fun y => f p + q y) = fderiv ℝ q from
          funext fun y => fderiv_const_add (f p), h0]
        exact hnd.2
      · filter_upwards [χ.open_source.mem_nhds hp] with x hx
        exact hfq x hx
  · rintro ⟨hf, hp, rfl⟩
    obtain ⟨j, hj, χ, hχ⟩ := exists_hasMorseIndex hf hp
    rw [Manifold.morseIndexB_eq_of_isMorseChart hj hχ]
    exact ⟨hj, χ, hχ⟩

end Published3.Links.MorseIndex
