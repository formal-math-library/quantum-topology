/-
Closures of a sutured manifold have odd curves and are joined by moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Genera
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.JoinedMultiple
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# All closures of a sutured manifold are joined

Every closure of a balanced sutured manifold has a closed curve that crosses its surface an odd
number of times.  Two closures with such curves, which have the same class modulo two on the sutured
manifold, are joined by moves that keep the top summand of instanton homology.

## Main results

* `InstantonKnot.exists_meetsOddly`: odd curves exist.
* `InstantonKnot.joined_closures`: closures are joined.
-/

open scoped Manifold ContDiff
open Set Topology Sutured
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M Y Y' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [CompactSpace Y'] {oY' : Manifold.Orientation (𝓡 3) Y'}

/-- A closure has an odd curve if another surface of its class and genus is odd. -/
theorem exists_meetsOddly_of_isOddSurface (hγ : γ.IsBalanced) (C : γ.Closure oY) {θ : Y → ℂ}
    {κ : Set Y} {g : ℕ} (h : IsOddSurface κ θ g) (hg : (g : ℤ) = C.genus)
    (hθ : SameClassOn univ C.dual θ) : ∃ w, MeetsOddly C.fibreSurface w := by
  have := connectedSpace_of_isBalanced C hγ
  obtain ⟨g', hg', ht⟩ := exists_isOfType_dual hγ C
  obtain rfl : g = g' := by exact_mod_cast hg.trans hg'.symm
  obtain ⟨w, hw, -⟩ := h.exists_joined_of_sameClassOn oY ⟨C.contMDiff_dual, C.norm_dual⟩
    (fun y hy => mfderiv_ne_zero hy (C.dual_regular y hy)) ht hθ
  exact ⟨w, hw.isTransverseCurve, hw.odd_ncard⟩

/-- A balanced sutured manifold that is not empty has an annulus. -/
theorem nonempty_annuli [Nonempty M] (hγ : γ.IsBalanced) : Nonempty (Fin γ.numAnnuli) := by
  obtain ⟨x, -, hx⟩ := hγ.1 (Classical.arbitrary M)
  obtain ⟨y, -, hy⟩ := hγ.2.2 x hx
  obtain ⟨i, -⟩ := mem_iUnion.1 hy
  exact ⟨i⟩

/-- **Odd curves exist** in every closure. -/
theorem exists_meetsOddly [Nonempty M] (hγ : γ.IsBalanced) (C : γ.Closure oY) (hg : 0 < C.genus) :
    ∃ w, MeetsOddly C.fibreSurface w := by
  obtain ⟨i⟩ := nonempty_annuli hγ
  obtain ⟨Y₀, _, _, _, _, _, oY₀, D, w₀, hD, hw₀⟩ := exists_closure_genusT hγ C.genusT
  have := connectedSpace_of_isBalanced C hγ
  have := connectedSpace_of_isBalanced D hγ
  have hCD : D.genus = C.genus := by rw [C.genus_eq, D.genus_eq, hD]
  obtain ⟨g, η, Ψ, hgD, -, hη, h1⟩ := exists_areReglued_of_genus_eq hγ i D C hCD
  obtain ⟨hw, -⟩ := exists_isOddSurface_closure D hw₀.isOddCurve.meetsOddly hgD
    h1.symm.isOfType
  obtain ⟨η', κ, h2, -, hη', -⟩ := h1.exists_joined (by omega) hw isClosed_empty fun _ h => h.elim
  exact exists_meetsOddly_of_isOddSurface hγ C h2 (hgD.trans hCD) (hη.trans hη')

/-- **Closures are joined**, with curves that have the same class modulo two on the sutured
manifold. -/
theorem joined_closures [Nonempty M] [ConnectedSpace Y] [ConnectedSpace Y'] (hγ : γ.IsBalanced)
    (C : γ.Closure oY) (C' : γ.Closure oY') (hg : 2 ≤ C.genus) (hC : C.HasNonseparatingCurve)
    (hg' : 2 ≤ C'.genus) (hC' : C'.HasNonseparatingCurve) {w : Set Y} {w' : Set Y'}
    (hw : MeetsOddly C.fibreSurface w) (hw' : MeetsOddly C'.fibreSurface w')
    (h : MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w C'.inclM w') :
    (Marked.ofClosure C hw isCircleMap_neg_one).Joined
      (.ofClosure C' hw' isCircleMap_neg_one) := by
  obtain ⟨i⟩ := nonempty_annuli hγ
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hg)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hg')
  obtain ⟨Z, _, _, _, _, _, oZ, E, w₀, hE, hw₀⟩ :=
    exists_closure_genusT hγ (C.genusT + (2 * b + 1) * (a + 1))
  have := connectedSpace_of_isBalanced E hγ
  have h1 : (E.genusT : ℤ) = C.genusT + (2 * b + 1 : ℕ) * (C.genus - 1) := by
    rw [hE, show C.genus - 1 = a + 1 by linarith]
    push_cast
    ring
  have h2 : (E.genusT : ℤ) = C'.genusT + (2 * a + 1 : ℕ) * (C'.genus - 1) := by
    have h3 := C.genus_eq
    have h4 := C'.genus_eq
    rw [hE, show C'.genus - 1 = b + 1 by linarith,
      show (C'.genusT : ℤ) = C.genusT + b - a by linarith]
    push_cast
    ring
  obtain ⟨K, hK, hKM, hdet⟩ := exists_isCompact_comparing hγ C C' E hw hw' h
    hw₀.isOddCurve.meetsOddly
  obtain ⟨g, θ, κ, hκ, G, hgE, hθ, hG, hGθ, hκK, hj⟩ :=
    exists_joined_closure hγ i C hC hg (odd_two_mul_add_one b) E h1 hw hK hKM
  obtain ⟨g', θ', κ', hκ', -, hgE', hθ', -, -, hκK', hj'⟩ :=
    exists_joined_closure hγ i C' hC' hg' (odd_two_mul_add_one a) E h2 hw' hK hKM
  obtain rfl : g = g' := by exact_mod_cast hgE.trans hgE'.symm
  refine (hj.trans _ _ _ (hκ.joined ?_ hκ' (hθ'.symm.trans hθ) fun ρ hρ => hdet θ θ' κ κ'
    hκ.toIsCircleMap hθ hκ.isTransverseCurve hκ.odd_ncard hκ'.toIsCircleMap hθ'
    hκ'.isTransverseCurve hκ'.odd_ncard (fun x hx => ⟨hκK x hx, hκK' x hx⟩) ρ
    fun c hc => ?_)).trans _ _ _ (.symm _ _ hj')
  · have h3 := C.genus_eq
    have h4 := E.genus_eq
    have h5 : 0 ≤ ((2 * b + 1 : ℕ) : ℤ) * (C.genus - 1) := mul_nonneg (by positivity) (by linarith)
    omega
  · obtain ⟨H⟩ := hG.comp (.refl c)
    exact (ρ.toFun_circleLoop_eq_of_homotopic H).symm.trans
      (hρ _ fun z => hGθ _ ((E.dual_eq_one _).2 (hc (mem_range_self z))))

end FurtherProofs.InstantonKnot
