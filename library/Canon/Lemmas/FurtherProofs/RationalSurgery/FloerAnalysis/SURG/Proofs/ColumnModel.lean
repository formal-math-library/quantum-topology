/-
The line `i = 0` of the knot complex of a diagram is a model of the hat grid complexes.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.FloerAnalysis.Grid.GradingExists
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.GradingUnique
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.HomologyTensorV

/-!
# The model of a knot complex on the line `i = 0`

Let `C` be a knot complex on the generators of a doubly pointed diagram of a knot, with the minus
differential of a path and normalised gradings.  If a copy of the hat complex of the diagram is
compared with the tilde complex of a grid presentation, then the line `i = 0` of the full complex
of `C` has the filtered type of the hat grid complexes of the knot: the normalisations of the two
gradings remove both shifts of the comparison.  So, given the
effect of extra pairs of basepoints, this holds for generic paths of every diagram of the knot.

## Main results

* `FloerAnalysis.Surgery.isHatKnotComplex_columnComplex_of_tildeComplex`: from one comparison.
-/

open Set HeegaardFloer KnotFloer
open GridConcordance (tildeComplex wPower shiftComplex IsHatKnotComplex)
open Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **The shifts between a compared copy and normalised gradings.**  The degrees of a copy of the
hat complex differ from a relative Maslov grading by a constant; if the tilde complex of a
presentation is a shift by `κ` of the levels of the copy tensored with a power of `V`, a symmetric
Alexander grading is the level plus `κ`. -/
theorem exists_maslov_shift_and_alexander_eq {m : ℕ} {G : Diagram (m + 1)} (hG : G.Presents K)
    {p : D.Surface} {C₁ : GridConcordance.FilteredComplex} (e : C₁.Generator ≃ D.Generator)
    (hm : ∀ x y n, D.HasDegreeDifference (e x) (e y) n → C₁.maslov x - C₁.maslov y = n)
    (hl : D.IsLevel {p} (C₁.level ∘ e.symm))
    (hentry : ∀ x y, D.hatDifferential J (Finsupp.single (e x) 1) (e y) =
      C₁.d (Finsupp.single x 1) y)
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hconn : ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c)
    {μ κ : ℤ} (hequiv : (tildeComplex G).Equivalent (shiftComplex (C₁.tensor (wPower m)) μ κ))
    {M : D.Generator → ℤ} {A : D.Generator → Fin 1 → ℚ}
    (hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
      (fun _ : Fin 1 => p) J id M A) :
    (∃ c, ∀ x, M (e x) = C₁.maslov x + c) ∧
      ∀ x, A (e x) 0 = ((C₁.level x + κ : ℤ) : ℚ) := by
  classical
  obtain ⟨hMrel, hArel, -, -, hsym⟩ := hMA
  have : Finite C₁.Generator := C₁.finite_generator
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := Finite.of_equiv _ e
  -- the degrees of the copy are the Maslov grading less a constant
  obtain ⟨c, hMc⟩ : ∃ c, ∀ x, M (e x) = C₁.maslov x + c := by
    rcases isEmpty_or_nonempty C₁.Generator with h | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x => isEmptyElim x⟩
    refine ⟨M (e x₀) - C₁.maslov x₀, fun x => ?_⟩
    obtain ⟨k, hk⟩ := Grid.exists_hasDegreeDifference hconn (e x) (e x₀)
    have h1 := hm x x₀ k hk
    have h2 : M (e x) - M (e x₀) = k := Grid.maslov_sub_eq i₀ hMrel hk
    omega
  -- the levels are the Alexander grading less a constant
  obtain ⟨L, r₁, hL, hAL⟩ := Grid.exists_isLevel_add_const i₀ hconn hp hArel
  obtain ⟨r₂, hlev⟩ : ∃ r₂ : ℤ, ∀ x, L (e x) = C₁.level x + r₂ := by
    rcases isEmpty_or_nonempty C₁.Generator with h | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x => isEmptyElim x⟩
    refine ⟨L (e x₀) - C₁.level x₀, fun x => ?_⟩
    have h1 := hL.sub_eq_sub hl (Grid.exists_class_multiplicities hconn
      (fun q hq => Finset.mem_singleton.1 hq ▸ hp) (e x) (e x₀))
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    omega
  set C₂ : GridConcordance.FilteredComplex := shiftComplex C₁ c 0
  have hA₂ : ∀ x : C₁.Generator, A (e x) 0 = (C₂.level x : ℚ) + ((r₂ : ℚ) + r₁) := fun x => by
    change A (e x) 0 = ((C₁.level x + 0 : ℤ) : ℚ) + ((r₂ : ℚ) + r₁)
    rw [hAL, hlev]
    push_cast
    ring
  have hδ : ∀ x y : C₁.Generator, hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => p) J
        (Finsupp.single (e x) 1) (e y) =
      if C₂.level x = C₂.level y then C₂.d (Finsupp.single x 1) y else 0 := fun x y => by
    refine (Grid.hatFloerDifferential_wz_apply hArel hp (e x) (e y)).trans ?_
    refine if_congr ?_ ((DFunLike.congr_fun (LinearMap.congr_fun
      (Grid.hatDifferential_eq_one i₀).symm _) _).trans (hentry x y)) rfl
    rw [hA₂, hA₂, add_left_inj, Int.cast_inj]
  have heq₂ : (tildeComplex G).Equivalent (shiftComplex (C₂.tensor (wPower m)) (μ - c) κ) := by
    refine hequiv.trans (GridConcordance.FilteredComplex.Equivalent.symm ?_)
    refine ((GridConcordance.equivalent_shiftComplex
      (Grid.shiftComplex_tensor_equivalent C₁ m c 0).symm (μ - c) κ).trans
        (Grid.shiftComplex_shiftComplex_equivalent _ _ _ _ _)).trans ?_
    rw [add_sub_cancel, zero_add]
    exact GridConcordance.FilteredComplex.Equivalent.refl _
  obtain ⟨hr, -⟩ := Grid.eq_offset_and_isHatTau_iff_of_symmetric C₂
    (e : C₂.Generator ≃ D.Generator) (M := M) (fun x => hMc x) hA₂ hδ hG heq₂ hsym 0
  refine ⟨⟨c, hMc⟩, fun x => ?_⟩
  rw [hA₂, hr]
  change ((C₁.level x + 0 : ℤ) : ℚ) + (κ : ℚ) = _
  push_cast
  ring

/-- **The line `i = 0` models the hat grid complexes.**  Let a copy of the hat complex of a
diagram be, tensored with a power of `V` and shifted, the tilde complex of the transpose of a
presentation of a knot, with its cycles of non-zero degree bounding.  Then the line `i = 0` of
every knot complex with the minus differential of the diagram and normalised gradings has the
filtered type of the hat grid complexes of the knot. -/
theorem isHatKnotComplex_columnComplex_of_tildeComplex {m : ℕ} {G : Diagram (m + 1)}
    (hG : G.Presents K) {p : D.Surface} {C₁ : GridConcordance.FilteredComplex}
    (hC : IsHatComplex D J {p} C₁)
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C₁.grading d, C₁.d c = 0 → c ∈ LinearMap.range C₁.d)
    {μ κ : ℤ}
    (hequiv : (tildeComplex G.transpose).Equivalent (shiftComplex (C₁.tensor (wPower m)) μ κ))
    (hconn : ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c)
    [Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))]
    (C : KnotComplex ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)))
    (hdiff : C.differential = minusDifferential (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.w i₀) J)
    (hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
      (fun _ : Fin 1 => p) J id C.maslov (fun x _ => (C.alexander x : ℚ))) :
    IsHatKnotComplex K (columnComplex (infinityDifferential C.differential) C.alexander C.maslov
      C.infinityDifferential_sq (infinityDifferential_le C) (infinityDifferential_grading C)) := by
  classical
  obtain ⟨C₀, h₀⟩ := Grid.exists_isHatKnotComplex hG
  replace hequiv := (Grid.equivalent_tildeComplex_transpose hG).trans hequiv
  obtain ⟨e, hm, hl, hd⟩ := hC
  have hentry : ∀ x y, D.hatDifferential J (Finsupp.single (e x) 1) (e y) =
      C₁.d (Finsupp.single x 1) y := fun x y => (hd x y).symm
  obtain ⟨⟨c, hMc⟩, hA⟩ :=
    exists_maslov_shift_and_alexander_eq i₀ hG e hm hl hentry hp hconn hequiv hMA
  obtain ⟨hMrel, -, htop, hle, -⟩ := hMA
  have e₀ := Grid.equivalent_shiftComplex_of_tildeComplex hG h₀ hequiv
  obtain rfl := Grid.eq_zero_of_isHatKnotComplex_shift h₀ hdeg e₀
  -- the top class pins the Maslov shift
  obtain rfl : c = 0 := by
    obtain ⟨v, hv, hdv, hnv⟩ := Grid.exists_cycle_of_equivalent_shiftComplex h₀ e₀
    have hconst : ∀ v, constantTerms (minusDifferential (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => D.w i₀) J v) = D.hatDifferential J (constantTerms v) := fun v => by
      rw [← constantPart_constantTerms, Grid.constantPart_minusDifferential_eq hMrel]
      exact LinearMap.congr_fun (Grid.hatDifferential_eq_one i₀).symm _
    refine Grid.eq_zero_of_top_class (G := D.Generator) (p := fun _ => False)
      (dhat := D.hatDifferential J) (fun v => ?_)
      (Grid.minusDifferential_single_mem hMrel) hconst
      (fun k hk b hb hdb => Grid.exists_preimage_mem_supported hentry hMc hdeg hk hb hdb)
      (by simpa using Grid.domLCongr_mem_supported hMc hv)
      ((Grid.map_domLCongr hentry v).trans (by rw [hdv, map_zero]))
      (Grid.domLCongr_notMem_range hentry hnv) htop hle
    rw [(Finsupp.filter_eq_zero_iff _ _).2 fun _ h => h.elim, smul_zero]
    have h := LinearMap.congr_fun C.differential_sq v
    rwa [hdiff] at h
  refine ⟨h₀.1, fun n G' hG' i => (h₀.2 n G' hG' i).trans (e₀.trans ?_)⟩
  refine GridConcordance.equivalent_of_entries (C := shiftComplex C₁ 0 κ)
    (e : C₁.Generator ≃ D.Generator) (fun x => hMc x) (fun x => Int.cast_inj.1 (hA x))
    fun x y => ?_
  change columnDifferential (infinityDifferential C.differential) (Finsupp.single (e x) 1) (e y) =
    C₁.d (Finsupp.single x 1) y
  rw [columnDifferential_eq, hdiff, Grid.constantPart_minusDifferential_eq hMrel,
    ← Grid.hatDifferential_eq_one i₀]
  exact hentry x y

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
