/-
The last page of the spectral sequence of Batson and Seed over a commutative ring.
-/
import Canon.Lemmas.Khovanov.BatsonSeedLimit
import Canon.Lemmas.StandardForms.BatsonSeed.Degeneration

/-!
# The last page of the link-splitting spectral sequence over a commutative ring

For weights with invertible differences in any commutative ring, a change of a crossing between
different components costs at most one page of the spectral sequence of the deformed complex of
Batson and Seed, so all differentials past the splitting number vanish.

## Main results

* `FurtherTheorems.BatsonSeed.nonempty_page_equiv_succ`: where the differentials of a page vanish,
  the page is the next one; `FurtherTheorems.BatsonSeed.nonempty_page_equiv_add`: several pages.
* `FurtherTheorems.BatsonSeed.hasBoundaryDepth_of_mixedChange`: one change of a crossing.
* `FurtherTheorems.BatsonSeed.hasBoundaryDepth_of_splittingSequence`: a sequence of changes.
* `FurtherTheorems.BatsonSeed.exists_hasBoundaryDepth_le_splittingNumber`: the boundary depth is at
  most the splitting number.
-/

open scoped Manifold
open Metric

namespace FurtherTheorems.BatsonSeed

open Diagram FilteredComplex KhovanovB

section Pages

universe u v

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] {d : M →ₗ[R] M}
  {F : ℤ → Submodule R M}

/-- If the differentials `d_r` of a page vanish, its terms are those of the next page. -/
theorem nonempty_page_equiv_succ (hd : d ∘ₗ d = 0) (hF : Antitone F) {r : ℤ}
    (h : ∀ p, pageDifferential d d d F F F F hd hd r p = 0) (p : ℤ) :
    Nonempty (page d d F F F r p ≃ₗ[R] page d d F F F (r + 1) p) := by
  have hdec : ∀ p, F (p + 1) ≤ F p := fun p => hF (le_add_of_nonneg_right zero_le_one)
  obtain ⟨E⟩ := nonempty_homology_pageDifferential_equiv d d d d F F F F F hd hd hd hdec hdec hdec
    r (p - r)
  rw [h (p - r), h (p - r + r), LinearMap.ker_zero, LinearMap.range_zero] at E
  let T : Submodule R (page d d F F F r (p - r + r)) := ⊤
  have e : page d d F F F r (p - r + r) ≃ₗ[R] ↥T ⧸ (⊥ : Submodule R _).submoduleOf T :=
    Submodule.topEquiv.symm.trans (Submodule.quotEquivOfEqBot _ (by
      rw [Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype])).symm
  rw [← sub_add_cancel p r]
  exact ⟨e.trans E⟩

/-- If all differentials from the page `r` on vanish, the terms of this page are those of every
later one. -/
theorem nonempty_page_equiv_add (hd : d ∘ₗ d = 0) (hF : Antitone F) {r : ℕ}
    (h : ∀ k : ℕ, r ≤ k → ∀ p, pageDifferential d d d F F F F hd hd k p = 0) (m : ℕ) (p : ℤ) :
    Nonempty (page d d F F F r p ≃ₗ[R] page d d F F F (r + m : ℕ) p) := by
  induction m with
  | zero => exact ⟨LinearEquiv.refl _ _⟩
  | succ m ih =>
    obtain ⟨E⟩ := ih
    obtain ⟨E'⟩ := nonempty_page_equiv_succ hd hF (h (r + m) (by omega)) p
    have hcast : ((r + m : ℕ) : ℤ) + 1 = (r + (m + 1) : ℕ) := by push_cast; ring
    rw [hcast] at E'
    exact ⟨E.trans E'⟩

/-- **The last page with a non-zero differential.**  A differential module of boundary depth at
most `m` has such a page, at most `m`, unless all differentials from the first page on vanish. -/
theorem exists_isGreatest_page (hd : d ∘ₗ d = 0) (hF : Antitone F) {m : ℕ}
    (h : HasBoundaryDepth d F m) :
    ∃ b : ℕ, b ≤ m ∧ IsGreatest {k : ℕ | k = 0 ∨
      ∃ p : ℤ, pageDifferential d d d F F F F hd hd k p ≠ 0} b := by
  have hle : ∀ k ∈ {k : ℕ | k = 0 ∨ ∃ p : ℤ, pageDifferential d d d F F F F hd hd k p ≠ 0},
      k ≤ m := by
    rintro k (rfl | ⟨p, hp⟩)
    · exact Nat.zero_le m
    · by_contra hk
      exact hp (h.pageDifferential_eq_zero hF hd (by omega) p)
  have hne : {k : ℕ | k = 0 ∨
      ∃ p : ℤ, pageDifferential d d d F F F F hd hd k p ≠ 0}.Nonempty := ⟨0, Or.inl rfl⟩
  exact ⟨sSup _, csSup_le hne hle, Nat.sSup_mem hne ⟨m, hle⟩, fun k hk => le_csSup ⟨m, hle⟩ hk⟩

/-- Filtered homotopy equivalent differential modules have their non-zero differentials on the
same pages, from the first page on. -/
theorem setOf_pageDifferential_ne_zero_eq {M' : Type*} [AddCommGroup M'] [Module R M']
    {d' : M' →ₗ[R] M'} {F' : ℤ → Submodule R M'} (h : FilteredHomotopyEquiv d F d' F')
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hF : Antitone F) (hF' : Antitone F') :
    {k : ℕ | k = 0 ∨ ∃ p : ℤ, pageDifferential d d d F F F F hd hd k p ≠ 0} =
      {k : ℕ | k = 0 ∨ ∃ p : ℤ, pageDifferential d' d' d' F' F' F' F' hd' hd' k p ≠ 0} := by
  ext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact iff_of_true (Or.inl rfl) (Or.inl rfl)
  obtain ⟨φ, hφ⟩ := h.exists_pageEquiv hd hd' hF hF' (by exact_mod_cast hk : (1 : ℤ) ≤ k)
  refine or_congr Iff.rfl (exists_congr fun p => not_congr ⟨fun h0 => ?_, fun h0 => ?_⟩) <;>
    refine LinearMap.ext fun x => ?_
  · obtain ⟨y, rfl⟩ := (φ p).surjective x
    rw [← hφ, h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  · refine (φ (p + k)).injective ?_
    rw [hφ, h0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end Pages

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **One change of a crossing between different components.**  If `K'` arises from `K` by such a
change, then for weights with invertible differences there are a numbered diagram of `K'`, weights
with invertible differences and a sign assignment for it, such that the boundary depth of the
deformed complex of every numbered diagram of `K` is at most one more than that of `K'`. -/
theorem hasBoundaryDepth_of_mixedChange
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : K.IsMixedCrossingChange K') {w : Fin n → R}
    (hw : ∀ i j : Fin n, i ≠ j → IsUnit (w i - w j)) {D : PD} {o : D.Orientation}
    {e : D.Component ≃ Fin n} (hD : D.IsNumberedDiagramOfSphere o K e) {s : D.Crossing → ℤˣ}
    (hs : D.IsSignAssignment s) :
    ∃ (D' : PD) (o' : D'.Orientation) (e' : D'.Component ≃ Fin n) (w' : Fin n → R)
      (s' : D'.Crossing → ℤˣ), D'.IsNumberedDiagramOfSphere o' K' e' ∧
        (∀ i j : Fin n, i ≠ j → IsUnit (w' i - w' j)) ∧ D'.IsSignAssignment s' ∧
          ∀ b : ℤ, 0 ≤ b →
            HasBoundaryDepth (batsonSeedDifferential R D' s' fun a => w' (e' a))
                (fun p => batsonSeedFiltration R D' o' (-p)) b →
              HasBoundaryDepth (batsonSeedDifferential R D s fun a => w (e a))
                (fun p => batsonSeedFiltration R D o (-p)) (b + 1) := by
  obtain ⟨P, oP, c, hc, hP, hP'⟩ := hK
  obtain ⟨eP, hnP⟩ := hP.exists_numbering
  obtain ⟨e', hn'⟩ := hP'.exists_numbering
  obtain ⟨sP, hsP⟩ := hP.isPlanar.exists_signs
  let w' : Fin n → R := fun i => w (eP (e'.symm i : P.Component))
  let s' : (P.crossingChange c).Crossing → ℤˣ := Function.update sP c (-sP c)
  have hw'e : ∀ a : P.Component, w' (e' a) = w (eP a) := fun a =>
    congrArg (fun x => w (eP x)) (e'.symm_apply_apply a)
  have hweight : batsonSeedWeight (D := P.crossingChange c) s' (fun a => w' (e' a)) =
      batsonSeedWeight sP fun a => w (eP a) := by
    funext x
    simp only [batsonSeedWeight]
    refine Eq.trans ?_ (P.weight_crossingChange c sP (fun a => w (eP a)) x)
    exact congrArg₂ (fun u v => ((s' x : ℤ) : R) * (u - v)) (hw'e _) (hw'e _)
  refine ⟨P.crossingChange c, oP.crossingChange c, e', w', s', hn',
    fun i j hij => hw _ _ fun h => hij (e'.symm.injective (eP.injective h)),
    P.signs_crossingChange c hsP, fun b hb hdepth => ?_⟩
  have hunit : IsUnit (batsonSeedWeight sP (fun a => w (eP a)) c) :=
    ((sP c).isUnit.map (Int.castRingHom R)).mul (hw _ _ fun h => hc (eP.injective h))
  refine ((filteredHomotopyEquiv_batsonSeed hD hnP w hs hsP).hasBoundaryDepth_iff
    (batsonSeedDifferential_comp_self s _ hD.isDiagramOfSphere.isPlanar hs)
    (batsonSeedDifferential_comp_self sP _ hP.isPlanar hsP) (batsonSeedFiltration_antitone o)
    (batsonSeedFiltration_antitone oP) (by omega)).2 ?_
  rw [batsonSeedDifferential_eq_deformedMatrix hP'.isPlanar, hweight] at hdepth
  rw [batsonSeedDifferential_eq_deformedMatrix hP.isPlanar]
  simp only [batsonSeedFiltration_neg_apply] at hdepth ⊢
  rw [hP'.card_component] at hdepth
  rw [hP.card_component]
  exact hasBoundaryDepth_crossingChange oP hunit (n : ℤ) hdepth

/-- **A sequence of changes ending at a split union.**  If `b` changes of crossings between
different components lead from `K` to a split union of knots, then for every numbered diagram of
`K`, weights with invertible differences and a sign assignment, the boundary depth of the deformed
complex is at most `b`. -/
theorem hasBoundaryDepth_of_splittingSequence
    {κ : Fin n → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (b : ℕ)
    (f : Fin (b + 1) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hf : ∀ i : Fin b, (f i.castSucc).IsMixedCrossingChange (f i.succ))
    (hsplit : (f (Fin.last b)).IsSplitUnionOfKnots κ) {w : Fin n → R}
    (hw : ∀ i j : Fin n, i ≠ j → IsUnit (w i - w j)) {D : PD} {o : D.Orientation}
    {e : D.Component ≃ Fin n} (hD : D.IsNumberedDiagramOfSphere o (f 0) e)
    {s : D.Crossing → ℤˣ} (hs : D.IsSignAssignment s) :
    HasBoundaryDepth (batsonSeedDifferential R D s fun a => w (e a))
      (fun p => batsonSeedFiltration R D o (-p)) b := by
  induction b generalizing w D with
  | zero =>
    obtain ⟨P, oP, eP, hnP, hunmixed⟩ := PD.exists_unmixed_numberedDiagram hsplit
    obtain ⟨sP, hsP⟩ := hnP.isDiagramOfSphere.isPlanar.exists_signs
    refine ((filteredHomotopyEquiv_batsonSeed hD hnP w hs hsP).hasBoundaryDepth_iff
      (batsonSeedDifferential_comp_self s _ hD.isDiagramOfSphere.isPlanar hs)
      (batsonSeedDifferential_comp_self sP _ hnP.isDiagramOfSphere.isPlanar hsP)
      (batsonSeedFiltration_antitone o) (batsonSeedFiltration_antitone oP) le_rfl).2 ?_
    rw [batsonSeedDifferential_eq_differential hunmixed]
    exact hasBoundaryDepth_zero_differential hnP.isDiagramOfSphere.isPlanar oP
  | succ b ih =>
    have h01 : (f 0).IsMixedCrossingChange (f (Fin.succ 0)) := hf 0
    obtain ⟨D', o', e', w', s', hD', hw', hs', hdepth⟩ :=
      hasBoundaryDepth_of_mixedChange h01 hw hD hs
    exact_mod_cast hdepth b (Int.natCast_nonneg b) (ih (fun i => f i.succ)
      (fun i => by rw [Fin.succ_castSucc]; exact hf i.succ) (by rw [Fin.succ_last]; exact hsplit)
      hw' hD' hs')

/-- **The boundary depth is at most the splitting number**, for weights with invertible
differences in any commutative ring. -/
theorem exists_hasBoundaryDepth_le_splittingNumber
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {w : Fin n → R}
    (hw : ∀ i j : Fin n, i ≠ j → IsUnit (w i - w j)) {D : PD} {o : D.Orientation}
    {e : D.Component ≃ Fin n} (hD : D.IsNumberedDiagramOfSphere o K e) {s : D.Crossing → ℤˣ}
    (hs : D.IsSignAssignment s) :
    ∃ b : ℕ, (b : ℕ∞) ≤ K.splittingNumber ∧
      HasBoundaryDepth (batsonSeedDifferential R D s fun a => w (e a))
        (fun p => batsonSeedFiltration R D o (-p)) b := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 K.splittingNumber_ne_top
  have hlt : K.splittingNumber < (m + 1 : ℕ) := by
    rw [← hm]
    exact_mod_cast Nat.lt_succ_self m
  rw [Knot.Link.splittingNumber, iInf_lt_iff] at hlt
  obtain ⟨b, hb'⟩ := hlt
  obtain ⟨⟨f, h0, hf, σ, hsplit⟩, hb⟩ := iInf_lt_iff.1 hb'
  refine ⟨b, ?_, hasBoundaryDepth_of_splittingSequence b f hf hsplit hw (h0 ▸ hD) hs⟩
  rw [← hm]
  exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hb)

end FurtherTheorems.BatsonSeed
