/-
Hat grid homology of a knot in one Alexander grading, read on a finite model of the hat complex.
-/
import Canon.Lemmas.FloerAnalysis.ALG.LevelPieces
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.EulerCharacteristic.AssociatedGraded
import Canon.Lemmas.FurtherProofs.RationalSurgery.Homology.PiecesTotal

/-!
# Hat grid homology in one Alexander grading

For a grid diagram of a knot and a finitely generated filtered complex of the filtered homotopy
type of its hat complex, the sum over the Maslov gradings of the hat grid homology in Alexander
grading `a` is the homology of the part of the finite complex on the generators of level `a`.
-/

open scoped DirectSum Manifold
open HeegaardFloer Module Finsupp GridConcordance Grid

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

variable {C : GridConcordance.FilteredComplex}

/-- The differential of a finitely generated filtered complex lowers the grading by one. -/
theorem d_mem_grading (C : GridConcordance.FilteredComplex) (m : ℤ)
    {v : C.Generator →₀ ZMod 2} (hv : v ∈ C.grading m) : C.d v ∈ C.grading (m - 1) := by
  rw [FilteredComplex.grading, supported_eq_span_single] at hv
  refine (Submodule.span_le.2 ?_ : _ ≤ (C.grading (m - 1)).comap C.d) hv
  rintro _ ⟨x, hx, rfl⟩
  intro y hy
  have h : C.maslov x = m := hx
  show C.maslov y = m - 1
  rw [← h]
  exact C.maslov_of_mem_support x y hy

/-- The differential of a finitely generated filtered complex keeps every level. -/
theorem d_mem_filtration (C : GridConcordance.FilteredComplex) (a : ℤ)
    {v : C.Generator →₀ ZMod 2} (hv : v ∈ C.filtration a) : C.d v ∈ C.filtration a := by
  rw [FilteredComplex.filtration, supported_eq_span_single] at hv
  refine (Submodule.span_le.2 ?_ : _ ≤ (C.filtration a).comap C.d) hv
  rintro _ ⟨x, hx, rfl⟩
  intro y hy
  exact (C.level_le_of_mem_support x y hy).trans hx

/-- A filtered homotopy equivalence gives isomorphisms of the associated graded homologies. -/
theorem nonempty_gradedPieceHomology_equiv_of_filteredHomotopyEquivalent {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] {P F : ℤ → Submodule (ZMod 2) W}
    {D : W →ₗ[ZMod 2] W} (hD : ∀ m, ∀ x ∈ P m, D x ∈ P (m - 1))
    (h : FilteredHomotopyEquivalent P F D C.grading C.filtration C.d) (m a : ℤ) :
    Nonempty (GradedPieceHomology P F D m a ≃ₗ[ZMod 2]
      GradedPieceHomology C.grading C.filtration C.d m a) := by
  obtain ⟨-, -, f, g, k, k', hfG, hgG, hkG, hkG', hfF, hgF, hkF, hkF', hf, hg, hgf, hfg⟩ := h
  refine nonempty_gradedPieceHomology_equiv hD (fun j x hx => d_mem_grading C j hx)
    f g (-k) (-k') hf hg hfG hgG hfF hgF
    (fun j x hx => neg_mem (hkG j x hx)) (fun j x hx => neg_mem (hkF j x hx))
    (fun j x hx => neg_mem (hkG' j x hx)) (fun j x hx => neg_mem (hkF' j x hx))
    (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_) m a
  · have h1 : D (k v) + k (D v) = g (f v) - v := LinearMap.congr_fun hgf v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply, map_neg]
    rw [← sub_add_cancel (g (f v)) v, ← h1]
    abel
  · have h1 : C.d (k' v) + k' (C.d v) = f (g v) - v := LinearMap.congr_fun hfg v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply, map_neg]
    rw [← sub_add_cancel (f (g v)) v, ← h1]
    abel

/-- The generators of level `a` in Maslov degree `m`, inside the span of those of level `a`. -/
def degreePart (C : GridConcordance.FilteredComplex) (a m : ℤ) :
    Submodule (ZMod 2) ({x : C.Generator // C.level x ∈ ({a} : Set ℤ)} →₀ ZMod 2) :=
  supported (ZMod 2) (ZMod 2) {x | C.maslov x = m}

/-- The part of the differential on one level lowers the degree by one. -/
theorem levelComponent_mem_degreePart (C : GridConcordance.FilteredComplex) (a m : ℤ)
    {v : {x : C.Generator // C.level x ∈ ({a} : Set ℤ)} →₀ ZMod 2}
    (hv : v ∈ degreePart C a m) :
    levelComponent C.level C.level {a} C.d v ∈ degreePart C a (m - 1) := by
  rw [degreePart, supported_eq_span_single] at hv
  refine (Submodule.span_le.2 ?_ : _ ≤ (degreePart C a (m - 1)).comap _) hv
  rintro _ ⟨x, hx, rfl⟩
  intro y hy
  have h : C.maslov x = m := hx
  rw [SetLike.mem_coe, Finsupp.mem_support_iff, levelComponent_single] at hy
  show C.maslov y = m - 1
  rw [← h]
  exact C.maslov_of_mem_support x y (Finsupp.mem_support_iff.2 hy)

/-- The homology of the associated graded complex in one bidegree is that of the part on one
level in that degree. -/
theorem nonempty_gradedPieceHomology_equiv_levelPiece (C : GridConcordance.FilteredComplex)
    (m a : ℤ) :
    Nonempty (GradedPieceHomology C.grading C.filtration C.d m a ≃ₗ[ZMod 2]
      cyclesModBoundaries (levelComponent C.level C.level {a} C.d) (degreePart C a m)
        (degreePart C a (m + 1))) := by
  classical
  refine nonempty_subquotient_equiv_cyclesModBoundaries C.d (levelComponent C.level C.level {a} C.d)
    C.grading (C.filtration a) (C.filtration (a - 1)) (degreePart C a)
    (lmapDomain (ZMod 2) (ZMod 2) Subtype.val) m (fun j v hv => d_mem_grading C j hv)
    (fun v hv => d_mem_filtration C (a - 1) hv)
    (fun j v hv => levelComponent_mem_degreePart C a j hv)
    (fun j v hv => ?_) (fun j x hx => ?_) (fun j v hv hv₀ => ?_) (fun j v hv => ?_)
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mapDomain_support (Finset.mem_coe.1 hy))
    · exact hv hx
    · exact le_of_eq x.2
  · refine ⟨x.subtypeDomain (fun y => C.level y ∈ ({a} : Set ℤ)), fun y hy => ?_, ?_, ?_⟩
    · rw [SetLike.mem_coe, Finsupp.mem_support_iff, subtypeDomain_apply] at hy
      exact hx.1 (Finsupp.mem_support_iff.2 hy)
    · refine sub_mem hx.1 fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (mapDomain_support (Finset.mem_coe.1 hy))
      rw [Finsupp.mem_support_iff, subtypeDomain_apply] at hz
      exact hx.1 (Finsupp.mem_support_iff.2 hz)
    · intro y hy
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.sub_apply, lmapDomain_apply] at hy
      show C.level y ≤ a - 1
      by_cases h : C.level y ∈ ({a} : Set ℤ)
      · rw [show y = Subtype.val (⟨y, h⟩ : {x // C.level x ∈ ({a} : Set ℤ)}) from rfl,
          mapDomain_apply Subtype.val_injective, subtypeDomain_apply, sub_self] at hy
        exact absurd rfl hy
      · rw [mapDomain_of_notMem_range _ _ (fun ⟨z, hz⟩ => h (hz ▸ z.2)), sub_zero] at hy
        have : C.level y ≤ a := hx.2 (Finsupp.mem_support_iff.2 hy)
        have : C.level y ≠ a := h
        omega
  · ext z
    by_contra hz
    rw [Finsupp.zero_apply] at hz
    have h1 : C.level z ≤ a - 1 := hv₀ (Finsupp.mem_support_iff.2 (by
      rwa [lmapDomain_apply, mapDomain_apply Subtype.val_injective]))
    have h2 : C.level z = a := z.2
    omega
  · intro y hy
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.sub_apply, lmapDomain_apply,
      lmapDomain_apply] at hy
    show C.level y ≤ a - 1
    have hva : mapDomain Subtype.val v ∈ C.filtration a := fun z hz => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support (Finset.mem_coe.1 hz))
      exact le_of_eq x.2
    by_cases h : C.level y ∈ ({a} : Set ℤ)
    · rw [show y = Subtype.val (⟨y, h⟩ : {x // C.level x ∈ ({a} : Set ℤ)}) from rfl,
        mapDomain_apply Subtype.val_injective] at hy
      exact absurd (sub_self _) hy
    · rw [mapDomain_of_notMem_range _ _ (fun ⟨z, hz⟩ => h (hz ▸ z.2)), sub_zero] at hy
      have : C.level y ≤ a := d_mem_filtration C a hva (Finsupp.mem_support_iff.2 hy)
      have : C.level y ≠ a := h
      omega

/-- The homology of a differential of degree `-1` on an internal direct sum is the sum of its
homologies in all degrees. -/
theorem nonempty_directSum_cyclesModBoundaries_equiv {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (δ : V →ₗ[ZMod 2] V) (Q : ℤ → Submodule (ZMod 2) V)
    (hint : DirectSum.IsInternal fun j => Q (-j)) (hd : ∀ m, ∀ v ∈ Q m, δ v ∈ Q (m - 1)) :
    Nonempty ((⨁ m : ℤ, cyclesModBoundaries δ (Q m) (Q (m + 1))) ≃ₗ[ZMod 2]
      differentialHomology δ) := by
  let _ : DirectSum.Decomposition fun j => Q (-j) := hint.chooseDecomposition
  have hd' : ∀ j, ∀ v ∈ Q (-j), δ v ∈ Q (-(j + 1)) := fun j v hv => by
    rw [show -(j + 1) = -j - 1 by ring]
    exact hd _ v hv
  exact ⟨(DirectSum.lequivCongrLeft (ZMod 2) (Equiv.neg ℤ)) ≪≫ₗ
    DFinsupp.mapRange.linearEquiv (fun j =>
      Submodule.quotEquivOfEq (((Q (-j + 1)).map δ).comap (LinearMap.ker δ ⊓ Q (-j)).subtype)
        (((Q (-(j - 1))).map δ).comap (LinearMap.ker δ ⊓ Q (-j)).subtype)
        (by rw [show -(j - 1) = -j + 1 by ring])) ≪≫ₗ
    ModuleComplex.piecesTotalEquiv (P := fun j => Q (-j)) hd'⟩

/-- The degrees split the span of the generators of one level. -/
theorem isInternal_degreePart (C : GridConcordance.FilteredComplex) (a : ℤ) :
    DirectSum.IsInternal fun j => degreePart C a (-j) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun j => ?_) ?_
  · refine (disjoint_supported_supported
      (s := {x : {x : C.Generator // C.level x ∈ ({a} : Set ℤ)} | C.maslov x.1 = -j})
      (t := {x : {x : C.Generator // C.level x ∈ ({a} : Set ℤ)} | C.maslov x.1 ≠ -j})
      (Set.disjoint_left.2 fun x h h' => h' h)).mono_right ?_
    refine iSup₂_le fun j' hj => supported_mono fun x hx h => hj ?_
    have h1 : C.maslov x.1 = -j' := hx
    have h2 : C.maslov x.1 = -j := h
    omega
  · rw [eq_top_iff, ← supported_univ]
    exact (supported_mono fun x _ =>
      Set.mem_iUnion.2 ⟨-C.maslov x.1, show C.maslov x.1 = - -C.maslov x.1 by omega⟩).trans
      (supported_iUnion fun j : ℤ =>
        {x : {x : C.Generator // C.level x ∈ ({a} : Set ℤ)} | C.maslov x.1 = -j}).le

/-- Hat grid homology in one bidegree is the homology of the associated graded complex of a
finite model of the hat complex. -/
theorem nonempty_gridHomology_equiv_gradedPiece {n : ℕ} {G : Diagram n} (i : Fin n)
    (hG : ∀ j j', G.comp j = G.comp j')
    (h : FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i)
      ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2))
      C.grading C.filtration C.d) (m a : ℤ) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} m (fun _ => (a : ℚ)) ≃ₗ[ZMod 2]
      GradedPieceHomology C.grading C.filtration C.d m a) := by
  have hd : ∀ j, ∀ x ∈ hatGrading G i j, ((Diagram.IsHatTau.differential G i).restrictScalars
      (ZMod 2)) x ∈ hatGrading G i (j - 1) := fun _ _ hx => differential_mem_hatGrading G i hx
  obtain ⟨e₁⟩ := nonempty_hatPieceHomology_equiv_gridHomology i hG m a
  obtain ⟨e₂⟩ : Nonempty (GradedPieceHomology (hatGrading G i) (hatFiltration G i)
      ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2)) m a ≃ₗ[ZMod 2]
        GradedPieceHomology C.grading C.filtration C.d m a) :=
    nonempty_gradedPieceHomology_equiv_of_filteredHomotopyEquivalent hd h m a
  exact ⟨e₁.symm.trans e₂⟩

/-- **Hat grid homology in one Alexander grading.**  For a grid diagram `G` of a knot, a column
`i` and a finitely generated filtered complex `C` of the filtered homotopy type of `Ĉ(G)`, the
sum over the Maslov gradings of hat grid homology in Alexander grading `a` is the homology of
the part of `C` on the generators of level `a`. -/
theorem nonempty_directSum_gridHomology_equiv_levelPiece {n : ℕ} {G : Diagram n} (i : Fin n)
    (hG : ∀ j j', G.comp j = G.comp j')
    (h : FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i)
      (GridConcordance.hatDifferential G i) C.grading C.filtration C.d) (a : ℤ) :
    Nonempty ((⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) ≃ₗ[ZMod 2]
      differentialHomology (levelComponent C.level C.level {a} C.d)) := by
  have key : ∀ m, Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} m (fun _ => (a : ℚ))
      ≃ₗ[ZMod 2] cyclesModBoundaries (levelComponent C.level C.level {a} C.d) (degreePart C a m)
        (degreePart C a (m + 1))) := fun m =>
    (nonempty_gridHomology_equiv_gradedPiece i hG h m a).elim fun e₁ =>
      (nonempty_gradedPieceHomology_equiv_levelPiece C m a).map fun e₂ => e₁ ≪≫ₗ e₂
  obtain ⟨e⟩ := nonempty_directSum_cyclesModBoundaries_equiv
    (levelComponent C.level C.level {a} C.d)
    (degreePart C a) (isInternal_degreePart C a)
    fun m v hv => levelComponent_mem_degreePart C a m hv
  exact ⟨DFinsupp.mapRange.linearEquiv (fun m => (key m).some) ≪≫ₗ e⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
