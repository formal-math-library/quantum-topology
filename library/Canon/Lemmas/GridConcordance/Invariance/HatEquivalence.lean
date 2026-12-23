/-
The filtered homotopy type of the hat complex of a knot does not depend on the diagram.
-/
import Canon.GridConcordance.HatComplex
import Canon.Lemmas.Grid.HatTauExists
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Algebra.FilteredModel
import Canon.Lemmas.GridConcordance.Hat.Graded
import Canon.Lemmas.GridConcordance.Invariance.HatRoof
import Canon.Lemmas.GridConcordance.Invariance.Lifting
import Canon.Lemmas.Knot.Isotopy

/-!
# The hat complexes of the diagrams of a knot

A finitely generated complex homotopy equivalent to the hat complex of one grid diagram of a knot
is homotopy equivalent to that of every diagram of an isotopic knot: its map to the first hat
complex lifts through the roof over the two hat complexes to a map to the second that is bijective
on the homology of every level, hence a homotopy equivalence over a field.

## Main results

* `GridConcordance.filteredHomotopyEquivalent_hat_of_presents`: transfer to another diagram.
* `GridConcordance.isHatKnotComplex_of_presents`: one diagram is enough.
* `GridConcordance.IsHatKnotComplex.equivalent`: two complexes of one knot are equivalent.
-/

open scoped Manifold
open Grid Module

namespace GridConcordance

variable {n n' : ℕ}

/-- The backward map of a filtered homotopy equivalence is a level quasi-isomorphism. -/
theorem isLevelQuasiIso_of_homotopyEquiv {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {gA LA : ℤ → Submodule R A} {dA : A →ₗ[R] A}
    {gB LB : ℤ → Submodule R B} {dB : B →ₗ[R] B}
    (h : FilteredHomotopyEquivalent gA LA dA gB LB dB) :
    ∃ g : B →ₗ[R] A, IsLevelQuasiIso (fun e => (gB e).toAddSubgroup)
      (fun s => (LB s).toAddSubgroup) dB.toAddMonoidHom (fun e => (gA e).toAddSubgroup)
      (fun s => (LA s).toAddSubgroup) dA.toAddMonoidHom g.toAddMonoidHom := by
  obtain ⟨-, -, f, g, k, k', hfP, hgP, hkP, hk'P, hfF, hgF, hkF, hk'F, hfd, hgd, hk, hk'⟩ := h
  refine ⟨g, hgP, hgF, fun b => LinearMap.congr_fun hgd b, ?_, ?_⟩
  · rintro s e a ha hae hda ⟨p, hp, hpe, hdp⟩
    refine ⟨f p - k' a, sub_mem (hfF s p hp) (hk'F s a ha),
      sub_mem (hfP _ p hpe) (hk'P e a hae), ?_⟩
    have h1 := LinearMap.congr_fun hk' a
    have h2 := LinearMap.congr_fun hfd p
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at h1 h2
    simp only [LinearMap.toAddMonoidHom_coe] at hdp hda ⊢
    rw [hdp] at h2
    rw [hda, map_zero, add_zero] at h1
    rw [map_sub, ← h2, h1, sub_sub_cancel]
  · intro s e b hb hbe hdb
    have hdb' : dA b = 0 := hdb
    refine ⟨f b, hfF s b hb, hfP e b hbe, ?_, k b, hkF s b hb, hkP e b hbe, ?_⟩
    · have h2 := LinearMap.congr_fun hfd b
      simp only [LinearMap.comp_apply, hdb', map_zero] at h2
      exact h2.symm
    · have h1 := LinearMap.congr_fun hk b
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, hdb', map_zero, add_zero] at h1
      exact h1

/-- **Transfer between diagrams related by moves.**  A finitely generated complex homotopy
equivalent to the hat complex of one diagram of a knot is homotopy equivalent to that of every
diagram related to it by grid moves, for any column. -/
theorem filteredHomotopyEquivalent_hat_of_lMoveEquiv {G : Diagram n} {G' : Diagram n'}
    {lab : Fin n → Fin 1} {lab' : Fin n' → Fin 1} (h : G.LMoveEquiv lab G' lab')
    (hG : ∀ j j', G.comp j = G.comp j') (hG' : ∀ j j', G'.comp j = G'.comp j') (i : Fin n)
    (i' : Fin n') {C : FilteredComplex}
    (hC : FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
      C.grading C.filtration C.d) :
    FilteredHomotopyEquivalent (hatGrading G' i') (hatFiltration G' i') (hatDifferential G' i')
      C.grading C.filtration C.d := by
  obtain ⟨g, hg⟩ := isLevelQuasiIso_of_homotopyEquiv hC
  obtain ⟨Q, _, _, gQ, LQ, dQ, hmono, ⟨φ, hφ⟩, ψ, hψ⟩ :=
    exists_hatRoof_of_lMoveEquiv h hG hG' i i'
  have hgr : ∀ e, C.grading e = Submodule.span (ZMod 2)
      ((Finsupp.basisSingleOne : Basis C.Generator (ZMod 2) _) '' {x | C.maslov x = e}) :=
    fun e => by rw [Finsupp.coe_basisSingleOne]; exact Finsupp.supported_eq_span_single _ _
  have hlev : ∀ m, C.filtration m = Submodule.span (ZMod 2)
      ((Finsupp.basisSingleOne : Basis C.Generator (ZMod 2) _) '' {x | C.level x ≤ m}) :=
    fun m => by rw [Finsupp.coe_basisSingleOne]; exact Finsupp.supported_eq_span_single _ _
  have hd : ∀ x, C.d ((Finsupp.basisSingleOne : Basis C.Generator (ZMod 2) _) x) ∈
      Submodule.span (ZMod 2) ((Finsupp.basisSingleOne : Basis C.Generator (ZMod 2) _) ''
        {y | C.maslov y = C.maslov x - 1 ∧ C.level y ≤ C.level x}) := fun x => by
    rw [Finsupp.coe_basisSingleOne, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported]
    exact fun y hy => ⟨C.maslov_of_mem_support x y hy, C.level_le_of_mem_support x y hy⟩
  obtain ⟨g', hg'⟩ : ∃ g' : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] _,
      IsLevelQuasiIso (fun e => (C.grading e).toAddSubgroup)
        (fun s => (C.filtration s).toAddSubgroup) C.d.toAddMonoidHom
        (fun e => (hatGrading G' i' e).toAddSubgroup)
        (fun s => (hatFiltration G' i' s).toAddSubgroup)
        (hatDifferential G' i').toAddMonoidHom g'.toAddMonoidHom := by
    simp only [hgr, hlev] at hg ⊢
    exact exists_isLevelQuasiIso_of_roof Finsupp.basisSingleOne C.maslov C.level C.d hφ hψ hmono
      (fun a b hab => (gradedFiltered_hat G i hG).mono hab) hd
      (fun x => LinearMap.congr_fun C.d_comp_d _) g hg
  refine (GradedFiltered.filteredHomotopyEquivalent C.gradedFiltered
    (gradedFiltered_hat G' i' hG') C.isComplex.exists_level_eq_top
    (exists_hatFiltration_eq_top G' i' hG') g' hg'.map_grade hg'.map_level hg'.map_d
    (fun m e x hx hdx hy => ?_) fun m e y hy hdy => ?_).symm
  · obtain ⟨y, ⟨hy₁, hy₂⟩, hdy⟩ := hy
    obtain ⟨x', h1, h2, h3⟩ := hg'.injective m e x hx.1 hx.2 hdx ⟨y, hy₁, hy₂, hdy⟩
    exact ⟨x', ⟨h1, h2⟩, h3⟩
  · obtain ⟨x, h1, h2, h3, y', h4, h5, h6⟩ := hg'.surjective m e y hy.1 hy.2 hdy
    exact ⟨x, ⟨h1, h2⟩, h3, y', ⟨h4, h5⟩, h6⟩

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Transfer between presentations of isotopic knots.** -/
theorem filteredHomotopyEquivalent_hat_of_presents {G : Diagram n} {G' : Diagram n'}
    (hG : G.Presents K) (hG' : G'.Presents K') (hK : K.IsotopicB K') (i : Fin n) (i' : Fin n')
    {C : FilteredComplex}
    (hC : FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
      C.grading C.filtration C.d) :
    FilteredHomotopyEquivalent (hatGrading G' i') (hatFiltration G' i') (hatDifferential G' i')
      C.grading C.filtration C.d := by
  obtain ⟨start, L, hL, hLK⟩ := hG
  obtain ⟨start', hs'⟩ := Diagram.presents_iff_exists_presentsAt.1 hG'
  have hs : G.PresentsAt start K' := ⟨L, hL, hLK.trans hK⟩
  have hm := Diagram.lMoveEquiv_of_presentsAt K' G G' start start' hs hs' (fun _ => 0) (fun _ => 0)
    (fun _ => rfl) (fun a => Subsingleton.elim _ a) (fun _ => rfl) fun a => Subsingleton.elim _ a
  exact filteredHomotopyEquivalent_hat_of_lMoveEquiv hm
    (Diagram.Presents.comp_eq (K := K) ⟨start, L, hL, hLK⟩) hG'.comp_eq i i' hC

/-- **One diagram is enough.**  A complex homotopy equivalent to the hat complex of one diagram of
a knot, for one column, is a hat complex of the knot. -/
theorem isHatKnotComplex_of_presents {G : Diagram n} (hG : G.Presents K) (i : Fin n)
    {C : FilteredComplex}
    (hC : FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
      C.grading C.filtration C.d) :
    IsHatKnotComplex K C :=
  ⟨⟨n, G, hG⟩, fun _ _ hG' i' => filteredHomotopyEquivalent_hat_of_presents hG hG'
    (Knot.Link.IsotopicB.refl K) i i' hC⟩

/-- Two filtered hat complexes of one knot are filtered chain homotopy equivalent. -/
theorem IsHatKnotComplex.equivalent {C C' : FilteredComplex} (h : IsHatKnotComplex K C)
    (h' : IsHatKnotComplex K C') : C.Equivalent C' := by
  obtain ⟨n, G, hG⟩ := h.1
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  exact (h.2 _ G hG 0).symm.trans (h'.2 _ G hG 0)

end GridConcordance
