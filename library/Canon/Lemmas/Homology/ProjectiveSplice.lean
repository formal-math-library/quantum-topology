/-
Projective resolutions that continue the first three terms of a given complex.
-/
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Projective resolutions continuing a complex that is exact in low degrees

Let `K` be a chain complex in an abelian category with enough projective objects, and suppose
that `K.X 0`, `K.X 1` and `K.X 2` are projective, that `ε : K.X 0 ⟶ Z` is an epimorphism whose
kernel is the image of `K.d 1 0`, and that `K` is exact in degree `1`.  Then the three terms
`K.X 2 ⟶ K.X 1 ⟶ K.X 0` are the beginning of a projective resolution of `Z`: one continues them
with syzygies.  Since the homology of a complex in degrees `0` and `1` only depends on these
three terms, an additive functor applied to `K` and to this resolution gives the same homology in
degrees `0` and `1`.  Nothing is assumed on `K` in degrees `≥ 3`, nor on its homology in
degrees `≥ 2`.

## Main definitions and results

* `CategoryTheory.ProjectiveResolution.spliceComplex K`: the complex that agrees with `K` in
  degrees `≤ 2` and is continued by syzygies.
* `CategoryTheory.ProjectiveResolution.splice`: it is a projective resolution of `Z`.
* `CategoryTheory.ProjectiveResolution.mapSpliceHomologyIso`: an additive functor applied to
  `K` and to `spliceComplex K` gives the same homology in degrees `0` and `1`.
* `CategoryTheory.ProjectiveResolution.ofExact`: if all terms of `K` are projective and `K` is
  exact in every positive degree, then `K` itself is a projective resolution of `Z`.
-/

universe v u v' u'

namespace CategoryTheory.ProjectiveResolution

open Category Limits Projective

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]

set_option backward.isDefEq.respectTransparency.types false in
/-- The chain complex that agrees with `K` in degrees `0`, `1`, `2`, with the differentials
of `K` between them, and whose term in degree `n + 3` is a projective object mapping onto the
kernel of the differential from degree `n + 2` to degree `n + 1`. -/
noncomputable def spliceComplex (K : ChainComplex C ℕ) : ChainComplex C ℕ :=
  ChainComplex.mk (K.X 0) (K.X 1) (K.X 2) (K.d 1 0) (K.d 2 1) (K.d_comp_d 2 1 0)
    (fun S => ⟨syzygies S.f, Projective.d S.f, by simp⟩)

/-- The first differential of `spliceComplex K` is that of `K`. -/
theorem spliceComplex_d_1_0 (K : ChainComplex C ℕ) : (spliceComplex K).d 1 0 = K.d 1 0 :=
  ChainComplex.mk_d_1_0 ..

/-- The second differential of `spliceComplex K` is that of `K`. -/
theorem spliceComplex_d_2_1 (K : ChainComplex C ℕ) : (spliceComplex K).d 2 1 = K.d 2 1 :=
  ChainComplex.mk_d_2_1 ..

set_option backward.isDefEq.respectTransparency.types false in
/-- The complex `spliceComplex K` is exact in every degree `≥ 2`. -/
theorem spliceComplex_exactAt_add_two (K : ChainComplex C ℕ) (n : ℕ) :
    (spliceComplex K).ExactAt (n + 2) := by
  change (spliceComplex K).ExactAt (n + 1 + 1)
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1 + 1) (n + 1 + 1) (n + 1) (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', spliceComplex,
    ChainComplex.mk, ChainComplex.of_d]
  match n with
  | 0 => apply exact_d_f
  | n + 1 => apply exact_d_f

set_option backward.isDefEq.respectTransparency false in
/-- The complex `spliceComplex K` is exact in degree `1` when `K` is. -/
theorem spliceComplex_exactAt_one (K : ChainComplex C ℕ) (h₁ : K.ExactAt 1) :
    (spliceComplex K).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)] at h₁ ⊢
  refine (ShortComplex.exact_iff_of_iso ?_).1 h₁
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [spliceComplex_d_2_1]) (by simp [spliceComplex_d_1_0])

set_option backward.isDefEq.respectTransparency false in
/-- The terms of `spliceComplex K` are projective when the first three terms of `K` are. -/
theorem projective_spliceComplex_X (K : ChainComplex C ℕ) [Projective (K.X 0)]
    [Projective (K.X 1)] [Projective (K.X 2)] (n : ℕ) : Projective ((spliceComplex K).X n) := by
  obtain (_ | _ | _ | n) := n
  · exact inferInstanceAs (Projective (K.X 0))
  · exact inferInstanceAs (Projective (K.X 1))
  · exact inferInstanceAs (Projective (K.X 2))
  · exact Projective.projective_over _

set_option backward.isDefEq.respectTransparency false in
/-- The morphism from `spliceComplex K` to `Z` in degree `0` given by a morphism
`ε : K.X 0 ⟶ Z` that vanishes on the image of `K.d 1 0`. -/
noncomputable def spliceπ (K : ChainComplex C ℕ) {Z : C} (ε : K.X 0 ⟶ Z) (w : K.d 1 0 ≫ ε = 0) :
    spliceComplex K ⟶ (ChainComplex.single₀ C).obj Z :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ε, by rw [spliceComplex_d_1_0]; exact w⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- **Splicing.**  Let `K` be a chain complex whose terms in degrees `0`, `1`, `2` are
projective, let `ε : K.X 0 ⟶ Z` be an epimorphism such that `K.X 1 ⟶ K.X 0 ⟶ Z` is exact, and
let `K` be exact in degree `1`.  Then `spliceComplex K`, with `ε`, is a projective resolution of
`Z`. -/
noncomputable def splice (K : ChainComplex C ℕ) [Projective (K.X 0)] [Projective (K.X 1)]
    [Projective (K.X 2)] {Z : C} (ε : K.X 0 ⟶ Z) [Epi ε] (w : K.d 1 0 ≫ ε = 0)
    (h₀ : (ShortComplex.mk _ _ w).Exact) (h₁ : K.ExactAt 1) : ProjectiveResolution Z where
  complex := spliceComplex K
  projective := projective_spliceComplex_X K
  π := spliceπ K ε w
  quasiIso := ⟨fun n => by
    obtain (_ | _ | n) := n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨h₀, by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [spliceComplex_d_1_0]) (by simp [spliceπ])
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · exact spliceComplex_exactAt_one K h₁
      · apply ChainComplex.exactAt_succ_single_obj
    · rw [quasiIsoAt_iff_exactAt']
      · exact spliceComplex_exactAt_add_two K n
      · apply ChainComplex.exactAt_succ_single_obj⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D]

set_option backward.isDefEq.respectTransparency false in
/-- An additive functor applied to `spliceComplex K` and to `K` gives isomorphic short
complexes around degree `1`. -/
noncomputable def mapSpliceScOneIso (K : ChainComplex C ℕ) (F : C ⥤ D) [F.Additive] :
    ((F.mapHomologicalComplex _).obj (spliceComplex K)).sc' 2 1 0 ≅
      ((F.mapHomologicalComplex _).obj K).sc' 2 1 0 :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [spliceComplex_d_2_1]) (by simp [spliceComplex_d_1_0])

set_option backward.isDefEq.respectTransparency false in
/-- An additive functor applied to `spliceComplex K` and to `K` gives isomorphic short
complexes around degree `0`. -/
noncomputable def mapSpliceScZeroIso (K : ChainComplex C ℕ) (F : C ⥤ D) [F.Additive] :
    ((F.mapHomologicalComplex _).obj (spliceComplex K)).sc' 1 0 0 ≅
      ((F.mapHomologicalComplex _).obj K).sc' 1 0 0 :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [spliceComplex_d_1_0]) (by simp)

/-- An additive functor applied to `spliceComplex K` and to `K` gives the same homology in
degree `1`. -/
noncomputable def mapSpliceHomologyOneIso (K : ChainComplex C ℕ) (F : C ⥤ D) [F.Additive] :
    ((F.mapHomologicalComplex _).obj (spliceComplex K)).homology 1 ≅
      ((F.mapHomologicalComplex _).obj K).homology 1 :=
  ShortComplex.homologyMapIso
      (((F.mapHomologicalComplex _).obj (spliceComplex K)).isoSc' 2 1 0 (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso (mapSpliceScOneIso K F) ≪≫
    (ShortComplex.homologyMapIso
      (((F.mapHomologicalComplex _).obj K).isoSc' 2 1 0 (by simp) (by simp))).symm

/-- An additive functor applied to `spliceComplex K` and to `K` gives the same homology in
degree `0`. -/
noncomputable def mapSpliceHomologyZeroIso (K : ChainComplex C ℕ) (F : C ⥤ D) [F.Additive] :
    ((F.mapHomologicalComplex _).obj (spliceComplex K)).homology 0 ≅
      ((F.mapHomologicalComplex _).obj K).homology 0 :=
  ShortComplex.homologyMapIso
      (((F.mapHomologicalComplex _).obj (spliceComplex K)).isoSc' 1 0 0 (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso (mapSpliceScZeroIso K F) ≪≫
    (ShortComplex.homologyMapIso
      (((F.mapHomologicalComplex _).obj K).isoSc' 1 0 0 (by simp) (by simp))).symm

/-- An additive functor applied to `spliceComplex K` and to `K` gives the same homology in
degrees `0` and `1`. -/
noncomputable def mapSpliceHomologyIso (K : ChainComplex C ℕ) (F : C ⥤ D) [F.Additive] :
    ∀ (i : ℕ), i ≤ 1 → (((F.mapHomologicalComplex _).obj (spliceComplex K)).homology i ≅
      ((F.mapHomologicalComplex _).obj K).homology i)
  | 0, _ => mapSpliceHomologyZeroIso K F
  | 1, _ => mapSpliceHomologyOneIso K F
  | (n + 2), h => absurd h (by omega)

omit [EnoughProjectives C] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A chain complex `K` of projective objects that is exact in positive degrees, with an
epimorphism `ε : K.X 0 ⟶ Z` such that `K.X 1 ⟶ K.X 0 ⟶ Z` is exact, is a projective resolution
of `Z`. -/
noncomputable def ofExact (K : ChainComplex C ℕ) [∀ n, Projective (K.X n)] {Z : C}
    (ε : K.X 0 ⟶ Z) [Epi ε] (w : K.d 1 0 ≫ ε = 0) (h₀ : (ShortComplex.mk _ _ w).Exact)
    (h : ∀ n, K.ExactAt (n + 1)) : ProjectiveResolution Z where
  complex := K
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ε, w⟩
  quasiIso := ⟨fun n => by
    obtain (_ | n) := n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨h₀, by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      all_goals simp
    · rw [quasiIsoAt_iff_exactAt']
      · exact h n
      · apply ChainComplex.exactAt_succ_single_obj⟩

end CategoryTheory.ProjectiveResolution
