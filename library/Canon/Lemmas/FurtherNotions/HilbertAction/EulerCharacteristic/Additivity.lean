/-
The Euler characteristic of the sheaves on the Hilbert schemes of points of the plane.
-/
import Canon.Lemmas.Homology.EulerShortExact
import Canon.Lemmas.FurtherNotions.HilbertAction.AdditiveFunctions
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.FiniteCohomology
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.GradedDimensions
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The dimensions of the cohomology

The cohomology of a coherent sheaf on the Hilbert scheme has parts of finite dimension.  The
alternating sums of their dimensions are additive in the sheaf.

## Main definitions and results

* `Supplements.HilbertKTheory.eulerDimension F w`: the alternating sum of the dimensions of the
  parts of degree `w`.
* `Supplements.HilbertKTheory.eulerDimension_add`: it is additive on short exact sequences.
* `Supplements.HilbertKTheory.cohomologyShiftIso`: the cohomology of a twist.
-/

noncomputable section

open CategoryTheory Limits

-- the zero morphisms of the additive structure
attribute [local instance 2000] Preadditive.preadditiveHasZeroMorphisms

namespace Supplements.HilbertKTheory

open Functions Site GradedModule Degree

attribute [local instance] frameOrder

variable {n : ℕ} {F G H : Site {n} ⥤ ModuleCat.{0} ℂ} {S T : Finset (Frame n)}

/-- The map of the sections over an intersection. -/
def frameMapApp (f : F ⟶ G) (S : Finset (Frame n)) :
    (frameSystem F).obj S ⟶ (frameSystem G).obj S where
  app v := ModuleCat.ofHom (LinearMap.pi fun hS =>
    (f.app (frameSite S hS.down v.val)).hom ∘ₗ LinearMap.proj hS)
  naturality v w k := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
    show f.app _ (((frameSystem F).obj S).map k x hS) = ((frameSystem G).obj S).map k _ hS
    rw [frameSystem_map_apply, frameSystem_map_apply, HilbertKTheory.app_map]
    rfl

/-- The map of the systems of sections over the intersections. -/
def frameMap (f : F ⟶ G) : frameSystem F ⟶ frameSystem G where
  app := frameMapApp f
  naturality S T h := NatTrans.ext <| funext fun v => ModuleCat.hom_ext <| LinearMap.ext fun x => by
    show (frameMapApp f T).app v (((frameSystem F).map h).app v x) =
      ((frameSystem G).map h).app v ((frameMapApp f S).app v x)
    by_cases hS : S.Nonempty
    · refine funext fun hT => ?_
      refine (congrArg (f.app _) (frameSystem_trans_apply (leOfHom h) hS x hT)).trans ?_
      refine Eq.trans ?_ (frameSystem_trans_apply (leOfHom h) hS _ hT).symm
      exact HilbertKTheory.app_map _ _
    · have hx : x = 0 := funext fun hS' => (hS hS'.down).elim
      rw [hx, map_zero, map_zero, map_zero, map_zero]

section ShortExact

variable {f : F ⟶ G} {g : G ⟶ H} (hf : ∀ A, Function.Injective (f.app A))
  (hg : ∀ A, Function.Surjective (g.app A)) (hfg : ∀ A x, g.app A x = 0 ↔ ∃ y, f.app A y = x)

include hf hg hfg in
/-- A short exact sequence of sheaves gives one of the Čech complexes. -/
theorem exists_frameComplex_shortExact :
    ∃ w : FinsetComplex.map (frameMap f) ≫ FinsetComplex.map (frameMap g) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  have h : ∀ i, ∃ w : FinsetComplex.mapObj (frameMap f) i ≫ FinsetComplex.mapObj (frameMap g) i = 0,
      (ShortComplex.mk _ _ w).ShortExact := fun i => by
    have h1 : ∀ v x, (FinsetComplex.mapObj (frameMap g) i).app v x = 0 ↔
        ∃ y, (FinsetComplex.mapObj (frameMap f) i).app v y = x := fun v =>
      CechFamilies.mapObj_exact fun S _ x => ⟨fun h => by
        choose y hy using fun hS => (hfg _ (x hS)).1 (congrFun h hS)
        exact ⟨y, funext hy⟩, by
        rintro ⟨y, rfl⟩
        exact funext fun hS => (hfg _ _).2 ⟨y hS, rfl⟩⟩
    refine ⟨NatTrans.ext <| funext fun v => ModuleCat.hom_ext <| LinearMap.ext fun x =>
      (h1 v _).2 ⟨x, rfl⟩, ?_⟩
    have := mono_of_injective (FinsetComplex.mapObj (frameMap f) i) fun v =>
      CechFamilies.mapObj_injective fun S _ x y h => funext fun hS => hf _ (congrFun h hS)
    have := epi_of_surjective (FinsetComplex.mapObj (frameMap g) i) fun v =>
      CechFamilies.mapObj_surjective fun S _ y => by
        choose x hx using fun hS => hg _ (y hS)
        exact ⟨x, funext hx⟩
    exact .mk' (exact_iff_forall.2 fun v y hy => (h1 v y).1 hy) ‹_› ‹_›
  choose w hw using h
  exact ⟨HomologicalComplex.hom_ext _ _ w,
    HomologicalComplex.shortExact_of_degreewise_shortExact _ hw⟩

end ShortExact

/-- The Čech complex of the sections of one degree. -/
abbrev partComplex (F : Site {n} ⥤ ModuleCat.{0} ℂ) (w : ℤ × ℤ) :
    CochainComplex (ModuleCat.{0} ℂ) ℕ :=
  (((evaluation (Degree (basePiece n)) (ModuleCat.{0} ℂ)).obj ⟨w⟩).mapHomologicalComplex _).obj
    (FinsetComplex.complex (frameSystem F))

/-- The parts of the cohomology. -/
def cohomologyPartIso (F : Site {n} ⥤ ModuleCat.{0} ℂ) (i : ℕ) (w : ℤ × ℤ) :
    (partComplex F w).homology i ≅ (cohomology i F).obj ⟨w⟩ :=
  ((FinsetComplex.complex (frameSystem F)).sc i).mapHomologyIso ((evaluation _ _).obj ⟨w⟩)

/-- There is no cohomology where the intersections have no sections. -/
theorem subsingleton_cohomology {i : ℕ} {v : Degree (basePiece n)} (h : ∀ S hS, S.card = i + 1 →
    Subsingleton (F.obj (frameSite S hS v.val))) : Subsingleton ((cohomology i F).obj v) :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨z, hz⟩ := exists_hasClass x
    refine hz.eq_zero_iff.2 ⟨0, (map_zero _).trans ?_⟩
    refine CechFamilies.ext (H := frameSystem F) (i := i) fun S hS => funext fun hS' => ?_
    have := h S hS'.down hS
    exact Subsingleton.elim _ _

/-- There is only finitely much cohomology. -/
theorem subsingleton_cohomology_of_le {i : ℕ} (hi : Fintype.card (Frame n) ≤ i)
    (v : Degree (basePiece n)) : Subsingleton ((cohomology i F).obj v) :=
  subsingleton_cohomology fun S _ hS => absurd S.card_le_univ (by omega)

/-- The alternating sum of the dimensions of the parts of degree `w` of the cohomology. -/
def eulerDimension (F : Site {n} ⥤ ModuleCat.{0} ℂ) (w : ℤ × ℤ) : ℤ :=
  ∑ᶠ i : ℕ, (-1) ^ i * dimension (cohomology i F) w

theorem eulerDimension_eq_sum (F : Site {n} ⥤ ModuleCat.{0} ℂ) (w : ℤ × ℤ) : eulerDimension F w =
    ∑ i ∈ Finset.range (Fintype.card (Frame n)), (-1) ^ i * dimension (cohomology i F) w := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  by_contra h
  have := subsingleton_cohomology_of_le (F := F) (i := i) (by simpa using h) ⟨w⟩
  exact hi (by simp [dimension, Module.finrank_zero_of_subsingleton])

theorem IsCoherent.finite_cohomology (hF : IsCoherent F) (i : ℕ) (v : Degree (basePiece n)) :
    Module.Finite ℂ ((cohomology i F).obj v) :=
  (hF.isFinite_cohomology i).finite_obj finite_basePiece v

/-- **The Euler characteristic is additive.** -/
theorem eulerDimension_add (hF : IsCoherent F) (hG : IsCoherent G) (hH : IsCoherent H)
    (f : F ⟶ G) (g : G ⟶ H) (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact) :
    eulerDimension G = eulerDimension F + eulerDimension H := by
  have := h.mono_f
  have := h.epi_g
  obtain ⟨w, hT⟩ := exists_frameComplex_shortExact (f := f) (g := g)
    (fun A => (ModuleCat.mono_iff_injective (f.app A)).1 inferInstance)
    (fun A => (ModuleCat.epi_iff_surjective (g.app A)).1 inferInstance)
    fun A => app_eq_zero_iff h.exact
  funext v
  have hv := hT.map_of_exact
    (((evaluation (Degree (basePiece n)) (ModuleCat.{0} ℂ)).obj ⟨v⟩).mapHomologicalComplex
      (ComplexShape.up ℕ))
  have hfin {F : Site {n} ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F) (i : ℕ) :
      Module.Finite ℂ ((partComplex F v).homology i) :=
    have := hF.finite_cohomology i ⟨v⟩
    Module.Finite.equiv (cohomologyPartIso F i v).toLinearEquiv.symm
  have h0 : Subsingleton ((partComplex F v).homology (Fintype.card (Frame n))) :=
    have := subsingleton_cohomology_of_le (F := F) le_rfl ⟨v⟩
    (cohomologyPartIso F _ v).toLinearEquiv.injective.subsingleton
  have h1 := CochainComplex.sum_finrank_homology_of_shortExact hv (hfin hF) (hfin hG) (hfin hH) h0
  have h2 (F : Site {n} ⥤ ModuleCat.{0} ℂ) : eulerDimension F v =
      ∑ i ∈ Finset.range (Fintype.card (Frame n)),
        (-1) ^ i * (Module.finrank ℂ ((partComplex F v).homology i) : ℤ) := by
    rw [eulerDimension_eq_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg _ <| congrArg _
      (cohomologyPartIso F i v).toLinearEquiv.finrank_eq.symm
  rw [Pi.add_apply, h2, h2, h2]
  exact h1

/-- Isomorphic sheaves have isomorphic cohomology. -/
def cohomologyIso (e : F ≅ G) (i : ℕ) : cohomology i F ≅ cohomology i G :=
  have : IsIso (frameMap e.hom) := ⟨frameMap e.inv,
    NatTrans.ext <| funext fun _ => NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <|
      LinearMap.ext fun x => funext fun hS => Iso.hom_inv_id_apply (e.app _) (x hS),
    NatTrans.ext <| funext fun _ => NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <|
      LinearMap.ext fun x => funext fun hS => Iso.inv_hom_id_apply (e.app _) (x hS)⟩
  have (i : ℕ) : IsIso ((FinsetComplex.map (frameMap e.hom)).f i) :=
    inferInstanceAs (IsIso (FinsetComplex.mapObj (frameMap e.hom) i))
  have := HomologicalComplex.Hom.isIso_of_components (FinsetComplex.map (frameMap e.hom))
  (HomologicalComplex.homologyFunctor _ _ i).mapIso (asIso (FinsetComplex.map (frameMap e.hom)))

instance (w : ℤ × ℤ) : ((Functor.whiskeringLeft _ _ (ModuleCat.{0} ℂ)).obj
    (up (𝒜 := basePiece n) w)).Additive where
  map_add := rfl

/-- The cohomology of a twist. -/
def cohomologyShiftIso (F : Site {n} ⥤ ModuleCat.{0} ℂ) (w : ℤ × ℤ) (i : ℕ) :
    cohomology i (shift w ⋙ F) ≅ up w ⋙ cohomology i F :=
  (HomologicalComplex.homologyFunctor _ _ i).mapIso
    (FinsetComplex.mapIso (frameSystem F) ((Functor.whiskeringLeft _ _ _).obj (up w))).symm ≪≫
    ((FinsetComplex.complex (frameSystem F)).sc i).mapHomologyIso
      ((Functor.whiskeringLeft _ _ _).obj (up w))

end Supplements.HilbertKTheory

end
