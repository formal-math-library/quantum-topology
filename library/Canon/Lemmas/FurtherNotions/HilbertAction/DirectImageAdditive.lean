/-
Alternating sums of the higher direct images from the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.AdditiveFunctions
import Canon.Lemmas.FurtherNotions.HilbertAction.DirectImageFinite
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The Euler characteristic of the direct images

The alternating sum of the classes of the higher direct images is additive in short exact sequences.

## Main results

* `Supplements.HilbertKTheory.directImage_eq_zero`: there are only finitely many direct images.
* `Supplements.HilbertKTheory.isAdditive_directImage`: additivity.
-/

noncomputable section

open CategoryTheory Limits

-- the zero morphisms of the additive structure
attribute [local instance 2000] Preadditive.preadditiveHasZeroMorphisms

namespace Supplements.HilbertKTheory

open Functions Site

attribute [local instance] frameOrder

section LongExact

variable {s : Finset ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q t : K}
  {e : (Site s ⥤ ModuleCat.{0} ℂ) → V}

/-- An additive function in an exact sequence. -/
theorem IsAdditive.eq_ker_add_ker (he : IsAdditive q t e) {F G H : Site s ⥤ ModuleCat.{0} ℂ}
    (hF : IsCoherent F) (hG : IsCoherent G) (hH : IsCoherent H) (f : F ⟶ G) (g : G ⟶ H)
    (h : ∀ A x, g.app A x = 0 ↔ ∃ y, f.app A y = x) :
    e F = e (isSubsheaf_ker hG f).functor + e (isSubsheaf_ker hH g).functor := by
  have h1 : (fun A => LinearMap.range (f.app A).hom) = fun A => LinearMap.ker (g.app A).hom :=
    funext fun A => Submodule.ext fun x => (h A x).symm
  have h2 : ∀ {p p' : ∀ A, Submodule ℂ (G.obj A)} (hp : IsSubsheaf G p) (hp' : IsSubsheaf G p'),
      p = p' → hp.functor = hp'.functor := by
    rintro p _ hp hp' rfl
    rfl
  rw [he.eq_ker_add_range hF hG f, h2 (isSubsheaf_range hF hG f) (isSubsheaf_ker hH g) h1]

/-- An additive function in a long exact sequence. -/
theorem IsAdditive.sum_eq_sum_add_sum (he : IsAdditive q t e)
    {F G H : ℕ → Site s ⥤ ModuleCat.{0} ℂ} (hF : ∀ i, IsCoherent (F i))
    (hG : ∀ i, IsCoherent (G i)) (hH : ∀ i, IsCoherent (H i)) (f : ∀ i, F i ⟶ G i)
    (g : ∀ i, G i ⟶ H i) (δ : ∀ i, H i ⟶ F (i + 1)) (hf : ∀ A, Function.Injective ((f 0).app A))
    (hfg : ∀ i A x, (g i).app A x = 0 ↔ ∃ y, (f i).app A y = x)
    (hgδ : ∀ i A x, (δ i).app A x = 0 ↔ ∃ y, (g i).app A y = x)
    (hδf : ∀ i A x, (f (i + 1)).app A x = 0 ↔ ∃ y, (δ i).app A y = x) {N : ℕ}
    (hN : ∀ A (x : (F N).obj A), x = 0) :
    ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • e (G i) =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • e (F i) +
        ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • e (H i) := by
  let κ : ℕ → V := fun i => e (isSubsheaf_ker (hG i) (f i)).functor
  have h : ∀ N, ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • e (F i) +
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • e (H i) - ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • e (G i) =
        κ 0 - (-1 : ℤ) ^ N • κ N := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        he.eq_ker_add_ker (hF N) (hG N) (hH N) (f N) (g N) (hfg N),
        he.eq_ker_add_ker (hG N) (hH N) (hF (N + 1)) (g N) (δ N) (hgδ N),
        he.eq_ker_add_ker (hH N) (hF (N + 1)) (hG (N + 1)) (δ N) (f (N + 1)) (hδf N)]
      linear_combination (norm := module) ih
  have h0 : κ 0 = 0 := he.eq_zero ((isSubsheaf_ker (hG 0) (f 0)).isCoherent (hF 0)) fun A x =>
    Subtype.ext (hf A (x.2.trans (map_zero _).symm))
  have hN' : κ N = 0 := he.eq_zero ((isSubsheaf_ker (hG N) (f N)).isCoherent (hF N)) fun A x =>
    Subtype.ext (hN A _)
  have h1 := h N
  rw [h0, hN', smul_zero, sub_zero, sub_eq_zero] at h1
  exact h1.symm

end LongExact

variable {n : ℕ} {F G H : Site {n, n + 1} ⥤ ModuleCat.{0} ℂ} {S T : Finset (Frame n)}

/-- The map of the sections over the inverse images. -/
def cechMapApp (f : F ⟶ G) (S : Finset (Frame n)) :
    (cechSystem F).obj S ⟶ (cechSystem G).obj S where
  app A := ModuleCat.ofHom (LinearMap.pi fun hS =>
    (f.app (fibreSite S hS.down A)).hom ∘ₗ LinearMap.proj hS)
  naturality A B k := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
    show f.app _ (((cechSystem F).obj S).map k x hS) = ((cechSystem G).obj S).map k _ hS
    rw [cechSystem_map_apply, cechSystem_map_apply, app_map]
    rfl

/-- The map of the systems of sections over the inverse images. -/
def cechMap (f : F ⟶ G) : cechSystem F ⟶ cechSystem G where
  app := cechMapApp f
  naturality S T h := NatTrans.ext <| funext fun A => ModuleCat.hom_ext <| LinearMap.ext fun x => by
    show (cechMapApp f T).app A (((cechSystem F).map h).app A x) =
      ((cechSystem G).map h).app A ((cechMapApp f S).app A x)
    by_cases hS : S.Nonempty
    · refine funext fun hT => ?_
      refine (congrArg (f.app _) (cechSystem_trans_apply (leOfHom h) hS x hT)).trans ?_
      refine Eq.trans ?_ (cechSystem_trans_apply (leOfHom h) hS _ hT).symm
      exact app_map _ _
    · have hx : x = 0 := funext fun hS' => (hS hS'.down).elim
      rw [hx, map_zero, map_zero, map_zero, map_zero]

section ShortExact

variable {f : F ⟶ G} {g : G ⟶ H} (hf : ∀ A, Function.Injective (f.app A))
  (hg : ∀ A, Function.Surjective (g.app A)) (hfg : ∀ A x, g.app A x = 0 ↔ ∃ y, f.app A y = x)

include hf hg hfg in
/-- A short exact sequence of sheaves gives one of the Čech complexes. -/
theorem exists_cech_shortExact :
    ∃ w : FinsetComplex.map (cechMap f) ≫ FinsetComplex.map (cechMap g) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  have h : ∀ i, ∃ w : FinsetComplex.mapObj (cechMap f) i ≫ FinsetComplex.mapObj (cechMap g) i = 0,
      (ShortComplex.mk _ _ w).ShortExact := fun i => by
    refine exists_shortExact _ _ (fun A => CechFamilies.mapObj_injective fun S _ x y h =>
        funext fun hS => hf _ (congrFun h hS))
      (fun A => CechFamilies.mapObj_surjective fun S _ y => ?_)
      fun A => CechFamilies.mapObj_exact fun S _ x => ⟨fun h => ?_, ?_⟩
    · choose x hx using fun hS => hg _ (y hS)
      exact ⟨x, funext hx⟩
    · choose y hy using fun hS => (hfg _ (x hS)).1 (congrFun h hS)
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun hS => (hfg _ _).2 ⟨y hS, rfl⟩
  choose w hw using h
  exact ⟨HomologicalComplex.hom_ext _ _ w,
    HomologicalComplex.shortExact_of_degreewise_shortExact _ hw⟩

end ShortExact

/-- There are only finitely many higher direct images. -/
theorem directImage_eq_zero {i : ℕ} (hi : Fintype.card (Frame n) ≤ i) {A : Site {n + 1}}
    (x : (directImage i F).obj A) : x = 0 := by
  obtain ⟨z, hz⟩ := exists_hasClass x
  refine hz.eq_zero_iff.2 ⟨0, (map_zero _).trans ?_⟩
  refine CechFamilies.ext (H := cechSystem F) (i := i) fun S hS => ?_
  have h := S.card_le_univ
  omega

variable {K : Type*} [Field K] {q t : K}

/-- The alternating sum of the classes of the direct images is finite. -/
theorem finsum_directImage (hF : IsCoherent F) {N : ℕ} (hN : Fintype.card (Frame n) ≤ N) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F) =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • sheafClass q t (directImage i F) :=
  finsum_eq_sum_of_support_subset _ fun i hi => by
    by_contra h
    refine hi ?_
    beta_reduce
    rw [(isAdditive_sheafClass _).eq_zero (hF.directImage i) fun A => directImage_eq_zero (hN.trans
      (by simpa using h)), smul_zero]

theorem finsum_directImage_add (hF : IsCoherent F) (hG : IsCoherent G) (hH : IsCoherent H)
    (f : F ⟶ G) (g : G ⟶ H) (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i G) =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F) +
        ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i H) := by
  have := h.mono_f
  have := h.epi_g
  obtain ⟨w, hT⟩ := exists_cech_shortExact (f := f) (g := g)
    (fun A => (ModuleCat.mono_iff_injective (f.app A)).1 inferInstance)
    (fun A => (ModuleCat.epi_iff_surjective (g.app A)).1 inferInstance)
    fun A => app_eq_zero_iff h.exact
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (Frame n) ≤ N := ⟨_, le_rfl⟩
  rw [finsum_directImage hF hN, finsum_directImage hG hN, finsum_directImage hH hN]
  obtain ⟨δ, h₂, h₃, h₁⟩ := exists_longExact hT
  refine (isAdditive_sheafClass _).sum_eq_sum_add_sum hF.directImage hG.directImage hH.directImage
    (fun i => HomologicalComplex.homologyMap (FinsetComplex.map (cechMap f)) i)
    (fun i => HomologicalComplex.homologyMap (FinsetComplex.map (cechMap g)) i) δ (fun A => ?_) h₂
    h₃
    h₁ fun A => directImage_eq_zero hN
  refine homologyMap_zero_injective _ (CechFamilies.mapObj_injective fun S _ x y h => ?_)
  exact funext fun hS => (ModuleCat.mono_iff_injective (f.app _)).1 inferInstance (congrFun h hS)

/-- Isomorphic sheaves have isomorphic direct images. -/
def directImageIso (e : F ≅ G) (i : ℕ) : directImage i F ≅ directImage i G :=
  have : IsIso (cechMap e.hom) := ⟨cechMap e.inv,
    NatTrans.ext <| funext fun _ => NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <|
      LinearMap.ext fun x => funext fun hS => Iso.hom_inv_id_apply (e.app _) (x hS),
    NatTrans.ext <| funext fun _ => NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <|
      LinearMap.ext fun x => funext fun hS => Iso.inv_hom_id_apply (e.app _) (x hS)⟩
  have (i : ℕ) : IsIso ((FinsetComplex.map (cechMap e.hom)).f i) :=
    inferInstanceAs (IsIso (FinsetComplex.mapObj (cechMap e.hom) i))
  have := HomologicalComplex.Hom.isIso_of_components (FinsetComplex.map (cechMap e.hom))
  (HomologicalComplex.homologyFunctor _ _ i).mapIso (asIso (FinsetComplex.map (cechMap e.hom)))

instance (s : Finset ℕ) (w : ℤ × ℤ) : ((Functor.whiskeringLeft _ _ (ModuleCat.{0} ℂ)).obj
    (shift (s := s) w)).Additive where
  map_add := rfl

/-- The direct images commute with twists. -/
def directImageShiftIso (F : Site {n, n + 1} ⥤ ModuleCat.{0} ℂ) (w : ℤ × ℤ) (i : ℕ) :
    directImage i (shift w ⋙ F) ≅ shift w ⋙ directImage i F :=
  (HomologicalComplex.homologyFunctor _ _ i).mapIso
    (FinsetComplex.mapIso (cechSystem F) ((Functor.whiskeringLeft _ _ _).obj (shift w))).symm ≪≫
    ((FinsetComplex.complex (cechSystem F)).sc i).mapHomologyIso
      ((Functor.whiskeringLeft _ _ _).obj (shift w))

/-- **The alternating sum of the classes of the direct images is additive.** -/
theorem isAdditive_directImage : IsAdditive q t fun F : Site {n, n + 1} ⥤ ModuleCat.{0} ℂ =>
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F) where
  eq_add := finsum_directImage_add
  eq_smul {F G} hF hG w e := by
    rw [finsum_directImage hF le_rfl, finsum_directImage hG le_rfl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(isAdditive_sheafClass _).eq_smul (hF.directImage i) (hG.directImage i) w
      (directImageIso e i ≪≫ directImageShiftIso F w i), smul_comm]

end Supplements.HilbertKTheory

end
