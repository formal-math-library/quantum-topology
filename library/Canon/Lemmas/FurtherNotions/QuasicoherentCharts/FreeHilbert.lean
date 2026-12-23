import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.OblomkovRozansky.QuotientScheme
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Glue

/-!
# Quasi-coherent sheaves on the free flag Hilbert scheme

A quasi-coherent sheaf on the free flag Hilbert scheme is given by its modules of sections over the
intersections of the affine charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory GluedSpectra Scheme.Modules Scheme.Modules.QuasicoherentCharts

namespace OblomkovRozansky

variable {n : ℕ} (M N P : (freeHilbertScheme n).Modules)

/-- The chart of the free flag Hilbert scheme. -/
abbrev openChart (J : ChartSet n) : (freeHilbertScheme n).Opens :=
  chart (quotientRings n) J

/-- The regular functions on a chart as functions of the scheme. -/
def chartFunctions (J : ChartSet n) :
    quotientFunctions J.1 ≃+* Γ(freeHilbertScheme n, openChart J) :=
  (chartIso (quotientRings n) J).commRingCatIsoToRingEquiv

theorem fres_chartFunctions {J K : ChartSet n} (h : J ≤ K) (a : quotientFunctions J.1) :
    (freeHilbertScheme n).fres (chart_mono _ h) (chartFunctions J a) =
      chartFunctions K (quotientRestrict h a) :=
  congr($(chartIso_naturality (quotientRings n) h) a)

theorem basicOpen_chartFunctions {J K : ChartSet n} (h : J ≤ K) :
    (freeHilbertScheme n).basicOpen (chartFunctions J (overlap J.1 K.1)) = openChart K :=
  (chart_eq_basicOpen (quotientRings n) h).symm

theorem exists_openChart (J K : ChartSet n) :
    ∃ L, J ≤ L ∧ K ≤ L ∧ openChart J ⊓ openChart K ≤ openChart L :=
  ⟨J ⊔ K, le_sup_left, le_sup_right, (chart_sup _ J K).ge⟩

theorem exists_mem_openChart (x : freeHilbertScheme n) : ∃ J : ChartSet n, x ∈ openChart J :=
  TopologicalSpace.Opens.mem_iSup.1 ((iSup_chart (quotientRings n)).ge trivial)

/-- The sections over a chart. -/
def ChartSections (J : ChartSet n) : Type :=
  Γ(M, openChart J)

namespace ChartSections

variable {M} {J K : ChartSet n}

instance : AddCommGroup (ChartSections M J) :=
  inferInstanceAs (AddCommGroup Γ(M, openChart J))

instance : Module (quotientFunctions J.1) (ChartSections M J) :=
  Module.compHom Γ(M, openChart J) (chartFunctions J).toRingHom

instance : Module ℂ (ChartSections M J) :=
  Module.compHom _ (algebraMap ℂ (quotientFunctions J.1))

instance : IsScalarTower ℂ (quotientFunctions J.1) (ChartSections M J) where
  smul_assoc c a m := by
    rw [Algebra.smul_def, mul_smul]
    rfl

theorem smul_def (a : quotientFunctions J.1) (m : ChartSections M J) :
    a • m = (show ChartSections M J from chartFunctions J a • (show Γ(M, openChart J) from m)) :=
  rfl

/-- The restriction of sections to a smaller chart. -/
def restrict (h : J ≤ K) : ChartSections M J →+ ChartSections M K where
  toFun m := M.res (chart_mono _ h) m
  map_zero' := res_zero _
  map_add' := res_add _

theorem restrict_smul (h : J ≤ K) (a : quotientFunctions J.1) (m : ChartSections M J) :
    restrict h (a • m) = quotientRestrict h a • restrict h m :=
  let m' : Γ(M, openChart J) := m
  (res_smul' (chart_mono _ h) (chartFunctions J a) m').trans
    (congrArg (· • M.res (chart_mono _ h) m') (fres_chartFunctions h a))

end ChartSections

/-- The sections of a quasi-coherent sheaf over the charts. -/
def chartSheaf [M.IsQuasicoherent] : QuotientSheaf n where
  sections := ChartSections M
  restrict h := { ChartSections.restrict h with
    map_smul' c m := by
      refine (ChartSections.restrict_smul h (algebraMap ℂ _ c) m).trans ?_
      rw [AlgHom.commutes]
      rfl }
  restrict_self h m := res_self _
  restrict_restrict h h' m := res_res _ _ _
  restrict_smul := ChartSections.restrict_smul
  exists_restrict_eq {J K} h m := by
    obtain ⟨k, l, hl⟩ := exists_res_eq_fres_pow_smul_of_eq (isAffineOpen_chart _ J)
      (basicOpen_chartFunctions h) (chart_mono _ h) (show Γ(M, openChart K) from m)
    refine ⟨k, l, hl.trans ?_⟩
    rw [fres_chartFunctions, ← map_pow]
    rfl
  exists_smul_eq_zero {J K} h m hm := by
    obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_of_eq (isAffineOpen_chart _ J)
      (basicOpen_chartFunctions h) (chart_mono _ h) (show Γ(M, openChart J) from m) hm
    refine ⟨k, ?_⟩
    rw [← map_pow] at hk
    exact hk

section Maps

variable {M N P} [M.IsQuasicoherent] [N.IsQuasicoherent] [P.IsQuasicoherent]

/-- The maps on the sections over the charts. -/
def chartMap (f : M ⟶ N) : chartSheaf M ⟶ chartSheaf N where
  linear J :=
    { toFun m := f.app (openChart J) (show Γ(M, openChart J) from m)
      map_add' := map_add (f.app (openChart J)).hom
      map_smul' a := f.app_smul (chartFunctions J a) }
  map_restrict h m := app_res f (chart_mono _ h) (show Γ(M, openChart _) from m)

theorem existsUnique_chartMap (φ : chartSheaf M ⟶ chartSheaf N) :
    ∃! f : M ⟶ N, chartMap f = φ := by
  obtain ⟨f, hf, huniq⟩ := existsUnique_hom (M := M) (N := N) (V := openChart (n := n))
    (φ := fun J => (φ.linear J).toAddMonoidHom) (isAffineOpen_chart _)
    (fun J a m => by
      obtain ⟨b, rfl⟩ := (chartFunctions J).surjective a
      exact (φ.linear J).map_smul b m) (fun _ _ => chart_mono _) exists_openChart
    (fun J K h m => (φ.map_restrict h m).symm) exists_mem_openChart
  exact ⟨f, QuotientSheaf.Hom.ext (funext fun J => LinearMap.ext fun m => hf J m),
    fun g hg => huniq g fun J m => congr(($hg).linear J m)⟩

end Maps

/-- Every system of modules on the charts comes from a quasi-coherent sheaf. -/
theorem exists_iso_chartSheaf (N : QuotientSheaf n) :
    ∃ (M : (freeHilbertScheme n).Modules) (_ : M.IsQuasicoherent), Nonempty (N ≅ chartSheaf M) := by
  let _ (J : ChartSet n) : Module Γ(freeHilbertScheme n, openChart J) (N.sections J) :=
    Module.compHom _ (chartFunctions J).symm.toRingHom
  have smul_def (J : ChartSet n) (a : quotientFunctions J.1) (m : N.sections J) :
      chartFunctions J a • m = a • m :=
    congrArg (· • m) ((chartFunctions J).symm_apply_apply a)
  obtain ⟨M, hM, e, he⟩ := exists_isQuasicoherent (isAffineOpen_chart (quotientRings n))
    (D := N.sections) (fun h => chart_mono _ h)
    (fun {J K} h => { N.restrict h with
      map_smul' a m := by
        obtain ⟨b, rfl⟩ := (chartFunctions J).surjective a
        rw [smul_def, fres_chartFunctions, smul_def]
        exact N.restrict_smul h b m })
    (fun h h' => N.restrict_restrict h h') (fun {J K} _ => chartFunctions J (overlap J.1 K.1))
    basicOpen_chartFunctions (fun {J K} h m => by
      obtain ⟨k, l, hl⟩ := N.exists_restrict_eq h m
      refine ⟨k, l, ?_⟩
      rw [fres_chartFunctions, ← map_pow, smul_def]
      exact hl) (fun {J K} h m hm => by
      obtain ⟨k, hk⟩ := N.exists_smul_eq_zero h m hm
      refine ⟨k, ?_⟩
      rw [← map_pow, smul_def, hk]) exists_openChart exists_mem_openChart
  have hsmul (J : ChartSet n) (a : quotientFunctions J.1) (m : N.sections J) :
      e J (a • m) = chartFunctions J a • e J m := by
    rw [← smul_def]
    exact (e J).map_smul _ _
  let f (J : ChartSet n) : N.sections J ≃ₗ[quotientFunctions J.1] ChartSections M J :=
    { (e J).toAddEquiv with map_smul' := hsmul J }
  exact ⟨M, hM, ⟨
    { hom := ⟨fun J => (f J).toLinearMap, fun h m => (he h m).symm⟩
      inv := ⟨fun J => (f J).symm.toLinearMap, fun {J K} h m => (f K).injective <| by
        obtain ⟨m, rfl⟩ := (f J).surjective m
        refine ((f K).apply_symm_apply _).trans ?_
        refine (he h m).trans ?_
        exact congrArg (fun x => f K (N.restrict h x)) ((f J).symm_apply_apply m).symm⟩
      hom_inv_id := QuotientSheaf.Hom.ext (funext fun J => LinearMap.ext (f J).symm_apply_apply)
      inv_hom_id := QuotientSheaf.Hom.ext (funext fun J => LinearMap.ext (f J).apply_symm_apply) }⟩⟩

variable (n) in
/-- The sections over the charts, as a functor. -/
def chartFunctor : (qcProp (freeHilbertScheme n)).FullSubcategory ⥤ QuotientSheaf n where
  obj M := chartSheaf M.obj
  map f := chartMap f.hom

/-- A quasi-coherent sheaf on the free flag Hilbert scheme is a system of modules on the charts. -/
instance isEquivalence_chartFunctor : (chartFunctor n).IsEquivalence where
  faithful := ⟨fun {M N} f g h =>
    ObjectProperty.hom_ext _ ((existsUnique_chartMap (chartMap f.hom)).unique rfl h.symm)⟩
  full := ⟨fun {M N} φ => by
    obtain ⟨f, hf, -⟩ := existsUnique_chartMap φ
    exact ⟨⟨f⟩, hf⟩⟩
  essSurj := ⟨fun N => by
    obtain ⟨M, hM, ⟨e⟩⟩ := exists_iso_chartSheaf N
    exact ⟨⟨M, hM⟩, ⟨e.symm⟩⟩⟩

end OblomkovRozansky
