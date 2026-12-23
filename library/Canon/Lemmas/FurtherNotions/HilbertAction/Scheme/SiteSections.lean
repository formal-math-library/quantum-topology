import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Weight
import Canon.Lemmas.FurtherNotions.HilbertAction.Fractions
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.ChartSections
import Canon.Lemmas.QuantumGroup.RepFd.InternalSum

/-!
# The sections of each degree of an equivariant sheaf

The sections of each degree over the charts, with the products with homogeneous functions, are a
functor on the category of the charts with a degree.

## Main definitions and results

* `Supplements.HilbertKTheory.siteSections`: this functor, with the instances of `Functor.Full`
  and `Functor.Faithful` for its dependence on the sheaf.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.GluedSpectra
open ComplementaryLemmas MatrixFactorization

namespace Supplements.HilbertKTheory

open Functions Site

attribute [local instance] semilatticeSupChartSet

variable {s : Finset ℕ}

namespace ChartSections

variable {E : (flagScheme s).Modules} {M N P : ChartSet s}

theorem restrict_self (h : M ≤ M) (m : ChartSections E M) : restrict E h m = m :=
  res_self _

theorem restrict_restrict (h : M ≤ N) (h' : N ≤ P) (m : ChartSections E M) :
    restrict E h' (restrict E h m) = restrict E (h.trans h') m :=
  res_res _ _ _

theorem restrict_complex_smul (h : M ≤ N) (c : ℂ) (m : ChartSections E M) :
    restrict E h (c • m) = c • restrict E h m := by
  rw [← algebraMap_smul (Functions M.1), map_smulₛₗ, ← algebraMap_smul (Functions N.1)]
  exact congrArg (· • restrict E h m) ((res h).commutes c)

end ChartSections

/-- The sections of one degree over a chart. -/
def degreePart {E : (flagScheme s).Modules} [E.IsQuasicoherent]
    (φ : SheafEquivariance torus (flagOver s) E) (M : ChartSet s) (w : ℤ × ℤ) :
    Submodule ℂ (ChartSections E M) :=
  weightVectors (chartRep M φ) (weightHom w)

section Sections

variable {E : (flagScheme s).Modules} [E.IsQuasicoherent]
  {φ : SheafEquivariance torus (flagOver s) E} {A B C : Site s}

theorem mem_degreePart {M : ChartSet s} {w : ℤ × ℤ} {m : ChartSections E M} :
    m ∈ degreePart φ M w ↔ ∀ τ, chartRep M φ τ m = (character τ w : ℂ) • m :=
  Iff.rfl

theorem smul_restrict_mem_degreePart (f : A ⟶ B) {m : ChartSections E A.1}
    (hm : m ∈ degreePart φ A.1 A.2) :
    Hom.fn f • ChartSections.restrict E (Hom.le f) m ∈ degreePart φ B.1 B.2 :=
  mem_degreePart.2 fun τ => by
    rw [chartRep_smul, ← restrict_chartRep, mem_degreePart.1 hm, Hom.mem f τ,
      ChartSections.restrict_complex_smul, smul_assoc, smul_comm (Hom.fn f), smul_smul,
      ← Units.val_mul, ← character_add, sub_add_cancel]

variable (φ) in
/-- The product of a homogeneous function with the restriction of a section. -/
def degreeMap (f : A ⟶ B) : degreePart φ A.1 A.2 →ₗ[ℂ] degreePart φ B.1 B.2 where
  toFun m := ⟨_, smul_restrict_mem_degreePart f m.2⟩
  map_add' m n := Subtype.ext <|
    (congrArg (Hom.fn f • ·) (map_add (ChartSections.restrict E (Hom.le f)) m.1 n.1)).trans
      (smul_add _ _ _)
  map_smul' c m := Subtype.ext <|
    (congrArg (Hom.fn f • ·) (ChartSections.restrict_complex_smul (Hom.le f) c m.1)).trans
      (smul_comm _ _ _)

end Sections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

instance (E : EquivariantQcSheaf torus (flagOver s)) :
    SheafOfModules.IsQuasicoherent (R := (flagScheme s).ringCatSheaf) E.sheaf :=
  E.quasicoherent

/-- **The sections of each degree** of an equivariant sheaf over the charts. -/
def siteSections (E : EquivariantQcSheaf torus (flagOver s)) : Site s ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (degreePart E.equivariance A.1 A.2)
  map f := ModuleCat.ofHom (degreeMap E.equivariance f)
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <|
    (one_smul _ _).trans (ChartSections.restrict_self (Hom.le (𝟙 A)) m.1)
  map_comp {A B C} f g := ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <| by
    show (res (Hom.le g) (Hom.fn f) * Hom.fn g) • ChartSections.restrict E.sheaf _ m.1 =
      Hom.fn g • ChartSections.restrict E.sheaf (Hom.le g)
        (Hom.fn f • ChartSections.restrict E.sheaf (Hom.le f) m.1)
    rw [map_smulₛₗ, smul_smul, mul_comm, ChartSections.restrict_restrict]
    rfl

variable {E F : EquivariantQcSheaf torus (flagOver s)}

/-- A map of sheaves on the sections over a chart. -/
def chartMap (f : E.sheaf ⟶ F.sheaf) (M : ChartSet s) :
    ChartSections E.sheaf M →ₗ[Functions M.1] ChartSections F.sheaf M where
  toFun m := f.app (openChart M) (show Γ(E.sheaf, openChart M) from m)
  map_add' := map_add (f.app (openChart M)).hom
  map_smul' a := f.app_smul (chartFunctions M a)

theorem chartMap_restrict (f : E.sheaf ⟶ F.sheaf) {M N : ChartSet s} (h : M ≤ N)
    (m : ChartSections E.sheaf M) : chartMap f N (ChartSections.restrict E.sheaf h m) =
      ChartSections.restrict F.sheaf h (chartMap f M m) :=
  QuasicoherentCharts.app_res f (chart_mono _ h) (show Γ(E.sheaf, openChart M) from m)

/-- The character `q ^ a * t ^ b` for `w = (a, b)` as a function on the torus. -/
def characterFunction (w : ℤ × ℤ) : Γ(torus.left, ⊤) :=
  torusFunctionEquiv.symm ⟨weightHom w, weightHom_mem w⟩

theorem pointValue_characterFunction (w : ℤ × ℤ) (τ : ℂˣ × ℂˣ) :
    pointValue (torusPoint (𝟙_ _) τ) (characterFunction w) = weightHom w τ := by
  rw [← torusFunctionEquiv_apply, characterFunction, RingEquiv.apply_symm_apply]

/-- **The maps that change the action by a character** in terms of the sections over the charts. -/
theorem comp_map_eq_iff_chartRep {f : E.sheaf ⟶ F.sheaf} {w : ℤ × ℤ} :
    E.equivariance.iso.hom ≫ (Scheme.Modules.pullback (snd torus (flagOver s)).left).map f =
      (Scheme.Modules.pullback (γ[torus, flagOver s] : torus ⊗ flagOver s ⟶ _).left).map f ≫
        F.equivariance.iso.hom ≫
          globalSMul _ ((fst torus (flagOver s)).left.appTop (characterFunction w)) ↔
    ∀ M τ m, chartMap f M (chartRep M E.equivariance τ m) =
      weightHom w τ • chartRep M F.equivariance τ (chartMap f M m) := by
  let (M : ChartSet s) : Module ℂ Γ(F.sheaf, openChart M) :=
    inferInstanceAs (Module ℂ (ChartSections F.sheaf M))
  refine (comp_map_eq_iff_actionAtPoint torusFunctionEquiv torusFunctionEquiv_apply
    (isAffineOpen_chart _) exists_mem_openChart isStableOpen_openChart
    (fun M c m => ChartSections.complex_smul_eq (E := F.sheaf) (M := M) c m)).trans ?_
  refine forall₃_congr fun M τ m => iff_of_eq (congrArg₂ (· = ·) ?_ ?_)
  · rw [chartRep_apply]
    rfl
  · rw [chartRep_apply, appLE_pointSection_appTop_fst, pointValue_characterFunction]
    exact (ChartSections.complex_smul_eq _ _).symm

/-- **The equivariant maps** are those that commute with the action on the sections over the
charts. -/
theorem comm_iff_chartRep {f : E.sheaf ⟶ F.sheaf} :
    E.equivariance.iso.hom ≫
        (Scheme.Modules.pullback (snd torus (flagOver s)).left).map f =
      (Scheme.Modules.pullback (γ[torus, flagOver s] : torus ⊗ flagOver s ⟶ _).left).map f ≫
        F.equivariance.iso.hom ↔
    ∀ M τ m, chartMap f M (chartRep M E.equivariance τ m) =
      chartRep M F.equivariance τ (chartMap f M m) := by
  have h1 : characterFunction 0 = 1 := torusFunctionEquiv.symm_apply_eq.2 <| by
    rw [map_one]
    exact Subtype.ext (funext fun τ => congrArg Units.val (character_zero τ))
  have h := comp_map_eq_iff_chartRep (f := f) (w := 0)
  simp only [weightHom_apply, character_zero, Units.val_one, one_smul] at h
  rw [h1, map_one, map_one] at h
  exact (iff_of_eq (congrArg (_ = _ ≫ ·) (Category.comp_id _).symm)).trans h

/-- The sections over a chart are sums of those of the different degrees. -/
theorem isInternal_degreePart (E : EquivariantQcSheaf torus (flagOver s)) (M : ChartSet s) :
    DirectSum.IsInternal (degreePart E.equivariance M) :=
  isInternal_weights (chartRep_mem_regularMaps M E.equivariance)

/-- A map of equivariant sheaves on the sections of each degree. -/
def siteMap (f : E ⟶ F) : siteSections E ⟶ siteSections F where
  app A := ModuleCat.ofHom (((chartMap f.hom A.1).restrictScalars ℂ).restrict fun _ =>
    map_mem_weightVectors _ (comm_iff_chartRep.1 f.comm A.1))
  naturality A B g := ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <| by
    refine ((chartMap f.hom B.1).map_smul (Hom.fn g) _).trans ?_
    exact congrArg (Hom.fn g • ·) (chartMap_restrict f.hom (Hom.le g) m.1)

variable (s) in
/-- The sections of each degree, as a functor. -/
def toSite : EquivariantQcSheaf torus (flagOver s) ⥤ Site s ⥤ ModuleCat.{0} ℂ where
  obj := siteSections
  map := siteMap

/-- Maps on the sections over a chart agree if they agree on those of each degree. -/
theorem linearMap_ext_degreePart {M : ChartSet s} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : ChartSections E.sheaf M →ₗ[ℂ] V}
    (h : ∀ w, ∀ m ∈ degreePart E.equivariance M w, f m = g m) (m : ChartSections E.sheaf M) :
    f m = g m :=
  LinearMap.congr_fun ((isInternal_degreePart E M).linearMap_ext h) m

instance : (toSite s).Faithful where
  map_injective {_ _ f g} h := EquivariantQcSheaf.Hom.ext <|
    QuasicoherentCharts.hom_ext_of_app (isAffineOpen_chart _) exists_mem_openChart fun M =>
      linearMap_ext_degreePart (f := (chartMap f.hom M).restrictScalars ℂ)
        (g := (chartMap g.hom M).restrictScalars ℂ)
        fun w m hm => congrArg Subtype.val (congr(($h).app (M, w) ⟨m, hm⟩))

/-! ### Maps from the sections of each degree -/

section Full

variable (g : siteSections E ⟶ siteSections F)

theorem app_degreeMap {A B : Site s} (f : A ⟶ B) (m : degreePart E.equivariance A.1 A.2) :
    g.app B (degreeMap E.equivariance f m) = degreeMap F.equivariance f (g.app A m) :=
  congr($(g.naturality f) m)

/-- A natural map on the sections of all degrees over a chart. -/
theorem exists_linearMap (M : ChartSet s) :
    ∃ L : ChartSections E.sheaf M →ₗ[ℂ] ChartSections F.sheaf M,
      ∀ w (m : degreePart E.equivariance M w), L m = (g.app (M, w) m).1 :=
  ⟨(isInternal_degreePart E M).lsum fun w =>
    (degreePart F.equivariance M w).subtype ∘ₗ (g.app (M, w)).hom,
    fun _ m => (isInternal_degreePart E M).lsum_apply_of_mem _ m.2⟩

variable {g} {L : ∀ M, ChartSections E.sheaf M →ₗ[ℂ] ChartSections F.sheaf M}
  (hL : ∀ M w (m : degreePart E.equivariance M w), L M m = (g.app (M, w) m).1)
include hL

/-- It commutes with products and restrictions. -/
theorem linearMap_smul_restrict {A B : Site s} (f : A ⟶ B) {m : ChartSections E.sheaf A.1}
    (hm : m ∈ degreePart E.equivariance A.1 A.2) :
    L B.1 (Hom.fn f • ChartSections.restrict E.sheaf (Hom.le f) m) =
      Hom.fn f • ChartSections.restrict F.sheaf (Hom.le f) (L A.1 m) := by
  refine (hL B.1 B.2 (degreeMap E.equivariance f ⟨m, hm⟩)).trans ?_
  refine (congrArg Subtype.val (app_degreeMap g f ⟨m, hm⟩)).trans ?_
  exact congrArg (Hom.fn f • ChartSections.restrict F.sheaf (Hom.le f) ·) (hL A.1 A.2 ⟨m, hm⟩).symm

theorem linearMap_smul (M : ChartSet s) (f : Functions M.1) (m : ChartSections E.sheaf M) :
    L M (f • m) = f • L M m := by
  induction f using DirectSum.Decomposition.inductionOn (piece M.1) with
  | zero => rw [zero_smul, zero_smul, map_zero]
  | @homogeneous v f =>
    refine linearMap_ext_degreePart (f := L M ∘ₗ DistribSMul.toLinearMap ℂ _ f.1)
      (g := DistribSMul.toLinearMap ℂ _ f.1 ∘ₗ L M) (fun w m hm => ?_) m
    have h := linearMap_smul_restrict hL (mulHom (M, w) f.2) hm
    rw [ChartSections.restrict_self, ChartSections.restrict_self] at h
    exact h
  | add f f' hf hf' => rw [add_smul, map_add, hf, hf', add_smul]

theorem linearMap_restrict {M N : ChartSet s} (h : M ≤ N) (m : ChartSections E.sheaf M) :
    L N (ChartSections.restrict E.sheaf h m) = ChartSections.restrict F.sheaf h (L M m) := by
  let r (E : EquivariantQcSheaf torus (flagOver s)) :
      ChartSections E.sheaf M →ₗ[ℂ] ChartSections E.sheaf N :=
    { toFun := ChartSections.restrict E.sheaf h
      map_add' := map_add _
      map_smul' := ChartSections.restrict_complex_smul h }
  refine linearMap_ext_degreePart (f := L N ∘ₗ r E) (g := r F ∘ₗ L M) (fun w m hm => ?_) m
  have h := linearMap_smul_restrict hL (restrict (A := (M, w)) (B := (N, w)) h rfl) hm
  rw [restrict_fn, one_smul, one_smul] at h
  exact h

end Full

instance : (toSite s).Full where
  map_surjective {E F} g := by
    choose L hL using exists_linearMap g
    obtain ⟨f, hf, -⟩ := QuasicoherentCharts.existsUnique_hom (M := E.sheaf) (N := F.sheaf)
      (V := openChart) (φ := fun M => (L M).toAddMonoidHom) (isAffineOpen_chart _)
      (fun M a m => by
        obtain ⟨b, rfl⟩ := (chartFunctions M).surjective a
        exact linearMap_smul hL M b m) (fun _ _ => chart_mono _)
      (fun M N => ⟨M ⊔ N, le_sup_left, le_sup_right, (chart_sup _ M N).ge⟩)
      (fun M N h m => (linearMap_restrict hL h m).symm) exists_mem_openChart
    have hf (M) (m : ChartSections E.sheaf M) : chartMap f M m = L M m := hf M m
    refine ⟨⟨f, comm_iff_chartRep.2 fun M τ m => ?_⟩, ?_⟩
    · refine linearMap_ext_degreePart (f := (chartMap f M).restrictScalars ℂ ∘ₗ
        chartRep M E.equivariance τ) (g := chartRep M F.equivariance τ ∘ₗ
          (chartMap f M).restrictScalars ℂ) (fun w m hm => ?_) m
      show chartMap f M (chartRep M E.equivariance τ m) =
        chartRep M F.equivariance τ (chartMap f M m)
      rw [mem_degreePart.1 hm, hf, hf, LinearMap.map_smul, hL M w ⟨m, hm⟩]
      exact (mem_degreePart.1 (g.app (M, w) ⟨m, hm⟩).2 τ).symm
    · exact NatTrans.ext (funext fun A => ModuleCat.hom_ext (LinearMap.ext fun m =>
        Subtype.ext ((hf A.1 m.1).trans (hL A.1 A.2 m))))

end Supplements.HilbertKTheory

end
