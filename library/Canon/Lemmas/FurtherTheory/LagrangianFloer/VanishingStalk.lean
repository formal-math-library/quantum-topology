/-
Stalks of the vanishing cycles of a sum of squares.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CycleStalk
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LogSheets
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.QuadraticGerms

/-!
# Stalks of the vanishing cycles of a sum of squares

Where a function is a sum of `m` squares in some coordinates, the stalk of its vanishing cycles with
coefficients in the local system of a double cover has rank one, in degree `m - 1`, over every
commutative ring.

## Main results

* `FurtherTheory.LagrangianFloer.homology_stalk_vanishingCycles`: the stalk.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal Topology
  FarTopology.CochainSheaf

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k]

/-- Isomorphic objects of the derived category have isomorphic cohomology. -/
def homologyEquiv {A B : CochainComplex (ModuleCat.{0} k) ℤ}
    (e : DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj B) (i : ℤ) :
    A.homology i ≃ₗ[k] B.homology i :=
  (((DerivedCategory.homologyFunctorFactors _ i).app A).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app B).toLinearEquiv

section Cover

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p)
include hp

/-- The part of a double cover over a subspace. -/
theorem isDoubleCovering_restrictPreimage (V : Set U) :
    IsDoubleCovering (V.restrictPreimage p) := by
  refine ⟨hp.1.restrictPreimage V, fun b => ?_⟩
  rw [← hp.2 b, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine congrArg Set.ncard (Set.ext fun y => ⟨?_, fun hy => ?_⟩)
  · rintro ⟨z, hz, rfl⟩
    exact congrArg Subtype.val hz
  · exact ⟨⟨y, show p y ∈ V from (show p y = b from hy) ▸ b.2⟩, Subtype.ext hy, rfl⟩

/-- A double cover has sections near every point. -/
theorem exists_localSection (u : U) : ∃ (V : Opens U) (s : C(V, (V : Set U).preimage p)),
    u ∈ V ∧ ∀ x, (V : Set U).restrictPreimage p (s x) = x := by
  obtain ⟨y, hy⟩ : (p ⁻¹' {u}).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hp.2]; simp)
  obtain ⟨e, he, rfl⟩ := hp.1.isLocalHomeomorph y
  refine ⟨⟨e.target, e.open_target⟩, ⟨fun x => ⟨e.symm x, ?_⟩, ?_⟩, hy ▸ e.map_source he,
    fun x => Subtype.ext (e.right_inv x.2)⟩
  · exact (congrArg (· ∈ e.target) (e.right_inv x.2)).mpr x.2
  · exact (e.continuousOn_symm.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _

end Cover

section Trivial

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U} [MetrizableSpace U]
  {f : U → ℂ} (hf : Continuous f) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source) (hp : IsDoubleCovering p)

section Section

variable {s : C(U, Q)} (hs : ∀ x, p (s x) = x) {P : TopCat.{0}} (i : P ⟶ TopCat.of U) (x : P)

variable (k) in
/-- The stalks of the vanishing cycles of the local system of a double cover with a section. -/
def stalkTrivialIso : DerivedCategory.Q.obj ((stalkFunctor k x).obj
    ((vanishingCycleFunctor k (U := TopCat.of U) f i).obj (localSystem k hp))) ≅
      DerivedCategory.Q.obj (constantsCone k (expProjection (U := TopCat.of U) f) (i x)) :=
  have : MetrizableSpace (expCover (U := TopCat.of U) f) :=
    IsEmbedding.subtypeVal.metrizableSpace (Y := U × ℂ)
  DerivedCategory.Q.mapIso ((stalkFunctor k x).mapIso
    ((vanishingCycleFunctor k (U := TopCat.of U) f i).mapIso
      (trivialLocalSystemIso k hp hs))).symm ≪≫
      stalkCyclesIso k i x f paracompactSpace_opens
        (exists_contractible_opens_le (exists_chart_expCover hf hU))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x₀ : Y} {m : ℕ}
  {e : OpenPartialHomeomorph (Y × (Fin m → ℂ)) U} (h₀ : (x₀, (0 : Fin m → ℂ)) ∈ e.source)
  (he : ∀ p ∈ e.source, f (e p) = ∑ i, p.2 i ^ 2)
include hf hU hs h₀ he

theorem homology_stalk_of_section (hx : e (x₀, 0) = i x) :
    Nonempty (((stalkFunctor k x).obj ((vanishingCycleFunctor k (U := TopCat.of U) f i).obj
      (localSystem k hp))).homology ((m : ℤ) - 1) ≃ₗ[k] k) ∧ ∀ j ≠ (m : ℤ) - 1,
        IsZero (((stalkFunctor k x).obj ((vanishingCycleFunctor k (U := TopCat.of U) f i).obj
          (localSystem k hp))).homology j) := by
  have : MetrizableSpace (expCover (U := TopCat.of U) f) :=
    IsEmbedding.subtypeVal.metrizableSpace (Y := U × ℂ)
  let θ := homologyEquiv (stalkTrivialIso k hf hU hp hs i x)
  obtain ⟨⟨a⟩, ha⟩ := homology_constantsCone_of_squares (U := TopCat.of U) k
    paracompactSpace_opens h₀ he
  rw [hx] at a ha
  refine ⟨⟨(θ _).trans a⟩, fun j hj => ?_⟩
  have := ModuleCat.subsingleton_of_isZero (ha j hj)
  have := (θ j).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Section

variable {P : TopCat.{0}} (i : P ⟶ TopCat.of U) (x : P)

variable (k) in
omit [MetrizableSpace U] in
/-- The stalks of vanishing cycles do not change when the space gets smaller. -/
theorem exists_homology_stalk_equiv {V : Opens U} (hV : i x ∈ V) :
    Nonempty (∀ j : ℤ, ((stalkFunctor k x).obj ((vanishingCycleFunctor k (U := TopCat.of U) f i).obj
        (localSystem k hp))).homology j ≃ₗ[k]
      ((stalkFunctor k (U := TopCat.of Unit) ()).obj ((vanishingCycleFunctor k (U := TopCat.of V)
        (fun v => f v) (TopCat.ofHom (.const Unit ⟨i x, hV⟩))).obj (localSystem k
          (isDoubleCovering_restrictPreimage hp (V : Set U))))).homology j) := by
  let G : C(V, U) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : TopCat.of Unit ⟶ P := TopCat.ofHom (.const Unit x)
  let i' : TopCat.of Unit ⟶ TopCat.of V := TopCat.ofHom (.const Unit ⟨i x, hV⟩)
  have h : j ≫ i = i' ≫ TopCat.ofHom G := rfl
  let m : C((V : Set U).preimage p, Q) := ⟨Subtype.val, continuous_subtype_val⟩
  let c := localSystemMap k hp (isDoubleCovering_restrictPreimage hp (V : Set U)) G m (fun _ => rfl)
    fun _ _ _ h => Subtype.ext h
  have hf (v : TopCat.of V) : f v = f (TopCat.ofHom G v) := rfl
  have hc : IsIso (((imageAdjunction k (TopCat.ofHom G)).homEquiv _ _).symm c) :=
    isIso_adjunct_localSystemMap ..
  have q : QuasiIso (vanishingCyclesMap k h (exp_coverLog hf) c) :=
    quasiIso_vanishingCyclesMap hf h V.isOpen.isOpenEmbedding_subtypeVal c inferInstance
  have q' : QuasiIso ((stalkFunctor k (U := TopCat.of Unit) ()).map
    (vanishingCyclesMap k h (exp_coverLog hf) c)) := inferInstance
  exact ⟨fun l => ((HomologicalComplex.homologyFunctor _ _ l).mapIso
    ((stalkImageIso k j ()).app _).symm ≪≫ @asIso _ _ _ _ (HomologicalComplex.homologyMap _ l)
      ((quasiIsoAt_iff_isIso_homologyMap _ l).1 (q'.1 l))).toLinearEquiv⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x₀ : Y} {m : ℕ}
  {e : OpenPartialHomeomorph (Y × (Fin m → ℂ)) U} (h₀ : (x₀, (0 : Fin m → ℂ)) ∈ e.source)
  (he : ∀ p ∈ e.source, f (e p) = ∑ i, p.2 i ^ 2)
include hf hU h₀ he

/-- **The stalk of the vanishing cycles of a sum of `m` squares**, with coefficients in the local
system of a double cover, has rank one, in degree `m - 1`. -/
theorem homology_stalk_vanishingCycles (hx : e (x₀, 0) = i x) :
    Nonempty (((stalkFunctor k x).obj ((vanishingCycleFunctor k (U := TopCat.of U) f i).obj
      (localSystem k hp))).homology ((m : ℤ) - 1) ≃ₗ[k] k) ∧ ∀ j ≠ (m : ℤ) - 1,
        IsZero (((stalkFunctor k x).obj ((vanishingCycleFunctor k (U := TopCat.of U) f i).obj
          (localSystem k hp))).homology j) := by
  obtain ⟨V, s, hV, hs⟩ := exists_localSection hp (i x)
  obtain ⟨θ⟩ := exists_homology_stalk_equiv k (f := f) hp i x hV
  let ι := V.openPartialHomeomorphSubtypeCoe ⟨⟨i x, hV⟩⟩
  have hι (u : U) (hu : u ∈ ι.target) : (ι.symm u).1 = u := ι.right_inv hu
  have hV' : e (x₀, 0) ∈ ι.target := by
    rw [Opens.openPartialHomeomorphSubtypeCoe_target, hx]
    exact hV
  have : MetrizableSpace V := IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨⟨a⟩, ha⟩ := homology_stalk_of_section (k := k) (f := fun v : V => f v)
    (hf.comp continuous_subtype_val)
    (fun v => (hU v).imp' (fun e => ι.trans e) fun e hv => ⟨trivial, hv⟩)
    (isDoubleCovering_restrictPreimage hp (V : Set U)) hs
    (TopCat.ofHom (.const Unit ⟨i x, hV⟩)) () (e := e.trans ι.symm) ⟨h₀, hV'⟩
    (fun p hp => (congrArg f (hι _ hp.2)).trans (he p hp.1)) (Subtype.ext ((hι _ hV').trans hx))
  refine ⟨⟨(θ _).trans a⟩, fun j hj => ?_⟩
  have := ModuleCat.subsingleton_of_isZero (ha j hj)
  have := (θ j).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Trivial

section Manifold

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U Q : Type} [TopologicalSpace U]
  [MetrizableSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ω U] [TopologicalSpace Q] {p : Q → U}
  {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯} (hp : IsDoubleCovering p) {X : Set U} (hX : ∀ x ∈ X, f x = 0)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y₀ : Y} {m : ℕ}
  {e : OpenPartialHomeomorph (Y × (Fin m → ℂ)) U} (h₀ : (y₀, (0 : Fin m → ℂ)) ∈ e.source)
  (he : ∀ p ∈ e.source, f (e p) = ∑ i, p.2 i ^ 2) (x : X) (hx : e (y₀, 0) = x)
include h₀ he hx

/-- **The vanishing cycles of a holomorphic function which is a sum of `m` squares in some
coordinates** have a stalk of rank one, in degree `m - 1`. -/
theorem stalk_vanishingCycles :
    Nonempty (((stalkFunctor k (U := TopCat.of X) x).obj (vanishingCycles k f hp hX)).homology
      ((m : ℤ) - 1) ≃ₗ[k] k) ∧ ∀ j ≠ (m : ℤ) - 1,
        IsZero (((stalkFunctor k (U := TopCat.of X) x).obj
          (vanishingCycles k f hp hX)).homology j) := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  have hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  exact homology_stalk_vanishingCycles f.contMDiff.continuous hU hp
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of X ⟶ TopCat.of U) x h₀ he hx

end Manifold

end FurtherTheory.LagrangianFloer

end
