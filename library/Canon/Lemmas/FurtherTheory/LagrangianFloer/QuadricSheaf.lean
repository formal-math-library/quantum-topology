/-
The perverse sheaf of a clean intersection in a cotangent bundle.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HypercohomologyTransport
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Existence
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PerverseInvariance
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Quadric
import Canon.Lemmas.FurtherTheory.SkeinFloer.SpinIndependence

/-!
# The perverse sheaf of a quadric

Let the zero section of `T*ℂ^{m+a}` meet the graph of the differential of a function cleanly, in a
space of dimension `m` that lies in one chart.  If the ratio of the volume forms of the Lagrangians
has a square root there, then their perverse sheaf is the constant sheaf in degree `-m`.

## Main results

* `FurtherTheory.LagrangianFloer.Cotangent.isPerverseSheafOfPair_iff_of_root`
-/

open Set Manifold TopologicalSpace CategoryTheory TopCat.Sheaf.Microlocal
open FarTopology.SkeinFloer hiding Coord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- A complex with a generator in one degree is the constant sheaf in this degree. -/
theorem nonempty_iso_single_of_pieceGenerators {R : Type} [Ring R] {X : TopCat.{0}} {d : ℤ}
    {C : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ}
    {s : ∀ j, (C.homology j).presheaf.obj (.op ⊤)} (hs : ∀ j, IsPieceGenerator
      (degreePiece (fun _ : Unit => (⊤ : Opens X)) (fun _ => d) j) (C.homology j) (s j)) :
    Nonempty (DerivedCategory.Q.obj C ≅
      (DerivedCategory.singleFunctor _ d).obj (rankOneSheaf R X)) :=
  (nonempty_derivedInverseImage_iso_single_of_pieceGenerators (S := fun _ : Unit => ⊤)
    (fun _ _ h => absurd (Subsingleton.elim _ _) h) (𝟙 X) (i := ()) (fun _ => trivial) hs).map
    fun e => (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (sheafPullbackId R X) _).app
      C)).symm ≪≫ ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (𝟙 X)).mapDerivedCategoryFactors.app
        C).symm ≪≫ e

/-- The constant sheaf in one degree has a generating section of its cohomology. -/
theorem exists_bijective_germ_of_iso_single {k : Type} [Ring k] {X : TopCat.{0}} {d : ℤ}
    {K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
    (e : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor _ d).obj (rankOneSheaf k X)) :
    ∃ s : (K.homology d).presheaf.obj (.op ⊤), ∀ x, Function.Bijective fun a : k =>
      a • (K.homology d).presheaf.germ ⊤ x (Opens.mem_top x) s := by
  let φ : rankOneSheaf k X ≅ K.homology d :=
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d (rankOneSheaf k X)).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors _ d).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ d).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ d).app _
  refine ⟨φ.hom.hom.app (.op ⊤) (rankOneSection k X), fun x => ?_⟩
  have h : (fun a : k => a • (K.homology d).presheaf.germ ⊤ x (Opens.mem_top x)
      (φ.hom.hom.app (.op ⊤) (rankOneSection k X))) = ((moduleStalk k x).map φ.hom) ∘ fun a : k =>
        a • (rankOneSheaf k X).presheaf.germ ⊤ x (Opens.mem_top x) (rankOneSection k X) :=
    funext fun a => (congrArg (a • ·) (moduleStalk_map_germ φ.hom ⊤
      (Opens.mem_top x) (rankOneSection k X)).symm).trans (map_smul _ _ _).symm
  rw [h]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).comp
    (bijective_smul_germ_rankOneSection x)

namespace Cotangent

attribute [local instance] graphChartedSpace graph_isManifold

/-- Over a simply connected open set the spin structures do not matter. -/
theorem exists_isEmbeddedPair {n : ℕ} {U : Opens (Coord n)} [Nonempty U] [SimplyConnectedSpace U]
    (f : HolomorphicOn U) {w : Coord n → ℂ} (hw : ContinuousOn w U) (hw0 : ∀ q ∈ U, w q ≠ 0)
    (S₀ : CanonicalRoot n (graph (zeroOn U))) (S₁ : CanonicalRoot n (graph f)) : ∃ s₀ s₁,
      IsEmbeddedPair (L := pairData f hw hw0) (A := pair f S₀ S₁) id s₀ s₁ := by
  have hs (g : HolomorphicOn U) : SimplyConnectedSpace (graph g) :=
    (graphHomeomorph g).toHomotopyEquiv.simplyConnectedSpace
  have hU : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  have hl (g : HolomorphicOn U) : LocallyPathConnectedSpace (graph g) :=
    (graphHomeomorph g).isOpenEmbedding.locallyPathConnectedSpace
  have h₀ := hs (zeroOn U)
  have h₁ := hs f
  have l₀ := hl (zeroOn U)
  have l₁ := hl f
  refine SkeinFloer.exists_sections_isEmbeddedPair (L := pairData f hw hw0) (A := pair f S₀ S₁)
    (ι := id) .id range_id (fun x v w => ?_) (fun _ => Iff.rfl) fun _ => Iff.rfl
  rw [mfderiv_id]
  rfl

section Root

variable {n : ℕ} {U : Opens (Coord n)} [Nonempty U] (f : HolomorphicOn U) {w : Coord n → ℂ}
  (hw : ContinuousOn w U) (hw0 : ∀ q ∈ U, w q ≠ 0)

/-- The square of the section. -/
theorem square_rootOn (x : graph f) (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) x) :
    (rootOn f hw hw0).square x (1 : ℂ) v = w x.1.1 • baseVolume n fun i =>
      mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) (Subtype.val : graph f → _) x (v i) := by
  have h (u : TangentSpace 𝓘(ℂ, Coord n) x) :
      (show Coord n × Coord n from mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n)
        (Subtype.val : graph f → _) x u).1 =
      mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (projection f) x u := by
    rw [(hasMFDerivAt_val f x).mfderiv, (hasFDerivAt_graphMap f x.2.1).fderiv]
    rfl
  have e : (rootOn f hw hw0).square x (1 : ℂ) = graphVolume f (fun x => w x.1.1) x :=
    (congrArg (· • graphVolume f _ x) (one_pow (M := ℂ) 2)).trans (one_smul ℂ _)
  rw [e]
  exact congrArg (w x.1.1 • coordVolume n ·) (funext fun i => (h (v i)).symm)

/-- The Lagrangians with these spin structures are the pair with the volume forms. -/
theorem isEmbeddedPair_rootOn : IsEmbeddedPair (L := pairData f hw hw0)
    (A := pair f (rootOn (zeroOn U) (w := fun _ => 1) continuousOn_const fun _ _ => one_ne_zero)
      (rootOn f hw hw0)) id (fun _ => (1 : ℂ)) fun _ => (1 : ℂ) where
  isSmoothEmbedding := .id
  range_eq := range_id
  form_eq x v u := by
    rw [mfderiv_id]
    rfl
  mem_fst_iff _ := Iff.rfl
  mem_snd_iff _ := Iff.rfl
  isSection₀ := ⟨(Bundle.Trivial.homeomorphProd (graph (zeroOn U)) ℂ).symm.continuous.comp
    (continuous_id.prodMk continuous_const), fun _ => one_ne_zero (α := ℂ)⟩
  isSection₁ := ⟨(Bundle.Trivial.homeomorphProd (graph f) ℂ).symm.continuous.comp
    (continuous_id.prodMk continuous_const), fun _ => one_ne_zero (α := ℂ)⟩
  square₀ x v := (square_rootOn (zeroOn U) continuousOn_const (fun _ _ => one_ne_zero) x v).trans
    (one_smul ℂ _)
  square₁ := square_rootOn f hw hw0

end Root

variable {m a : ℕ}

/-- If the ratio of the volume forms has a square root on a clean intersection in one chart, then
the perverse sheaf is the constant sheaf. -/
theorem isPerverseSheafOfPair_iff_of_root (k : Type) [Field k] {U : Opens (Coord (m + a))}
    [Nonempty U] {f : HolomorphicOn U} (hf : ∀ q ∈ U, differential f.1 q = quadricDeriv m a q)
    {w : Coord (m + a) → ℂ} (hw : ContinuousOn w U) (hw0 : ∀ q ∈ U, w q ≠ 0)
    {r : Coord (m + a) × Coord (m + a) → ℂ} (hr : ContinuousOn r (graph (zeroOn U) ∩ graph f))
    (hrw : ∀ x ∈ graph (zeroOn U) ∩ graph f, r x ^ 2 * (-2) ^ a = w x.1)
    {S₀ : CanonicalRoot (m + a) (graph (zeroOn U))} {S₁ : CanonicalRoot (m + a) (graph f)} {s₀ s₁}
    (H : IsEmbeddedPair (L := pairData f hw hw0) (A := pair f S₀ S₁) id s₀ s₁)
    (hj : IsIntersection (X := (pair f S₀ S₁).intersection) (pair f S₀ S₁) Subtype.val)
    (c : LZeroChart (pair f S₀ S₁)) (hc : ∀ x : (pair f S₀ S₁).intersection, x.1 ∈ c.toChart.source)
    (K : CochainComplex.Plus ((pair f S₀ S₁).intersection.Sheaf (ModuleCat.{0} k))) :
    IsPerverseSheafOfPair k hj K ↔ Nonempty (DerivedCategory.Q.obj K.obj ≅
      (DerivedCategory.singleFunctor _ (-(m : ℤ))).obj (rankOneSheaf k _)) := by
  have key : ∃ K : CochainComplex.Plus ((pair f S₀ S₁).intersection.Sheaf (ModuleCat.{0} k)),
      IsPerverseSheafOfPair k hj K ∧ Nonempty (DerivedCategory.Q.obj K.obj ≅
        (DerivedCategory.singleFunctor _ (-(m : ℤ))).obj (rankOneSheaf k _)) := by
    refine (nonempty_stalkGenerators hf hw hw0 k hr hrw).elim fun G => ?_
    refine (G.exists_isPerverseSheafOfPair (fun _ _ h => absurd (Subsingleton.elim _ _) h)
      ciSup_const ((exists_chart_iff H hj fun _ => rfl).2 fun x => ⟨c, hc x⟩)).elim fun K h =>
        h.elim fun s hs => ⟨K, ?_, nonempty_iso_single_of_pieceGenerators hs.1⟩
    exact (isPerverseSheafOfPair_embedded_iff H hj (fun _ => rfl) k K).1 hs.2
  exact key.elim fun _ h => ⟨fun hK => (hK.nonempty_iso h.1 c hc).elim fun e =>
    h.2.map fun e' => e ≪≫ e',
      fun hK => hK.elim fun e => h.2.elim fun e' => h.1.of_iso (e' ≪≫ e.symm)⟩

end Cotangent

end FurtherTheory.LagrangianFloer

end
