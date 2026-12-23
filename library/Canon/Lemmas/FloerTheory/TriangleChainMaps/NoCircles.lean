/-
Triangles without circles, and the triple-diagram of genus zero of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroTriangles
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.FloerAnalysis.TripleDiagram.CharacteristicVectors
import Canon.Lemmas.FloerAnalysis.TripleDiagram.SpherePairing
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Mathlib.Tactic

/-!
# Triangles without circles

Without circles the top generator is the empty tuple at level zero and the one triangle has
multiplicity zero.  The diagram of genus zero of the three-sphere has an admissible triple with
data.  Nothing here mentions steps.

## Main results

In the namespace `FloerTheory.TriangleChainMaps`:

* `isTopGenerator_iff`, `triangleLevelCount_eq`: the top generator and the count.
* `exists_triangleData`, `zeroVector`, `isTriangleAdmissibleFor`: the triple on the three-sphere.
* `not_inducesOnHomology_id`: the zero map does not induce the identity.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Set

noncomputable section

namespace FloerTheory.TriangleChainMaps

section Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {z : S}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Without circles there is one generator. -/
theorem nonempty_unique_generator (hd : d = 0) :
    Nonempty (Unique ↥(torus a ∩ torus b)) := by
  subst hd
  exact PointModel.nonempty_unique_torus_inter a b

/-- Without circles the top generator is `[p, 0]` at the one generator `p`. -/
theorem isTopGenerator_iff (hd : d = 0) (p : ↥(torus a ∩ torus b))
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    IsTopGenerator a b z J θ ↔ θ = Finsupp.single (p, ⟨0, mem_Iic.2 le_rfl⟩) 1 := by
  subst hd
  have hμ := fun {y y' : ↥(torus a ∩ torus b)}
      (φ : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S 0) y') μ =>
    PointModel.hasClassMaslovIndex_iff SymmetricProductSpace.mk a b φ μ
  have hn := fun {y y' : ↥(torus a ∩ torus b)}
      (φ : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S 0) y') n =>
    PointModel.hasClassMultiplicity_iff SymmetricProductSpace.mk a b z φ n
  have heq : ∀ y : ↥(torus a ∩ torus b), y = p := fun y => Subtype.ext (Subsingleton.elim _ _)
  have htor : ∀ y, IsTorsionGenerator a b z y := fun y φ μ n h₁ h₂ => by
    rw [(hμ φ μ).1 h₁, (hn φ n).1 h₂, mul_zero]
  have hδ : nonPositiveDifferential a b z J = 0 := by
    refine Finsupp.lhom_ext fun q r => ?_
    have hc : ∀ (x y : ↥(torus a ∩ torus b)) (k : ℤ),
        levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S 0) y k = 0 := by
      intro x y k
      unfold levelCount
      split_ifs
      · rfl
      · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
          one_ne_zero ((hμ φ 1).1 h.1)
    simp [nonPositiveDifferential, levelDifferential, hc]
  have hone : ∀ v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2,
      (∀ q ∈ v.support, (q.2 : ℤ) = 0) →
        v = 0 ∨ v = Finsupp.single (p, ⟨0, mem_Iic.2 le_rfl⟩) 1 := by
    intro v hv
    obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1
      (show v.support ⊆ {(p, ⟨0, mem_Iic.2 le_rfl⟩)} from fun q hq =>
        Finset.mem_singleton.2 (Prod.ext (heq q.1) (Subtype.ext (hv q hq))))
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
  constructor
  · rintro ⟨-, M, e, -, hhom, -, hne, -, hmax⟩
    simp only [hδ, LinearMap.range_zero, Submodule.mem_bot] at hne hmax
    have hle : M p ≤ e := by
      by_contra h
      have h' := hmax (M p) (Finsupp.single (p, ⟨0, mem_Iic.2 le_rfl⟩) 1) (not_le.1 h)
        (fun q hq => by
          obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
          exact ⟨htor _, by simp⟩) rfl
      exact one_ne_zero (Finsupp.single_eq_zero.1 h')
    refine (hone θ fun q hq => ?_).resolve_left hne
    have h1 := (hhom q hq).2
    rw [heq q.1] at h1
    have hi : (q.2 : ℤ) ≤ 0 := q.2.2
    omega
  · rintro rfl
    refine ⟨fun y y' _ _ => ⟨Quot.mk _ ⟨_, PointModel.isWhitneyDisk_disk _ a b _ _⟩, 0, 0,
        (hμ _ 0).2 rfl, (hn _ 0).2 rfl⟩,
      fun _ => 0, 0, fun y y' _ _ φ μ n h₁ h₂ => ?_, fun q hq => ?_, by simp [hδ], ?_,
      fun v hv _ => ?_, fun e v he hv _ => ?_⟩
    · rw [(hμ φ μ).1 h₁, (hn φ n).1 h₂]
      simp
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
      exact ⟨htor _, by simp⟩
    · simp [hδ]
    · refine (hone v fun q hq => ?_).imp (fun h => ?_) fun h => ?_
      · have : (0 : ℤ) + 2 * (q.2 : ℤ) = 0 := (hv q hq).2
        omega
      all_goals simp [h]
    · have hv0 : v = 0 := Finsupp.support_eq_empty.1 <|
        Finset.eq_empty_of_forall_notMem fun q hq => by
          have : (0 : ℤ) + 2 * (q.2 : ℤ) = e := (hv q hq).2
          have hi : (q.2 : ℤ) ≤ 0 := q.2.2
          omega
      simp [hv0]

/-- Without circles one triangle is counted, at multiplicity zero. -/
theorem triangleLevelCount_eq (hd : d = 0) (x y v : SymmetricProductSpace S d)
    (K : ℂ → ∀ q : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q) (n : ℤ) :
    triangleLevelCount a b c z K x y v n = if n = 0 then 1 else 0 := by
  subst hd
  unfold triangleLevelCount
  rw [GenusZeroTriangles.ncard_counted]
  split_ifs <;> simp

/-- Without circles a proposition holds for a generic family over the triangle exactly when it
holds. -/
theorem holdsForGenericTriangleFamily_const_iff (hd : d = 0)
    {F : ∀ q : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hab : IsNearlySymmetric a b B V g F) (hbc : IsNearlySymmetric b c B V g F)
    (Jab Jbc Jac : ℝ → ∀ q : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q) (P : Prop) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac (fun _ => P) ↔ P := by
  subst hd
  refine ⟨fun h => ?_, fun h =>
    GenusZeroTriangles.holdsForGenericTriangleFamily hab hbc _ _ _ fun _ => h⟩
  obtain ⟨⟨K, hK⟩, G, -, hG, hP⟩ := h 1 le_rfl
  have : Nonempty {J : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0) //
      IsTriangleFamily a b c B V g Jab Jbc Jac 1 J} := ⟨⟨K, hK⟩⟩
  obtain ⟨L, hL⟩ := hG.nonempty
  exact hP L hL

/-- A proposition holds for a generic nearly symmetric path exactly when it holds. -/
theorem holdsForGenericPath_const_iff (h : ∃ J, IsNearlySymmetric a b B V g J) (P : Prop) :
    HeegaardFloer.HoldsForGenericPath h (fun _ => P) ↔ P := by
  refine ⟨fun ⟨G, _, hG, hP⟩ => ?_, fun hP => ⟨univ, IsGδ.univ, dense_univ, fun _ _ => hP⟩⟩
  obtain ⟨F, hF⟩ := id h
  have : Nonempty ↥(nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F}) := ⟨⟨fun _ => F, hF.2, fun _ _ => hF⟩⟩
  obtain ⟨J, hJ⟩ := hG.nonempty
  exact hP J hJ

end Point

/-- With zero differential the zero map does not induce the identity. -/
theorem not_inducesOnHomology_id {G : Type*} [Nonempty G] {c : G → G → ℤ → ZMod 2} {L : Set ℤ}
    {F : (G × L →₀ ZMod 2) →ₗ[ZMod 2] G × L →₀ ZMod 2} (hL : L.Nonempty)
    (hc : levelDifferential c L = 0) (hF : F = 0) :
    ¬ InducesOnHomology (cG := c) (cG' := c) F LinearMap.id := by
  subst hF
  rintro ⟨-, -, h⟩
  obtain ⟨x⟩ := ‹Nonempty G›
  obtain ⟨i, hi⟩ := hL
  set v : G × L →₀ ZMod 2 := Finsupp.single (x, ⟨i, hi⟩) 1
  have hv : Module.AEval'.of (lowerLevel (ZMod 2) G L) v ∈
      stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c L) := fun P => by
    rw [hc]; rfl
  obtain ⟨h0, e⟩ := h v hv
  have e0 : (⟨_, h0⟩ : stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c L)) = 0 :=
    Subtype.ext (map_zero _)
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 (e.trans (congrArg Submodule.Quotient.mk e0))
  have hbot : Submodule.span (Polynomial (ZMod 2)) (Module.AEval'.of (lowerLevel (ZMod 2) G L) ''
      (LinearMap.range (levelDifferential c L) : Set (G × L →₀ ZMod 2))) = ⊥ := by
    rw [hc, LinearMap.range_zero, Submodule.bot_coe, image_singleton, map_zero]
    exact Submodule.span_zero_singleton _
  have h2 : Module.AEval'.of (lowerLevel (ZMod 2) G L) v = 0 :=
    (Submodule.mem_bot _).1 (by rw [← hbot]; exact Submodule.mem_comap.1 h1)
  exact one_ne_zero (Finsupp.single_eq_zero.1 ((LinearEquiv.map_eq_zero_iff _).1 h2))

section Sphere

open StabilisationExample (baseSphere base)
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable (f : Flavour)

/-- The identity intertwines a path with itself. -/
theorem intertwinesPaths_self {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {n : ℕ} (J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    IntertwinesPaths id J J := by
  refine ⟨id, fun x => ?_, fun r _ x v => ?_⟩
  · obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, hp, hp⟩
  · erw [mfderiv_id]
    rfl

/-- The diagram of genus zero with no circles as the third family is a triple with its data. -/
theorem exists_triangleData : ∃ τ : TripleData (X := baseSphere) base,
    τ.nearDiagonal = ∅ ∧ τ.metric = base.metric := by
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  have key : ∀ (C : Set base.Surface) (p q : base.Surface), C = ∅ →
      q ∈ connectedComponentIn Cᶜ p := by
    rintro C p q rfl
    rw [compl_empty, connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ _
  exact ⟨{
    third := fun k => k.elim0
    isTripleDiagram := isTripleDiagram_of_third (D := base) (fun i => i.elim0) (fun i => i.elim0)
      fun p _ => key _ p _ (iUnion_eq_empty.2 fun i => i.elim0)
    transverse_lower := fun i => i.elim0
    transverse_upper := fun i => i.elim0
    no_triple_point := fun i => i.elim0
    marked := base.marked
    basepoint_mem := base.basepoint_mem_marked
    nearDiagonal := ∅
    metric := base.metric
    exists_isNearlySymmetric := ⟨_, SphereDiagram.isNearlySymmetric_id _ _,
      SphereDiagram.isNearlySymmetric_id _ _, SphereDiagram.isNearlySymmetric_id _ _⟩
    meetsEveryRegion := fun p _ =>
      ⟨_, base.basepoint_mem_marked, key _ p _ (iUnion_eq_empty.2 fun i => i.elim0)⟩
    disjoint_closure := by rw [closure_empty]; exact empty_disjoint _ }, rfl, rfl⟩

variable {a b c : Fin (base.genus + 1 - 1) → Circle → base.Surface}

/-- Without circles zero is a characteristic vector. -/
def zeroVector : CharacteristicVector a b c base.basepoint :=
  .ofPairing (fun i => i.elim0) (fun _ => 0) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) fun _ _ => Even.zero

/-- Triple-diagrams without circles on the diagram of genus zero are admissible: periodic domains of
them vanish. -/
theorem isTriangleAdmissibleFor (K : CharacteristicVector a b c base.basepoint) :
    IsTriangleAdmissibleFor K f true := by
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  have hzero : ∀ {a b : Fin 0 → Circle → base.Surface} {P : base.Surface → ℤ},
      IsDoublyPeriodicDomain a b base.basepoint P → ∀ q, P q = 0 := fun {a b P} hP q => by
    have he : univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b) = univ :=
      sdiff_eq_left.2 (disjoint_left.2 fun q _ h =>
        h.elim (fun h => (mem_iUnion.1 h).elim fun k _ => k.elim0)
          fun h => (mem_iUnion.1 h).elim fun k _ => k.elim0)
    rw [← hP.2.1 base.basepoint rfl]
    refine hP.1 _ (by rw [he]; trivial) _ ?_
    rw [he, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have key : ∀ P P₁ P₂ P₃, ¬ IsDoublyPeriodicSum a b c base.basepoint P P₁ P₂ P₃ := by
    rintro _ P₁ P₂ P₃ ⟨-, ⟨p, -, hne⟩, h₁, h₂, h₃, rfl⟩
    exact hne (by simp [hzero h₁, hzero h₂, hzero h₃])
  exact ⟨fun _ P P₁ P₂ P₃ h => absurd h (key _ _ _ _), fun _ P P₁ P₂ P₃ h => absurd h (key _ _ _ _),
    fun _ P hP ⟨p, _, hne⟩ => absurd (hzero hP p) hne⟩

/-- Without circles every path is nearly symmetric for the empty set. -/
theorem isNearlySymmetricPathFor_empty {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (J : ℝ → ∀ x : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk ∅ g J :=
  ⟨PointModel.isAlmostComplexPath J,
    fun _ _ _ hx => hx.elim,
    fun _ _ _ _ _ _ hv => (hv (Subsingleton.elim (α := Fin 0 → ℂ) _ _)).elim⟩

end Sphere

end FloerTheory.TriangleChainMaps

end
