/-
Lemmas only: counts of strips and triangles, and top generators, under a new order of the circles.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Stab.SplitChart
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.CircleOrder
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.Relabelled
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.BorderedUniqueness.Split.TriangleIndex

/-!
# Strips, triangles and top generators of reordered circles

The tori of two families of circles, the classes of discs and triangles between them, their indices
and multiplicities do not depend on the order of the circles.  Hence the counts of strips and of
triangles, the regularity of their families and the chains that represent the top generator are the
same.

## Main results

* `FurtherProofs.FloerNaturality.continuationCount_of_perm`: the counts of strips.
* `FurtherProofs.FloerNaturality.triangleLevelCount_of_perm`: the counts of triangles.
* `FurtherProofs.FloerNaturality.isTopGenerator_of_perm`: top generators.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerTheory.BorderedUniqueness
open scoped Manifold ENNReal ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The strips of the class of a disc depend on the tori alone. -/
theorem continuationModuli_eq_of_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (K : StripFamily 𝓘(ℝ, E) X) {T T' U U' : Set X} (hT : T' = T) (hU : U' = U) {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk T U x y u)
    (hu' : IsWhitneyDisk T' U' x y u) :
    continuationModuli 𝓘(ℝ, E) K T' U' x y (Quot.mk _ ⟨u, hu'⟩) =
      continuationModuli 𝓘(ℝ, E) K T U x y (Quot.mk _ ⟨u, hu⟩) := by
  subst hT hU
  rfl

/-- Classes of triangles are equal whichever of two equal triples of sets bound the triangles. -/
theorem triangleClass_eq_iff_of_eq {X : Type*} [TopologicalSpace X] {A B C A' B' C' : Set X}
    (hA : A' = A) (hB : B' = B) (hC : C' = C) {x y v : X} {u w : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle A B C x y v u) (hu' : IsWhitneyTriangle A' B' C' x y v u)
    (hw : IsWhitneyTriangle A B C x y v w) (hw' : IsWhitneyTriangle A' B' C' x y v w) :
    (Quot.mk _ ⟨w, hw'⟩ : TriangleClass A' B' C' x y v) = Quot.mk _ ⟨u, hu'⟩ ↔
      (Quot.mk _ ⟨w, hw⟩ : TriangleClass A B C x y v) = Quot.mk _ ⟨u, hu⟩ := by
  subst hA hB hC
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c a' b' c' : Fin d → Set S} {π ρ σ : Equiv.Perm (Fin d)}
  (ha : ∀ k, a' k = a (π k)) (hb : ∀ k, b' k = b (ρ k)) (hc : ∀ k, c' k = c (σ k))
  {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {J₁ J₂ J₃ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}

include ha hb

/-- The class of a disc has the same indices and multiplicities for the reordered circles. -/
theorem isMaslovIndex_perm_iff {x y x' y' : SymmetricProductSpace S d} (hx : x' = x) (hy : y' = y)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hu' : IsWhitneyDisk (torus a') (torus b') x' y' u) :
    (∀ μ, IsMaslovIndex a' b' (Quot.mk _ ⟨u, hu'⟩) μ ↔ IsMaslovIndex a b (Quot.mk _ ⟨u, hu⟩) μ) ∧
      ∀ z n, HasClassMultiplicity SymmetricProductSpace.mk a' b' z (Quot.mk _ ⟨u, hu'⟩) n ↔
        HasClassMultiplicity SymmetricProductSpace.mk a b z (Quot.mk _ ⟨u, hu⟩) n := by
  subst hx hy
  have ha' : ∀ k, a k = a' (π.symm k) := fun k => by rw [ha, π.apply_symm_apply]
  have hb' : ∀ k, b k = b' (ρ.symm k) := fun k => by rw [hb, ρ.apply_symm_apply]
  exact ⟨fun μ => ⟨isMaslovIndex_of_perm ha' hb' hu' hu, isMaslovIndex_of_perm ha hb hu hu'⟩,
    fun z n => ⟨isClassMultiplicity_of_perm ha' hb' hu' hu,
      isClassMultiplicity_of_perm ha hb hu hu'⟩⟩

/-- **The counts of strips do not depend on the order of the circles.** -/
theorem continuationCount_of_perm (z : S)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x y : SymmetricProductSpace S d) (n : ℤ) :
    continuationCount a' b' z K x y n = continuationCount a b z K x y n := by
  suffices key : ∀ {a b a' b' : Fin d → Set S} {π ρ : Equiv.Perm (Fin d)},
      (∀ k, a' k = a (π k)) → (∀ k, b' k = b (ρ k)) →
      {u | ∃ φ : WhitneyClass (torus a) (torus b) x y,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ} ⊆
      {u | ∃ φ : WhitneyClass (torus a') (torus b') x y,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a' b' φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk a' b' z φ m ↔ m = n) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a') (torus b') x y φ} from
    congrArg (fun A : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) =>
      (A.ncard : ZMod 2)) (Subset.antisymm
        (key (π := π.symm) (ρ := ρ.symm) (fun k => by rw [ha, π.apply_symm_apply])
          fun k => by rw [hb, ρ.apply_symm_apply]) (key ha hb))
  rintro a b a' b' π ρ ha hb u ⟨φ, hμ, hm, hJ, hu, rfl, h⟩
  have hT : torus a' = torus a := torus_eq_of_perm ha
  have hU : torus b' = torus b := torus_eq_of_perm hb
  have hu' : IsWhitneyDisk (torus a') (torus b') x y u := by rwa [hT, hU]
  have hiff := isMaslovIndex_perm_iff ha hb rfl rfl hu hu'
  exact ⟨Quot.mk _ ⟨u, hu'⟩, fun μ => (hiff.1 μ).trans (hμ μ), fun m => (hiff.2 z m).trans (hm m),
    hJ, hu', rfl, h⟩

/-- Nearly symmetric structures do not depend on the order of the circles. -/
theorem isNearlySymmetric_of_perm
    {J : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : IsNearlySymmetric a b B V g J) : IsNearlySymmetric a' b' B V g J := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hT : torus a' = torus a := torus_eq_of_perm ha
  have hU : torus b' = torus b := torus_eq_of_perm hb
  refine ⟨⟨h1, ?_, ?_⟩, h4⟩
  · rwa [show ⋃ k, a' k ∪ b' k = ⋃ k, a k ∪ b k by
      simp only [iUnion_union_distrib, funext ha, funext hb]
      rw [π.surjective.iUnion_comp a, ρ.surjective.iUnion_comp b]]
  · rwa [show torus.model SymmetricProductSpace.mk a' = torus.model SymmetricProductSpace.mk a from
      hT, show torus.model SymmetricProductSpace.mk b' = torus.model SymmetricProductSpace.mk b from
      hU]

/-- Nor do families over the strip. -/
theorem isStripFamily_of_perm {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : IsStripFamily a b B V g U J₁ J₂ T K) : IsStripFamily a' b' B V g U J₁ J₂ T K :=
  ⟨h.1, fun s hs t => ⟨⟨isNearlySymmetric_of_perm ha hb (h.2 s hs t).1.1, (h.2 s hs t).1.2⟩,
    (h.2 s hs t).2⟩⟩

/-- Their regularity does not depend on the order either. -/
theorem isRegularStripFamily_of_perm
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : IsRegularStripFamily a b K) : IsRegularStripFamily a' b' K := by
  have hT : torus a' = torus a := torus_eq_of_perm ha
  have hU : torus b' = torus b := torus_eq_of_perm hb
  refine ⟨by rw [hT, hU]; exact h.1, fun x hx y hy φ hφ => ?_⟩
  induction φ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu'⟩ := u
    have hu : IsWhitneyDisk (torus a) (torus b) x y u := by rwa [← hT, ← hU]
    rw [continuationModuli_eq_of_eq K hT hU hu hu']
    rw [hT, hU] at hx hy
    exact h.2 x hx y hy _ (((isMaslovIndex_perm_iff ha hb rfl rfl hu hu').1 0).1 hφ)

section Top

variable {z : S} (e : ↥(torus a ∩ torus b) ≃ ↥(torus a' ∩ torus b')) (he : ∀ x, (e x).1 = x.1)

include he

/-- Each class of discs between two generators is one between the same points for the reordered
circles. -/
theorem exists_class_perm {x y : ↥(torus a ∩ torus b)}
    (φ : WhitneyClass (torus a') (torus b') (e x).1 (e y).1) :
    ∃ ψ : WhitneyClass (torus a) (torus b) x.1 y.1,
      (∀ μ, IsMaslovIndex a' b' φ μ ↔ IsMaslovIndex a b ψ μ) ∧
        ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a' b' z φ n ↔
          HasClassMultiplicity SymmetricProductSpace.mk a b z ψ n := by
  induction φ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu'⟩ := u
    have hu := hu'
    rw [he x, he y, torus_eq_of_perm ha, torus_eq_of_perm hb] at hu
    have h := isMaslovIndex_perm_iff ha hb (he x) (he y) hu hu'
    exact ⟨_, h.1, h.2 z⟩

/-- Conversely, each class for the first order is one for the second. -/
theorem exists_class_perm' {x y : ↥(torus a ∩ torus b)}
    (ψ : WhitneyClass (torus a) (torus b) x.1 y.1) :
    ∃ φ : WhitneyClass (torus a') (torus b') (e x).1 (e y).1,
      (∀ μ, IsMaslovIndex a' b' φ μ ↔ IsMaslovIndex a b ψ μ) ∧
        ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a' b' z φ n ↔
          HasClassMultiplicity SymmetricProductSpace.mk a b z ψ n := by
  induction ψ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu⟩ := u
    have hu' : IsWhitneyDisk (torus a') (torus b') (e x).1 (e y).1 u := by
      rwa [he x, he y, torus_eq_of_perm ha, torus_eq_of_perm hb]
    have h := isMaslovIndex_perm_iff ha hb (he x) (he y) hu hu'
    exact ⟨_, h.1, h.2 z⟩

/-- Torsion generators do not depend on the order of the circles. -/
theorem isTorsionGenerator_perm_iff (y : ↥(torus a ∩ torus b)) :
    IsTorsionGenerator a' b' z (e y) ↔ IsTorsionGenerator a b z y := by
  constructor
  · intro hy ψ μ n hμ hn
    obtain ⟨φ, h1, h2⟩ := exists_class_perm' ha hb (z := z) e he ψ
    exact hy φ μ n ((h1 μ).2 hμ) ((h2 n).2 hn)
  · intro hy φ μ n hμ hn
    obtain ⟨ψ, h1, h2⟩ := exists_class_perm ha hb (z := z) e he φ
    exact hy ψ μ n ((h1 μ).1 hμ) ((h2 n).1 hn)

/-- Nor do the homogeneous chains of torsion generators. -/
theorem isHomogeneousTorsion_perm_iff (M : ↥(torus a ∩ torus b) → ℤ) (k : ℤ)
    (v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    IsHomogeneousTorsion a' b' z (M ∘ e.symm) k (relabel (ZMod 2) _ e v) ↔
      IsHomogeneousTorsion a b z M k v := by
  classical
  have hinj : Injective (Prod.map e id : _ × ↥(Iic (0 : ℤ)) → _) := e.injective.prodMap injective_id
  unfold IsHomogeneousTorsion
  rw [relabel, Finsupp.lmapDomain_apply, Finsupp.mapDomain_support_of_injective hinj]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Prod.map_fst, Prod.map_snd, id_eq, comp_apply, e.symm_apply_apply,
    isTorsionGenerator_perm_iff ha hb e he]

/-- Nor does the differential. -/
theorem nonPositiveDifferential_relabel (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace S d)) (v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    nonPositiveDifferential a' b' z J (relabel (ZMod 2) _ e v) =
      relabel (ZMod 2) _ e (nonPositiveDifferential a b z J v) := by
  have h := isEquivariantChainMap_relabel (R := ZMod 2) (L := Iic 0) e
    (a := fun x y => levelCount SymmetricProductSpace.mk a b z J x.1 y.1)
    (b := fun x y => levelCount SymmetricProductSpace.mk a' b' z J x.1 y.1) fun x y n => by
      rw [he, he]
      exact levelCount_of_perm ha hb z J x.1 y.1 n
  exact (LinearMap.congr_fun h.2 v).symm

/-- **Top generators do not depend on the order of the circles.** -/
theorem isTopGenerator_of_perm {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (h : IsTopGenerator a b z J₁ θ) : IsTopGenerator a' b' z J₁ (relabel (ZMod 2) _ e θ) := by
  obtain ⟨hspin, M, k, hM, hθ, h0, hne, huniq, hhigh⟩ := h
  have htor := isTorsionGenerator_perm_iff ha hb (z := z) e he
  have hhom := isHomogeneousTorsion_perm_iff ha hb (z := z) e he M
  have hd := nonPositiveDifferential_relabel ha hb (z := z) e he J₁
  have hbi := bijective_relabel (R := ZMod 2) (L := Iic 0) e
  have hr : ∀ v, relabel (ZMod 2) _ e v ∈ LinearMap.range (nonPositiveDifferential a' b' z J₁) ↔
      v ∈ LinearMap.range (nonPositiveDifferential a b z J₁) := by
    intro v
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨u, rfl⟩ := hbi.2 u
      exact ⟨u, hbi.1 ((hd u).symm.trans hu)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨relabel (ZMod 2) _ e u, hd u⟩
  have hz : ∀ v, nonPositiveDifferential a' b' z J₁ (relabel (ZMod 2) _ e v) = 0 ↔
      nonPositiveDifferential a b z J₁ v = 0 := fun v => by rw [hd, map_eq_zero_iff _ hbi.1]
  refine ⟨fun y y' hy hy' => ?_, M ∘ e.symm, k, fun y y' hy hy' φ μ n hμ hn => ?_, (hhom k θ).2 hθ,
    (hz θ).2 h0, fun hm => hne ((hr θ).1 hm), fun θ' hθ' h0' => ?_, fun k' θ' hk hθ' h0' => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨y', rfl⟩ := e.surjective y'
    obtain ⟨ψ, μ, n, hμ, hn⟩ := hspin y y' ((htor y).1 hy) ((htor y').1 hy')
    obtain ⟨φ, h1, h2⟩ := exists_class_perm' ha hb (z := z) e he ψ
    exact ⟨φ, μ, n, (h1 μ).2 hμ, (h2 n).2 hn⟩
  · obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨y', rfl⟩ := e.surjective y'
    obtain ⟨ψ, h1, h2⟩ := exists_class_perm ha hb (z := z) e he φ
    rw [comp_apply, comp_apply, e.symm_apply_apply, e.symm_apply_apply]
    exact hM y y' ((htor y).1 hy) ((htor y').1 hy') ψ μ n ((h1 μ).1 hμ) ((h2 n).1 hn)
  · obtain ⟨v, rfl⟩ := hbi.2 θ'
    rw [← map_sub, hr, hr]
    exact huniq v ((hhom k v).1 hθ') ((hz v).1 h0')
  · obtain ⟨v, rfl⟩ := hbi.2 θ'
    exact (hr v).2 (hhigh k' v hk ((hhom k' v).1 hθ') ((hz v).1 h0'))

end Top

include hc

/-- The class of a triangle has the same indices and multiplicities for the reordered circles. -/
theorem isTriangleIndex_perm_iff {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)
    (hu' : IsWhitneyTriangle (torus a') (torus b') (torus c') x y v u) :
    (∀ μ, IsTriangleIndex a' b' c' (Quot.mk _ ⟨u, hu'⟩) μ ↔
        IsTriangleIndex a b c (Quot.mk _ ⟨u, hu⟩) μ) ∧
      ∀ z n, IsTriangleMultiplicity z (Quot.mk _ ⟨u, hu'⟩ :
          TriangleClass (torus a') (torus b') (torus c') x y v) n ↔
        IsTriangleMultiplicity z (Quot.mk _ ⟨u, hu⟩ :
          TriangleClass (torus a) (torus b) (torus c) x y v) n := by
  have hA : torus a' = torus a := torus_eq_of_perm ha
  have hB : torus b' = torus b := torus_eq_of_perm hb
  have hC : torus c' = torus c := torus_eq_of_perm hc
  have hcl := fun w => triangleClass_eq_iff_of_eq hA hB hC (u := u) (w := w) hu hu'
  refine ⟨fun μ => ⟨?_, ?_⟩, fun z n => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw', h, hμ⟩
    have hw := hA ▸ hB ▸ hC ▸ hw'
    refine ⟨w, hw, (hcl w hw hw').1 h, ?_⟩
    convert hasTriangleIndex_comp_perm₃' π.symm ρ.symm σ.symm hμ using 1 <;> ext k : 1 <;>
      simp [ha, hb, hc]
  · rintro ⟨w, hw, h, hμ⟩
    have hw' : IsWhitneyTriangle (torus a') (torus b') (torus c') x y v w := by rwa [hA, hB, hC]
    refine ⟨w, hw', (hcl w hw hw').2 h, ?_⟩
    convert hasTriangleIndex_comp_perm₃' π ρ σ hμ using 1 <;> ext k : 1 <;> simp [ha, hb, hc]
  · rintro ⟨w, hw', h, hμ⟩
    have hw := hA ▸ hB ▸ hC ▸ hw'
    exact ⟨w, hw, (hcl w hw hw').1 h, hμ⟩
  · rintro ⟨w, hw, h, hμ⟩
    have hw' : IsWhitneyTriangle (torus a') (torus b') (torus c') x y v w := by rwa [hA, hB, hC]
    exact ⟨w, hw', (hcl w hw hw').2 h, hμ⟩

/-- **The counts of triangles do not depend on the order of the circles.** -/
theorem triangleLevelCount_of_perm (z : S)
    (K : ℂ → EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x y v : SymmetricProductSpace S d) (n : ℤ) :
    triangleLevelCount a' b' c' z K x y v n = triangleLevelCount a b c z K x y v n := by
  suffices key : ∀ {a b c a' b' c' : Fin d → Set S} {π ρ σ : Equiv.Perm (Fin d)},
      (∀ k, a' k = a (π k)) → (∀ k, b' k = b (ρ k)) → (∀ k, c' k = c (σ k)) →
      {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
        (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ} ⊆
      {u | ∃ ψ : TriangleClass (torus a') (torus b') (torus c') x y v,
        (∀ μ, IsTriangleIndex a' b' c' ψ μ ↔ μ = 0) ∧
        (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ} from
    congrArg (fun A : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) =>
      (A.ncard : ZMod 2)) (Subset.antisymm
        (key (π := π.symm) (ρ := ρ.symm) (σ := σ.symm) (fun k => by rw [ha, π.apply_symm_apply])
          (fun k => by rw [hb, ρ.apply_symm_apply]) fun k => by rw [hc, σ.apply_symm_apply])
        (key ha hb hc))
  rintro a b c a' b' c' π ρ σ ha hb hc u ⟨ψ, hμ, hm, hu, rfl, h⟩
  have hu' : IsWhitneyTriangle (torus a') (torus b') (torus c') x y v u := by
    rwa [torus_eq_of_perm ha, torus_eq_of_perm hb, torus_eq_of_perm hc]
  have hiff := isTriangleIndex_perm_iff ha hb hc hu hu'
  exact ⟨Quot.mk _ ⟨u, hu'⟩, fun μ => (hiff.1 μ).trans (hμ μ), fun m => (hiff.2 z m).trans (hm m),
    hu', rfl, h⟩

/-- Nor does their regularity. -/
theorem hasRegularTriangles_of_perm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : HasRegularTriangles a b c p K) : HasRegularTriangles a' b' c' p K := by
  unfold HasRegularTriangles
  rw [torus_eq_of_perm ha, torus_eq_of_perm hb, torus_eq_of_perm hc]
  exact h

/-- Nor do families over the triangle. -/
theorem isTriangleFamily_of_perm
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : IsTriangleFamily a b c B V g J₁ J₂ J₃ T K) :
    IsTriangleFamily a' b' c' B V g J₁ J₂ J₃ T K :=
  ⟨h.1, fun z hz => ⟨isNearlySymmetric_of_perm ha hb (h.2.1 z hz).1,
    isNearlySymmetric_of_perm hb hc (h.2.1 z hz).2⟩, h.2.2⟩

end FurtherProofs.FloerNaturality
