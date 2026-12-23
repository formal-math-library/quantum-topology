/-
Lemmas only: near the complex structure the triangles at a top point are an isomorphism of chains.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.LevelParity
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.RegionUnits
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.StepClasses
import Canon.Lemmas.FloerTheory.TriangleEdges.CornerCycle
import Canon.Lemmas.FloerTheory.TriangleEdges.LevelCommute
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.Invariance.TriangularCone

/-!
# Triangles at a top point near the complex structure

Let three families of circles with one basepoint be given, where each generator of the first pair
has a small triangle through one point `θ` of the middle pair to its partner, as for a family and
two small translates of another.  At regular paths near the complex structure at which `θ` is a
cycle there are regular families over the triangle with exactly one triangle to each partner.  As
the other rigid triangles make no cycle, the count of the triangles through `θ` is an isomorphism
of chain complexes over the polynomials in `U`, in each flavour (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Proposition 9.8).

## Main definitions

* `FurtherTheory.FloerNaturality.HasPartnerTriangles`: one triangle to each partner and no cycle.

## Main results

* `FurtherTheory.FloerNaturality.bijective_levelMap_of_steps`: counts whose steps make no cycle.
* `FurtherTheory.FloerNaturality.bijective_levelMap_swap_of_steps`: their transposes.
* `FurtherTheory.FloerNaturality.exists_nhds_forall_bijective_levelMap`: the isomorphism.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration FloerTheory
open FloerAnalysis.HS (IsTriangleMultiplicities)
open FloerAnalysis.FlavourLevels (HasDomainAntichain HasStrongDomainAntichain IsClassClosed
  convolve HasFiniteSupport)
open FurtherTheory.TriangleLevels (HasTriangleAntichain HasSmallTriangles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- A flavour whose levels are bounded below has no negative level. -/
private theorem neg_one_notMem_levels {F : Flavour} (hF : BddBelow F.levels) :
    (-1 : ℤ) ∉ F.levels := by
  obtain ⟨L, hL⟩ := F
  rcases hL with rfl | rfl | rfl | rfl
  exacts [by simp, by simp, absurd hF (not_bddBelow_Iio 0), absurd hF not_bddBelow_univ]

/-- **Counts whose steps make no cycle are bijective.**  Each generator counts a unit to its
partner and the other steps, read between the generators, make no cycle. -/
theorem bijective_levelMap_of_steps {R : Type*} [CommRing R] {G G' : Type*} [Finite G]
    (e : G ≃ G') {f : G → G' → ℤ → R} (F : Flavour) (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hunit : ∀ x, IsUnit (f x (e x) 0))
    (h : (HasFiniteSupport f ∧ ∀ a, ¬ Relation.TransGen (fun a b => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
        f a (e b) n ≠ 0) a a) ∨
      (BddBelow F.levels ∧ ∀ a, ¬ Relation.TransGen (fun a b => b ≠ a ∧ f a (e b) 0 ≠ 0) a a)) :
    Function.Bijective (levelMap f F.levels) := by
  have : Finite G' := Finite.of_equiv _ e
  rcases h with ⟨hs, hc⟩ | ⟨hb, hc⟩
  · refine FlavourLevels.bijective_levelMap_of_isTriangular (e := e)
      (E := fun y => {d | Relation.TransGen (fun a b => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
        f a (e b) n ≠ 0) (e.symm y) d}) ⟨hunit, fun a b n hab => ?_⟩ (hs.isSummable _)
    refine or_iff_not_imp_left.2 fun hne => ?_
    rw [e.symm_apply_apply]
    refine reachable_ssubset' hc ⟨n, ?_, by rwa [e.apply_symm_apply]⟩
    rw [Ne, e.symm_apply_eq]
    exact not_and_or.1 hne
  · refine FlavourLevels.bijective_levelMap_of_triangular_zero (e := e)
      (E := fun y => {d | Relation.TransGen (fun a b => b ≠ a ∧ f a (e b) 0 ≠ 0) (e.symm y) d})
      hneg hunit (fun a b hab => ?_) hb
    refine or_iff_not_imp_left.2 fun hne => ?_
    rw [e.symm_apply_apply]
    refine reachable_ssubset' hc ⟨?_, by rwa [e.apply_symm_apply]⟩
    rwa [Ne, e.symm_apply_eq]

/-- **The transposed counts are bijective** as well. -/
theorem bijective_levelMap_swap_of_steps {R : Type*} [CommRing R] {G G' : Type*} [Finite G]
    (e : G ≃ G') {f : G → G' → ℤ → R} (F : Flavour) (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hunit : ∀ x, IsUnit (f x (e x) 0))
    (h : (HasFiniteSupport f ∧ ∀ a, ¬ Relation.TransGen (fun a b => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
        f a (e b) n ≠ 0) a a) ∨
      (BddBelow F.levels ∧ ∀ a, ¬ Relation.TransGen (fun a b => b ≠ a ∧ f a (e b) 0 ≠ 0) a a)) :
    Function.Bijective (levelMap (fun y x => f x y) F.levels) := by
  have : Finite G' := Finite.of_equiv _ e
  refine bijective_levelMap_of_steps e.symm F (fun y x => hneg x y)
    (fun y => by simpa using hunit (e.symm y)) (h.imp (fun ⟨hs, hc⟩ => ⟨⟨fun y x => hs.neg x y,
      fun y x => hs.finite x y⟩, fun a ha => ?_⟩) fun ⟨hb, hc⟩ => ⟨hb, fun a ha => ?_⟩)
  · refine hc (e.symm a) (Relation.transGen_swap.1 (ha.lift e.symm fun b c ⟨n, hn, h⟩ => ⟨n, ?_⟩))
    exact ⟨hn.imp_left fun h' => e.symm.injective.ne h'.symm, by rwa [e.apply_symm_apply]⟩
  · refine hc (e.symm a) (Relation.transGen_swap.1 (ha.lift e.symm fun b c ⟨hn, h⟩ => ?_))
    exact ⟨e.symm.injective.ne hn.symm, by rwa [e.apply_symm_apply]⟩

section Generic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Two properties of generic families over the triangle hold for generic families at once. -/
theorem holdsForGenericTriangleFamily_and (hab : ∃ F, IsNearlySymmetric a b B V g F)
    (hbc : ∃ F, IsNearlySymmetric b c B V g F)
    {P Q : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P)
    (hQ : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac Q) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac fun K => P K ∧ Q K := fun T hT => by
  obtain ⟨F, hF⟩ := hab
  obtain ⟨F', hF'⟩ := hbc
  have := baireSpace_isTriangleFamily (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T) hF.1 hF'.1
  obtain ⟨hex, G, hG, hGd, hGP⟩ := hP T hT
  obtain ⟨-, G', hG', hGd', hGQ⟩ := hQ T hT
  exact ⟨hex, G ∩ G', hG.inter hG', hGd.inter_of_Gδ hG hG' hGd', fun K hK =>
    ⟨hGP K hK.1, hGQ K hK.2⟩⟩

end Generic

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- Along a bijection of two sets of generators there is one triangle through `θ` from each
generator to its partner that avoids the basepoint, and the others that avoid it make no cycle. -/
def HasPartnerTriangles (m : Fin D.k) (K : D.FamilyOn) (θ : D.Generator j l)
    (S : Set (D.Generator i j)) (S' : Set (D.Generator i l)) : Prop :=
  ∃ e : S ≃ S', (∀ x, Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l)
      (D.w m) K x.1 θ (e x).1 0) = 1) ∧
    ∀ x, ¬ Relation.TransGen (fun y z => z ≠ y ∧ Nonempty (MinusTriangle.LevelTriangle (D.curve i)
      (D.curve j) (D.curve l) (D.w m) K y.1 θ (e z).1 0)) x x

variable (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hall : ∀ a, a = i ∨ a = j ∨ a = l) (hk : D.k = 1) (m : Fin D.k)
  {Gab : Set (D.Generator i j)} {Gbc : Set (D.Generator j l)} {Gac : Set (D.Generator i l)}
  (hab : HasDomainAntichain (D.pair i j hij) Gab) (hab' : IsClassClosed (D.pair i j hij) Gab)
  (hbc : HasDomainAntichain (D.pair j l hjl) Gbc) (hbc' : IsClassClosed (D.pair j l hjl) Gbc)
  (hac' : IsClassClosed (D.pair i l hil) Gac)
  (hanti : ∀ x ∈ Gab, ∀ y ∈ Gbc, ∀ v ∈ Gac, HasTriangleAntichain ∅ x y v)
  {θ : D.Generator j l} (hθ : θ ∈ Gbc) [Fact (1 ≤ (3 : ℝ≥0∞))] (e : Gab ≃ Gac)
  (hregion : ∀ x : Gab, HasSmallTriangles x.1 θ (e x).1)
  {Q : Set D.Surface} (hQfin : Q.Finite) (hQ : ∀ p ∈ Q, ∀ a k, p ∉ range (D.curve a k))
  (hw : D.w m ∈ Q)
  (hfree : ∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) θ.1 θ.1) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ f ∧
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
      ∀ k t, (∀ a, D.curve j k (Circle.exp t) ∉ range (D.curve l a)) →
        HasJump f (D.curve j k) t (n k))
  (hsmall : ∀ x : Gab, ∃ (ψ : TriangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1.1 θ.1 (e x).1.1)
      (g : D.Surface → ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ g ∧ ∀ p ∈ Q, g p = 0)
  (hsep : ∀ (y y' : Gab) (φ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (e y).1.1 (e y').1.1)
    (g : D.Surface → ℤ), IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g →
      (∀ p ∈ Q, g p = 0) → y = y')
  {F : Flavour}
  (hflav : (BddBelow F.levels ∧ HasLoopGuard (D.pair i l hil) (range D.w) Q Gac) ∨
    (HasStrongDomainAntichain (D.pair i j hij) Gab ∧ HasLoopGuard (D.pair i l hil) ∅ Q Gac))

include hall hk hab hab' hbc hbc' hac' hanti hθ hregion hQfin hQ hw hfree hsmall hsep hflav

/-- **The triangles at a top point near the complex structure are an isomorphism of chains.**  At
regular paths near it that make the point a cycle, families with any generic property are found
whose triangles through the point count a bijective chain map over the polynomials. -/
theorem exists_nhds_forall_bijective_levelMap :
    ∃ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∀ L : Fin N → Fin N → D.PathOn, L i j ∈ O → L j l ∈ O → L i l ∈ O →
        Δ.IsRegularPath 3 i j hij (L i j) → Δ.IsRegularPath 3 j l hjl (L j l) →
        Δ.IsRegularPath 3 i l hil (L i l) →
        (∀ y k, DiscLevels.count (D.curve j) (D.curve l) (D.w m) (L j l) θ y k = 0) →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
            (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (L i j) (L j l) (L i l) P →
          ∃ K, P K ∧ Δ.IsRegularFamily 3 L i j l K ∧
            levelMap (fun (x : Gab) (v : Gac) => triangleLevelCount (range ∘ D.curve i)
                (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1.1 θ.1 v.1.1) F.levels ∘ₗ
              levelDifferential (fun x y : Gab => DiscLevels.count (D.curve i) (D.curve j) (D.w m)
                (L i j) x.1 y.1) F.levels =
            levelDifferential (fun x y : Gac => DiscLevels.count (D.curve i) (D.curve l) (D.w m)
                (L i l) x.1 y.1) F.levels ∘ₗ
              levelMap (fun (x : Gab) (v : Gac) => triangleLevelCount (range ∘ D.curve i)
                (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1.1 θ.1 v.1.1) F.levels ∧
            Function.Bijective (levelMap (fun (x : Gab) (v : Gac) =>
              triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
                (D.w m) K x.1.1 θ.1 v.1.1) F.levels) ∧
            Function.Bijective (levelMap (fun (v : Gac) (x : Gab) =>
              triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
                (D.w m) K x.1.1 θ.1 v.1.1) F.levels) ∧ HasPartnerTriangles m K θ Gab Gac := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hQoff : Q ⊆ offCurves (range ∘ D.curve i) (range ∘ D.curve l) := fun p h =>
    mem_offCurves_of_notMem (hQ p h i) (hQ p h l)
  have hguard : HasLoopGuard (D.pair i l hil) (range D.w) Q Gac :=
    hflav.elim And.right fun h => h.2.mono (empty_subset _) Subset.rfl
  have hac : HasDomainAntichain (D.pair i l hil) Gac := hguard.hasDomainAntichain hQoff
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨O, hO, hcard⟩ := TriangleLevels.exists_nhds_forall_card_levelTriangle_zero Δ hij hjl hil
    hall hp hp' m hk (y := θ) (R := fun x v => ∃ x' : Gab, x = x'.1 ∧ v = (e x').1)
    (fun x v ⟨x', hx, hv⟩ => hx ▸ hv ▸ hregion x')
  refine ⟨O, hO, fun L hL₁ hL₂ hL₃ r₁ r₂ r₃ hcyc P hP => ?_⟩
  -- a generic family with one triangle to each partner
  have hreg : HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (L i j) (L j l) (L i l)
      (Δ.IsRegularFamily 3 L i j l) := fun T hT => by
    obtain ⟨hex, U, hU, hd, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
      hil r₁.path r₂.path r₃.path hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (fun T _ => Δ.hasTriangleFredholm hij hjl hil r₁.path r₂.path r₃.path hp hp' T) T hT
    exact ⟨hex, U, hU, hd, fun M hM => ⟨hUP M hM, T, hT, M.2⟩⟩
  obtain ⟨F₀, hF₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨K, ⟨hPK, hK⟩, hone⟩ := hcard _ hL₁ _ hL₂ _ hL₃ r₁.path r₂.path r₃.path _
    (holdsForGenericTriangleFamily_and ⟨F₀, hF₀ i j⟩ ⟨F₀, hF₀ j l⟩ hP hreg)
  refine ⟨K, hPK, hK, ?_⟩
  obtain ⟨-, T, -, hfam⟩ := id hK
  set f : Gab → Gac → ℤ → ZMod 2 := fun x v => triangleLevelCount (range ∘ D.curve i)
    (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1.1 θ.1 v.1.1 with hf
  set c : Gab → Gab → ℤ → ZMod 2 := fun x y =>
    DiscLevels.count (D.curve i) (D.curve j) (D.w m) (L i j) x.1 y.1 with hc
  set c' : Gac → Gac → ℤ → ZMod 2 := fun x y =>
    DiscLevels.count (D.curve i) (D.curve l) (D.w m) (L i l) x.1 y.1 with hc'
  have hcardf : ∀ x v n, f x v n = (Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
      (D.curve l) (D.w m) K x.1 θ v.1 n) : ZMod 2) := fun x v n =>
    MinusTriangle.triangleLevelCount_eq_natCard (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
      (fun k => ⟨D.w_notMem_circle' m i k, D.w_notMem_circle' m j k, D.w_notMem_circle' m l k⟩)
      x.1 θ v.1 n
  have hnf : ∀ x v n, n < 0 → f x v n = 0 := fun x v n hn => by
    rw [hcardf, Nat.card_eq_zero.2 (Or.inl ⟨fun t => ?_⟩), Nat.cast_zero]
    exact absurd (Δ.multiplicity_nonneg_of_triangle hfam t.1.2.2
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) t.2).1 hn.not_ge
  have hunit : ∀ x, IsUnit (f x (e x) 0) := fun x => by
    rw [hcardf, hone x.1 (e x).1 ⟨x, rfl, rfl⟩, Nat.cast_one]
    exact isUnit_one
  have htri : ∀ x y n, f x y n ≠ 0 → Finite (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
      (D.curve l) (D.w m) K x.1 θ y.1 n) ∧ Nonempty (MinusTriangle.LevelTriangle (D.curve i)
        (D.curve j) (D.curve l) (D.w m) K x.1 θ y.1 n) := fun x y n h => by
    rw [hcardf] at h
    exact (Nat.card_ne_zero.1 fun h0 => h (by rw [h0, Nat.cast_zero])).symm
  -- the Leibniz rule on the two sets
  have hcomm : convolve c f = convolve f c' := by
    funext x v n
    have hat := TriangleLevels.levelEndsAt_of_antichain Δ hij hjl hil hp hp' r₁ r₂ r₃ hK hk m hab
      hab' hbc hbc' hac hac' hanti x.2 hθ v.2
    have h := TriangleEdges.convolve_triangleLevelCount Δ hij hjl hil hp hp' r₁ r₂ r₃ hK hk m hat n
    have h0 : convolve (DiscLevels.count (D.curve j) (D.curve l) (D.w m) (L j l))
        (fun y' (v : D.Generator i l) => triangleLevelCount (range ∘ D.curve i)
          (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1.1 y'.1 v.1) θ v.1 n = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => by
        rw [hcyc y k, zero_mul]
    simp only [h0, add_zero] at h
    refine ((TriangleEdges.convolve_subtype (G := Gab)
      (a := fun a : Gab => DiscLevels.count (D.curve i) (D.curve j) (D.w m) (L i j) a.1)
      (b := fun x' (b : Gac) => triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) (D.w m) K x'.1 θ.1 b.1.1)
      x v (fun b hb => Or.inl fun k => ?_) n).symm.trans h).trans
        (TriangleEdges.convolve_subtype (G := Gac)
      (a := fun (a : Gab) v' => triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) (D.w m) K a.1.1 θ.1 v'.1)
      (b := fun v' (b : Gac) => DiscLevels.count (D.curve i) (D.curve l) (D.w m) (L i l) v' b.1)
      x v (fun b hb => Or.inr fun k => ?_) n)
    · by_contra hne
      exact hb ((hab' x.1 b (FlavourLevels.nonempty_cls_of_count_ne_zero
        (D := D.pair i j hij) hne)).1 x.2)
    · by_contra hne
      exact hb ((hac' b v.1 (FlavourLevels.nonempty_cls_of_count_ne_zero
        (D := D.pair i l hil) hne)).2 v.2)
  -- the other steps make no cycle
  let e' : Gab ⊕ (Empty ⊕ Empty) ≃ Gac := (Equiv.sumEmpty _ _).trans e
  have hsep' : ∀ (y y' : Gab ⊕ Empty) (φ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (e' (Sum.map id Sum.inr y)).1.1 (e' (Sum.map id Sum.inr y')).1.1)
      (g : D.Surface → ℤ), IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g →
        (∀ p ∈ Q, g p = 0) → y = y' := by
    rintro (y | y) (y' | y') φ g hg h0
    · exact congrArg _ (hsep y y' φ g hg h0)
    all_goals first | exact y.elim | exact y'.elim
  have hdisc : ∀ (y y' : Gac) (n : ℤ), (0 : Gac → Gac → ℤ → ZMod 2) y y' n ≠ 0 →
      Nonempty (DiscLevels.Counted (fun a b (t : Disc (D.curve i) (D.curve l) (L i l) a b) => t.1.1)
        (D.w m) y.1 y'.1 n) := fun y y' n h => absurd rfl h
  have hlens : ∀ q : Empty, ∃ (β : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (e' (.inr (.inl q))).1.1 (e' (.inr (.inr q))).1.1)
      (g : D.Surface → ℤ), IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) β 1 ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve l) β g ∧ ∀ p ∈ Q, g p = 0 := fun q => q.elim
  have hcycle : ∀ a, ¬ Relation.TransGen (fun a b => b ≠ a ∧ Nonempty (MinusTriangle.LevelTriangle
      (D.curve i) (D.curve j) (D.curve l) (D.w m) K a.1 θ (e b).1 0)) a a := fun a ha =>
    not_transGen_step_zero Δ hij hjl hil m r₃.path hfam hQ hw hfree e'
      (f := fun x y n => if Nonempty (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
        (D.curve l) (D.w m) K x.1 θ y.1 n) then 1 else 0)
      (fun x y n h => by_contra fun h' => h (if_neg h')) hdisc (fun x => hsmall x) hlens Subset.rfl
      Subset.rfl hsep' hk hguard (.inl a) (ha.lift Sum.inl fun a b h =>
        ⟨Sum.inl_injective.ne h.1, ((if_pos h.2).trans_ne one_ne_zero)⟩)
  have hfs : HasStrongDomainAntichain (D.pair i j hij) Gab ∧ HasLoopGuard (D.pair i l hil) ∅ Q Gac →
      HasFiniteSupport c ∧ HasFiniteSupport f ∧ HasFiniteSupport c' := fun ⟨hs, hg⟩ => by
    refine ⟨(Δ.pairData i j hij).hasFiniteSupport_setCount hp hp' hk m hs r₁.path r₁.isMinusRegular,
      ⟨hnf, fun x v => ?_⟩, (Δ.pairData i l hil).hasFiniteSupport_setCount hp hp' hk m
        (hg.hasStrongDomainAntichain hQoff) r₃.path r₃.isMinusRegular⟩
    refine ((hasFiniteSupport_triangleWeightCount_third (R := ZMod 2) Δ hij hjl hil hfam hQfin hQ
      (fun _ _ _ _ => 1) hw (G := Gab) (G' := Gac) hfree fun v hv φ g hμ hg' h0 p hp =>
        hg v hv φ g hμ hg' (fun _ h => absurd h (notMem_empty _)) h0 p (hQoff hp)).finite x
          v).subset fun n hn => ?_
    have := (htri x v n hn).1
    exact (TriangleEdges.finsum_one_eq_natCard.trans (hcardf x v n).symm).trans_ne hn
  have hs : ((-1 : ℤ) ∈ F.levels → HasFiniteSupport c ∧ HasFiniteSupport f ∧ HasFiniteSupport c') :=
    fun hm => hflav.elim (fun h => absurd hm (neg_one_notMem_levels h.1)) hfs
  refine ⟨(TriangleEdges.levelMap_commute F (fun x y n hn => DiscLevels.count_of_neg _ _ hn) hnf
    (fun x y n hn => DiscLevels.count_of_neg _ _ hn) hs hcomm).1,
    (fun h => ⟨bijective_levelMap_of_steps e F hnf hunit h,
      bijective_levelMap_swap_of_steps e F hnf hunit h, e, fun x => hone _ _ ⟨x, rfl, rfl⟩,
      hcycle⟩) ?_⟩
  rcases hflav with ⟨hb, -⟩ | ⟨hst, hg⟩
  · exact Or.inr ⟨hb, fun a ha => hcycle a (Relation.TransGen.mono
      (fun a b h => ⟨h.1, (htri a (e b) 0 h.2).2⟩) _ _ ha)⟩
  · refine Or.inl ⟨(hfs ⟨hst, hg⟩).2.1, fun a ha => ?_⟩
    refine not_transGen_step Δ hij hjl hil m r₃.path hfam hQ hw hfree e'
      (fun x y n h => (htri x y n h).2) hdisc (fun x => hsmall x) hlens Subset.rfl Subset.rfl hsep'
      hg (.inl a) (ha.lift Sum.inl fun a b ⟨n, h, h'⟩ => ⟨n, h.imp_left Sum.inl_injective.ne, h'⟩)

end FurtherTheory.FloerNaturality

end
