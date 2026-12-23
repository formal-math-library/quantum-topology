/-
Lemmas only: the triangles at the top of a small translate are an isomorphism of complexes.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Guards
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Waves
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# Small translates

Two families of a multi-diagram are small translates of one another for a third when they are waves
of bands, the generators of the third with either correspond along short triangular regions at the
tops, in both orders, and finitely many points off the bands see all regions of both pairs.  Then
closed sets of generators and antichains of domains pass from one pair to the other, and near the
complex structure the triangles at the top are an isomorphism of complexes (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Proposition 9.8).

## Main definitions

* `FurtherTheory.FloerNaturality.IsWaveTranslate`: small translates.

## Main results

* `FurtherTheory.FloerNaturality.IsWaveTranslate.swap`: the order does not matter.
* `FurtherTheory.FloerNaturality.IsWaveTranslate.isClassClosed`,
  `FurtherTheory.FloerNaturality.IsWaveTranslate.hasDomainAntichain`,
  `FurtherTheory.FloerNaturality.IsWaveTranslate.hasStrongDomainAntichain`: what passes.
* `FurtherTheory.FloerNaturality.IsWaveTranslate.exists_nhds_forall_bijective`: the isomorphism.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Degeneration FloerTheory
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FloerAnalysis.FlavourLevels (HasDomainAntichain HasStrongDomainAntichain IsClassClosed)
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
  {i j l : Fin N}

/-- A triangle through `θ` joins a generator in `S` with one in `S'` and one outside with one
outside. -/
def MatchesAlong (θ : D.Generator j l) (S : Set (D.Generator i j)) (S' : Set (D.Generator i l)) :
    Prop :=
  ∀ x y, Nonempty (TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 θ.1 y.1) → (x ∈ S ↔ y ∈ S')

/-- The families `j` and `l` of `D` are the waves `v` and `v'` of bands, and they are small
translates of one another for the family `i`. -/
structure IsWaveTranslate (D : MultiDiagram N) (G : Fin D.d → ℝ × ℝ → D.Surface) (v v' : ℝ × ℝ)
    (i j l : Fin N) : Prop where
  /-- The first wave stays in the bands. -/
  lt_one : |v.1| + |v.2| < 1
  /-- So does the second. -/
  lt_one' : |v'.1| + |v'.2| < 1
  /-- The waves differ. -/
  ne : v ≠ v'
  /-- The family `j` is the first wave. -/
  curve_eq : D.curve j = bandCurve G v
  /-- The family `l` is the second. -/
  curve_eq' : D.curve l = bandCurve G v'
  /-- Finitely many points off the bands and the family `i` see all regions of both pairs. -/
  marks : ∃ Q : Set D.Surface, Q.Finite ∧ range D.w ⊆ Q ∧ IsBandFamily Q G ∧
    (∀ p ∈ Q, p ∉ circleSet (D.curve i)) ∧
    MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) Q ∧
    MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve l) Q
  /-- The generators correspond along regions at the tops, in both orders. -/
  copies : ∃ ε > 0, ∃ e : D.Generator i j ≃ D.Generator i l, ∀ x,
    ∃ (τ : Equiv.Perm (Fin D.d)) (r r' : Fin D.d → D.Surface), x.1 = SymmetricProductSpace.mk r ∧
      (e x).1 = SymmetricProductSpace.mk r' ∧
      ∀ k, HasWaveRegion' G (D.curve i) ε v v' k (τ k) (r k) (r' k) ∧
        HasWaveRegion' G (D.curve i) ε v' v k (τ k) (r' k) (r k)

namespace IsWaveTranslate

/-- The order of the two families does not matter. -/
theorem swap (h : IsWaveTranslate D G v v' i j l) : IsWaveTranslate D G v' v i l j := by
  obtain ⟨Q, hQ, hw, hG, hoff, h₁, h₂⟩ := h.marks
  obtain ⟨ε, hε, e, he⟩ := h.copies
  refine ⟨h.lt_one', h.lt_one, h.ne.symm, h.curve_eq', h.curve_eq, ⟨Q, hQ, hw, hG, hoff, h₂, h₁⟩,
    ε, hε, e.symm, fun y => ?_⟩
  obtain ⟨τ, r, r', hx, hy, hr⟩ := he (e.symm y)
  rw [e.apply_symm_apply] at hy
  exact ⟨τ, r', r, hy, hx, fun k => (hr k).symm⟩

variable (h : IsWaveTranslate D G v v' i j l) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Q : Set D.Surface} (hG : IsBandFamily Q G) (hoff : ∀ p ∈ Q, p ∉ circleSet (D.curve i)) {ε : ℝ}
  {e : D.Generator i j ≃ D.Generator i l}
  (he : ∀ x, ∃ (τ : Equiv.Perm (Fin D.d)) (r r' : Fin D.d → D.Surface),
    x.1 = SymmetricProductSpace.mk r ∧ (e x).1 = SymmetricProductSpace.mk r' ∧
      ∀ k, HasWaveRegion' G (D.curve i) ε v v' k (τ k) (r k) (r' k))

include h hG hoff in
/-- Points off the bands and the family `i` are off all three families. -/
theorem notMem_face (hf : Injective ![i, j, l]) :
    ∀ p ∈ Q, ∀ (a : Fin 3) k, p ∉ range ((D.face ![i, j, l] hf (by norm_num)).curve a k) := by
  have hband : ∀ u : ℝ × ℝ, |u.1| + |u.2| < 1 → ∀ p ∈ Q, ∀ k, p ∉ range (bandCurve G u k) := by
    intro u hu p hp k hm
    rw [hG.range_bandCurve] at hm
    obtain ⟨t, rfl⟩ := hm
    exact hG.notMem k (t, Isotopy.wave u t) ((Isotopy.abs_wave_le _ t).trans_lt hu) hp
  intro p hp a k hm
  fin_cases a
  · exact hoff p hp (mem_iUnion.2 ⟨k, hm⟩)
  · exact hband v h.lt_one p hp k (h.curve_eq ▸ hm)
  · exact hband v' h.lt_one' p hp k (h.curve_eq' ▸ hm)

include h hij hjl hil hG hoff he in
/-- **Classes of discs pass to the copies** with their index and their values. -/
theorem exists_class {x y : D.Generator i j}
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1} {μ : ℤ}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ)
    (hf : IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f) :
    ∃ (φ' : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) (e x).1 (e y).1)
      (f' : D.Surface → ℤ), IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ' μ ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ' f' ∧ ∀ p ∈ Q, f' p = f p := by
  obtain ⟨τ, r, r', hx, hy, hr⟩ := he x
  obtain ⟨τ', s, s', hx', hy', hr'⟩ := he y
  exact exists_class_of_waves (D := D.face ![i, j, l] (injective_three hij hjl hil) (by norm_num))
    (i := 0) (j := 1) (l := 2) (by decide) (by decide) hG h.lt_one h.lt_one' h.ne h.curve_eq
    h.curve_eq' (by decide) subset_rfl (h.notMem_face hG hoff _) hx hy hr hx' hy' hr' hμ hf

variable {θ : D.Generator j l} (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v'))
  {S : Set (D.Generator i j)} {S' : Set (D.Generator i l)}

include h hij hjl hil hG hoff he hθ in
/-- A generator and its copy are joined by a triangle through the top. -/
theorem nonempty_triangleClass (x : D.Generator i j) :
    Nonempty (TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 θ.1 (e x).1) := by
  obtain ⟨τ, r, r', hx, hy, hr⟩ := he x
  obtain ⟨ψ, -⟩ := exists_class_of_waveRegions
    (D := D.face ![i, j, l] (injective_three hij hjl hil) (by norm_num))
    (i := 0) (j := 1) (l := 2) hG h.lt_one h.lt_one' h.curve_eq h.curve_eq' subset_rfl (θ := θ) hθ
    (h.notMem_face hG hoff _) τ hx hy hr
  exact ⟨ψ⟩

variable (he' : ∀ x, ∃ (τ : Equiv.Perm (Fin D.d)) (r r' : Fin D.d → D.Surface),
    x.1 = SymmetricProductSpace.mk r ∧ (e x).1 = SymmetricProductSpace.mk r' ∧
      ∀ k, HasWaveRegion' G (D.curve i) ε v v' k (τ k) (r k) (r' k) ∧
        HasWaveRegion' G (D.curve i) ε v' v k (τ k) (r' k) (r k))

omit he in
include he' in
/-- The regions of one order. -/
theorem regions (x : D.Generator i j) : ∃ (τ : Equiv.Perm (Fin D.d)) (r r' : Fin D.d → D.Surface),
    x.1 = SymmetricProductSpace.mk r ∧ (e x).1 = SymmetricProductSpace.mk r' ∧
      ∀ k, HasWaveRegion' G (D.curve i) ε v v' k (τ k) (r k) (r' k) := by
  obtain ⟨τ, r, r', hx, hy, hr⟩ := he' x
  exact ⟨τ, r, r', hx, hy, fun k => (hr k).1⟩

include he' in
/-- The regions of the other order. -/
theorem regions_symm (y : D.Generator i l) :
    ∃ (τ : Equiv.Perm (Fin D.d)) (r r' : Fin D.d → D.Surface),
      y.1 = SymmetricProductSpace.mk r ∧ (e.symm y).1 = SymmetricProductSpace.mk r' ∧
        ∀ k, HasWaveRegion' G (D.curve i) ε v' v k (τ k) (r k) (r' k) := by
  obtain ⟨τ, r, r', hx, hy, hr⟩ := he' (e.symm y)
  rw [e.apply_symm_apply] at hy
  exact ⟨τ, r', r, hy, hx, fun k => (hr k).2⟩

include h hij hjl hil hG hoff he' in
/-- **Classes of discs pass back** with their index and their values. -/
theorem exists_class_symm {x y : D.Generator i j}
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) (e x).1 (e y).1}
    {μ : ℤ} {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ μ)
    (hf : IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ f) :
    ∃ (φ' : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1)
      (f' : D.Surface → ℤ), IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ' μ ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ' f' ∧ ∀ p ∈ Q, f' p = f p := by
  have := h.swap.exists_class hil hjl.symm hij hG hoff (regions_symm he') hμ hf
  rwa [e.symm_apply_apply, e.symm_apply_apply] at this

include h hij hjl hil hG hoff he' in
/-- Copies of a closed set are a closed set. -/
theorem isClassClosed_of_iff (hS : IsClassClosed (D.pair i j hij) S)
    (hiff : ∀ x, x ∈ S ↔ e x ∈ S') : IsClassClosed (D.pair i l hil) S' := by
  rintro y y' ⟨φ⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨x', rfl⟩ := e.surjective y'
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve l) (D.pair i l hil).crosses φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨φ', -⟩ := h.exists_class_symm hij hjl hil hG hoff he' hμ hf
  rw [← hiff, ← hiff]
  exact hS x x' ⟨φ'⟩

include h hij hjl hil hG hoff he' hθ in
/-- A closed set and its copies match along the top. -/
theorem matchesAlong_of_iff (hS : IsClassClosed (D.pair i j hij) S)
    (hiff : ∀ x, x ∈ S ↔ e x ∈ S') : MatchesAlong θ S S' := by
  rintro x y ⟨ψ⟩
  rw [hiff]
  refine h.isClassClosed_of_iff hij hjl hil hG hoff he' hS hiff _ _ ?_
  have hoff' := h.notMem_face hG hoff (injective_three hij hjl hil)
  obtain ⟨τ, r, r', hx, hy, hr⟩ := regions he' x
  obtain ⟨ψ₀, f₀, h₀, hf₀, -⟩ := exists_class_of_waveRegions
    (D := D.face ![i, j, l] (injective_three hij hjl hil) (by norm_num))
    (i := 0) (j := 1) (l := 2) hG h.lt_one h.lt_one' h.curve_eq h.curve_eq' subset_rfl (θ := θ) hθ
    hoff' τ hx hy hr
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.pair i j hij).crosses
    (D.pair j l hjl).crosses (D.pair i l hil).crosses ψ
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨φ, -⟩ := exists_class_triangle_sub_source (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.pair i j hij).crosses
    (D.pair j l hjl).crosses (D.pair i l hil).crosses
    (fun p hp => ⟨hoff' p hp 0, hoff' p hp 1, hoff' p hp 2⟩) x.2 θ.2 (e x).2 y.2
    (exists_loop_of_waves (D := D) hG h.lt_one h.lt_one' h.curve_eq h.curve_eq' subset_rfl h.ne θ)
    h₀ hμ hf₀ hf
  exact ⟨φ⟩

include h hij hjl hil hθ in
/-- **Every closed set has a match** along the top, closed as well. -/
theorem exists_matchesAlong (hS : IsClassClosed (D.pair i j hij) S) :
    ∃ S' : Set (D.Generator i l), IsClassClosed (D.pair i l hil) S' ∧ MatchesAlong θ S S' := by
  obtain ⟨Q, -, -, hG, hoff, -⟩ := h.marks
  obtain ⟨ε, -, e, he⟩ := h.copies
  have hiff : ∀ x, x ∈ S ↔ e x ∈ e '' S := fun x => e.injective.mem_set_image.symm
  exact ⟨e '' S, h.isClassClosed_of_iff hij hjl hil hG hoff he hS hiff,
    h.matchesAlong_of_iff hij hjl hil hG hoff hθ he hS hiff⟩

include h hij hjl hil hθ in
/-- **Matches in one order are matches in the other.** -/
theorem matchesAlong_swap {θ' : D.Generator l j}
    (hθ' : θ'.1 = SymmetricProductSpace.mk (topPoint G v' v))
    (hS : IsClassClosed (D.pair i j hij) S) (hSS : MatchesAlong θ S S') : MatchesAlong θ' S' S := by
  obtain ⟨Q, -, -, hG, hoff, -⟩ := h.marks
  obtain ⟨ε, -, e, he⟩ := h.copies
  have hiff : ∀ x, x ∈ S ↔ e x ∈ S' := fun x =>
    hSS _ _ (h.nonempty_triangleClass hij hjl hil hG hoff (regions he) hθ x)
  refine h.swap.matchesAlong_of_iff hil hjl.symm hij hG hoff hθ' (e := e.symm) (ε := ε)
    (fun y => ?_) (h.isClassClosed_of_iff hij hjl hil hG hoff he hS hiff) fun y => ?_
  · obtain ⟨τ, r, r', hx, hy, hr⟩ := he (e.symm y)
    rw [e.apply_symm_apply] at hy
    exact ⟨τ, r', r, hy, hx, fun k => (hr k).symm⟩
  · rw [hiff, e.apply_symm_apply]

include h hij hjl hil hθ in
/-- **Closed sets pass.** -/
theorem isClassClosed (hS : IsClassClosed (D.pair i j hij) S) (hSS : MatchesAlong θ S S') :
    IsClassClosed (D.pair i l hil) S' := by
  obtain ⟨Q, -, -, hG, hoff, -⟩ := h.marks
  obtain ⟨ε, -, e, he⟩ := h.copies
  exact h.isClassClosed_of_iff hij hjl hil hG hoff he hS fun x =>
    hSS _ _ (h.nonempty_triangleClass hij hjl hil hG hoff (regions he) hθ x)

include h hij hjl hil hG hoff hθ he' in
/-- **Guards pass.** -/
theorem hasLoopGuard
    (hQl : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve l) Q) {W : Set D.Surface}
    (hWQ : W ⊆ Q) (hSS : MatchesAlong θ S S') (hS : HasLoopGuard (D.pair i j hij) W Q S) :
    HasLoopGuard (D.pair i l hil) W Q S' := by
  have hoff' := h.notMem_face hG hoff (injective_three hij hjl hil)
  refine hasLoopGuard_of_passage hij hil e
    (fun p hp => mem_offCurves_of_notMem (hoff' p hp 0) (hoff' p hp 1)) hQl hWQ
    (fun x y φ μ f hμ hf => h.exists_class_symm hij hjl hil hG hoff he' hμ hf)
    (fun x hx => (hSS _ _
      (h.nonempty_triangleClass hij hjl hil hG hoff (regions he') hθ x)).2 hx) hS

include h hij hjl hil hθ in
/-- **Antichains of domains pass.** -/
theorem hasDomainAntichain (hSS : MatchesAlong θ S S')
    (hS : HasDomainAntichain (D.pair i j hij) S) : HasDomainAntichain (D.pair i l hil) S' := by
  obtain ⟨Q, -, hw, hG, hoff, hQ₁, hQ₂⟩ := h.marks
  obtain ⟨ε, -, e, he⟩ := h.copies
  have hoff' := h.notMem_face hG hoff (injective_three hij hjl hil)
  exact (h.hasLoopGuard hij hjl hil hG hoff hθ he hQ₂ hw hSS
    (hasLoopGuard_of_antichain (D := D.pair i j hij) hQ₁ hS)).hasDomainAntichain
      fun p hp => mem_offCurves_of_notMem (hoff' p hp 0) (hoff' p hp 2)

include h hij hjl hil hθ in
/-- **Strong antichains of domains pass.** -/
theorem hasStrongDomainAntichain (hSS : MatchesAlong θ S S')
    (hS : HasStrongDomainAntichain (D.pair i j hij) S) :
    HasStrongDomainAntichain (D.pair i l hil) S' := by
  obtain ⟨Q, -, -, hG, hoff, hQ₁, hQ₂⟩ := h.marks
  obtain ⟨ε, -, e, he⟩ := h.copies
  have hoff' := h.notMem_face hG hoff (injective_three hij hjl hil)
  exact (h.hasLoopGuard hij hjl hil hG hoff hθ he hQ₂ (empty_subset Q) hSS
    (hasLoopGuard_of_strongAntichain (D := D.pair i j hij) hQ₁ hS)).hasStrongDomainAntichain
      fun p hp => mem_offCurves_of_notMem (hoff' p hp 0) (hoff' p hp 2)

variable (Δ : MultiAnalyticData D) (hk : D.k = 1) (m : Fin D.k) [Fact (1 ≤ (3 : ℝ≥0∞))]
  {F : Flavour}

include h hij hjl hil hθ hk in
/-- **The triangles at the top of a small translate** are, near the complex structure, an
isomorphism of complexes. -/
theorem exists_nhds_forall_bijective (hS : IsClassClosed (D.pair i j hij) S)
    (hSS : MatchesAlong θ S S')
    (hF : (BddBelow F.levels ∧ HasDomainAntichain (D.pair i j hij) S) ∨
      HasStrongDomainAntichain (D.pair i j hij) S) :
    ∃ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∀ L : Fin N → Fin N → D.PathOn, L i j ∈ O → L j l ∈ O → L i l ∈ O →
        Δ.IsRegularPath 3 i j hij (L i j) → Δ.IsRegularPath 3 j l hjl (L j l) →
        Δ.IsRegularPath 3 i l hil (L i l) →
        (∀ y k, DiscLevels.count (D.curve j) (D.curve l) (D.w m) (L j l) θ y k = 0) →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
            (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (L i j) (L j l) (L i l) P →
          ∃ K, P K ∧ Δ.IsRegularFamily 3 L i j l K ∧
            levelMap (fun (x : S) (v : S') => triangleLevelCount (range ∘ D.curve i)
                (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1.1 θ.1 v.1.1) F.levels ∘ₗ
              levelDifferential (fun x y : S => DiscLevels.count (D.curve i) (D.curve j) (D.w m)
                (L i j) x.1 y.1) F.levels =
            levelDifferential (fun x y : S' => DiscLevels.count (D.curve i) (D.curve l) (D.w m)
                (L i l) x.1 y.1) F.levels ∘ₗ
              levelMap (fun (x : S) (v : S') => triangleLevelCount (range ∘ D.curve i)
                (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1.1 θ.1 v.1.1) F.levels ∧
            Function.Bijective (levelMap (fun (x : S) (v : S') =>
              triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
                (D.w m) K x.1.1 θ.1 v.1.1) F.levels) ∧
            Function.Bijective (levelMap (fun (v : S') (x : S) =>
              triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
                (D.w m) K x.1.1 θ.1 v.1.1) F.levels) ∧ HasPartnerTriangles m K θ S S' := by
  by_contra hgoal
  obtain ⟨Q, hQ, hw, hG, hoff, hQ₁, hQ₂⟩ := h.marks
  obtain ⟨ε, hε, e, he⟩ := h.copies
  have hiff : ∀ x, x ∈ S ↔ e x ∈ S' := fun x =>
    hSS _ _ (h.nonempty_triangleClass hij hjl hil hG hoff (regions he) hθ x)
  have hanti : HasDomainAntichain (D.pair i j hij) S :=
    hF.elim And.right HasStrongDomainAntichain.hasDomainAntichain
  refine hgoal ?_
  refine exists_nhds_forall_bijective_waves Δ hij hjl hil hk m hG hw h.lt_one h.lt_one' h.ne
    h.curve_eq h.curve_eq' hθ hanti hS (h.isClassClosed hij hjl hil hθ hS hSS) hQ subset_rfl hoff hw
    (e.subtypeEquiv hiff) hε (fun x => ?_) (fun y y' φ g hg h0 => ?_)
    (hF.imp (fun hF => ⟨hF.1, ?_⟩) fun hF => ⟨hF, ?_⟩)
  · obtain ⟨τ, r, r', hx, hy, hr⟩ := he x
    exact ⟨τ, r, r', hx, hy, fun k => (hr k).1⟩
  · refine Subtype.ext (e.injective (Subtype.ext ?_))
    refine eq_of_isDomain_zero (D.isCurveFamily_curve i) (D.isCurveFamily_curve l)
      (D.pair i l hil).crosses (e y).2 (e y').2 hg fun p hp => ?_
    obtain ⟨q, hq, e'⟩ := exists_mem_eq_of_meetsEveryRegion (D := D.pair i l hil) hQ₂ hg hp
    exact e' ▸ h0 q hq
  · exact h.hasLoopGuard hij hjl hil hG hoff hθ he hQ₂ hw hSS
      (hasLoopGuard_of_antichain (D := D.pair i j hij) hQ₁ hF.2)
  · exact h.hasLoopGuard hij hjl hil hG hoff hθ he hQ₂ (empty_subset Q) hSS
      (hasLoopGuard_of_strongAntichain (D := D.pair i j hij) hQ₁ hF)

end IsWaveTranslate

end FurtherTheory.FloerNaturality

end
