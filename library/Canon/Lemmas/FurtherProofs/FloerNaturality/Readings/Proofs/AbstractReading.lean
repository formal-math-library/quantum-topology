/-
Analytic diagrams read on the surface of any pointed diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StripFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ExistsReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ReadingMap

/-!
# Readings on abstract surfaces

A diagram with analytic data in a manifold is read on the surface of any pointed diagram `Q` by a
diffeomorphism that carries the circles and the basepoint of `Q` to those of the diagram.  Its
surface is then a marked surface of `Q`, and its paths are paths over this marked surface with the
same discs and strips.

## Main definitions

* `FurtherProofs.FloerNaturality.IsDiagramMarking`: the diffeomorphisms.
* `FurtherProofs.FloerNaturality.IsDiagramMarking.path`: the paths.

## Main results

* `FurtherProofs.FloerNaturality.IsDiagramMarking.exists_data`: they are paths of data of `Q`.
* `FurtherProofs.FloerNaturality.IsDiagramMarking.exists_joining`: families over the strip.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Tuples with one point on every set are carried to such tuples. -/
theorem mem_torus_of_carries {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ}
    {h : S → S'} {a : Fin n → Set S} {a' : Fin n' → Set S'} {τ : Fin n' ≃ Fin n}
    (ha : ∀ i, h '' a (τ i) ⊆ a' i) {x : SymmetricProductSpace S n}
    {y : SymmetricProductSpace S' n'} (hy : Carries h x y) (hx : x ∈ torus a) : y ∈ torus a' := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨h ∘ p ∘ τ, fun i => ha i (mem_image_of_mem h (hp (τ i))), ?_⟩
  exact Carries.unique ⟨p, τ, rfl, rfl⟩ hy

/-- Every tuple is carried to a tuple with as many points. -/
theorem exists_carries_of_eq {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ}
    (h : S → S') (e : n' = n) (x : SymmetricProductSpace S n) :
    ∃ y : SymmetricProductSpace S' n', Carries h x y := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨_, p, finCongr e, rfl, rfl⟩

variable {X : BasedThreeManifold} {Q : PointedDiagram} {D : AnalyticDiagram X.orientation}

/-- The diffeomorphism `Φ` from the surface of the pointed diagram `Q` to that of the diagram `D`
preserves the orientation and carries the basepoint and the circles, in any order, to those of
`D`. -/
structure IsDiagramMarking (Q : PointedDiagram) (D : AnalyticDiagram X.orientation)
    (Φ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) : Prop where
  /-- The orientation is preserved. -/
  orientation : IsOrientationPreservingOn Φ univ
  /-- The basepoint is carried to the basepoint. -/
  basepoint (m : Fin Q.k) : Φ (Q.w m) = D.basepoint
  /-- The lower circles. -/
  lower : (range fun i => range (Φ ∘ Q.lower i)) = range (range ∘ D.lower)
  /-- The upper circles. -/
  upper : (range fun i => range (Φ ∘ Q.upper i)) = range (range ∘ D.upper)

namespace IsDiagramMarking

variable {Φ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (h : IsDiagramMarking Q D Φ)

/-- The surface of the diagram as a marked surface. -/
abbrev surface : MarkedSurface Q.Surface := ⟨D.Surface, Φ, h.orientation⟩

include h in
/-- The diagram has circles. -/
theorem genus_pos : 0 < D.genus + 1 - 1 := genus_pos_of_range_eq Q.d_pos h.lower

include h in
/-- The circles of the diagram are those of `Q` in another order. -/
theorem exists_equiv_circles : ∃ π ρ : Fin (D.genus + 1 - 1) ≃ Fin Q.d,
    (∀ i, range (D.lower i) = range (Φ ∘ Q.lower (π i))) ∧
      ∀ i, range (D.upper i) = range (Φ ∘ Q.upper (ρ i)) := by
  have key : ∀ {c : Fin Q.d → Circle → Q.Surface}
      {c' : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      (Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) →
      (range fun i => range (Φ ∘ c i)) = range (range ∘ c') →
        ∃ π : Fin (D.genus + 1 - 1) ≃ Fin Q.d, ∀ i, range (c' i) = range (Φ ∘ c (π i)) :=
    fun {c c'} hc hc' e => IsConjugateDiagram.exists_equiv_of_range_eq (fun i j hij => by
      have h1 := (disjoint_image_iff Φ.injective).2 (hc hij)
      rwa [← range_comp, ← range_comp] at h1) (fun i j hij => hc' hij)
      (fun _ => range_nonempty _) (fun _ => range_nonempty _) e.symm
  let D' := AnalyticBridge.pointed D h.genus_pos
  obtain ⟨π, hπ⟩ := key Q.lower_disjoint D'.lower_disjoint h.lower
  obtain ⟨ρ, hρ⟩ := key Q.upper_disjoint D'.upper_disjoint h.upper
  exact ⟨π, ρ, hπ, hρ⟩

include h in
/-- The numbers of circles are equal. -/
theorem points_eq : D.genus + 1 - 1 = Q.d :=
  let ⟨π, _⟩ := h.exists_equiv_circles
  Fin.equiv_iff_eq.1 ⟨π⟩

/-- The path of the diagram over the marked surface. -/
def path (K : D.StructurePath) :
    EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace h.surface.Carrier Q.d) :=
  castPath (S := D.Surface) h.points_eq K

/-- It is the path of the diagram. -/
theorem intertwinesPaths (K : D.StructurePath) :
    IntertwinesPaths (Homeomorph.refl D.Surface) (h.path K) K :=
  intertwinesPaths_castPath_self h.points_eq K

/-- **The paths of a diagram are paths of data** of `Q` over the marked surface. -/
theorem exists_data : ∃ A : AnalyticData Q, ∀ K : D.StructurePath,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric K →
      (markedData h.surface A).IsPath (h.path K) := by
  obtain ⟨A', hA', -⟩ := exists_carriedData (D := AnalyticBridge.pointed D h.genus_pos)
    (Q := markedDiagram Q h.surface) (k := Homeomorph.refl D.Surface)
    ⟨mdifferentiable_id, mdifferentiable_id⟩ h.lower h.upper (fun m => ⟨0, (h.basepoint m).symm⟩)
    (AnalyticBridge.data D h.genus_pos)
  obtain ⟨A, hA⟩ := exists_markedData_isPath_iff h.surface A'
  exact ⟨A, fun K hK => (hA _).2 (hA' _ _ (h.intertwinesPaths K) hK)⟩

/-- The path of the diagram is carried to the path over the marked surface. -/
theorem intertwinesPaths_symm (K : D.StructurePath) :
    IntertwinesPaths (Homeomorph.refl D.Surface) K (h.path K) :=
  (h.intertwinesPaths K).symm (exists_diffeomorph_carries_of_mdifferentiable
    (h := Homeomorph.refl D.Surface) mdifferentiable_id mdifferentiable_id h.points_eq)

include h in
/-- **The generators of the diagram are those of `Q`.** -/
theorem exists_generatorEquiv :
    ∃ e : D.Generator ≃ Q.Generator, ∀ x y, Carries Φ y.1 x.1 ↔ y = e x := by
  obtain ⟨π, ρ, hπ, hρ⟩ := h.exists_equiv_circles
  have hΦ : ∀ {x : SymmetricProductSpace Q.Surface Q.d} {y : D.SymProduct}, Carries Φ x y →
      Carries Φ.symm y x := fun hx => Carries.symm (h := Φ.toHomeomorph) hx
  have hΦ' : ∀ {x : SymmetricProductSpace Q.Surface Q.d} {y : D.SymProduct}, Carries Φ.symm y x →
      Carries Φ x y := fun hx => Carries.symm (h := Φ.symm.toHomeomorph) hx
  have h1 : ∀ y : Q.Generator, ∃ x : D.Generator, Carries Φ y.1 x.1 := fun y => by
    obtain ⟨x, hx⟩ := exists_carries_of_eq Φ h.points_eq y.1
    exact ⟨⟨x, mem_torus_of_carries (τ := π) (fun i => ((hπ i).trans (range_comp _ _)).ge) hx y.2.1,
      mem_torus_of_carries (τ := ρ) (fun i => ((hρ i).trans (range_comp _ _)).ge) hx y.2.2⟩, hx⟩
  have hs : ∀ {c : Circle → D.Surface} {c' : Circle → Q.Surface}, range c = range (Φ ∘ c') →
      Φ.symm '' range c ⊆ range c' := by
    rintro c c' e _ ⟨_, ht, rfl⟩
    obtain ⟨t, rfl⟩ := e.le ht
    exact ⟨t, (Φ.symm_apply_apply _).symm⟩
  have h2 : ∀ x : D.Generator, ∃ y : Q.Generator, Carries Φ y.1 x.1 := fun x => by
    obtain ⟨y, hy⟩ := exists_carries_of_eq Φ.symm h.points_eq.symm x.1
    exact ⟨⟨y, mem_torus_of_carries (τ := π.symm) (fun i => hs (by simp [hπ])) hy x.2.1,
      mem_torus_of_carries (τ := ρ.symm) (fun i => hs (by simp [hρ])) hy x.2.2⟩, hΦ' hy⟩
  choose u hu using h1
  choose v hv using h2
  refine ⟨⟨v, u, fun x => Subtype.ext ((hu (v x)).unique (hv x)),
    fun y => Subtype.ext ((hΦ (hv (u y))).unique (hΦ (hu y)))⟩, fun x y => ⟨fun hy =>
      Subtype.ext ((hΦ hy).unique (hΦ (hv x))), ?_⟩⟩
  rintro rfl
  exact hv x

/-- Generators of `Q` are the tuples of their images on the marked surface. -/
theorem carries {x : Q.Generator} {y : D.SymProduct} (hx : Carries Φ x.1 y) :
    Carries (Homeomorph.refl D.Surface) (markedGenerator Q h.surface x).1 y := by
  obtain ⟨p, σ, hp, hy⟩ := hx
  exact ⟨Φ ∘ p, σ, (symmetricMap_mk Φ p).symm.trans (congrArg _ hp), hy⟩

/-- The same in the other direction. -/
theorem carries_symm {x : Q.Generator} {y : D.SymProduct} (hx : Carries Φ x.1 y) :
    Carries (Homeomorph.refl D.Surface) y (markedGenerator Q h.surface x).1 :=
  (h.carries hx).symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Regularity in low index** on a set of generators that are read as generators in `T`. -/
theorem isLowRegular {T : Set (AnalyticBridge.pointed D h.genus_pos).Generator}
    {K : D.StructurePath} (hK : IsLowRegular (D := AnalyticBridge.pointed D h.genus_pos) 3 T K)
    {S : Set Q.Generator} (hS : ∀ x ∈ S, ∃ y ∈ T, Carries Φ x.1 y.1) :
    IsLowRegular (D := markedDiagram Q h.surface) 3 (markedGenerator Q h.surface '' S)
      (h.path K) := by
  obtain ⟨π, ρ, hπ, hρ⟩ := h.exists_equiv_circles
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ψ μ hμ hμ1 u hu ⟨z, z', hz⟩
  obtain ⟨x₁, hx₁, hxx⟩ := hS x hx
  obtain ⟨y₁, hy₁, hyy⟩ := hS y hy
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_isCarriedClass (a := range ∘ D.lower) (b := range ∘ D.upper)
    (a' := range ∘ (markedDiagram Q h.surface).lower)
    (b' := range ∘ (markedDiagram Q h.surface).upper) (τ := π.symm) (ρ := ρ.symm) h.points_eq.symm
    (h := Homeomorph.refl D.Surface) mdifferentiable_id mdifferentiable_id
    (h.intertwinesPaths_symm K) (fun i => by simp [hπ]) (fun i => by simp [hρ])
    (h.carries_symm hxx) (h.carries_symm hyy) (p := 3) (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨ψ, rfl⟩ := Ψ.surjective ψ
  obtain ⟨u', hu', hconst, hreg⟩ := (hΨ ψ).exists_disc u hu
  exact hreg (hK x₁ hx₁ y₁ hy₁ ψ μ (((hΨ ψ).isMaslovIndex_iff μ).1 hμ) hμ1 u' hu'
    ⟨z, z', fun e => hz (hconst z z' e)⟩)

/-- **Families over the strip are read over the marked surface**: a family between two paths of the
diagram whose strips are cut out transversally gives a joining with the same counts. -/
theorem exists_joining {S : Set Q.Generator} {K₀ K₁ : D.StructurePath}
    (h₀ : IsLowRegular (D := markedDiagram Q h.surface) 3 (markedGenerator Q h.surface '' S)
      (h.path K₀))
    (h₁ : IsLowRegular (D := markedDiagram Q h.surface) 3 (markedGenerator Q h.surface '' S)
      (h.path K₁)) {T : ℝ}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    {L : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hL : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U K₀ K₁
      T L) (ht : IsTransverseStripFamily L (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :
    ∃ (A : AnalyticData Q) (N : ℝ → (markedDiagram Q h.surface).target.Path Q.d) (R : ℝ),
      (∀ K, IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric K →
        (markedData h.surface A).IsPath (h.path K)) ∧
      IsLowRegularJoining (markedData h.surface A) 3 (markedGenerator Q h.surface '' S) N
        (h.path K₀) (h.path K₁) R ∧
      ∀ {x y x' y'}, Carries (id : D.Surface → D.Surface) x x' → Carries id y y' → ∀ z n,
        continuationCount (range ∘ (markedDiagram Q h.surface).lower)
            (range ∘ (markedDiagram Q h.surface).upper) z (fun s t => N t s) x y n =
          continuationCount (range ∘ D.lower) (range ∘ D.upper) z L x' y' n := by
  obtain ⟨A', hK, hA'⟩ := exists_carriedData (D := AnalyticBridge.pointed D h.genus_pos)
    (Q := markedDiagram Q h.surface) (k := Homeomorph.refl D.Surface)
    ⟨mdifferentiable_id, mdifferentiable_id⟩ h.lower h.upper (fun m => ⟨0, (h.basepoint m).symm⟩)
    (AnalyticBridge.data D h.genus_pos)
  obtain ⟨A, hA⟩ := exists_markedData_isPath_iff h.surface A'
  obtain ⟨L', hL', ht', hc⟩ := hA' (h.intertwinesPaths K₀) (h.intertwinesPaths K₁) hL ht
  obtain ⟨N, R, hN, hNL⟩ := exists_isLowRegularJoining_of_isStripFamily A' (by norm_num)
    ENNReal.ofNat_ne_top h₀ h₁ hL' fun x _ y _ φ u hu => ht' x.1 x.2 y.1 y.2 φ u hu
  refine ⟨A, N, R, fun K h' => (hA _).2 (hK _ _ (h.intertwinesPaths K) h'),
    ⟨hN.joins, fun t => (hA _).2 (hN.isPath t), hN.bot, hN.top, hN.members⟩,
    fun {x y x' y'} hx hy z n => Eq.trans ?_ (hc hx hy z n)⟩
  unfold continuationCount
  simp only [continuationModuli_congr (K := fun s t => N t s) (K' := L') hNL]

end IsDiagramMarking

end FurtherProofs.FloerNaturality

end
