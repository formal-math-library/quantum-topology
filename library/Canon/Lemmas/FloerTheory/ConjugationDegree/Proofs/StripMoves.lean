/-
The maps of tautological moves, continuations and deformations are homotopic to homogeneous maps.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.Transfer
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps

/-!
# The degree of maps that count strips

In a structure with torsion first Chern class the strips of index zero from `x` to `y` of
multiplicity `n` raise a relative degree by `2 n`, and identifications of the surfaces carry the
differences of one relative degree to those of another.  So the maps of continuations, changes of
data and diffeomorphisms are homotopic to homogeneous maps.

## Main definitions

* `FloerTheory.ConjugationDegree.IsHomogeneousUpToHomotopy`: the property at two vertices.

## Main results

* `FloerTheory.ConjugationDegree.isHomogeneousUpToHomotopy_tautological`,
  `FloerTheory.ConjugationDegree.isHomogeneousUpToHomotopy_continuation`,
  `FloerTheory.ConjugationDegree.isHomogeneousUpToHomotopy_deformation`: the three moves.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis HeegaardFloer
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.ConjugationDegree

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The map of complexes at two vertices is homotopic to one homogeneous in relative degrees. -/
abbrev IsHomogeneousUpToHomotopy (n n' : FloerVertex X f s) (M : n.diagram.Generator → ℤ)
    (M' : n'.diagram.Generator → ℤ) (φ : n.Chains →ₗ[ZMod 2] n'.Chains) : Prop :=
  IsHomotopicToHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
    (levelDegree fun y : n'.diagram.spinGenerators s => M' y) n.chainU n.chainDifferential
    n'.chainU n'.chainDifferential φ

/-- A map homotopic to counts that shift the degree is one of these. -/
theorem isHomogeneousUpToHomotopy_of_levelMap {n n' : FloerVertex X f s}
    {M : n.diagram.Generator → ℤ} {M' : n'.diagram.Generator → ℤ}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2}
    (e : n.AreHomotopic n' φ (levelMap c f.levels))
    (h : ∀ x y k x' y' k', c x y k ≠ 0 → c x' y' k' ≠ 0 →
      M' y.1 - 2 * k - M x.1 = M' y'.1 - 2 * k' - M x'.1) :
    IsHomogeneousUpToHomotopy n n' M M' φ :=
  let ⟨_, hk⟩ := exists_shiftsBy (M := fun x : n.diagram.spinGenerators s => M x.1)
    (M' := fun y : n'.diagram.spinGenerators s => M' y.1) h
  .of_homotopic e (.of_isHomogeneous e.2.1 hk.isHomogeneous)

variable (ht : HasTorsionChernClass X.orientation s)

/-- A non-zero count of strips comes from a class. -/
theorem exists_class_of_continuationCount {D : AnalyticDiagram X.orientation}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    {x y : D.SymProduct} {k : ℤ}
    (h : continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x y k ≠ 0) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ k := by
  obtain ⟨u, φ, hμ, hn, -⟩ := Set.nonempty_of_ncard_ne_zero fun h0 => h <| by
    rw [continuationCount, h0, Nat.cast_zero]
  exact ⟨φ, (hμ 0).2 rfl, (hn k).2 rfl⟩

include ht

/-- The strips of index zero shift a relative degree by twice their multiplicity. -/
theorem sub_eq_of_continuationCount {D : AnalyticDiagram X.orientation}
    {M : D.Generator → ℤ} (hM : D.IsRelativeGrading (D.spinGenerators s) M)
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) {k : ℤ}
    (h : continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1 y.1 k ≠ 0) :
    y ∈ D.spinGenerators s ∧ M y - 2 * k = M x := by
  obtain ⟨φ, hμ, hn⟩ := exists_class_of_continuationCount h
  have hy := (SpinClass.mem_spinGenerators_iff_joined D hx).2 ⟨φ⟩
  have := sub_eq_shiftedIndex ht hM hx hy φ hμ hn
  exact ⟨hy, by omega⟩

/-- Two relative gradings of one set differ by a constant. -/
theorem sub_sub_eq {D : AnalyticDiagram X.orientation} {M M' : D.Generator → ℤ}
    (hM : D.IsRelativeGrading (D.spinGenerators s) M)
    (hM' : D.IsRelativeGrading (D.spinGenerators s) M') {y y' : D.Generator}
    (hy : y ∈ D.spinGenerators s) (hy' : y' ∈ D.spinGenerators s) :
    M' y - M' y' = M y - M y' := by
  obtain ⟨φ, μ, k, hμ, hk⟩ := exists_class hy hy'
  rw [sub_eq_shiftedIndex ht hM hy hy' φ hμ hk, sub_eq_shiftedIndex ht hM' hy hy' φ hμ hk]

/-- **The map of a change of path.** -/
theorem isHomogeneousUpToHomotopy_continuation (n : FloerVertex X f s)
    (J : n.diagram.StructurePath) (hP : J ∈ GenericPaths n.diagram)
    {M M' : n.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M')
    {φ : n.Chains →ₗ[ZMod 2]
      FloerVertex.Chains ({ n with path := J, mem_generic := hP } : FloerVertex X f s)}
    (hφ : IsContinuationChainMap n J hP φ) :
    IsHomogeneousUpToHomotopy n { n with path := J, mem_generic := hP } M M' φ := by
  obtain ⟨-, -, T, K, -, -, e⟩ := hφ
  rw [continuationChainMap_eq_levelMap] at e
  refine isHomogeneousUpToHomotopy_of_levelMap e fun x y k x' y' k' h h' => ?_
  have h1 := (sub_eq_of_continuationCount ht hM x.2 h).2
  have h2 := (sub_eq_of_continuationCount ht hM x'.2 h').2
  have h3 := sub_sub_eq ht hM hM' y.2 y'.2
  omega

omit ht in
/-- The images in the manifold determine the images on the surface. -/
theorem range_comp_eq_of_inclusion {D' : AnalyticDiagram X.orientation} {S : Type*} {m m' : ℕ}
    (h : S → D'.Surface) (c : Fin m → Circle → S) (c' : Fin m' → Circle → D'.Surface)
    (hc : (range fun i => range (D'.inclusion ∘ h ∘ c i)) =
      range fun i => range (D'.inclusion ∘ c' i)) :
    (range fun i => range (h ∘ c i)) = range (range ∘ c') := by
  refine D'.isDiagram.complexStructure.isEmbedding.injective.image_injective.image_injective ?_
  rw [← range_comp, ← range_comp]
  exact ((congrArg range (funext fun i => (range_comp D'.inclusion (h ∘ c i)).symm)).trans
    hc).trans (congrArg range (funext fun i => range_comp D'.inclusion (c' i)))

omit ht in
/-- An image diagram has the images of the circles. -/
theorem range_eq_of_isImageDiagram {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    {D D' : AnalyticDiagram X.orientation} {h : D.Surface ≃ₜ D'.Surface}
    (hI : IsImageDiagram d D D' h) :
    (range fun i => range (h ∘ D.lower i)) = range (range ∘ D'.lower) ∧
      (range fun i => range (h ∘ D.upper i)) = range (range ∘ D'.upper) := by
  obtain ⟨-, -, -, hh, hl, hu, -⟩ := hI
  have key : ∀ c : Circle → D.Surface,
      range (D'.inclusion ∘ h ∘ c) = d '' range (D.inclusion ∘ c) := fun c => by
    rw [← Function.comp_assoc, hh, Function.comp_assoc, range_comp]
  exact ⟨range_comp_eq_of_inclusion h D.lower D'.lower (by simpa only [key] using hl),
    range_comp_eq_of_inclusion h D.upper D'.upper (by simpa only [key] using hu)⟩

omit ht in
/-- A homeomorphism holomorphic in both directions preserves orientation. -/
theorem exists_diffeomorph_of_holomorphic {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] (h : S ≃ₜ S')
    (h₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (h₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S', IsOrientationPreservingOn e univ ∧ ⇑e = h := by
  let e : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    { toEquiv := h.toEquiv
      contMDiff_toFun := (Transport.contMDiff_omega h₁).of_le le_top
      contMDiff_invFun := (Transport.contMDiff_omega h₂).of_le le_top }
  exact ⟨{ toEquiv := h.toEquiv
           contMDiff_toFun := BP.contMDiff_biholomorphism e
           contMDiff_invFun := BP.contMDiff_biholomorphism e.symm },
    BP.isOrientationPreservingOn_biholomorphism e, rfl⟩

/-- **The map of a diffeomorphism.** -/
theorem isHomogeneousUpToHomotopy_tautological {n n' : FloerVertex X f s}
    (d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier)
    {M : n.diagram.Generator → ℤ} {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M')
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hT : IsTransport d n.diagram n.path n'.diagram n'.path h)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (e : n.AreHomotopic n' φ (levelMap (pointCoefficient
      fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries h x.1.1 y.1.1) f.levels)) :
    IsHomogeneousUpToHomotopy n n' M M' φ := by
  obtain ⟨hI, hh, hh', -⟩ := hT
  obtain ⟨E, hE, hEh⟩ := exists_diffeomorph_of_holomorphic h hh hh'
  obtain ⟨hl, hu⟩ := range_eq_of_isImageDiagram hI
  refine isHomogeneousUpToHomotopy_of_levelMap e fun x y k x' y' k' h₁ h₂ => ?_
  simp only [pointCoefficient, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h₁ h₂
  have h3 := sub_eq_of_diffeomorph ht ht E hE hI.1 (hEh ▸ hl) (hEh ▸ hu)
    (hEh ▸ hI.2.2.2.2.2.2) hM hM' x.2 x'.2 y.2 y'.2 (hEh ▸ h₁.2) (hEh ▸ h₂.2)
  omega

/-- **The map of a change of data.** -/
theorem isHomogeneousUpToHomotopy_deformation {n n' : FloerVertex X f s}
    {M : n.diagram.Generator → ℤ} {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M') {T : ℝ}
    {E : ℝ → AnalyticDiagram X.orientation} {F : ∀ t, n.diagram.SymProduct → (E t).SymProduct}
    {F' : n.diagram.SymProduct → n'.diagram.SymProduct}
    {K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct}
    (hG : IsGenericDeformation n.diagram n.path n'.diagram n'.path T E F F' K)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (e : n.AreHomotopic n' φ (deformationChainMap f s F' K)) :
    IsHomogeneousUpToHomotopy n n' M M' φ := by
  obtain ⟨⟨U, -, -, -, hlast, h, himg, ⟨G, hG', -⟩, -⟩, -⟩ := hG
  have key : ∀ (C : AnalyticDiagram X.orientation) (C' : n.diagram.SymProduct → C.SymProduct)
      (g : n.diagram.Surface → C.Surface),
      (⟨C, C'⟩ : (C : AnalyticDiagram X.orientation) × (n.diagram.SymProduct → C.SymProduct)) =
        ⟨n'.diagram, F'⟩ →
      (∃ k : n.diagram.Surface ≃ₜ C.Surface, ⇑k = g ∧
        IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram C k) →
      (∀ x ∈ torus (range ∘ n.diagram.lower) ∪ torus (range ∘ n.diagram.upper),
        Carries g x (C' x)) →
      ∃ k : n.diagram.Surface ≃ₜ n'.diagram.Surface,
        IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram k ∧
        ∀ x ∈ torus (range ∘ n.diagram.lower) ∪ torus (range ∘ n.diagram.upper),
          Carries k x (F' x) := by
    rintro C C' g heq ⟨k, rfl, hk⟩ hc
    cases heq
    exact ⟨k, hk, hc⟩
  obtain ⟨k₀, hI, hcar⟩ := key (E (T + 1)) (F (T + 1)) (h (T + 1))
    (hlast (T + 1) (lt_add_one T)).1 (himg _) fun x hx => by
      have := (hG' (T + 1)).2.2.2.1 x
      rwa [(hG' (T + 1)).2.2.2.2.1 x hx] at this
  obtain ⟨hl, hu⟩ := range_eq_of_isImageDiagram hI
  have hinc : n'.diagram.inclusion ∘ k₀ = n.diagram.inclusion := hI.2.2.2.1.trans (by ext; rfl)
  refine isHomogeneousUpToHomotopy_of_levelMap e fun x y k x' y' k' h₁ h₂ => ?_
  obtain ⟨z, hzy, hz⟩ := exists_ne_zero_of_finsum_mem_ne_zero h₁
  obtain ⟨z', hzy', hz'⟩ := exists_ne_zero_of_finsum_mem_ne_zero h₂
  have hmem : ∀ {u v : n.diagram.SymProduct} {m : ℤ},
      continuationCount (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint K
        u v m ≠ 0 → v ∈ torus (range ∘ n.diagram.lower) ∩ torus (range ∘ n.diagram.upper) := by
    intro u v m hne
    obtain ⟨ψ, -⟩ := exists_class_of_continuationCount hne
    induction ψ using Quot.ind with
    | mk w =>
      have hi : Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
      rw [← w.2.2.1 ⟨_, hi⟩ rfl]
      exact ⟨w.2.2.2.1 _ (by simp) (by simp), w.2.2.2.2 _ (by simp) (by simp)⟩
  obtain ⟨hzs, e1⟩ := sub_eq_of_continuationCount (y := ⟨z, hmem hz⟩) ht hM x.2 hz
  obtain ⟨hzs', e2⟩ := sub_eq_of_continuationCount (y := ⟨z', hmem hz'⟩) ht hM x'.2 hz'
  have hc := hcar z (Or.inl (hmem hz).1)
  have hc' := hcar z' (Or.inl (hmem hz').1)
  rw [show F' z = y.1.1 from hzy] at hc
  rw [show F' z' = y'.1.1 from hzy'] at hc'
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | h0
  · obtain ⟨-, ⟨u⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero h0
      (n.diagram.spinGenerators s)
    obtain ⟨-, ⟨u'⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero (hI.1.trans h0)
      (n'.diagram.spinGenerators s)
    rw [(u'.uniq y.1).trans (u'.uniq y'.1).symm]
    have hzz : (⟨z, hmem hz⟩ : n.diagram.Generator) = ⟨z', hmem hz'⟩ :=
      (u.uniq _).trans (u.uniq _).symm
    rw [hzz] at e1
    omega
  · obtain ⟨ε, hε, hεk⟩ := exists_diffeomorph_of_inclusion h0 (by rw [hI.1]; exact h0)
      (by simpa using hI.2.1.symm) k₀ hinc
    have h3 := sub_eq_of_diffeomorph ht ht ε hε hI.1 (hεk ▸ hl) (hεk ▸ hu)
      (hεk ▸ hI.2.2.2.2.2.2) hM hM' hzs hzs' y.2 y'.2 (hεk ▸ hc) (hεk ▸ hc')
    omega

end FloerTheory.ConjugationDegree
