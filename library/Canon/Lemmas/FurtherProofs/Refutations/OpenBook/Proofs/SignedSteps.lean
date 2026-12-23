/-
The maps over the integers of the moves carry parts of one degree to parts of one degree.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.StabilisationMove
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.TriangleMoves
import Canon.Lemmas.GaugeAnalysis.Proofs.PlusHomologyExists
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.DegreeParts
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Correspond
import Canon.Lemmas.StatementNotions.SignedPerturbation.SmallDeformation
import Canon.Lemmas.StatementNotions.SignedTriangleMap.SignedMaps

/-!
# The degree of the maps of moves over the integers

In a structure with torsion first Chern class the terms of a signed count shift a relative degree
by one number, as those of the count modulo two do.  So the map over the integers of every move
carries the parts of a hat class to the parts of its image, and an element of the direct limit of
the groups over the integers is homogeneous at every vertex if it is so at one.

## Main definitions

* `FurtherProofs.OpenBook.ShiftsDegrees`: maps that do so in all relative gradings.

## Main results

* `FurtherProofs.OpenBook.shiftsDegrees_of_isSignedStepMap`: the map of every move does.
* `FurtherProofs.OpenBook.isHomogeneousModulo_of_eq`: homogeneous elements of the limit.
-/

open scoped Manifold ContDiff Polynomial
open Set Function FloerAnalysis HeegaardFloer FloerTheory.ConjugationDegree
open FarFloer.ContactIndependence StatementNotions

noncomputable section

namespace FurtherProofs.OpenBook

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {N : ℕ}

section Coefficients

variable {R : Type*} [CommRing R] {G G' : Type*} {M : G → ℤ} {M' : G' → ℤ} {c : G → G' → ℤ → R}

/-- A uniform shift, as soon as any two non-zero coefficients shift alike. -/
theorem exists_shiftsModulo (h : ∀ x y n x' y' n', c x y n ≠ 0 → c x' y' n' ≠ 0 →
    M' y - 2 * n - M x = M' y' - 2 * n' - M x') : ∃ k, ShiftsModulo M M' N k c := by
  by_cases hc : ∃ x y n, c x y n ≠ 0
  · obtain ⟨x₀, y₀, n₀, h₀⟩ := hc
    refine ⟨M' y₀ - 2 * n₀ - M x₀, fun x y n hne => ?_⟩
    have := h x y n x₀ y₀ n₀ hne h₀
    rw [show M' y - 2 * n = M x + (M' y₀ - 2 * n₀ - M x₀) by omega]
  · exact ⟨0, fun x y n hne => absurd ⟨x, y, n, hne⟩ hc⟩

/-- A non-zero coefficient of a signed relation has level difference zero and matches its
generators. -/
theorem of_signedPointCoefficient_ne_zero {r : G → G' → Prop} {ε : G → G' → ℤˣ} {x : G} {y : G'}
    {n : ℤ} (h : signedPointCoefficient r ε x y n ≠ 0) : n = 0 ∧ r x y := by
  unfold signedPointCoefficient at h
  split_ifs at h with h0
  · exact h0
  · exact absurd rfl h

end Coefficients

/-- The coefficients of the differential over the integers. -/
abbrev diskCoefficient {D : AnalyticDiagram X.orientation} (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) (x y : G) (n : ℤ) : ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
    (fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O) n

/-- **The differential over the integers lowers the degree by one.** -/
theorem lowersByOne_diskCoefficient (ht : HasTorsionChernClass X.orientation s)
    {D : AnalyticDiagram X.orientation} (or : D.Orientations) (J : D.StructurePath)
    {M : D.Generator → ℤ} (hM : D.IsRelativeGrading (D.spinGenerators s) M) (N : ℕ) :
    LowersByOne (fun x : D.spinGenerators s => M x) N
      (diskCoefficient or J (D.spinGenerators s)) := by
  intro x y n hne
  unfold diskCoefficient AnalyticDiagram.integralHomology.count at hne
  split_ifs at hne with hn
  · exact absurd rfl hne
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  split_ifs at hφ with h
  · have := sub_eq_shiftedIndex ht hM x.2 y.2 φ ((h.1 1).2 rfl) ((h.2 n).2 rfl)
    rw [show M y - 2 * n = M x + -1 by omega]
  · exact absurd rfl hφ

/-- The map carries parts of one degree to parts of one degree, in all relative gradings. -/
def ShiftsDegrees (N : ℕ) {D D' : AnalyticDiagram X.orientation} {o : D.Orientations}
    {o' : D'.Orientations} {J : D.StructurePath} {J' : D'.StructurePath}
    (m : D.integralHomology o J Flavour.hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' Flavour.hat (D'.spinGenerators s)) : Prop :=
  ∀ (M : D.Generator → ℤ) (M' : D'.Generator → ℤ), D.IsRelativeGrading (D.spinGenerators s) M →
    D'.IsRelativeGrading (D'.spinGenerators s) M' →
    ∀ (hc : LowersByOne (fun x : D.spinGenerators s => M x) N
        (diskCoefficient o J (D.spinGenerators s)))
      (hc' : LowersByOne (fun x : D'.spinGenerators s => M' x) N
        (diskCoefficient o' J' (D'.spinGenerators s))), ShiftsParts hc hc' m

section Moves

variable {D D' : AnalyticDiagram X.orientation} {o : D.Orientations} {o' : D'.Orientations}
  {J : D.StructurePath} {J' : D'.StructurePath}
  {m : D.integralHomology o J Flavour.hat (D.spinGenerators s) →ₗ[ℤ[X]]
    D'.integralHomology o' J' Flavour.hat (D'.spinGenerators s)}

/-- A map induced by coefficients of which any two shift the degrees alike. -/
theorem shiftsDegrees_of_levelMap {c : D.spinGenerators s → D'.spinGenerators s → ℤ → ℤ}
    (hm : InducesOnHomology (levelMap c Flavour.hat.levels) m)
    (h : ∀ (M : D.Generator → ℤ) (M' : D'.Generator → ℤ),
      D.IsRelativeGrading (D.spinGenerators s) M → D'.IsRelativeGrading (D'.spinGenerators s) M' →
      ∀ x y k x' y' k', c x y k ≠ 0 → c x' y' k' ≠ 0 →
        M' y.1 - 2 * k - M x.1 = M' y'.1 - 2 * k' - M x'.1) : ShiftsDegrees N m :=
  fun M M' hM hM' _ _ =>
    let ⟨_, hk⟩ := exists_shiftsModulo (M := fun x : D.spinGenerators s => M x)
      (M' := fun y : D'.spinGenerators s => M' y) (h M M' hM hM')
    .of_inducesOnHomology hm hk

/-- The inverse of such an isomorphism is one. -/
theorem ShiftsDegrees.symm
    {m : D.integralHomology o J Flavour.hat (D.spinGenerators s) ≃ₗ[ℤ[X]]
      D'.integralHomology o' J' Flavour.hat (D'.spinGenerators s)}
    (h : ShiftsDegrees N m.toLinearMap) : ShiftsDegrees N m.symm.toLinearMap :=
  fun M' M hM' hM hc' hc => (h M M' hM hM' hc hc').symm

variable (ht : HasTorsionChernClass X.orientation s)
include ht

/-- Composites of such maps are such maps. -/
theorem ShiftsDegrees.comp {D'' : AnalyticDiagram X.orientation} {o'' : D''.Orientations}
    {J'' : D''.StructurePath}
    {m' : D'.integralHomology o' J' Flavour.hat (D'.spinGenerators s) →ₗ[ℤ[X]]
      D''.integralHomology o'' J'' Flavour.hat (D''.spinGenerators s)}
    (h' : ShiftsDegrees N m') (h : ShiftsDegrees N m) : ShiftsDegrees N (m' ∘ₗ m) :=
  fun M M'' hM hM'' hc hc'' =>
    let ⟨M', hM'⟩ := GaugeAnalysis.exists_isRelativeGrading D' s
    (h' M' M'' hM' hM'' (lowersByOne_diskCoefficient ht o' J' hM' N) hc'').comp
      (h M M' hM hM' hc (lowersByOne_diskCoefficient ht o' J' hM' N))

/-- The identity is such a map. -/
theorem ShiftsDegrees.refl {D : AnalyticDiagram X.orientation} (o : D.Orientations)
    (J : D.StructurePath) : ShiftsDegrees (s := s) N
      (LinearMap.id : D.integralHomology o J Flavour.hat (D.spinGenerators s) →ₗ[ℤ[X]] _) :=
  fun _ _ hM hM' _ _ => .id fun x y => sub_sub_eq ht hM hM' x.2 y.2

/-- The strips with signs shift a relative degree by twice their multiplicity. -/
theorem sub_eq_of_signedStripCount {M : D.Generator → ℤ}
    (hM : D.IsRelativeGrading (D.spinGenerators s) M)
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))} {T : ℝ} {x y : D.spinGenerators s}
    {k : ℤ} (h : signedStripCount D.basepoint o J K T x.1 y.1 k ≠ 0) : M y - 2 * k = M x := by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  split_ifs at hφ with h0
  · have := sub_eq_shiftedIndex ht hM x.2 y.2 φ ((h0.1 0).2 rfl) ((h0.2 k).2 rfl)
    omega
  · exact absurd rfl hφ

/-- **The signed count of strips.** -/
theorem shiftsDegrees_of_isSignedStripCount {J' : D.StructurePath}
    {m : D.integralHomology o J Flavour.hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' Flavour.hat (D.spinGenerators s)}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hm : IsSignedStripCount o J J' m U) : ShiftsDegrees N m := by
  obtain ⟨T, K, -, -, hm⟩ := hm
  replace hm : InducesOnHomology (levelMap (fun x y : D.spinGenerators s =>
    signedStripCount D.basepoint o J K T x.1 y.1) Flavour.hat.levels) m := hm
  refine shiftsDegrees_of_levelMap hm fun M M' hM hM' x y k x' y' k' h₁ h₂ => ?_
  have h1 := sub_eq_of_signedStripCount ht hM h₁
  have h2 := sub_eq_of_signedStripCount ht hM h₂
  have h3 := sub_sub_eq ht hM hM' y.2 y'.2
  omega

/-- The matching of the generators of an image diagram, when a diffeomorphism of the surfaces does
it. -/
theorem shiftsDegrees_of_diffeomorph {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    {h : D.Surface ≃ₜ D'.Surface} (hI : IsImageDiagram d D D' h)
    (hE : 0 < D.genus → ∃ E : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      IsOrientationPreservingOn E univ ∧ ⇑E = h) {ε : D.Generator → D'.Generator → ℤˣ}
    (hm : IsInducedBySignedRelation (Carries h) ε o o' Flavour.hat J J' (D.spinGenerators s)
      (D'.spinGenerators s) m) : ShiftsDegrees N m := by
  refine shiftsDegrees_of_levelMap hm fun M M' hM hM' x y k x' y' k' h₁ h₂ => ?_
  replace h₁ := of_signedPointCoefficient_ne_zero h₁
  replace h₂ := of_signedPointCoefficient_ne_zero h₂
  have h3 : M' y - M' y' = M x - M x' := by
    rcases Nat.eq_zero_or_pos D.genus with h0 | h0
    · obtain ⟨-, ⟨u⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero h0 (D.spinGenerators s)
      obtain ⟨-, ⟨u'⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero (hI.1.trans h0)
        (D'.spinGenerators s)
      rw [(u'.uniq y.1).trans (u'.uniq y'.1).symm, (u.uniq x.1).trans (u.uniq x'.1).symm, sub_self,
        sub_self]
    · obtain ⟨E, hE, hEh⟩ := hE h0
      obtain ⟨hl, hu⟩ := range_eq_of_isImageDiagram hI
      exact sub_eq_of_diffeomorph ht ht E hE hI.1 (hEh ▸ hl) (hEh ▸ hu)
        (hEh ▸ hI.2.2.2.2.2.2) hM hM' x.2 x'.2 y.2 y'.2 (hEh ▸ h₁.2) (hEh ▸ h₂.2)
  omega

/-- **The map of a change of the complex structure and the path.** -/
theorem shiftsDegrees_of_isSignedPerturbation {n n' : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'} (he : IsSignedPerturbation o o' e) :
    ShiftsDegrees N e.toLinearMap := by
  induction he with
  | count _ e he => exact shiftsDegrees_of_isSignedStripCount ht he
  | @unchanged _ _ h small _ _ _ _ _ _ _ _ _ e he =>
    have hh := small.isImageDiagram (right_mem_Icc.2 zero_le_one)
    exact shiftsDegrees_of_diffeomorph ht hh (fun h0 => exists_diffeomorph_of_inclusion h0
      (hh.1 ▸ h0) (by simpa using hh.2.1.symm) (h 1) (hh.2.2.2.1.trans rfl)) he
  | trans e e' _ _ ih ih' => exact ih'.comp ht ih

/-- **The map of a stabilisation.** -/
theorem shiftsDegrees_of_isSignedStabilisationMap {K : StabilisationDatum D J} {η : ℝ}
    (hstr : IsStretchedStabilisation K η D' J') (hm : IsSignedStabilisationMap K η J' o o' m) :
    ShiftsDegrees N m := by
  obtain ⟨-, hη, h, hpl, -, hσ⟩ := hm
  refine shiftsDegrees_of_levelMap hσ fun M M' hM hM' x y k x' y' k' h₁ h₂ => ?_
  replace h₁ := of_signedPointCoefficient_ne_zero h₁
  replace h₂ := of_signedPointCoefficient_ne_zero h₂
  have := sub_eq_of_appendsCrossing ht hpl hstr.1 hM hM' x.2 x'.2 y.2 y'.2 h₁.2 h₂.2
  omega

end Moves

section Triangles

/-- A non-zero signed count of triangles comes from a class. -/
theorem exists_class_of_levelCount {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S}
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
    {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
    {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set ↥(torus a ∩ torus b)} (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {z : S}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)} {v : ↥(torus a ∩ torus c)} {n : ℤ}
    (h : τ.levelCount z K x y v n ≠ 0) :
    ∃ ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v,
      IsTriangleIndex a b c ψ 0 ∧ IsTriangleMultiplicity z ψ n := by
  obtain ⟨ψ, hψ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  split_ifs at hψ with h0
  · exact ⟨ψ, (h0.1 0).2 rfl, (h0.2 n).2 rfl⟩
  · exact absurd rfl hψ

/-- A non-zero term of a sum over the corners of a chain over the integers. -/
theorem exists_mem_support_of_sum_ne_zero {Q : Type*} {θ : Q →₀ ℤ} {F : Q → ℤ}
    (h : (θ.sum fun q e => e * F q) ≠ 0) : ∃ q ∈ θ.support, F q ≠ 0 := by
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨q, hq, right_ne_zero_of_mul hne⟩

variable (ht : HasTorsionChernClass X.orientation s) {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
include ht

/-- **The map of a change of the upper circles.** -/
theorem shiftsDegrees_of_isSignedUpperMap
    {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (hm : IsSignedUpperMap σ o o' m) : ShiftsDegrees N m := by
  have := INV.compactSpace_surface n.diagram.isDiagram
  obtain ⟨J₂, oβ, oγ, θ, τ, K, F, ⟨-, hone, M₂, d, hM₂, hθM, -⟩, -, -, -, -, hK⟩ := hm
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families n.diagram
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  have hw := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves n.diagram)
  refine shiftsDegrees_of_levelMap (hasCoefficients_iff.1 hK)
    fun M M' hM hM' x y k x' y' k' h₁ h₂ => ?_
  have aux : ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) (k : ℤ),
      middleCoefficient τ n.diagram.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1 k ≠ 0 →
      ∃ v : ↥(torus (range ∘ n.diagram.lower) ∩ torus (range ∘ σ.third)),
        Carries σ.surfaceEquiv v.1 y.1.1 ∧ ∃ q ∈ θ.support,
          τ.levelCount n.diagram.basepoint K x.1 q.1 v (k + (q.2 : ℤ)) ≠ 0 := by
    intro x y k hne
    obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
    split_ifs at hv with hcv
    · exact ⟨v, hcv, exists_mem_support_of_sum_ne_zero (right_ne_zero_of_mul hv)⟩
    · exact absurd rfl hv
  obtain ⟨v, hv, q, hq, hqn⟩ := aux x y k h₁
  obtain ⟨v', hv', q', hq', hqn'⟩ := aux x' y' k' h₂
  obtain ⟨ψ, hψ, hψn⟩ := exists_class_of_levelCount τ hqn
  obtain ⟨ψ', hψ', hψn'⟩ := exists_class_of_levelCount τ hqn'
  obtain ⟨φ₁, μ, m, hμ, hm⟩ := exists_class x.2 x'.2
  obtain ⟨π, ν, m₂, hν, hm₂⟩ := hone q.1 q'.1 (hθM q hq).1 (hθM q' hq').1
  obtain ⟨χ, μ', m', hμ', hm', hdiff⟩ := exists_class_third_of_torsion_second ha hb hc hab
    σ.transverse_upper σ.transverse_lower hw.1 hw.2 (basepoint_notMem_third σ.toTripleData)
    x.1.2 q.1.2 v.2 v'.2 hμ hm hν hm₂ hψ hψn hψ' hψn' (hθM q hq).1
    (exists_loop hb hc q.1.2 (.inl σ.isEquivalent)).1
  obtain ⟨ξ, hξμ, hξn⟩ := exists_class_of_holomorphic ha hc σ.holomorphic σ.lower_eq σ.upper_eq
    σ.inclusion_eq.2 hμ' hm' hv hv'
  have e₁ := sub_eq_shiftedIndex ht hM' y.2 y'.2 ξ hξμ hξn
  have e₂ := sub_eq_shiftedIndex ht hM x.2 x'.2 φ₁ hμ hm
  have e₃ := hM₂ q.1 q'.1 (hθM q hq).1 (hθM q' hq').1 π ν m₂ hν hm₂
  have e₄ := (hθM q hq).2
  have e₅ := (hθM q' hq').2
  omega

/-- **The map of a change of the lower circles.** -/
theorem shiftsDegrees_of_isSignedLowerMap
    {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (hm : IsSignedLowerMap σ o o' m) : ShiftsDegrees N m := by
  have := INV.compactSpace_surface n.diagram.isDiagram
  obtain ⟨J₂, oα, oγ, θ, τ, K, F, ⟨-, hone, M₂, d, hM₂, hθM, -⟩, -, -, -, -, hK⟩ := hm
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families n.diagram
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  have hw := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves n.diagram)
  refine shiftsDegrees_of_levelMap (hasCoefficients_iff.1 hK)
    fun M M' hM hM' x y k x' y' k' h₁ h₂ => ?_
  have aux : ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) (k : ℤ),
      firstCoefficient τ n.diagram.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1 k ≠ 0 →
      ∃ v : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.upper)),
        Carries σ.surfaceEquiv v.1 y.1.1 ∧ ∃ q ∈ θ.support,
          τ.levelCount n.diagram.basepoint K q.1 x.1 v (k + (q.2 : ℤ)) ≠ 0 := by
    intro x y k hne
    obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
    split_ifs at hv with hcv
    · exact ⟨v, hcv, exists_mem_support_of_sum_ne_zero (right_ne_zero_of_mul hv)⟩
    · exact absurd rfl hv
  obtain ⟨v, hv, q, hq, hqn⟩ := aux x y k h₁
  obtain ⟨v', hv', q', hq', hqn'⟩ := aux x' y' k' h₂
  obtain ⟨ψ, hψ, hψn⟩ := exists_class_of_levelCount τ hqn
  obtain ⟨ψ', hψ', hψn'⟩ := exists_class_of_levelCount τ hqn'
  obtain ⟨φ₁, μ, m, hμ, hm⟩ := exists_class x.2 x'.2
  obtain ⟨π, ν, m₂, hν, hm₂⟩ := hone q.1 q'.1 (hθM q hq).1 (hθM q' hq').1
  have hca : CurveFamily.Crosses σ.third n.diagram.lower :=
    Duality.crosses_symm σ.transverse_lower
  have hcb : CurveFamily.Crosses σ.third n.diagram.upper :=
    Duality.crosses_symm σ.transverse_upper
  obtain ⟨χ, μ', m', hμ', hm', hdiff⟩ := exists_class_third_of_torsion_first hc ha hb hca
    hab hcb (basepoint_notMem_third σ.toTripleData) hw.1 hw.2
    q.1.2 x.1.2 v.2 v'.2 hν hm₂ hμ hm hψ hψn hψ' hψn' (hθM q hq).1
    (exists_loop hc ha q.1.2 (.inr σ.isEquivalent)).2
  obtain ⟨ξ, hξμ, hξn⟩ := exists_class_of_holomorphic hc hb σ.holomorphic σ.lower_eq σ.upper_eq
    σ.inclusion_eq.2 hμ' hm' hv hv'
  have e₁ := sub_eq_shiftedIndex ht hM' y.2 y'.2 ξ hξμ hξn
  have e₂ := sub_eq_shiftedIndex ht hM x.2 x'.2 φ₁ hμ hm
  have e₃ := hM₂ q.1 q'.1 (hθM q hq).1 (hθM q' hq').1 π ν m₂ hν hm₂
  have e₄ := (hθM q hq).2
  have e₅ := (hθM q' hq').2
  omega

end Triangles

section Limit

variable (ht : HasTorsionChernClass X.orientation s)
include ht

/-- **The isomorphism of every step** carries parts of one degree to parts of one degree. -/
theorem shiftsDegrees_of_isSignedStepMap {n n' : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'} (h : IsSignedStepMap n n' o o' e) :
    ShiftsDegrees N e.toLinearMap := by
  induction h with
  | signs ε hε e he =>
    refine shiftsDegrees_of_levelMap he fun M M' hM hM' x y k x' y' k' h₁ h₂ => ?_
    replace h₁ := of_signedPointCoefficient_ne_zero h₁
    replace h₂ := of_signedPointCoefficient_ne_zero h₂
    obtain rfl : x = y := Subtype.ext (Subtype.ext h₁.2)
    obtain rfl : x' = y' := Subtype.ext (Subtype.ext h₂.2)
    have := sub_sub_eq ht hM hM' x.2 x'.2
    omega
  | diffeomorphism d hd h hh Φ hΦ ho e he =>
    exact shiftsDegrees_of_diffeomorph ht hh.1
      (fun _ => exists_diffeomorph_of_holomorphic h hh.2.1 hh.2.2.1) he
  | perturbation e he => exact shiftsDegrees_of_isSignedPerturbation ht he
  | upper σ e he => exact shiftsDegrees_of_isSignedUpperMap ht he
  | lower σ e he => exact shiftsDegrees_of_isSignedLowerMap ht he
  | stabilisation K hs hK ε J' stretched long m hm c hc e he =>
    exact he ▸ (shiftsDegrees_of_isSignedStripCount ht hc).comp ht
      (shiftsDegrees_of_isSignedStabilisationMap ht stretched hm)
  | symm e _ ih => exact ih.symm

/-- **Representatives of one element of the limit**, with canonical systems of orientations, are
both zero or joined by an isomorphism that carries parts of one degree to parts of one degree. -/
theorem exists_shiftsDegrees_of_eq {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : n.diagram.IsCanonicalOrientation o s)
    (ho' : n'.diagram.IsCanonicalOrientation o' s) {h : integralGroup n o}
    {h' : integralGroup n' o'}
    (e : SignedFloerLimit.of n o h = SignedFloerLimit.of n' o' h') :
    (∃ F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o', ShiftsDegrees N F.toLinearMap ∧
      F h = h') ∨ h = 0 ∧ h' = 0 :=
  (SignedFloerLimit.exists_or_of_eq (q := fun _ _ F => ShiftsDegrees N F.toLinearMap)
    ⟨fun _ => .refl ht _ _, fun hF => hF.symm, fun hF hG => hG.comp ht hF⟩
    (fun hF => shiftsDegrees_of_isSignedStepMap ht hF) e).imp_right fun h =>
      ⟨h.1 (SignedFloerLimit.isInCanonicalClass ho), h.2 (SignedFloerLimit.isInCanonicalClass ho')⟩

/-- **Homogeneous elements of the limit**: with one representative all are homogeneous. -/
theorem isHomogeneousModulo_of_eq {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : n.diagram.IsCanonicalOrientation o s)
    (ho' : n'.diagram.IsCanonicalOrientation o' s) {h : integralGroup n o}
    {h' : integralGroup n' o'}
    (e : SignedFloerLimit.of n o h = SignedFloerLimit.of n' o' h') {M : n.diagram.Generator → ℤ}
    {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M')
    (hh : IsHomogeneousModulo (c := diskCoefficient o n.path (n.diagram.spinGenerators s))
      (fun x : n.diagram.spinGenerators s => M x) N h) :
    IsHomogeneousModulo (c := diskCoefficient o' n'.path (n'.diagram.spinGenerators s))
      (fun x : n'.diagram.spinGenerators s => M' x) N h' := by
  have hc' := lowersByOne_diskCoefficient ht o' n'.path hM' N
  rcases exists_shiftsDegrees_of_eq (N := N) ht ho ho' e with ⟨F, hF, rfl⟩ | ⟨-, rfl⟩
  · exact (hF M M' hM hM' (lowersByOne_diskCoefficient ht o n.path hM N) hc').isHomogeneousModulo hh
  · exact (isHomogeneousModulo_iff hc').2 ⟨0, map_zero _⟩

end Limit

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
