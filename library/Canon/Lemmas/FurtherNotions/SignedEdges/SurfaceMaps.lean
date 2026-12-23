/-
The maps over the integers of a diagram of genus one.
-/
import Canon.FloerApplications.ContactIndependence.SignedSystem
import Canon.Lemmas.FloerApplications.ContactIndependence.ScalarMaps
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiagramRatio
import Canon.Lemmas.FurtherNotions.SignedEdges.CarriedSign
import Canon.Lemmas.FurtherNotions.SignedEdges.SurfaceCount
import Canon.Lemmas.StatementNotions.SignedPerturbation.CarriedSystems

/-!
# The maps over the integers of a diagram of genus one

On a diagram of genus one without strips of Maslov index zero, such as the diagram of `S² × S¹` with
two intersection points, a map of a change of path matches each generator with itself with a sign.
The signs at two joined generators are determined, up to one common sign, by the two coherent
systems.  So the map is unique up to sign, and composition holds up to sign.

## Main results

* `FurtherNotions.SignedEdges.IsMatching`: the maps that match each generator with itself with a sign,
  as the two coherent systems prescribe.
* `FurtherNotions.SignedEdges.isMatching_of_isSignedContinuation`: the maps of a change of path are
  such.
* `FurtherNotions.SignedEdges.IsMatching.comp`: composition up to sign.
* `FurtherNotions.SignedEdges.IsMatching.eq_id_or_eq_neg`: from a path and a system to themselves only
  the identity and its negative are such.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.ContactIndependence
open StatementNotions (pushRep_refl)

noncomputable section

namespace FurtherNotions.SignedEdges

section Diagonal

variable {G : Type*} {ε ε' ε'' : G → ℤˣ} {c c' c'' : G → G → ℤ → ℤ} {L : Set ℤ}

/-- The coefficients are `ε x` from each generator `x` to itself at multiplicity zero, and zero
otherwise. -/
def IsDiagonal (ε : G → ℤˣ) (c : G → G → ℤ → ℤ) : Prop :=
  ∀ x y n, (y = x ∧ n = 0 → c x y n = ε x) ∧ (¬(y = x ∧ n = 0) → c x y n = 0)

/-- The map of diagonal coefficients. -/
theorem IsDiagonal.levelMap_single (h : IsDiagonal ε c) (p : G × L) (r : ℤ) :
    levelMap c L (Finsupp.single p r) = Finsupp.single p (r * ε p.1) := by
  rw [levelMap, Finsupp.linearCombination_single, finsum_eq_single _ p, Finsupp.smul_single,
    smul_eq_mul, (h _ _ _).1 ⟨rfl, sub_self _⟩]
  intro q hq
  rw [(h _ _ _).2, Finsupp.single_zero]
  exact fun h => hq (Prod.ext h.1 (Subtype.ext (by have := h.2; omega)))

/-- Diagonal maps compose. -/
theorem IsDiagonal.comp (h : IsDiagonal ε c) (h' : IsDiagonal ε' c')
    (h'' : IsDiagonal ε'' c'') (he : ∀ x, ε'' x = ε x * ε' x) :
    levelMap c' L ∘ₗ levelMap c L = levelMap c'' L :=
  Finsupp.lhom_ext fun p r => by
    rw [LinearMap.comp_apply, h.levelMap_single, h'.levelMap_single, h''.levelMap_single, he,
      Units.val_mul, mul_assoc]

/-- A common sign of diagonal coefficients comes out. -/
theorem IsDiagonal.eq_smul (h : IsDiagonal ε c) (h' : IsDiagonal ε' c') {u : ℤˣ}
    (he : ∀ x, ε' x = u * ε x) : levelMap c' L = ((u : ℤ) • LinearMap.id) ∘ₗ levelMap c L :=
  Finsupp.lhom_ext fun p r => by
    rw [LinearMap.comp_apply, h.levelMap_single, h'.levelMap_single, he, Units.val_mul,
      LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, mul_left_comm]

end Diagonal

section Diagram

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {o o' o'' : D.Orientations}
  {J J' J'' : D.StructurePath}

/-- The classes of discs of the diagram. -/
abbrev SurfaceClass (D : AnalyticDiagram X.orientation) (x y : D.Generator) : Type _ :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1

/-- The map `m` of homology is induced by the matching of each generator `x` with itself with a sign
`ε x`, and over every class from `x` to `y` the system `o'` is `ε x ε y` times the system `o`. -/
def IsMatching (o o' : D.Orientations) (f : Flavour) (J J' : D.StructurePath) (G : Set D.Generator)
    (m : D.integralHomology o J f G →ₗ[ℤ[X]] D.integralHomology o' J' f G) : Prop :=
  ∃ (ε : D.Generator → ℤˣ) (c : G → G → ℤ → ℤ), IsDiagonal (fun x => ε x.1) c ∧
    (∀ (x y : D.Generator) (φ : SurfaceClass D x y), HasSignRatio o o' φ (ε x * ε y)) ∧
    InducesOnHomology (levelMap c f.levels) m

/-- A family of nearly symmetric structures begins at its first path. -/
theorem beginsAt_of_isStripFamily {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J'
      T K) : BeginsAt K J T :=
  ⟨hK.1, fun t ht s hs => (hK.2 s hs t).2.1 ht, fun t ht t' ht' s hs =>
    ((hK.2 s hs t).2.2 ht).trans ((hK.2 s hs t').2.2 ht').symm⟩

/-- The signs at the generators with which the identity carries one system to another are the ratio
of the two systems. -/
theorem hasSignRatio_of_carriesOrientation (hg : 0 < D.genus)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {ε : D.Generator → ℤˣ} (h : CarriesOrientation univ id (fun _ => J) J o o' ε)
    {x y : D.Generator} (φ : SurfaceClass D x y) : HasSignRatio o o' φ (ε x * ε y) := by
  obtain ⟨u, hu⟩ := exists_hasSignRatio_of_analyticDiagram D hg o o' φ
  obtain ⟨-, r, -, -, hr, -⟩ := exists_framed_operator D hg φ
  obtain ⟨b, b', σ, hb, hb', hσ⟩ := hasTransports_of_analyticDiagram D φ (fun _ => J) (fun _ => r)
    (fun _ _ => ⟨hJ, hr⟩) continuousOn_const (isContinuousFamily_const hr)
  have h1 := o.sign_transport φ (fun _ => J) (fun _ => r) b b' σ (fun _ _ => ⟨hJ, hr⟩)
    continuousOn_const (isContinuousFamily_const hr) hb hb' hσ
  have hp := pushRep_refl r
  have h2 := sign_pushRep_of_carriesOrientation
    (Φ := Diffeomorph.refl 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct ∞) h rfl rfl hr
    (φ' := φ) (hp.symm ▸ hr) (fun _ _ _ _ => by erw [mfderiv_id]; rfl) hb hσ hb'
  rw [hp, ← h1] at h2
  rwa [← (hu J r hJ hr).unique (isRatioAt_of_framing hJ hr hb' h2) hJ hr hb']

/-- **The maps of a change of path are signed matchings.** -/
theorem isMatching_of_isSignedContinuation (hD : IsLowDiagram D)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o' J' f (D.spinGenerators s)}
    (h : IsSignedContinuation o o' f s J J' m) :
    IsMatching o o' f J J' (D.spinGenerators s) m := by
  classical
  obtain ⟨T, K, ε, hK, -, hc, hm⟩ := h
  refine ⟨ε, _, fun x y n => ?_, fun x y φ => ?_, hm⟩
  · rw [signedStripCount_surface hD (beginsAt_of_isStripFamily hK) hJ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [if_pos ⟨congrArg Subtype.val h.1, h.2⟩, h.1, mul_one]
    · rw [if_neg fun h' => h ⟨Subtype.ext h'.1, h'.2⟩, mul_zero]
  · exact hasSignRatio_of_carriesOrientation (by have := hD.genus; omega) hJ hc φ

/-- The signs at joined generators whose products are those of two other families differ from the
product of these by one sign. -/
theorem exists_common_sign (hg : 0 < D.genus) {G : Set D.Generator}
    (hG : ∀ x ∈ G, ∀ y ∈ G, Nonempty (SurfaceClass D x y)) {ε ε' ε'' : D.Generator → ℤˣ}
    (h : ∀ (x y : D.Generator) (φ : SurfaceClass D x y), HasSignRatio o o' φ (ε x * ε y))
    (h' : ∀ (x y : D.Generator) (φ : SurfaceClass D x y), HasSignRatio o' o'' φ (ε' x * ε' y))
    (h'' : ∀ (x y : D.Generator) (φ : SurfaceClass D x y), HasSignRatio o o'' φ (ε'' x * ε'' y)) :
    ∃ u : ℤˣ, ∀ x ∈ G, ε'' x = u * (ε x * ε' x) := by
  have dec : ∀ p p₀ q q₀ r r₀ : ℤˣ, p * p₀ = r * r₀ * (q * q₀) → p = p₀ * (r₀ * q₀) * (r * q) := by
    decide
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, fun x hx => hx.elim⟩
  refine ⟨ε'' x₀ * (ε x₀ * ε' x₀), fun x hx => dec _ _ _ _ _ _ ?_⟩
  obtain ⟨φ⟩ := hG x hx x₀ hx₀
  obtain ⟨J₀, r, b, hJ, hr, hb⟩ := exists_framed_operator D hg φ
  refine (h'' x x₀ φ J₀ r hJ hr).unique (isRatioAt_of_framing hJ hr hb ?_) hJ hr hb
  rw [h' x x₀ φ J₀ r hJ hr b hb, h x x₀ φ J₀ r hJ hr b hb, ← mul_assoc, ← Units.val_mul,
    mul_comm (ε' x * ε' x₀)]

/-- **Signed matchings compose up to sign**: where the generators of the set are joined by classes,
a signed matching from the first path to the third is one sign times the composite of two signed
matchings through the second. -/
theorem IsMatching.comp (hg : 0 < D.genus) {G : Set D.Generator}
    (hG : ∀ x ∈ G, ∀ y ∈ G, Nonempty (SurfaceClass D x y))
    {m : D.integralHomology o J f G →ₗ[ℤ[X]] D.integralHomology o' J' f G}
    {m' : D.integralHomology o' J' f G →ₗ[ℤ[X]] D.integralHomology o'' J'' f G}
    {m'' : D.integralHomology o J f G →ₗ[ℤ[X]] D.integralHomology o'' J'' f G}
    (h : IsMatching o o' f J J' G m) (h' : IsMatching o' o'' f J' J'' G m')
    (h'' : IsMatching o o'' f J J'' G m'') : m'' = m' ∘ₗ m ∨ m'' = -(m' ∘ₗ m) := by
  classical
  obtain ⟨ε, c, hc, hs, hm⟩ := h
  obtain ⟨ε', c', hc', hs', hm'⟩ := h'
  obtain ⟨ε'', c'', hc'', hs'', hm''⟩ := h''
  obtain ⟨u, hu⟩ := exists_common_sign hg hG hs hs' hs''
  have hd : IsDiagonal (fun x : G => ε x.1 * ε' x.1)
      fun x y n => if y = x ∧ n = 0 then ((ε x.1 * ε' x.1 : ℤˣ) : ℤ) else 0 :=
    fun x y n => ⟨fun h => if_pos h, fun h => if_neg h⟩
  have h1 := (ScalarMaps.inducesOnHomology_smul_id (u : ℤ)).comp (hm'.comp hm)
  rw [hc.comp hc' hd fun _ => rfl, ← hd.eq_smul hc'' fun x => hu x.1 x.2] at h1
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact .inl ((hm''.unique h1).trans (LinearMap.ext fun v => one_smul ℤ _))
  · exact .inr ((hm''.unique h1).trans (LinearMap.ext fun v => neg_one_smul ℤ _))

/-- The identity matches each generator with itself. -/
theorem IsMatching.refl (G : Set D.Generator) : IsMatching o o f J J G LinearMap.id := by
  classical
  have hd : IsDiagonal (fun _ : G => 1) fun x y n => if y = x ∧ n = 0 then 1 else 0 :=
    fun x y n => ⟨fun h => if_pos h, fun h => if_neg h⟩
  refine ⟨1, _, hd, fun x y φ J₀ r _ _ b _ => by simp, ?_⟩
  have h : levelMap (fun x y n => if y = x ∧ n = 0 then 1 else 0) f.levels =
      (LinearMap.id : (G × f.levels →₀ ℤ) →ₗ[ℤ] G × f.levels →₀ ℤ) :=
    Finsupp.lhom_ext fun p r => by rw [hd.levelMap_single, Units.val_one, mul_one]; rfl
  rw [h]
  exact InducesOnHomology.id

/-- **From a path and a system to themselves only the identity and its negative are signed
matchings**, where the generators of the set are joined by classes. -/
theorem IsMatching.eq_id_or_eq_neg (hg : 0 < D.genus) {G : Set D.Generator}
    (hG : ∀ x ∈ G, ∀ y ∈ G, Nonempty (SurfaceClass D x y))
    {m : D.integralHomology o J f G →ₗ[ℤ[X]] D.integralHomology o J f G}
    (h : IsMatching o o f J J G m) : m = LinearMap.id ∨ m = -LinearMap.id :=
  (IsMatching.refl G).comp hg hG (.refl G) h

end Diagram

end FurtherNotions.SignedEdges

end
