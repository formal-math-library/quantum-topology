/-
The skein-valued count in the class of the zero section of the resolved conifold.
-/
import Canon.Lemmas.BareCurves.Path.StandardPath
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ClosedTerm
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Lagrangian
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.Admissible
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.DegreeOne
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.PushOff
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.RiemannSphere
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ZeroSectionClass
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ZeroSectionSign
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree
import Canon.Lemmas.FurtherProofs.SkeinCount.LinkMultiple

/-!
# The sphere in the resolved conifold

The zero section of the resolved conifold is a holomorphic sphere.  It is the only curve of its
class with boundary on the Lagrangian of the great circle, and it contributes `z⁻² aⁿ` times the
empty link to the skein-valued count.

## Main result

* `FurtherProofs.OoguriVafa.exists_isListOf_sphere`: the sphere is the only curve of its class.
-/

open AlgebraicTopology ConifoldTransition JHolomorphic Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (ClosedLink)
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs.OoguriVafa

attribute [local instance] ContactCurves.SkeinScheme.SphereSurface.charts
  ContactCurves.SkeinScheme.SphereSurface.surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : SkeinCount.thickening Homfly.Annulus.region → X}

/-- A holomorphic curve with the class of the zero section lies in the zero section, if the solid
torus with its boundary is a Lagrangian of a knot for the Kähler forms `coneForm + c κ`. -/
theorem mem_zeroSection_of_isKnotLagrangian (h : IsComplexConifold e J)
    {κ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hi : ∀ c ∈ Ioc 0 c₀, IsKnotLagrangian (fun x => coneForm + c • κ x) γ w (e ∘ i))
    {u v : BareMap (range i)} (hu : u.IsHolomorphic fun _ => J) (hv : v.IsHolomorphic fun _ => J)
    (hv0 : ∀ p, e (v.toFun p) ∈ zeroSection) {A} (hA : HasClass (range i) u.toFun A)
    (hA' : HasClass (range i) v.toFun A) (p : u.carrier) : e (u.toFun p) ∈ zeroSection := by
  have he := h.isSmoothEmbedding
  have h1 := hi c₀ (right_mem_Ioc.2 hc₀)
  have h2 := hi (c₀ / 2) ⟨half_pos hc₀, half_le_self hc₀.le⟩
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_apply he h.range_eq h1.1
  obtain ⟨σ', hσ'⟩ := exists_symplecticForm_apply he h.range_eq h2.1
  obtain ⟨hemb, -, hL⟩ := isSmoothEmbedding_of_isKnotLagrangian
    ⟨h1.1, h1.2.1, he, h.range_eq, hσ⟩ h1
  obtain ⟨-, -, hL'⟩ := isSmoothEmbedding_of_isKnotLagrangian
    ⟨h2.1, h2.2.1, he, h.range_eq, hσ'⟩ h2
  refine mem_zeroSection_of_hasClass he h.range_eq h.mfderiv_apply hemb (fun x a b => ?_) hL hL' hu
    hv.1 hv0 hA hA' p
  let q : ℝ := coneForm ![mvfderiv 𝓘(ℝ, E) e x a, mvfderiv 𝓘(ℝ, E) e x b]
  let k : ℝ := κ (e x) ![mvfderiv 𝓘(ℝ, E) e x a, mvfderiv 𝓘(ℝ, E) e x b]
  have h3 : σ.toFun x ![a, b] = q + c₀ * k := hσ x a b
  have h4 : σ'.toFun x ![a, b] = q + c₀ / 2 * k := hσ' x a b
  show _ + q = _
  rw [h3, h4]
  ring

variable {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation Homfly.Annulus.region)}
  {𝔰 : Manifold.SpinStructureB _ p₀}

/-- **The curves in the class of the zero section**: a small perturbation has one sphere as its only
solution. -/
theorem exists_isListOf_sphere {κ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hX : IsResolvedConifold (fun x => coneForm + c₀ • κ x) e σ)
    (h : IsComplexConifold e J) {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hi : ∀ c ∈ Ioc 0 c₀, IsKnotLagrangian (fun x => coneForm + c • κ x) γ w (e ∘ i))
    (B : Brane J i 𝔰) {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree e i d) {ε : ℝ} (hε : 0 < ε) :
    let S : Set (BareMap (range i)) := {u | ∃ A, HasClass (range i) u.toFun A ∧ d A = (0, 2)}
    ∃ (Λ : Perturbation σ J (range i)) (v : BareMap (range i)) (n : ℤ), Λ.IsSmall ε ∧
      IsRegular B Λ h.toIsAlmostComplexStructure S 2 ∧
      IsListOf (solutions Λ S 2) (fun _ : Fin 1 => v) ∧
      ConnectedSpace v.carrier ∧ (𝓡∂ 2).boundary v.carrier = ∅ ∧
      eulerCharacteristic v.carrier = 2 ∧
      HasTerm B Λ v h.toIsAlmostComplexStructure
        (HahnSeries.single (-2) (LaurentPolynomial.T n : ℚ[T;T⁻¹]) •
          linkClass (ClosedLink.empty Homfly.Annulus.region)) := by
  intro S
  have hK := hi c₀ (right_mem_Ioc.2 hc₀)
  have hemb := (isSmoothEmbedding_of_isKnotLagrangian hX hK).1
  have hoff := fun m => (hK.mem m).2
  obtain ⟨e', J', K, h', hKc, hKi, heq, hwithin, htame, hclass, ht⟩ :=
    exists_pushOff hX h B.chain hoff hε
  -- the sphere
  obtain ⟨P₀, hP₀, -⟩ := existsUnique_zeroSection h.isSmoothEmbedding.isEmbedding h.range_eq
  obtain ⟨P, hP, -⟩ := existsUnique_zeroSection h'.isSmoothEmbedding.isEmbedding h'.range_eq
  have hinj : Function.Injective P := fun z z' hz => bijective_sphereVector.1 (Subtype.ext
    ((hP z).symm.trans ((congrArg e' hz).trans (hP z'))))
  set v := sphereCurve (range i) P hinj
  have hv : v.IsHolomorphic fun _ => J' := isHolomorphic_sphereCurve h' hP hinj
  have hv0 : ∀ p, e' (v.toFun p) ∈ zeroSection := fun p => by
    rw [show e' (v.toFun p) = _ from hP p]
    exact sphereVector_mem p
  have hvA : HasClass (range i) v.toFun (relativeSphereClass (range i) P) := hasClass_sphere _ P
  have hdA : d (relativeSphereClass (range i) P) = (0, 2) := by
    obtain ⟨g, hg⟩ := exists_torusHomotopyEquiv hd.2.2.1
    rw [relativeSphereClass, hclass P₀ P P₀.continuous fun z => (hP z).trans (hP₀ z).symm]
    exact (hd.exists_basis hg hP₀).1
  -- the embedding is the same on the Lagrangian
  have hei : e' ∘ i = e ∘ i := funext fun m =>
    (heq (i m) fun hm => disjoint_left.1 hKi hm (mem_range_self m)).1
  have hoff' : ∀ x ∈ range i, e' x ∉ zeroSection := by
    rintro _ ⟨m, rfl⟩ hm
    exact hoff m (congrFun hei m ▸ hm)
  let Λ : Perturbation σ J (range i) :=
    .ofBranches h.toIsAlmostComplexStructure (h.isConifoldStructure hX).isTamed one_pos
      (J' := fun _ => J') (fun _ => h'.toIsAlmostComplexStructure) (fun _ => htame) hKc hKi
      fun _ x hx => (heq x hx).2
  have hsol : ∀ u ∈ solutions Λ S 2, u.IsHolomorphic (fun _ => J') ∧
      (∀ p, e' (u.toFun p) ∈ zeroSection) ∧ u.IsIsomorphic v := by
    rintro u ⟨⟨A, hA, hdA'⟩, ⟨-, ⟨k, hk⟩, -⟩, -⟩
    obtain rfl : A = relativeSphereClass (range i) P := hd.injective (by rw [hdA', hdA])
    have hu : u.IsHolomorphic fun _ => J' := hk
    have h0 := mem_zeroSection_of_isKnotLagrangian h' hc₀ (fun c hc => hei ▸ hi c hc) hu hv hv0 hA
      hvA
    exact ⟨hu, h0, isIsomorphic_sphereCurve h' hP hinj hoff' hu h0 hdA hA⟩
  -- a Kähler form for the moved structure
  obtain ⟨σ', hσ'⟩ := exists_symplecticForm_apply h'.isSmoothEmbedding h'.range_eq hK.1
  have hX' : IsResolvedConifold (fun x => coneForm + c₀ • κ x) e' σ' :=
    ⟨hK.1, hK.2.1, h'.isSmoothEmbedding, h'.range_eq, hσ'⟩
  have hL' := BareCurves.isLagrangianEmbedding_of_isKnotLagrangian hX' (hei ▸ hK)
  have hterm : ∀ u ∈ solutions Λ S 2, ∃ n : ℤ, HasTerm B Λ u h.toIsAlmostComplexStructure
      (HahnSeries.single (-2) (LaurentPolynomial.T n : ℚ[T;T⁻¹]) •
        linkClass (ClosedLink.empty Homfly.Annulus.region)) := fun u hu => by
    obtain ⟨hhol, h0, hiso⟩ := hsol u hu
    have hχ := eulerCharacteristic_of_isIsomorphic hinj hiso
    obtain ⟨g, -, hg⟩ := hiso
    have hS : (𝓡∂ 2).boundary u.carrier = ∅ := eq_empty_of_forall_notMem fun p hp =>
      hoff' _ (u.mapsTo_boundary hp) (h0 p)
    have hui : Function.Injective u.toFun := hg ▸ hinj.comp g.injective
    have : Nonempty u.carrier := ⟨g.symm OnePoint.infty⟩
    have hlin := curveDeriv_turn_of_isHolomorphic h'.toIsAlmostComplexStructure hhol
    have himm := injective_curveDeriv h'.isSmoothEmbedding.contMDiff h'.mfderiv_apply hhol.1 hlin h0
      hS h'.isSmoothEmbedding.isEmbedding.injective hui
    have hsign := hasSign_zeroSection (i := i) h'.toIsAlmostComplexStructure h'.isSmoothEmbedding
      h'.mfderiv_apply hlin h'.range_eq hhol.1 hui h0 hS (h'.isConifoldStructure hX').isTamed hL' 𝔰
    have h1 := hasTerm_of_boundary_eq_empty B h.toIsAlmostComplexStructure (Λ := Λ)
      (fun _ _ _ => rfl) hS hhol hui (ht _ _ hS hhol.1 himm h0) hsign
    rw [hχ] at h1
    exact ⟨_, h1⟩
  have hrefl : v.IsIsomorphic v := by
    have hid : BorderedRiemannSurface.IsHolomorphic (id : OnePoint ℂ → OnePoint ℂ) :=
      ⟨continuous_id, fun a ha b hb => BorderedRiemannSurface.isHolomorphicInside a ha b hb⟩
    exact ⟨.refl (𝓡∂ 2) _ _, ⟨hid, hid⟩, rfl⟩
  have hmem : v ∈ solutions Λ S 2 := ⟨⟨_, hvA, hdA⟩, ⟨_, ⟨⟨0, one_pos⟩, hv⟩, hvA⟩,
    (eulerCharacteristic_of_isIsomorphic hinj hrefl).ge⟩
  obtain ⟨n, hn⟩ := hterm v hmem
  have hlist : IsListOf (solutions Λ S 2) (fun _ : Fin 1 => v) :=
    ⟨fun _ => hmem, fun u hu => ⟨0, (hsol u hu).2.2, fun k _ => Subsingleton.elim k 0⟩⟩
  exact ⟨Λ, v, n, fun _ _ _ x => hwithin x,
    ⟨⟨1, _, hlist⟩, fun u hu => (hterm u hu).imp' _ fun _ => id⟩, hlist,
    inferInstanceAs (ConnectedSpace (OnePoint ℂ)),
    ContactCurves.SkeinScheme.SphereSurface.boundary_eq_empty,
    eulerCharacteristic_of_isIsomorphic hinj hrefl, hn⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
