/-
Bundles over orbifolds with frames over the regular points and twisted fibres over the others.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationNear
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueRelative
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TrivialAlgebra

/-!
# Framed bundles with twisted fibres

Let two bundles of quaternion algebras over a three-dimensional orbifold have frames over the
regular points, and let the isotropy act on the fibres over the singular points.  Then the bundles
are isomorphic near each compact set.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.isTwistedAt`: isomorphisms keep the twisted
  fibres.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isSmoothAt_const`: frames become constant after
  a change of the fibres.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_of_isTwistedAt`: the isomorphism.
-/

open scoped Manifold Topology Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- Isomorphisms keep the points where the isotropy acts on the fibres. -/
theorem MetricBundle.IsCovered.isTwistedAt [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    {j : OpenPartialHomeomorph X' X} {U : X' → V ≃ₗᵢ[ℝ] V} (h : F'.IsCovered F j U) {x : X'}
    (hx : x ∈ j.source) (hF : F.IsTwistedAt (j x)) : F'.IsTwistedAt x := by
  obtain ⟨v, hv⟩ := hF
  refine ⟨(U x).symm v, fun f hf hfx => hv _ (h.symm.isFibreMap.isSmoothAt (j.map_source hx)
    (s := f) ?_) ?_⟩
  · show F'.IsSmoothAt f (j.symm (j x))
    rwa [j.left_inv hx]
  · show U (j.symm (j x)) (f (j.symm (j x))) = v
    rw [j.left_inv hx, hfx, LinearIsometryEquiv.apply_symm_apply]

namespace QuaternionBundle

variable [I.Boundaryless]

/-- **Frames become constant** if the fibres are identified anew. -/
theorem exists_isSmoothAt_const (F : QuaternionBundle T) {O : Set X} (hO : IsOpen O) {p : X → ℍ[ℝ]}
    (hp : ∀ x, ‖p x‖ = 1) (h : ∀ x ∈ O, ∀ q, F.IsSmoothAt (fun y => p y * q * (p y)⁻¹) x) :
    ∃ (F₁ : QuaternionBundle T) (R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x p q, R x (p * q) = R x p * R x q) ∧ F₁.IsCovered F.toMetricBundle (.refl X) R ∧
        ∀ x ∈ O, ∀ q, F₁.IsSmoothAt (fun _ => q) x := by
  choose m hm using fun x => exists_forall_eq_mul_mul_inv (hp x)
  have hp0 (x : X) : p x ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  let j := OpenPartialHomeomorph.ofSet O hO
  have hc : (trivial T).IsCovered F.toMetricBundle j m := by
    refine .of_forall fun x hx => ?_
    obtain ⟨A, hA, hxA, -, U, hU, -, hUp⟩ := (trivial T).exists_isConjugation_of_mem F (x := x)
      (j := .refl X) (mem_univ x) ⟨_, isLift_refl x⟩
      (.of_forall fun y q => MetricBundle.isSmoothAt_trivial.2 contMDiffAt_const) hp
      ((hO.eventually_mem hx).mono fun y hy => h y hy) univ
    refine ⟨U, ?_, (OpenPartialHomeomorph.refl X).restrOpen A hA, ⟨mem_univ x, hxA⟩, .rfl, hU⟩
    filter_upwards [hA.mem_nhds hxA] with y hy
    exact LinearIsometryEquiv.ext fun q =>
      (hUp y ⟨⟨mem_univ y, hy⟩, mem_univ y⟩ q).trans (hm y q).symm
  have hT : T.IsPositive T j := ((MetricBundle.AgreesAlong.refl F.toMetricBundle).of_eqOn
    (j' := j) (subset_univ _) fun _ _ => rfl).isPositive
  obtain ⟨F₁, R, hR, hF₁, h1⟩ := F.exists_withFibres (η := Unit) (Z := fun _ => X)
    (S := fun _ => T) (fun _ => trivial T) (c := fun _ => j) (m := fun _ => m) (fun _ => hT)
    (fun _ x a b => by simp [hm, mul_assoc, hp0]) (fun _ => hc) fun _ _ h => absurd rfl h
  exact ⟨F₁, R, hR, hF₁, fun x hx q => ((h1 ()).1.isCovered.isSmoothAt_comp_iff
    (f := fun _ => q) hx).1 (MetricBundle.isSmoothAt_trivial.2 contMDiffAt_const)⟩

/-- **Framed bundles with twisted fibres are isomorphic** near compact sets. -/
theorem exists_isCovered_of_isTwistedAt [T2Space X] {T T' : MetricFrame I X 3}
    (h : IsLocallyDouble I X) (hX : IsSharp I X)
    (hr : IsNonseparating (regular : Set (Cover I X))ᶜ) {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {O : Set X} (hO : IsOpen O) {p p' : X → ℍ[ℝ]}
    (hp : ∀ x, ‖p x‖ = 1) (hp' : ∀ x, ‖p' x‖ = 1)
    (hF : ∀ x ∈ O, (lift x : Cover I X) ∈ regular →
      (∀ q, F.IsSmoothAt (fun y => p y * q * (p y)⁻¹) x) ∧
        ∀ q, F'.IsSmoothAt (fun y => p' y * q * (p' y)⁻¹) x)
    (ht : ∀ x ∈ O, (lift x : Cover I X) ∉ regular → F.IsTwistedAt x ∧ F'.IsTwistedAt x)
    {K : Set X} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (A : Set X) (hA : IsOpen A) (m : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), K ⊆ A ∧
      (∀ x p q, m x (p * q) = m x p * m x q) ∧
        F.IsCovered F'.toMetricBundle (OpenPartialHomeomorph.ofSet A hA) m := by
  let V : Set X := {x | (lift x : Cover I X) ∈ regular}
  have hV : IsOpen V := Subtype.range_coe (s := V) ▸
    (RegularPart.isOpenEmbedding_val (I := I) (X := X)).isOpen_range
  have hVr : proj ⁻¹' V = (regular : Set (Cover I X)) := by
    ext y
    exact lift_mem_regular_iff
  obtain ⟨F₁, R, hR, hF₁, h1⟩ := F.exists_isSmoothAt_const (hO.inter hV) hp
    fun x hx => (hF x hx.1 hx.2).1
  have hp1 (s : Set X) : ContinuousOn (fun x => (p' x)⁻¹ * p' x) s :=
    continuousOn_const (c := 1) |>.congr fun x _ =>
      inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hp']))
  let j := (OpenPartialHomeomorph.refl X).restrOpen O hO
  have hg (x : X) (hx : x ∈ O) : ∃ (A : Set X) (hA : IsOpen A) (g : X → ℍ[ℝ]), x ∈ A ∧
      F₁.IsConjugation F' (j.restrOpen A hA) V g ∧
        ContinuousOn (fun y => (p' y)⁻¹ * g y) (A ∩ V) := by
    have hl : ∃ e, OrbifoldSpace.IsLift (I := I) (I' := I) j x e :=
      ⟨_, (isLift_refl x).restrOpen hO hx⟩
    by_cases hxr : (lift x : Cover I X) ∈ regular
    · have h2 := (hO.inter hV).eventually_mem ⟨hx, hxr⟩
      obtain ⟨A, hA, hxA, h3⟩ := F₁.exists_isConjugation_of_mem F' (j := j) ⟨mem_univ x, hx⟩ hl
        (h2.mono h1) hp' (h2.mono fun y hy => (hF y hy.1 hy.2).2) V
      exact ⟨A, hA, _, hxA, h3, hp1 _⟩
    · have h2 := hO.eventually_mem hx
      exact exists_isConjugation_near h hX F₁ F' hl (.of_forall fun y => lift_mem_regular_iff)
        (h2.mono fun y hy hyV => h1 y ⟨hy, hyV⟩) hp' (h2.mono fun y hy hyV => (hF y hy hyV).2)
        (hF₁.isTwistedAt (mem_univ x) (ht x hx hxr).1) (ht x hx hxr).2
  obtain ⟨A, hA, f, hKA, hAO, ⟨-, U, hU, hUm, -⟩, -⟩ := exists_isConjugation_of_forall h F₁ F'
    (j := j) (V := V) (hVr ▸ hr) hVr.subset (fun x hx => h1 x ⟨hx.1.2, hx.2⟩) (ι := Unit)
    (P := fun _ => univ) (fun _ => isOpen_univ) (p := fun _ => p')
    (fun _ x => norm_ne_zero_iff.1 (by simp [hp'])) (fun _ _ => hp1 _) hK
    (fun x hx => ⟨mem_univ x, hKO hx⟩) fun x hx => ⟨(), mem_univ x, hg x (hKO hx)⟩
  refine ⟨A, hA, fun x => (R x).symm.trans (U x), hKA, fun x a b => ?_,
    .of_forall fun x hx => ⟨_, .rfl, (OpenPartialHomeomorph.refl X).symm.trans (j.restrOpen A hA),
      ⟨mem_univ x, hAO hx, hx⟩, .rfl, hF₁.symm.trans hU⟩⟩
  have h2 : (R x).symm (a * b) = (R x).symm a * (R x).symm b := (R x).injective (by simp [hR])
  exact (congrArg (U x) h2).trans (hUm x _ _)

end QuaternionBundle

end FurtherProofs.Orbifold
