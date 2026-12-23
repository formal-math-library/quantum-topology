/-
Isomorphisms of bundles over orbifolds from local ones which fit to given quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueConjugations

/-!
# Local isomorphisms which fit to given quaternions

Over open sets let unit quaternions be given such that their ratios are continuous off a set which
does not separate.  If the local isomorphisms of two bundles of quaternion algebras are conjugations
by unit quaternions which fit to these, then they glue to an isomorphism which fits as well.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsConjugation.trans`: composites.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConjugation.exists_agreesAlong`: an isomorphism over
  an open set becomes the identity if the fibres of the first bundle are identified anew.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation_of_forall`: the isomorphism.
-/

open scoped Manifold Topology Quaternion
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X'']

namespace IsConjugation

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {j : OpenPartialHomeomorph X X'} {V : Set X} {g : X → ℍ[ℝ]}

theorem ne_zero (h : F.IsConjugation F' j V g) (x : X) : g x ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [h.norm_eq_one])

/-- Part of a conjugation. -/
theorem of_eqOn (h : F.IsConjugation F' j V g) {i : OpenPartialHomeomorph X X'}
    (hi : i.source ⊆ j.source) (hij : EqOn i j i.source) : F.IsConjugation F' i V g := by
  obtain ⟨U, hU, hmul, hUg⟩ := h.exists_isCovered
  refine ⟨h.norm_eq_one, U, .of_forall fun x hx => ⟨U, .rfl, j, hi hx, ?_, hU⟩, hmul,
    fun x hx => hUg x ⟨hi hx.1, hx.2⟩⟩
  filter_upwards [i.open_source.mem_nhds hx] with y hy using (hij hy).symm

/-- Conjugations compose. -/
theorem trans (h : F.IsConjugation F' j V g) {i : OpenPartialHomeomorph X' X''} {V' : Set X'}
    {g' : X' → ℍ[ℝ]} (h' : F'.IsConjugation F'' i V' g') (hV : MapsTo j (j.source ∩ V) V') :
    F.IsConjugation F'' (j.trans i) V fun x => g' (j x) * g x := by
  obtain ⟨U, hU, hmul, hUg⟩ := h.exists_isCovered
  obtain ⟨U', hU', hmul', hUg'⟩ := h'.exists_isCovered
  refine ⟨fun x => by rw [norm_mul, h.norm_eq_one, h'.norm_eq_one, one_mul], _, hU.trans hU',
    fun x p q => (congrArg (U' (j x)) (hmul x p q)).trans (hmul' _ _ _), fun x hx q => ?_⟩
  have h1 : U' (j x) (U x q) = g' (j x) * U x q * (g' (j x))⁻¹ :=
    hUg' _ ⟨hx.1.2, hV ⟨hx.1.1, hx.2⟩⟩ _
  refine h1.trans ?_
  rw [hUg _ ⟨hx.1.1, hx.2⟩, mul_inv_rev]
  simp only [mul_assoc]

/-- The second bundle may be replaced by one which agrees with it. -/
theorem trans_agreesAlong (h : F.IsConjugation F' j V g) {i : OpenPartialHomeomorph X' X''}
    (h' : F'.AgreesAlong F''.toMetricBundle i) : F.IsConjugation F'' (j.trans i) V g := by
  obtain ⟨U, hU, hmul, hUg⟩ := h.exists_isCovered
  exact ⟨h.norm_eq_one, _, hU.trans h'.isCovered, hmul, fun x hx => hUg x ⟨hx.1.1, hx.2⟩⟩

/-- **Other identifications of the fibres** of the first bundle such that it agrees with the second
one over an open set. -/
theorem exists_agreesAlong [I.Boundaryless] {F₂ : QuaternionBundle T} {O : Set X} {hO : IsOpen O}
    (h : F.IsConjugation F₂ (OpenPartialHomeomorph.ofSet O hO) V g)
    (hV : proj ⁻¹' V ⊆ (regular : Set (Cover I X))) :
    ∃ (F₁ : QuaternionBundle T) (f : X → ℍ[ℝ]), F.IsConjugation F₁ (.refl X) V f ∧
      F₂.AgreesAlong F₁.toMetricBundle (OpenPartialHomeomorph.ofSet O hO) ∧ EqOn f g (O ∩ V) := by
  classical
  obtain ⟨U, hU, hmul, hUg⟩ := h.exists_isCovered
  have hp : T.IsPositive T (OpenPartialHomeomorph.ofSet O hO) :=
    ((MetricBundle.AgreesAlong.refl F.toMetricBundle).of_eqOn
      (j' := OpenPartialHomeomorph.ofSet O hO) (subset_univ _) fun _ _ => rfl).isPositive
  obtain ⟨F₁, R, hR, hF₁, h1⟩ := F.exists_withFibres (η := Unit) (Z := fun _ => X)
    (S := fun _ => T) (fun _ => F₂) (c := fun _ => OpenPartialHomeomorph.ofSet O hO)
    (m := fun _ x => (U x).symm) (fun _ => hp)
    (fun _ x p q => (U x).injective (by simp [hmul])) (fun _ => hU.symm)
    fun _ _ h => absurd rfl h
  obtain ⟨h2, h3⟩ := h1 ()
  have hc (x : X) : ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ p, (R x).symm p = q * p * q⁻¹ := by
    obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
      (τ := fun _ => (R x).symm) (fun _ p q => (R x).injective (by simp [hR]))
      fun p => contDiffOn_const
    exact ⟨u 0, hu 0 (mem_univ _)⟩
  choose f hf1 hf using hc
  refine ⟨F₁, fun x => if x ∈ O ∩ V then g x else f x, ⟨fun x => ?_, _, hF₁.symm,
    fun x p q => (R x).injective (by simp [hR]), fun x hx q => ?_⟩, h2, fun x hx => if_pos hx⟩
  · split_ifs
    exacts [h.norm_eq_one x, hf1 x]
  · by_cases hxO : x ∈ O
    · have h4 : R x = (U x).symm := h3.apply hxO (hV (by rw [mem_preimage, proj_lift]; exact hx.2))
      rw [if_pos ⟨hxO, hx.2⟩, ← hUg x ⟨hxO, hx.2⟩]
      exact congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L.symm q) h4
    · rw [if_neg fun h => hxO h.1]
      exact hf x q

end IsConjugation

variable [I.Boundaryless] [T2Space X] {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3}

/-- **Local isomorphisms glue**, if they are conjugations by unit quaternions which fit to given
ones. -/
theorem exists_isConjugation_of_forall (h : IsLocallyDouble I X) (F : QuaternionBundle T)
    (F' : QuaternionBundle T') {j : OpenPartialHomeomorph X X'} {V : Set X}
    (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X)))
    (hF : ∀ x ∈ j.source ∩ V, ∀ q, F.IsSmoothAt (fun _ => q) x) {ι : Type*} {P : ι → Set X}
    (hP : ∀ k, IsOpen (P k)) {p : ι → X → ℍ[ℝ]} (hp0 : ∀ k x, p k x ≠ 0)
    (hp : ∀ k l, ContinuousOn (fun x => (p k x)⁻¹ * p l x) (P k ∩ P l ∩ V)) {K : Set X}
    (hK : IsCompact K) (hKj : K ⊆ j.source) (hg : ∀ x ∈ K, ∃ k, x ∈ P k ∧ ∃ (A : Set X)
      (hA : IsOpen A) (g : X → ℍ[ℝ]), x ∈ A ∧ F.IsConjugation F' (j.restrOpen A hA) V g ∧
        ContinuousOn (fun y => (p k y)⁻¹ * g y) (A ∩ V)) :
    ∃ (O : Set X) (hO : IsOpen O) (f : X → ℍ[ℝ]), K ⊆ O ∧ O ⊆ j.source ∧
      F.IsConjugation F' (j.restrOpen O hO) V f ∧
      ∀ k, ContinuousOn (fun x => (p k x)⁻¹ * f x) (P k ∩ O ∩ V) := by
  choose k hxk A hA g hxA hgc hgp using fun x : K => hg x x.2
  have hA' (x : K) : IsOpen (j.source ∩ (A x ∩ P (k x))) :=
    j.open_source.inter ((hA x).inter (hP _))
  have hg0 (x : K) (y : X) : g x y ≠ 0 := (hgc x).ne_zero y
  have hi {s : Set X} {u v w : X → ℍ[ℝ]} (hu : ∀ y, u y ≠ 0)
      (h1 : ContinuousOn (fun y => (u y)⁻¹ * v y) s) (h2 : ContinuousOn (fun y => (v y)⁻¹ * w y) s)
      (hv : ∀ y, v y ≠ 0) : ContinuousOn (fun y => (u y)⁻¹ * w y) s :=
    (h1.mul h2).congr fun y _ => by simp [mul_assoc, hv y]
  have hs {s : Set X} {u v : X → ℍ[ℝ]} (hu : ∀ y, u y ≠ 0) (hv : ∀ y, v y ≠ 0)
      (h1 : ContinuousOn (fun y => (u y)⁻¹ * v y) s) : ContinuousOn (fun y => (v y)⁻¹ * u y) s :=
    (h1.inv₀ fun y _ => mul_ne_zero (inv_ne_zero (hu y)) (hv y)).congr fun y _ => by simp
  obtain ⟨O, hO, f, hKO, hOA, hf, hfg⟩ := exists_isConjugation h F F' (j := j) hV hVr hF
    (hA := hA') (g := g) (fun x => inter_subset_left) (fun x => (hgc x).of_eqOn
      (fun y hy => ⟨hy.1, hy.2.2.1⟩) fun _ _ => rfl)
    (fun x y => hi (hg0 x) (hs (hp0 _) (hg0 x) ((hgp x).mono fun z hz => ⟨hz.1.1.2.1, hz.2⟩))
      (hi (hp0 _) ((hp (k x) (k y)).mono fun z hz => ⟨⟨hz.1.1.2.2, hz.1.2.2.2⟩, hz.2⟩)
        ((hgp y).mono fun z hz => ⟨hz.1.2.2.1, hz.2⟩) (hp0 _)) (hp0 _)) hK
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hKj hx, hxA _, hxk _⟩
  refine ⟨O, hO, f, hKO, fun x hx => ?_, hf, fun l x hx => ?_⟩
  · obtain ⟨y, hy⟩ := mem_iUnion.1 (hOA hx)
    exact hy.1
  · obtain ⟨y, hy⟩ := mem_iUnion.1 (hOA hx.1.2)
    have h1 : ContinuousOn (fun x => (p l x)⁻¹ * f x)
        ((j.source ∩ (A y ∩ P (k y))) ∩ (P l ∩ O ∩ V)) :=
      hi (hp0 l) ((hp l (k y)).mono fun z hz => ⟨⟨hz.2.1.1, hz.1.2.2⟩, hz.2.2⟩)
        (hi (hp0 _) ((hgp y).mono fun z hz => ⟨hz.1.2.1, hz.2.2⟩)
          ((hfg y).mono fun z hz => ⟨⟨hz.1, hz.2.1.2⟩, hz.2.2⟩) (hg0 y)) (hp0 _)
    exact (h1 x ⟨hy, hx⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds ((hA' y).mem_nhds hy)) self_mem_nhdsWithin)

end FurtherProofs.Orbifold.QuaternionBundle
