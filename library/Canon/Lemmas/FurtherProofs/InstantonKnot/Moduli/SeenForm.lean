/-
Forms that are given for some connections and see them on a compact set only can be integrated.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldForm

/-!
# Forms that see a part of the connections

A form that is given for some connections only, and that sees them on a compact set only, is
extended to all sections such that it still sees them on this set only.  So it can be integrated
over spaces of solutions.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSeenOn F 𝒟 K Ω`: for the connections in `𝒟` the
  form `Ω` sees the connections on the set `K` only.
* `FurtherProofs.InstantonKnot.QuaternionBundle.seenForm F 𝒟 K Ω`: its extension to all sections.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.seenForm_apply`: its values for the connections in
  `𝒟`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isIntegrand_seenForm`: it can be integrated.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.isSeenOn_surfaceForm`: the form of
  a surface sees the connections where its field of connections does.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.isSeenOn_curveForm`: so does the
  form of a curve.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

private theorem exists_apply_apply_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (f : V →ₗ[ℝ] W) : ∃ g : W →ₗ[ℝ] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨g', fun v => ?_⟩
  have h1 : g' (f v) = g (f.rangeRestrict v) := LinearMap.congr_fun hg' (f.rangeRestrict v)
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict v))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n k : ℕ} {T : MetricFrame I M n}

section

variable (F : QuaternionBundle T) (𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])) (K : Set M)
  (Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k)

/-- For the connections in `𝒟` the form `Ω` sees the connections and their variations on the set `K`
only. -/
def IsSeenOn : Prop :=
  ∀ ⦃A A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]⦄ ⦃a a' : Fin k → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]⦄,
    A ∈ 𝒟 → A' ∈ 𝒟 → (∀ i, F.IsConnection (a i)) → (∀ i, F.IsConnection (a' i)) → EqOn A A' K →
      (∀ i, EqOn (a i) (a' i) K) → Ω A a = Ω A' a'

/-- The smooth one-forms with imaginary values are given, linearly, by their restrictions to `K`, up
to their values outside of `K`. -/
private theorem exists_part : ∃ L : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ]
    M → PiLp 2 fun _ : Fin n => ℍ[ℝ], (∀ b, F.IsConnection (L b)) ∧
      (∀ b, F.IsConnection b → EqOn (L b) b K) ∧ ∀ b b', EqOn b b' K → L b = L b' := by
  let ρ := LinearMap.funLeft ℝ (PiLp 2 fun _ : Fin n => ℍ[ℝ]) ((↑) : K → M)
  obtain ⟨g, hg⟩ := exists_apply_apply_eq (ρ ∘ₗ F.smoothPart)
  refine ⟨F.smoothPart ∘ₗ g ∘ₗ ρ, fun b => isConnection_smoothPart _, fun b hb x hx => ?_,
    fun b b' h => congrArg (F.smoothPart ∘ₗ g) (domRestrict_eq_domRestrict_iff.2 h)⟩
  have h := hg b
  rw [LinearMap.comp_apply, LinearMap.comp_apply, smoothPart_apply hb] at h
  exact congrFun h ⟨x, hx⟩

/-- The form `Ω`, which sees the connections in `𝒟` on the set `K` only, for all sections. -/
def seenForm : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k := fun A =>
  (Ω (invFunOn K.domRestrict 𝒟 (K.domRestrict A))).compLinearMap (F.exists_part K).choose

theorem seesOnly_seenForm : (F.seenForm 𝒟 K Ω).SeesOnly K := fun _ _ _ _ hA ha =>
  congrArg₂ (fun B b => Ω (invFunOn K.domRestrict 𝒟 B) b) (domRestrict_eq_domRestrict_iff.2 hA)
    (funext fun i => (F.exists_part K).choose_spec.2.2 _ _ (ha i))

end

variable {F : QuaternionBundle T} {𝒟 S : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {K : Set M}
  {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
  {Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)}

private theorem seenForm_eq (h : F.IsSeenOn 𝒟 K Ω) {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : A ∈ 𝒟) {a b : Fin k → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : ∀ i, F.IsConnection (b i))
    (hab : ∀ i, EqOn ((F.exists_part K).choose (a i)) (b i) K) : F.seenForm 𝒟 K Ω A a = Ω A b :=
  have h1 : ∃ B ∈ 𝒟, K.domRestrict B = K.domRestrict A := ⟨A, hA, rfl⟩
  h (invFunOn_mem h1) hA (fun _ => (F.exists_part K).choose_spec.1 _) hb
    (domRestrict_eq_domRestrict_iff.1 (invFunOn_eq h1)) hab

/-- The values of the extended form for connections in `𝒟`. -/
theorem seenForm_apply (h : F.IsSeenOn 𝒟 K Ω) {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : A ∈ 𝒟)
    {a : Fin k → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : ∀ i, F.IsConnection (a i)) :
    F.seenForm 𝒟 K Ω A a = Ω A a :=
  seenForm_eq h hA ha fun i => (F.exists_part K).choose_spec.2.1 _ (ha i)

/-- The extended form is basic. -/
theorem IsBasic.seenForm [BoundarylessManifold I M] [T2Space M] (hb : F.IsBasic 𝒟 Ω)
    (h : F.IsSeenOn 𝒟 K Ω) (h𝒟 : ∀ A ∈ 𝒟, ∀ u ∈ F.gaugeGroup, F.gaugeTransform u A ∈ 𝒟) :
    F.IsBasic 𝒟 (F.seenForm 𝒟 K Ω) where
  apply_gaugeTransform {A u a} hA hA' hu ha := by
    rw [seenForm_apply h (h𝒟 A hA u hu) fun i => (ha i).conjForm hu, seenForm_apply h hA ha]
    exact hb.apply_gaugeTransform hA hA' hu ha
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := by
    classical
    have hL := (F.exists_part K).choose_spec
    have h1 := ha ▸ isConnection_covForm hA' hξ hξ'
    refine (seenForm_eq (b := update (fun j => (F.exists_part K).choose (a j)) i (a i)) h hA
      (fun j => ?_) fun j => ?_).trans (hb.apply_eq_zero hA hA' hξ hξ' ((update_self ..).trans ha))
    all_goals obtain rfl | hj := eq_or_ne j i
    · rwa [update_self]
    · rw [update_of_ne hj]
      exact hL.1 _
    · rw [update_self]
      exact hL.2.1 _ h1
    · rw [update_of_ne hj]
      exact eqOn_refl _ _

/-- **Forms that see the connections on a compact set only** can be integrated. -/
theorem isIntegrand_seenForm [BoundarylessManifold I M] [T2Space M] (hK : IsCompact K)
    (h𝒟 : ∀ A ∈ 𝒟, F.IsConnection A ∧ ∀ u ∈ F.gaugeGroup, F.gaugeTransform u A ∈ 𝒟)
    (h : F.forms.IsExtDeriv 𝒟 Ω Ω') (hb : F.IsBasic 𝒟 Ω) (hb' : F.IsBasic 𝒟 Ω')
    (hΩ : F.IsSeenOn 𝒟 K Ω) (hΩ' : F.IsSeenOn 𝒟 K Ω') (hS : ∀ A ∈ S, F.IsNeighbourhood 𝒟 A) :
    F.IsIntegrand S (F.seenForm 𝒟 K Ω) (F.seenForm 𝒟 K Ω') := by
  have h1 {j : ℕ} {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) j} (hΩ : F.IsSeenOn 𝒟 K Ω)
      {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
      (hB' : MapsTo B U 𝒟) {p : P} (hp : p ∈ U) :
      (F.seenForm 𝒟 K Ω).pullback B p = Ω.pullback B p :=
    ContinuousAlternatingMap.ext fun v => seenForm_apply hΩ (hB' hp) fun i =>
      isConnection_fderiv hU hB (fun _ hq => (h𝒟 _ (hB' hq)).1.2) hp (v i)
  refine ⟨⟨𝒟, ⟨fun hU hB hB' => (h.contDiffOn hU hB hB').congr fun p hp => h1 hΩ hU hB hB' hp,
    fun {P _ _ _ U B} hU hB hB' p hp => ?_⟩, hb.seenForm hΩ fun A hA => (h𝒟 A hA).2,
      hb'.seenForm hΩ' fun A hA => (h𝒟 A hA).2, hS⟩, K, hK, F.seesOnly_seenForm 𝒟 K Ω,
        F.seesOnly_seenForm 𝒟 K Ω'⟩
  have h2 : (F.seenForm 𝒟 K Ω).pullback B =ᶠ[𝓝 p] Ω.pullback B :=
    Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => h1 hΩ hU hB hB' hq
  rw [h2.extDeriv_eq, h.extDeriv_eq hU hB hB' p hp, h1 hΩ' hU hB hB' hp]

namespace ConnectionField

variable {O : Set M} {θ : F.ConnectionField 𝒟 O} {A A' b b' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {x : M}

/-- The horizontal part at a point depends only on the part of the connection which is seen. -/
theorem horizontal_congr (hO : IsOpen O) (hθ : θ.SeesOnly K) (hA : A ∈ 𝒟) (hA' : A' ∈ 𝒟)
    (hb : F.IsConnection b) (hb' : F.IsConnection b') (hAA' : EqOn A A' K) (hbb' : EqOn b b' K)
    (hx : x ∈ O) (hxK : x ∈ K) : θ.horizontal A x b = θ.horizontal A' x b' := by
  have h : (fun y => (θ.toFun y).form A b) =ᶠ[𝓝 x] fun y => (θ.toFun y).form A' b' :=
    Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy =>
      (θ.toFun y).form_congr (hAA'.mono (hθ y hy)) (hbb'.mono (hθ y hy))
  rw [θ.horizontal_apply hA hx hb, θ.horizontal_apply hA' hx hb', hbb' hxK]
  refine congrArg (b' x - ·) (PiLp.ext fun i => ?_)
  rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq h, h.eq_of_nhds,
    hAA' hxK]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}

/-- **The form of a surface** sees the connections where its field of connections does. -/
theorem isSeenOn_surfaceForm (hO : IsOpen O) (hθ : θ.SeesOnly K) (hβO : tsupport β ⊆ O)
    (hβK : tsupport β ⊆ interior K) : F.IsSeenOn 𝒟 K (θ.surfaceForm β) := by
  intro A A' a a' hA hA' ha ha' hAA' haa'
  refine congrArg (linearIntegral _) (funext fun x => ?_)
  by_cases hx : β x = 0
  · simp [hx, alternate_apply]
  have hxO := hβO (subset_tsupport β hx)
  have hxK := hβK (subset_tsupport β hx)
  have h1 := (θ.toFun x).curvature_congr (hAA'.mono (hθ x hxO)) fun i => (haa' i).mono (hθ x hxO)
  have h2 (i) := horizontal_congr hO hθ hA hA' (ha i) (ha' i) hAA' (haa' i) hxO
    (interior_subset hxK)
  have h3 := curvature_congr (F := F) (hAA'.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hxK))
  refine (AlternatingMap.sub_apply ..).trans (Eq.trans ?_ (AlternatingMap.sub_apply ..).symm)
  simp only [LinearMap.compAlternatingMap_apply, alternate_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply, h1, h2, h3]

/-- **The form of a curve** sees the connections where its field of connections does. -/
theorem isSeenOn_curveForm (hO : IsOpen O) (hθ : θ.SeesOnly K) {γ : M → PiLp 2 fun _ : Fin n => ℝ}
    (hγO : tsupport γ ⊆ O) (hγK : tsupport γ ⊆ K) : F.IsSeenOn 𝒟 K (θ.curveForm γ) := by
  intro A A' a a' hA hA' ha ha' hAA' haa'
  refine curveForm_congr fun x hx i j k l => ?_
  have h := hθ x (hγO hx)
  rw [horizontal_congr hO hθ hA hA' (ha k) (ha' k) hAA' (haa' k) (hγO hx) (hγK hx),
    (θ.toFun x).curvature_congr (b' := ![a' i, a' j]) (hAA'.mono h)
      (Fin.forall_fin_two.2 ⟨(haa' i).mono h, (haa' j).mono h⟩)]

end ConnectionField

end FurtherProofs.InstantonKnot.QuaternionBundle
