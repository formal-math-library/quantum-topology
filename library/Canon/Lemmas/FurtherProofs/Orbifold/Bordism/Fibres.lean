/-
Other identifications of the fibres of a bundle over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableMap

/-!
# Identifications of fibres

An isomorphism of bundles over a partial homeomorphism of orbifolds may be changed at the singular
points in such a way that it is measurable.  So the fibres of a bundle can be identified anew by
means of such isomorphisms over disjoint open parts.

## Main definitions

* `FurtherProofs.Orbifold.EqOnRegular I f g s`: functions which agree at the regular points.
* `FurtherProofs.Orbifold.QuaternionBundle.withFibres`: other identifications of the fibres.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.exists_measurable_fibre`: the choice.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_withFibres`: the new identifications.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I X n}

/-- The functions `f` and `g` agree at the regular points of `s`. -/
def EqOnRegular (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {α : Type*} (f g : X → α) (s : Set X) : Prop :=
  ∀ z ∈ (regular : Set (Cover I X)), proj z ∈ s → f (proj z) = g (proj z)

/-- **Measurable isomorphisms of fibres.**  An isomorphism of bundles over a partial homeomorphism
may be changed at the singular points such that it is measurable. -/
theorem MetricBundle.IsCovered.exists_measurable_fibre {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    {j : OpenPartialHomeomorph X' X} {U : X' → V ≃ₗᵢ[ℝ] V} (h : F'.IsCovered F j U) :
    ∃ R : X → V ≃ₗᵢ[ℝ] V, (∀ p, @Measurable X V (borel X) (borel V) fun y => R y p) ∧
      F'.IsCovered F j (fun x => R (j x)) ∧ EqOnRegular I' (fun x => R (j x)) U j.source := by
  classical
  obtain h0 | h0 := j.source.eq_empty_or_nonempty
  · exact ⟨fun _ => .refl ℝ V, fun _ => @measurable_const _ _ (borel V) (borel X) _,
      fun x hx => absurd hx (h0 ▸ notMem_empty x), fun z _ hz => absurd hz (h0 ▸ notMem_empty _)⟩
  choose d W hd using fun x : j.source => h x x.2
  borelize X V
  obtain ⟨f, k, b, hk, hb, hz⟩ := exists_measurable_lift h0 fun x => (hd x).toIsLift
  choose w hw hw' using fun n => InstantonKnot.MetricBundle.measurable_of_isCovered
    (hd (f n)).isCovered
  let R (y : X) : V ≃ₗᵢ[ℝ] V :=
    if y ∈ j.target then W (f (k y)) ((d (f (k y))).symm (b y)) else .refl ℝ V
  have hR {x : X'} (hx : x ∈ j.source) {z : Cover I' X'} (hz : z ∈ (d (f (k (j x)))).source)
      (hdz : d (f (k (j x))) z = b (j x)) : R (j x) = W (f (k (j x))) z := by
    simp only [R, if_pos (j.map_source hx), ← hdz, (d (f (k (j x)))).left_inv hz]
  have hRU : EqOnRegular I' (fun x => R (j x)) U j.source := fun z hr hx => by
    obtain ⟨y, hy, hyz, hdy⟩ := hz _ hx
    have h1 : y ∈ regular := by rwa [← lift_mem_regular_iff, hyz, lift_mem_regular_iff]
    exact (hR hx hy hdy).trans (((hd _).apply_eq hy (.inr h1)).trans (congrArg U hyz))
  refine ⟨R, fun p => ?_, fun x hx => ?_, hRU⟩
  · have h1 : (fun y => R y p) = fun y => if y ∈ j.target then w (k y) p (b y) else p :=
        funext fun y => by
      by_cases hy : y ∈ j.target
      · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
        obtain ⟨z, hz, -, hdz⟩ := hz x hx
        rw [if_pos hy, hw' _ _ _ (hdz ▸ (d _).map_source hz), hR hx hz hdz, ← hdz,
          (d _).left_inv hz]
      · simp only [R, if_neg hy]
        rfl
    rw [h1]
    refine Measurable.ite j.open_target.measurableSet ?_ measurable_const
    refine (measurable_from_prod_countable_right (f := fun z : ℕ × Cover I X => w z.1 p z.2)
      fun n => ?_).comp (hk.prodMk hb)
    have h2 := hw n p
    rwa [← BorelSpace.measurable_eq] at h2
  · obtain ⟨z, hz, rfl, hdz⟩ := hz x hx
    obtain ⟨e, W₁, he, -⟩ := (hd _).exists_isCoveredLift hz (U₁ := fun x => R (j x)) hRU
      (hR hx hz hdz)
    exact ⟨e, W₁, he⟩

/-- The same bundle with other identifications of the fibres. -/
def QuaternionBundle.withFibres (F : QuaternionBundle T) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (hU : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
      F.cover.turn k y ((U (proj y)).symm p))
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) : QuaternionBundle T where
  cover := (F.onCover.withFibres (U ∘ proj) hU fun y => hmul (proj y)).toMetricBundle
  turn_carry {m k y} h hk := by
    show (U (proj (move m y))).symm.trans (F.cover.turn (T.carry m k) (move m y)) =
      (U (proj y)).symm.trans (F.cover.turn k y)
    rw [F.turn_carry h hk, proj_move m h.1]
  form_carry := F.form_carry
  turn_mul := (F.onCover.withFibres (U ∘ proj) hU fun y => hmul (proj y)).turn_mul
  form_mul := F.form_mul

/-- **Other identifications of the fibres** by means of isomorphisms over disjoint parts.  From then
on the sections are the same there. -/
theorem QuaternionBundle.exists_withFibres [I'.Boundaryless] (F : QuaternionBundle T) {η : Type}
    [Countable η] {Z : η → Type*} [∀ k, TopologicalSpace (Z k)] [∀ k, OrbifoldSpace I' (Z k)]
    {S : ∀ k, MetricFrame I' (Z k) n} (G : ∀ k, QuaternionBundle (S k))
    {c : ∀ k, OpenPartialHomeomorph (Z k) X} {m : ∀ k, Z k → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hp : ∀ k, (S k).IsPositive T (c k)) (hm : ∀ k x p q, m k x (p * q) = m k x p * m k x q)
    (hc : ∀ k, (G k).IsCovered F.toMetricBundle (c k) (m k))
    (hd : Pairwise (onFun Disjoint fun k => (c k).target)) :
    ∃ (F₁ : QuaternionBundle T) (R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x p q, R x (p * q) = R x p * R x q) ∧ F₁.IsCovered F.toMetricBundle (.refl X) R ∧
        ∀ k, (G k).AgreesAlong F₁.toMetricBundle (c k) ∧
          EqOnRegular I' (fun x => R (c k x)) (m k) (c k).source := by
  classical
  choose R₀ hR₀ hcR hRm using fun k => (hc k).exists_measurable_fibre
  let R (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if h : ∃ k, x ∈ (c k).target then R₀ h.choose x else .refl ℝ ℍ[ℝ]
  have hR {k : η} {x : X} (hx : x ∈ (c k).target) : R x = R₀ k x := by
    have h : ∃ k, x ∈ (c k).target := ⟨k, hx⟩
    have h2 : h.choose = k := by
      by_contra h2
      exact disjoint_left.1 (hd h2) h.choose_spec hx
    simp only [R, dif_pos h, h2]
  have hR' {x : X} (hx : ¬∃ k, x ∈ (c k).target) : R x = .refl ℝ _ := dif_neg hx
  have hmul (x : X) (p q : ℍ[ℝ]) : R x (p * q) = R x p * R x q := by
    by_cases hx : ∃ k, x ∈ (c k).target
    · obtain ⟨k, hk⟩ := hx
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (c k).source, c k y = x :=
        ⟨(c k).symm x, (c k).map_target hk, (c k).right_inv hk⟩
      obtain ⟨e, W, he⟩ := hcR k y hy
      have h2 := he.apply_eq he.lift_mem_source (mem_insert _ _)
      rw [proj_lift] at h2
      rw [hR hk, ← h2]
      refine map_mul_of_isCoveredLift he (fun z hz hr p q => ?_) he.lift_mem_source p q
      have h3 : R₀ k (c k (proj z)) = m k (proj z) := hRm k z hr (he.proj_mem_source hz)
      rw [h3, hm]
    · rw [hR' hx]
      rfl
  have hRme (p : ℍ[ℝ]) : @Measurable X ℍ[ℝ] (borel X) (borel ℍ[ℝ]) fun y => R y p := by
    borelize X ℍ[ℝ]
    refine InstantonKnot.measurable_of_forall_restrict (s := fun k : Option η =>
      k.elim (⋃ k, (c k).target)ᶜ fun k => (c k).target) ?_ (fun x => ?_) ?_
    · rintro (_ | k)
      · exact (isOpen_iUnion fun k => (c k).open_target).measurableSet.compl
      · exact (c k).open_target.measurableSet
    · by_cases hx : ∃ k, x ∈ (c k).target
      · exact hx.imp' some fun _ => id
      · exact ⟨none, fun h => hx (mem_iUnion.1 h)⟩
    · rintro (_ | k)
      · have h2 : (fun x : ↥(⋃ k, (c k).target)ᶜ => R x p) = fun _ => p := funext fun x => by
          rw [hR' fun h => x.2 (mem_iUnion.2 h)]
          rfl
        exact h2 ▸ measurable_const
      · have h2 : (fun x : (c k).target => R x p) = fun x : (c k).target => R₀ k x p :=
          funext fun x => by rw [hR x.2]
        exact h2 ▸ (hR₀ k p).comp measurable_subtype_coe
  have hs (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hRme p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  have hmul' (y : X) (p q : ℍ[ℝ]) : (R y).symm (p * q) = (R y).symm p * (R y).symm q :=
    (R y).injective (by simp [hmul])
  refine ⟨F.withFibres (fun y => (R y).symm) hs hmul', R, hmul, fun x _ => ?_,
    fun k => ⟨⟨hp k, fun x hx => ?_⟩, fun z hz hx => ?_⟩⟩
  · refine ⟨_, R ∘ proj, isLift_refl x, fun k l y _ hk hl => ?_, fun _ _ => rfl⟩
    refine (F.cover.contMDiffAt_change hk hl).congr_of_eventuallyEq (.of_forall fun z => ?_)
    refine ContinuousLinearMap.ext fun p => ?_
    show F.cover.turn k z (R (proj z) ((R (proj z)).symm ((F.cover.turn l z).symm p))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  · obtain ⟨e, W, he⟩ := hcR k x hx
    refine ⟨e, fun y => (W y).trans (R (proj (e y))).symm, he.toIsLift, fun a l y hy ha hl => ?_,
      fun {y} hy hy' => ?_⟩
    · refine (he.isCovered a l y hy ha hl).congr_of_eventuallyEq (.of_forall fun z => ?_)
      refine ContinuousLinearMap.ext fun p => ?_
      show F.cover.turn a (e z) (R (proj (e z)) ((R (proj (e z))).symm
        (W z (((G k).cover.turn l z).symm p)))) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    · rw [he.apply_eq hy hy', he.proj_apply hy, hR ((c k).map_source (he.proj_mem_source hy))]
      exact LinearIsometryEquiv.self_trans_symm _
  · exact (hR ((c k).map_source hx)).trans (hRm k z hz hx)

end FurtherProofs.Orbifold
