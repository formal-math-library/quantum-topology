/-
The connection between the base points over a family of cobordisms, over an orbifold.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedFields
import Canon.Lemmas.FurtherProofs.SingularCobordism.FamilySolutions

/-!
# The connection between the base points over a family

At each parameter of a family of cobordisms of links connections of the two ends are joined by a
connection over the cobordism.  Over the orbifold of the cobordism this is a bounded connection with
the given limits.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.hasLimits_of_readPath`: connections which are constant far
  out on the two ends.
* `FurtherProofs.Orbifold.IsCobordism.exists_isField_reference`: **the connection.**
-/

open scoped Manifold Quaternion Topology
open Set SingularInstanton Filter
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (Cover continuous_proj lift proj proj_lift)
open QuaternionBundle.Cobordism (bothForms)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)}
  [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)]
  {Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ β₁ β₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {c₁ c₀ s₁ s₀ : ℝ} {B : PairPath} {b : X → FormSpace}

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The value of a form at a point depends on the time of this point alone. -/
private theorem readPath_congr {u v : PairPath} {x : X} (e : u (r x).1 = v (r x).1) :
    readPath R r u x = readPath R r v x := by
  have h1 (ν : Fin 4) : component u ν (r x).1 (r x).2 = component v ν (r x).1 (r x).2 :=
    ν.cases (congrArg (fun w : Pair => w.1 (r x).2) e)
      fun a => congrArg (fun w : Pair => w.2 a (r x).2) e
  simp only [readPath, h1]

/-- **Connections which are constant far out on the two ends** are bounded and have limits. -/
theorem IsCobordism.hasLimits_of_readPath (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hc : c₁ ≤ c₀) (hk₁ : QuaternionBundle.Ends.IsReadAt Z (.inl 0) V R r V₁ R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt Z (.inr 0) V R r V₀ R₀ r₀ c₀)
    (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁) (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀)
    (hb : F.IsConnection b) (hB : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r (B - A₀) x)
    (hB₁ : ∀ t < s₁, B t = A₀ t + (0, β₁ - M₁)) (hB₀ : ∀ t > s₀, B t = A₀ t + (0, β₀ - M₀)) :
    F.theory.IsField b ∧ QuaternionBundle.Ends.HasLimits Z
      (bothForms (toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
        (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))) b := by
  obtain ⟨a, ⟨ha, C, hC⟩, har, ha₁, ha₀⟩ := h.exists_isField_between h₁ h₀ hc hk₁ hk₀ hβ₁ hβ₀
    (B := fun t => A₀ t + (0, Real.smoothTransition (c₁ - t) • (β₁ - M₁) +
      Real.smoothTransition (t - c₀) • (β₀ - M₀))) fun t => rfl
  have hτ : Continuous fun x => (r x).1 := continuous_fst.comp h.continuous
  -- smooth connections are determined by their values over the complement
  have key {x : X} {U : Set ℝ} (hU : IsOpen U) (hx : (r x).1 ∈ U)
      (e : ∀ t ∈ U, B t = A₀ t + (0, Real.smoothTransition (c₁ - t) • (β₁ - M₁) +
        Real.smoothTransition (t - c₀) • (β₀ - M₀))) : b x = a x := by
    have h1 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_dense (F := F.onCover.forms)
      (s := b ∘ proj) (t := a ∘ proj) (x := lift x) (hb.1.isSmoothAt x) (ha.1.isSmoothAt x)
      h.dense (by
        have h2 := (continuous_proj (I := I) (X := X)).continuousAt (x := lift x)
        rw [ContinuousAt, proj_lift] at h2
        filter_upwards [h2.eventually ((hU.preimage hτ).mem_nhds hx)] with y hy hyV
        refine (hB _ hyV).trans ((readPath_congr ?_).trans (har _ hyV).symm)
        rw [Pi.sub_apply, Pi.sub_apply, e _ hy])
    rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h1
  have e₁ {x : X} (hx : (r x).1 < min s₁ (c₁ - 1)) : b x = a x := by
    refine key isOpen_Iio hx fun t ht => ?_
    obtain ⟨ht₁, ht₂⟩ := lt_min_iff.1 (mem_Iio.1 ht)
    rw [hB₁ t ht₁, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), one_smul, zero_smul, add_zero]
  have e₀ {x : X} (hx : max s₀ (c₀ + 1) < (r x).1) : b x = a x := by
    refine key isOpen_Ioi hx fun t ht => ?_
    obtain ⟨ht₁, ht₂⟩ := max_lt_iff.1 (mem_Ioi.1 ht)
    rw [hB₀ t ht₁, Real.smoothTransition.one_of_one_le (show 1 ≤ t - c₀ by linarith),
      Real.smoothTransition.zero_of_nonpos (show c₁ - t ≤ 0 by linarith), one_smul, zero_smul,
      zero_add]
  -- far out
  obtain ⟨L, hL₀, hL₁, hL₂⟩ : ∃ L : ℝ, 1 ≤ L ∧ c₁ - L ≤ min s₁ (c₁ - 1) ∧
      max s₀ (c₀ + 1) ≤ c₀ + L :=
    ⟨max 1 (max (c₁ - min s₁ (c₁ - 1)) (max s₀ (c₀ + 1) - c₀)), le_max_left _ _, by
      have := (le_max_left (c₁ - min s₁ (c₁ - 1)) (max s₀ (c₀ + 1) - c₀)).trans (le_max_right 1 _)
      linarith, by
      have := (le_max_right (c₁ - min s₁ (c₁ - 1)) (max s₀ (c₀ + 1) - c₀)).trans (le_max_right 1 _)
      linarith⟩
  have hk {k : Fin 1 ⊕ Fin 1} {p}
      (hp : L < Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) k * p.1) :
      b ((Z.endAt k).map p) = a ((Z.endAt k).map p) := by
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
    · have hp' : L < -1 * p.1 := hp
      refine e₁ ?_
      rw [hk₁.map_eq p (show 0 < -1 * p.1 by linarith)]
      linarith
    · have hp' : L < 1 * p.1 := hp
      refine e₀ ?_
      rw [hk₀.map_eq p (show 0 < 1 * p.1 by linarith)]
      linarith
  refine ⟨⟨hb, ?_⟩, b, L, hb, .refl T b, fun k t y hp => (hk (p := (t, y)) hp).trans ?_⟩
  · obtain ⟨C', hC'⟩ := ((Z.isEndSystem.isCompact_le L).image hb.1.continuous_norm).bddAbove
    refine ⟨max C C', fun x => ?_⟩
    rcases le_or_gt (Z.time x) L with hx | hx
    · exact (hC' (mem_image_of_mem _ hx)).trans (le_max_right C C')
    · obtain ⟨k, p, hp, rfl⟩ := Z.isEndSystem.exists_map_eq ((zero_lt_one.trans_le hL₀).trans hx)
      have h2 := hk (k := k) (p := p) ((Z.isEndSystem.apply_map k p hp).symm.trans_gt hx)
      exact (congrArg norm h2).le.trans ((hC _).trans (le_max_left C C'))
  · rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
    · have hp' : L < -1 * t := hp
      exact ha₁ t (by linarith) y
    · have hp' : L < 1 * t := hp
      exact ha₀ t (by linarith) y

/-- **The connection between two connections of the ends** of a cobordism of a family is a bounded
connection over the orbifold with these limits. -/
theorem IsCobordism.exists_isField_reference {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
    {a₀ : AuxData Γ₀ M₀} {n : ℕ} {K : Finset (Fin n)} {hK : K.Nonempty}
    {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath}
    {τ : Fin n → ℝ} {S : Set (ℝ × ℍ[ℝ])} {P : ℝ → Form → Form}
    (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r)
    (hS : IsSingularCobordism (W τ) (G τ) P (A₀ τ) S (TranslationFamily.lower K hK τ)
      (TranslationFamily.upper K hK τ) a₁ a₀)
    (hX : ∀ u : PairPath, (∀ μ, IsSmoothOver (W τ) (component u μ)) →
      (IsOrbifoldForm S (W τ) (G τ) (A₀ τ) u ↔
        ∃ a, F.IsConnection a ∧ ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r u x))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀) (hc : c₁ ≤ c₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt Z (.inl 0) (W τ) R r Γ₁.complement R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt Z (.inr 0) (W τ) R r Γ₀.complement R₀ r₀ c₀)
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    (hR : IsOrbifoldForm S (W τ) (G τ) (A₀ τ)
      (TranslationFamily.reference K hK A₀ τ M₁ M₀ β₁ β₀ - A₀ τ)) :
    ∃ b, F.theory.IsField b ∧ (∀ x, (r x).2 ∈ W τ (r x).1 → b x =
        readPath R r (TranslationFamily.reference K hK A₀ τ M₁ M₀ β₁ β₀ - A₀ τ) x) ∧
      QuaternionBundle.Ends.HasLimits Z
        (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
          (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) b := by
  obtain ⟨b, hb, hbr⟩ := (hX _ (isSmoothOver_between h.isReading.isOpen hβ₁ hβ₀ (fun _ => rfl)
    (fun t ht => (hS.eq_of_end.1 t (le_of_lt ht)).1) fun t ht =>
      (hS.eq_of_end.2 t (le_of_lt ht)).1)).1 hR
  obtain ⟨h3, h4⟩ := reference_eq K hK A₀ τ M₁ M₀ β₁ β₀
  obtain ⟨h5, h6⟩ := h.hasLimits_of_readPath h₁ h₀ hc hk₁ hk₀ hβ₁ hβ₀ hb hbr h3 h4
  exact ⟨b, h5, hbr, h6⟩

end FurtherProofs.Orbifold
