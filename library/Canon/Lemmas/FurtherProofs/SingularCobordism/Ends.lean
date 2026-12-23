/-
The bundle of a cobordism with given slices at its ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugeIdentification
import Canon.Lemmas.FurtherProofs.SingularCobordism.CollarBundle
import Canon.Lemmas.FurtherProofs.SingularCobordism.EndSlice

/-!
# Cobordisms with given slices at their ends

Before a time `a` and after a later time `b` let a metric on `ℝ × S³` with cone angle `π` along a
surface, a connection form and a frame be products with those of two links in the three-sphere.
Then the bundle over `ℝ × S³` can be chosen so that its ends are the cylinders over given bundles of
the links.

## Main results

* `FurtherProofs.Orbifold.exists_cobordism_of_isIdentification`: ends from two collars.
* `FurtherProofs.Orbifold.IsCobordism.exists_cobordism_of_isLift`: the bundle with given slices.
* `FurtherProofs.Orbifold.IsCobordism.exists_cobordism`: the same over the three-sphere itself.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {a b : ℝ} (hab : a < b)

include hab in
/-- A smooth function of the time which is positive before `a` and after `b`. -/
private theorem exists_time : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t < a, f t = a - t) ∧
    (∀ t > b, f t = t - b) ∧ ∀ t, 0 < f t → t < a ∨ b < t := by
  have hs : ContDiff ℝ ∞ fun t => Real.smoothTransition ((t - a) / (b - a)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  refine ⟨fun t => (1 - Real.smoothTransition ((t - a) / (b - a))) * (a - t) +
    Real.smoothTransition ((t - a) / (b - a)) * (t - b), ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
  · exact ((contDiff_const.sub hs).mul (contDiff_const.sub contDiff_id)).add
      (hs.mul (contDiff_id.sub contDiff_const))
  · simp [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht.le) (sub_nonneg.2 hab.le))]
  · simp [Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right (le_of_lt ht) a))]
  · by_contra! h
    nlinarith [Real.smoothTransition.nonneg ((t - a) / (b - a)),
      Real.smoothTransition.le_one ((t - a) / (b - a))]

variable {S : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {A₀ : PairPath} {W : ℝ → Set ℍ[ℝ]}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

section Slices

variable {N₁ N₀ : SliceDatum (𝓡 3)}

include hab in
/-- **Two collars with the bundles of two slices** make up the ends of a cobordism. -/
theorem exists_cobordism_of_isIdentification
    (ht : IsSmoothFunction 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      fun q : ConeManifold D => (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1)
    {j₁ : OpenPartialHomeomorph (ℝ × N₁.Slice) (ConeManifold D)}
    {j₀ : OpenPartialHomeomorph (ℝ × N₀.Slice) (ConeManifold D)}
    (hs₁ : j₁.source = {p | a + p.1 ∈ Iio a}) (hs₀ : j₀.source = {p | b + p.1 ∈ Ioi b})
    (ht₁ : j₁.target = {q : ℝ × _ | q.1 ∈ Iio a}) (ht₀ : j₀.target = {q : ℝ × _ | q.1 ∈ Ioi b})
    (ha₁ : ∀ p, (j₁ p : ℝ × _).1 = a + p.1) (ha₀ : ∀ p, (j₀ p : ℝ × _).1 = b + p.1)
    (hi₁ : N₁.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j₁)
    (hi₀ : N₀.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j₀) :
    ∃ Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀,
      (∀ p, (Z.endAt (.inl 0)).map p = j₁ p) ∧ ∀ p, (Z.endAt (.inr 0)).map p = j₀ p := by
  obtain ⟨f, hf, hf1, hf0, hf'⟩ := exists_time hab
  have h1 (p : ℝ × N₁.Slice) (hp : a + p.1 < a) : f (j₁ p : ℝ × _).1 = -1 * p.1 := by
    rw [ha₁, hf1 _ hp, sub_add_cancel_left, neg_one_mul]
  have h0 (p : ℝ × N₀.Slice) (hp : b < b + p.1) : f (j₀ p : ℝ × _).1 = 1 * p.1 := by
    rw [ha₀, hf0 _ hp, add_sub_cancel_left, one_mul]
  refine ⟨{
    endAt := fun
      | .inl _ => ⟨j₁, fun p => (Set.ext_iff.1 hs₁ p).trans
          (by simp : a + p.1 < a ↔ 0 < -1 * p.1), hi₁⟩
      | .inr _ => ⟨j₀, fun p => (Set.ext_iff.1 hs₀ p).trans
          (by simp : b < b + p.1 ↔ 0 < 1 * p.1), hi₀⟩
    sign_mul_self := fun k => by rcases k with k | k <;> norm_num
    time := fun q => f (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1
    isEndSystem := ⟨hf.contMDiff.comp ht, fun c => ?_, fun k p hp => ?_, ?_, ?_⟩ },
    fun _ => rfl, fun _ => rfl⟩
  · refine ((isCompact_Icc (a := a - |c|) (b := b + |c|)).prod isCompact_univ).of_isClosed_subset
      (isClosed_le (hf.continuous.comp continuous_fst) continuous_const) fun q hq =>
        ⟨⟨?_, ?_⟩, mem_univ _⟩
    · by_contra! h3
      have h4 : f q.1 ≤ c := hq
      rw [hf1 _ (h3.trans_le (sub_le_self a (abs_nonneg c)))] at h4
      linarith [le_abs_self c]
    · by_contra! h3
      have h4 : f q.1 ≤ c := hq
      rw [hf0 _ ((le_add_of_nonneg_right (abs_nonneg c)).trans_lt h3)] at h4
      linarith [le_abs_self c]
  · rcases k with k | k
    exacts [h1 p ((Set.ext_iff.1 hs₁ p).1 hp), h0 p ((Set.ext_iff.1 hs₀ p).1 hp)]
  · refine Set.ext fun q => mem_iUnion.trans ⟨?_, fun hq => ?_⟩
    · rintro ⟨k | k, hk⟩
      · have h3 : q.1 < a := (Set.ext_iff.1 ht₁ q).1 hk
        exact (sub_pos.2 h3).trans_eq (hf1 _ h3).symm
      · have h3 : b < q.1 := (Set.ext_iff.1 ht₀ q).1 hk
        exact (sub_pos.2 h3).trans_eq (hf0 _ h3).symm
    · exact (hf' _ hq).elim (fun h3 => ⟨.inl 0, (Set.ext_iff.1 ht₁ q).2 h3⟩)
        fun h3 => ⟨.inr 0, (Set.ext_iff.1 ht₀ q).2 h3⟩
  · have h3 : Disjoint j₁.target j₀.target := by
      rw [ht₁, ht₀]
      exact disjoint_left.2 fun q (hq : q.1 < a) (hq' : b < q.1) => lt_asymm (hq.trans hab) hq'
    rintro (k | k) (l | l) hkl
    · exact (hkl (congrArg Sum.inl (Subsingleton.elim k l))).elim
    · exact h3
    · exact h3.symm
    · exact (hkl (congrArg Sum.inr (Subsingleton.elim k l))).elim

/-- The map of a collar, for another orbifold over the three-sphere. -/
private theorem IsStructureOf.exists_collarMap_comp {ζ : SimpleFunction} {g : ConeMetric ζ}
    {N : Type*} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N] {r : N ≃ₜ ConeSphere ζ}
    (hr : ∀ y, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) r.toOpenPartialHomeomorph y e)
    {s : Set ℝ} (hD : IsStructureOf D S G) (hs : IsOpen s) (h : IsProductOver s S G g) (a : ℝ) :
    ∃ j : OpenPartialHomeomorph (ℝ × N) (ConeManifold D),
      j.source = {p | a + p.1 ∈ s} ∧ j.target = {q : ℝ × _ | q.1 ∈ s} ∧
      (∀ p, j p = (a + p.1, (toConeSphere ζ).symm (r p.2))) ∧ ∀ p ∈ j.source, ∃ e,
        OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)))
          (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) j p e := by
  obtain ⟨j, hjs, hjt, hja, hj⟩ := hD.exists_collarMap hs h a
  refine ⟨((OpenPartialHomeomorph.refl ℝ).prod r.toOpenPartialHomeomorph).trans j, ?_, ?_,
    fun p => hja _, fun p hp => ?_⟩
  · ext p
    simp [hjs]
  · rw [OpenPartialHomeomorph.trans_target, hjt]
    exact inter_eq_left.2 fun _ _ => ⟨mem_univ _, mem_univ _⟩
  · obtain ⟨e, he⟩ := hr p.2
    obtain ⟨e', he'⟩ := hj _ hp.2
    exact ⟨_, (he.cylinder p.1).trans he'⟩

variable {ζ₁ ζ₀ : SimpleFunction} {q₁ : N₁.Slice ≃ₜ ConeSphere ζ₁} {q₀ : N₀.Slice ≃ₜ ConeSphere ζ₀}

include hab in
/-- **The bundle of a cobordism with given slices at its ends**, which may lie over other orbifolds
than the three-sphere: over the times before `a` it is the cylinder over `N₁`, and over those after
`b` the cylinder over `N₀`. -/
theorem IsCobordism.exists_cobordism_of_isLift
    (hF : IsCobordism W G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hD : IsStructureOf D S G)
    {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀}
    (hζ₁ : IsDefiningFunction Γ₁ ζ₁.toFun) (hζ₀ : IsDefiningFunction Γ₀ ζ₀.toFun)
    {g₁ : ConeMetric ζ₁} {g₀ : ConeMetric ζ₀} {M₁ M₀ : Form} {R₁ R₀ : Gram}
    (hM₁ : IsSingularModel Γ₁ M₁) (hM₀ : IsSingularModel Γ₀ M₀)
    (hq₁ : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) q₁.toOpenPartialHomeomorph x e)
    (hq₀ : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) q₀.toOpenPartialHomeomorph x e)
    (h₁ : IsSphere Γ₁.complement g₁.gram M₁ R₁ N₁.bundle fun x => (q₁ x).1)
    (h₀ : IsSphere Γ₀.complement g₀.gram M₀ R₀ N₀.bundle fun x => (q₀ x).1)
    (hc₁ : IsCollar (Iio a) S W G A₀ R g₁ Γ₁.complement M₁ R₁)
    (hc₀ : IsCollar (Ioi b) S W G A₀ R g₀ Γ₀.complement M₀ R₀) :
    ∃ (T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F' : QuaternionBundle T') (Z : F'.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀),
      IsCobordism W G A₀ R F' (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (q.1, toQuaternion q.2)) ∧
      (∀ p : ℝ × N₁.Slice, p.1 < 0 →
        (Z.endAt (.inl 0)).map p = (a + p.1, (toConeSphere ζ₁).symm (q₁ p.2))) ∧
      ∀ p : ℝ × N₀.Slice, 0 < p.1 →
        (Z.endAt (.inr 0)).map p = (b + p.1, (toConeSphere ζ₀).symm (q₀ p.2)) := by
  obtain ⟨j₁, hs₁, ht₁, ha₁, hl₁⟩ :=
    hD.exists_collarMap_comp hq₁ isOpen_Iio hc₁.toIsProductOver a
  obtain ⟨j₀, hs₀, ht₀, ha₀, hl₀⟩ :=
    hD.exists_collarMap_comp hq₀ isOpen_Ioi hc₀.toIsProductOver b
  obtain ⟨S₁, hS₁, hm₁, U₁, hU₁, hmul₁, hi₁, h2⟩ :=
    hc₁.exists_regauge_isIdentification hF hζ₁ hM₁ hq₁ h₁ hs₁ ha₁ hl₁
  have hF₁ := hF.regauge (hS := hS₁) (hm := hm₁) (hU := hU₁) (hmul := hmul₁)
    fun y hy => h2 y fun _ => hy
  obtain ⟨S₀, hS₀, hm₀, U₀, hU₀, hmul₀, hi₀, h3⟩ :=
    hc₀.exists_regauge_isIdentification hF₁ hζ₀ hM₀ hq₀ h₀ hs₀ ha₀ hl₀
  -- the second change does not touch the first end
  have hO : IsOpen {q : ConeManifold D | (q : ℝ × _).1 < b} := isOpen_Iio.preimage continuous_fst
  have hi : N₁.bundle.toMetricBundle.cylinder.IsIdentification ((F.regauge hS₁ hm₁ U₁ hU₁
      hmul₁).regauge hS₀ hm₀ U₀ hU₀ hmul₀).toMetricBundle j₁ := by
    refine (hi₁.trans (MetricBundle.isIdentification_regauge (hS := hS₀) (hm := hm₀) (hU := hU₀) hO
      fun y hy => h3 y fun hy' => (lt_asymm (mem_Ioi.1 hy') hy).elim)).of_eqOnSource
        ⟨Set.ext fun p => (and_iff_left_of_imp fun hp => ?_).symm, fun _ _ => rfl⟩
    have h4 : a + p.1 < a := (Set.ext_iff.1 hs₁ p).1 hp
    have h5 : (j₁ p : ℝ × _).1 < b := by
      rw [ha₁]
      exact h4.trans hab
    exact h5
  obtain ⟨Z, hZ₁, hZ₀⟩ := exists_cobordism_of_isIdentification hab
    (contDiff_fst.contMDiff.comp (g := Prod.fst (α := ℝ) (β := ℍ[ℝ])) hF.isReading.contMDiff)
    hs₁ hs₀ ht₁ ht₀ (fun p => congrArg Prod.fst (ha₁ p)) (fun p => congrArg Prod.fst (ha₀ p)) hi hi₀
  exact ⟨_, _, Z, hF₁.regauge fun y hy => h3 y fun _ => hy, fun p _ => (hZ₁ p).trans (ha₁ p),
    fun p _ => (hZ₀ p).trans (ha₀ p)⟩

end Slices

variable {ζ₁ ζ₀ : SimpleFunction} {T₁ : MetricFrame (𝓡 3) (ConeSphere ζ₁) 3}
  {T₀ : MetricFrame (𝓡 3) (ConeSphere ζ₀) 3} {F₁ : QuaternionBundle T₁} {F₀ : QuaternionBundle T₀}
  (N₁ : letI := borel (ConeSphere ζ₁); haveI : BorelSpace (ConeSphere ζ₁) := ⟨rfl⟩; SliceTerm F₁)
  (N₀ : letI := borel (ConeSphere ζ₀); haveI : BorelSpace (ConeSphere ζ₀) := ⟨rfl⟩; SliceTerm F₀)

include hab in
/-- **The bundle of a cobordism with given slices over the three-sphere**: over the times before `a`
it is the cylinder over the bundle `F₁`, and over those after `b` the cylinder over `F₀`. -/
theorem IsCobordism.exists_cobordism
    (hF : IsCobordism W G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hD : IsStructureOf D S G)
    {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀}
    (hζ₁ : IsDefiningFunction Γ₁ ζ₁.toFun) (hζ₀ : IsDefiningFunction Γ₀ ζ₀.toFun)
    {g₁ : ConeMetric ζ₁} {g₀ : ConeMetric ζ₀} {M₁ M₀ : Form} {R₁ R₀ : Gram}
    (hM₁ : IsSingularModel Γ₁ M₁) (hM₀ : IsSingularModel Γ₀ M₀)
    (h₁ : IsSphere Γ₁.complement g₁.gram M₁ R₁ F₁ fun x => x.1)
    (h₀ : IsSphere Γ₀.complement g₀.gram M₀ R₀ F₀ fun x => x.1)
    (hc₁ : IsCollar (Iio a) S W G A₀ R g₁ Γ₁.complement M₁ R₁)
    (hc₀ : IsCollar (Ioi b) S W G A₀ R g₀ Γ₀.complement M₀ R₀) :
    ∃ (T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F' : QuaternionBundle T') (Z : F'.Cobordism (fun _ : Fin 1 => sliceDatum N₁)
        fun _ : Fin 1 => sliceDatum N₀),
      IsCobordism W G A₀ R F' (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (q.1, toQuaternion q.2)) ∧
      (∀ p : ℝ × ConeSphere ζ₁, p.1 < 0 →
        (Z.endAt (.inl 0)).map p = (a + p.1, (toConeSphere ζ₁).symm p.2)) ∧
      ∀ p : ℝ × ConeSphere ζ₀, 0 < p.1 →
        (Z.endAt (.inr 0)).map p = (b + p.1, (toConeSphere ζ₀).symm p.2) :=
  hF.exists_cobordism_of_isLift hab (N₁ := sliceDatum N₁) (N₀ := sliceDatum N₀) (q₁ := .refl _)
    (q₀ := .refl _) hD hζ₁ hζ₀ hM₁ hM₀ (fun x => ⟨_, isLift_refl x⟩) (fun x => ⟨_, isLift_refl x⟩)
    h₁ h₀ hc₁ hc₀

end FurtherProofs.Orbifold
