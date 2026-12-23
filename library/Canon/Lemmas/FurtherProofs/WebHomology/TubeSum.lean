/-
The cylinder over the orbifold of a web, glued to a four-orbifold along the boundary of a tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.NeckLevel
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CoveredAt
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.SeenHomology
import Canon.Lemmas.FurtherProofs.WebHomology.TubeNeck

/-!
# Sums along tubes

A four-orbifold contains a tube about a circle of the Hopf link at one time.  The tube is replaced
by the cylinder over the orbifold of a web, without a tube about the corresponding circle.  The
result sees homology if both parts do, because there is one generator for the boundary of the tube.

## Main result

* `FurtherProofs.WebHomology.exists_tubeSum`
-/

open scoped Manifold Quaternion ContDiff
open Function Set

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonKnot.Join (IsCut isCut_of_level)
open InstantonWeb (ThreeSphere)
open Orbifold SliceType TightWeb

section Neck

variable {M M' : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  [TopologicalSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {K : ModTwoSlice}

/-- A part of a neck is a neck, also in another four-orbifold. -/
private theorem exists_neck {w : OpenPartialHomeomorph (ℝ × (datum K).Slice) M'}
    {n : (datum K).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hw : IsMark F' K w fun p => n p.2) {f : M' → M}
    {r s : ℝ} (hs : 0 < s) (hws : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, (r + s * t, y) ∈ w.source)
    (hf : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, F'.AgreesAt F.toMetricBundle f (w (r + s * t, y)))
    (hfi : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, ∀ t' ∈ Ioo (-1 : ℝ) 1, ∀ y',
      f (w (r + s * t, y)) = f (w (r + s * t', y')) → w (r + s * t, y) = w (r + s * t', y')) :
    ∃ c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M, c.source = Ioo (-1) 1 ×ˢ univ ∧
      (∀ p, c p = f (w (r + s * p.1, p.2))) ∧ IsMark F K c fun p => n p.2 := by
  have := K.connectedSpace
  let u : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ s hs.ne').trans (Homeomorph.addLeft r)
  have h0 (q : ℝ × (datum K).Slice) : (datum K).bundle.cylinder.AgreesAt
      (datum K).bundle.cylinder.toMetricBundle (fun q => (r + s * q.1, q.2)) q := by
    refine MetricBundle.AgreesAlong.agreesAt
      (j := u.toOpenPartialHomeomorph.prod (.refl (datum K).Slice))
      ((MetricBundle.AgreesAlong.refl (datum K).bundle.toMetricBundle).prod
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
        (contDiff_const.mul (contDiff_const.add contDiff_id)).contDiffOn fun t _ => ?_)
      ⟨mem_univ _, mem_univ _⟩
    have h1 : HasDerivAt (fun t : ℝ => r + s * t) (s * 1) t :=
      ((hasDerivAt_id t).const_mul s).const_add r
    exact (hs.trans_eq (mul_one s).symm).trans_eq h1.deriv.symm
  obtain ⟨c, h1, h2, h3, h4⟩ := MetricBundle.exists_isCovered_of_isCoveredAt
    (S := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (datum K).Slice)) (f := fun p => f (w (r + s * p.1, p.2)))
    (U := fun p => n p.2) (isOpen_Ioo.prod isOpen_univ) (fun p hp q hq hpq => by
      have h4 := w.injOn (hws _ hp.1 _) (hws _ hq.1 _) (hfi _ hp.1 _ _ hq.1 _ hpq)
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
      exact Prod.ext (mul_left_cancel₀ hs.ne' (add_left_cancel h5)) h6)
    fun p hp => by
      have h5 := (hw.isCovered.isCoveredAt hw.isPositive (hws _ hp.1 p.2)).trans
        (h0 p).isCoveredAt rfl
      exact MetricBundle.AgreesAt.comp_isCoveredAt (a := fun p => w (r + s * p.1, p.2)) (w := p)
        (hf _ hp.1 _) h5
  exact ⟨c, h1, h2, h3, fun p => hw.map_mul (0, p.2), h4⟩

end Neck

section Sum

/-- Lines in the cylinder on which the absolute value of the time grows: no component of a stratum
below a level is bounded. -/
private theorem not_subset_of_isCompact {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
    {g : X ≃ₜ ThreeSphere} {b : Bool} {r : ℝ} {V : Set (ℝ × X)}
    (hV : ∀ z, tubeHeight b (z.1, g z.2) < r → IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) V z)
    {z : ℝ × X} (hz : z ∈ V) (hzr : tubeHeight b (z.1, g z.2) < r) {D : Set (ℝ × X)}
    (hD : IsCompact D) : ¬ V ⊆ D := fun hVD => by
  obtain ⟨C, hC⟩ := (hD.image continuous_fst).isBounded.exists_norm_le
  have h1 (s : ℝ) (hs : |z.1| ≤ |s|) : tubeHeight b (s, g z.2) < r :=
    (tubeHeight_anti hs _).trans_lt hzr
  have h2 {S : Set ℝ} (hS : IsPreconnected S) (hzS : z.1 ∈ S) (hS' : ∀ s ∈ S, |z.1| ≤ |s|) {s : ℝ}
      (hs : s ∈ S) : |s| ≤ C :=
    hC s ⟨_, hVD ((mem_iff_of_isClopenOnStratumAt hS (x := z.2)
      (fun t ht => hV (t, z.2) (h1 t (hS' t ht))) hzS hs).1 hz), rfl⟩
  have h3 := neg_abs_le C
  have h4 := le_abs_self C
  rcases le_total 0 z.1 with h0 | h0
  · have h5 := h2 isPreconnected_Ici self_mem_Ici
      (fun s hs => abs_le_abs_of_nonneg h0 hs) (s := z.1 + |C| + 1)
      (by show z.1 ≤ z.1 + |C| + 1; linarith)
    linarith [le_abs_self (z.1 + |C| + 1)]
  · have h5 := h2 isPreconnected_Iic self_mem_Iic
      (fun s hs => abs_le_abs_of_nonpos h0 hs) (s := z.1 - |C| - 1)
      (by show z.1 - |C| - 1 ≤ z.1; linarith)
    linarith [neg_abs_le (z.1 - |C| - 1)]

variable [OrbifoldSpace (𝓡 3) ThreeSphere] {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
  {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Bool}
  {e : OpenPartialHomeomorph (ℝ × ThreeSphere) (ℝ × ThreeSphere)} {α β : ℝ} {X M₂ : Type}
  [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [TopologicalSpace M₂] [T2Space M₂]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂] {TX : MetricFrame (𝓡 3) X 3} {FX : QuaternionBundle TX}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂ 4} {F₂ : QuaternionBundle T₂}
  {i : OpenPartialHomeomorph (ℝ × ThreeSphere) M₂} {𝒞₁ : Set (Set (ℝ × X))} {𝒞₂ : Set (Set M₂)}

/-- **Sums along tubes.**  The four-orbifold `M₂` contains a tube about a circle of the Hopf link at
the time zero.  The tube is replaced by the cylinder over the orbifold `X`, without a tube about the
corresponding circle. -/
theorem exists_tubeSum (h₀ : IsHopfSphere F₀ U₀) (hes : e.source = {p | |tubeHeight b p| < 1})
    (he : F₀.cylinder.AgreesAlong F₀.cylinder.toMetricBundle e)
    (hee : ∀ p ∈ e.source, tubeHeight b (e p) = -tubeHeight b p ∧ e (e p) = p) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (g : X ≃ₜ ThreeSphere)
    (hX : ∀ x, -β < (bif b then -torusHeight (g x) else torusHeight (g x)) →
      FX.AgreesAt F₀.toMetricBundle g x)
    (hi : F₀.cylinder.AgreesAlong F₂.toMetricBundle i) (his : {p | α < tubeHeight b p} ⊆ i.source)
    (h₁ : FX.cylinder.SeesHomology 𝒞₁) (h₂ : F₂.SeesHomology 𝒞₂)
    (h𝒞₁ : ∀ C ∈ 𝒞₁, ∀ z ∈ C, tubeHeight b (z.1, g z.2) ≤ -β)
    (h𝒞₂ : ∀ C ∈ 𝒞₂, Disjoint C (i '' {p | α < tubeHeight b p})) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4)
      (F : QuaternionBundle T) (j₁ : OpenPartialHomeomorph (ℝ × X) M)
      (j₂ : OpenPartialHomeomorph M₂ M), j₁.source = {z | tubeHeight b (z.1, g z.2) < -α} ∧
      j₂.source = (i '' {p | β ≤ tubeHeight b p})ᶜ ∧
      FX.cylinder.AgreesAlong F.toMetricBundle j₁ ∧ F₂.AgreesAlong F.toMetricBundle j₂ ∧
      j₁.target ∪ j₂.target = univ ∧ (∀ z ∈ j₁.source, ∀ y ∈ j₂.source,
        j₁ z = j₂ y ↔ -β < tubeHeight b (z.1, g z.2) ∧ i (e (z.1, g z.2)) = y) ∧
      F.SeesHomology (image j₁ '' 𝒞₁ ∪ image j₂ '' 𝒞₂) := by
  have := g.symm.t2Space
  obtain ⟨K, w, n, hK, hws, hwt, hwh, hw⟩ := h₀.exists_tubeNeck b
  have hgc : Continuous fun z : ℝ × X => tubeHeight b (z.1, g z.2) :=
    (continuous_tubeHeight b).comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  obtain ⟨γ, s, hγ, hs, h1, h2⟩ : ∃ γ s : ℝ, α < γ ∧ 0 < s ∧ γ - s = α ∧ γ + s = β :=
    ⟨(α + β) / 2, (β - α) / 2, by linarith, by linarith, by ring, by ring⟩
  -- the common part of the tubes
  have hst {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : s * t ∈ Ioo (-s) s := by
    constructor <;> nlinarith [ht.1, ht.2]
  have hw' {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y) : (-γ + s * t, y) ∈ w.source := by
    rw [hws]
    exact ⟨⟨by linarith [(hst ht).1], by linarith [(hst ht).2]⟩, mem_univ _⟩
  have hh {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y) : tubeHeight b (w (-γ + s * t, y)) = γ - s * t := by
    rw [hwh _ (hw' ht y)]
    ring
  have hwe {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y) : w (-γ + s * t, y) ∈ e.source := by
    rw [hes]
    show |tubeHeight b _| < 1
    rw [hh ht, abs_lt]
    constructor <;> linarith [(hst ht).1, (hst ht).2]
  have hsurj {q : ℝ × ThreeSphere} (h3 : α < tubeHeight b q) (h4 : tubeHeight b q < β) :
      ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ y, w (-γ + s * t, y) = q := by
    have h5 : q ∈ w.target := by
      rw [hwt]
      show |tubeHeight b q| < 1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have h6 := hwh _ (w.map_target h5)
    rw [w.right_inv h5] at h6
    refine ⟨((w.symm q).1 + γ) / s, ⟨?_, ?_⟩, (w.symm q).2, ?_⟩
    · rw [lt_div_iff₀ hs]
      linarith
    · rw [div_lt_iff₀ hs]
      linarith
    · rw [mul_div_cancel₀ _ hs.ne', neg_add_cancel_comm_assoc]
      exact w.right_inv h5
  -- the neck in the second four-orbifold
  have hwi {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y) : w (-γ + s * t, y) ∈ i.source :=
    his (by show α < _; rw [hh ht]; linarith [(hst ht).2])
  obtain ⟨c₂, hc₂s, hc₂, hc₂m⟩ := exists_neck hw (f := i) hs (fun t ht => hw' ht)
    (fun t ht y => hi.agreesAt (hwi ht y)) fun t ht y t' ht' y' => i.injOn (hwi ht y) (hwi ht' y')
  -- the neck in the cylinder
  have hge {z : ℝ × X} : (z.1, g.symm (g z.2)) = z := Prod.ext rfl (g.symm_apply_apply _)
  have hX' {q : ℝ × ThreeSphere} (hq : -β < tubeHeight b q) :
      F₀.cylinder.AgreesAt FX.cylinder.toMetricBundle (Prod.map id g.symm) q := by
    have h3 := hX (g.symm q.2) (by
      rw [g.apply_symm_apply]
      exact hq.trans_le (tubeHeight_le b q))
    have h4 := h3.of_comp_eq (f := g.symm) (b := id)
      ((MetricBundle.AgreesAlong.refl FX.toMetricBundle).agreesAt (mem_univ _))
      (.of_forall g.symm_apply_apply)
    rw [g.apply_symm_apply] at h4
    exact h4.prodMap q.1
  obtain ⟨c₁, hc₁s, hc₁, hc₁m⟩ := exists_neck (F := FX.cylinder) hw
    (f := fun q => ((e q).1, g.symm (e q).2)) hs (fun t ht => hw' ht) (fun t ht y =>
      (hX' (by rw [(hee _ (hwe ht y)).1, hh ht]; linarith [(hst ht).1])).comp
        (he.agreesAt (hwe ht y))) (fun t ht y t' ht' y' h3 => by
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
      replace h4 : e (w (-γ + s * t, y)) = e (w (-γ + s * t', y')) :=
        Prod.ext h4 (g.symm.injective h5)
      rw [← (hee _ (hwe ht y)).2, h4, (hee _ (hwe ht' y')).2])
  -- points in the neck of the cylinder
  have hc₁g {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y) :
      ((c₁ (t, y)).1, g (c₁ (t, y)).2) = e (w (-γ + s * t, y)) := by
    rw [hc₁]
    exact Prod.ext rfl (g.apply_symm_apply _)
  have hc₁h {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y) :
      tubeHeight b ((c₁ (t, y)).1, g (c₁ (t, y)).2) = -γ + s * t := by
    rw [hc₁g ht, (hee _ (hwe ht y)).1, hh ht]
    ring
  have hc₁' {z : ℝ × X} (h3 : -β < tubeHeight b (z.1, g z.2))
      (h4 : tubeHeight b (z.1, g z.2) < -α) :
      ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ y, w (-γ + s * t, y) = e (z.1, g z.2) ∧ c₁ (t, y) = z := by
    have h5 : (z.1, g z.2) ∈ e.source := by
      rw [hes]
      show |tubeHeight b _| < 1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨h6, h7⟩ := hee _ h5
    obtain ⟨t, ht, y, h8⟩ := hsurj (q := e (z.1, g z.2)) (by linarith) (by linarith)
    refine ⟨t, ht, y, h8, ?_⟩
    rw [hc₁, h8, h7]
    exact hge
  have hm {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y : (datum K).Slice) :
      (t, y) ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (datum K).Slice) := ⟨ht, mem_univ _⟩
  -- the cuts
  have hUV₁ : IsCut (fun _ : Unit => c₁) (fun k => k.elim :
      ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) (ℝ × X))
      {z | tubeHeight b (z.1, g z.2) < -γ} {z | -γ < tubeHeight b (z.1, g z.2)} :=
    isCut_of_level _ (fun _ => hc₁s) hgc hs (fun _ t ht y => hc₁h ht y) fun z hz => by
      obtain ⟨t, ht, y, -, rfl⟩ := hc₁' (z := z) (by linarith) (by linarith)
      exact ⟨(), c₁.map_source (hc₁s.ge (hm ht y))⟩
  have h3 : {p | γ ≤ tubeHeight b p} ⊆ i.source := fun p hp => his (hγ.trans_le hp)
  have h3' : {p | γ < tubeHeight b p} ⊆ i.source := fun p hp => his (hγ.trans hp)
  have hci {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y) {S : Set (ℝ × ThreeSphere)} (hS : S ⊆ i.source) :
      c₂ (t, y) ∈ i '' S ↔ w (-γ + s * t, y) ∈ S := by
    rw [hc₂]
    exact i.injOn.mem_image_iff hS (hwi ht y)
  have hUV₂ : IsCut (fun _ : Unit => c₂) (fun k => k.elim :
      ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M₂)
      (i '' {p | γ < tubeHeight b p}) (i '' {p | γ ≤ tubeHeight b p})ᶜ := {
    isOpen_left := i.isOpen_image_of_subset_source
      (isOpen_lt continuous_const (continuous_tubeHeight b)) h3'
    isOpen_right := ((isCompact_tubeHeight b (by linarith)).image_of_continuousOn
      (i.continuousOn.mono h3)).isClosed.isOpen_compl
    disjoint := disjoint_compl_right_iff_subset.2 (image_mono fun p (hp : γ < _) => hp.le)
    compl_eq := by
      have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
      rw [compl_union, compl_compl, iUnion_const, iUnion_of_empty, union_empty]
      refine subset_antisymm ?_ (range_subset_iff.2 fun y => ⟨?_, ?_⟩)
      · rintro _ ⟨h4, q, hq, rfl⟩
        have h5 : tubeHeight b q = γ := (not_lt.1 fun h5 => h4 ⟨q, h5, rfl⟩).antisymm hq
        obtain ⟨t, ht, y, rfl⟩ := hsurj (q := q) (by linarith) (by linarith)
        rw [hh ht, sub_eq_self, mul_eq_zero_iff_left hs.ne'] at h5
        subst h5
        exact ⟨y, hc₂ _⟩
      · rw [mem_compl_iff, hci h0 y h3']
        show ¬ γ < _
        rw [hh h0]
        simp
      · rw [hci h0 y h3]
        show γ ≤ _
        rw [hh h0]
        simp
    source_eq := fun _ => hc₂s
    source_eq' := fun k => k.elim
    mem_left := fun _ t y h4 h5 => by
      rw [hci ⟨h4, h5.trans one_pos⟩ y h3']
      show γ < _
      rw [hh ⟨h4, h5.trans one_pos⟩]
      nlinarith
    mem_right := fun _ t y h4 h5 => by
      rw [mem_compl_iff, hci ⟨by linarith, h5⟩ y h3]
      show ¬ γ ≤ _
      rw [hh ⟨by linarith, h5⟩]
      nlinarith
    mem_right' := fun k => k.elim
    mem_left' := fun k => k.elim }
  have hc₁t {z : ℝ × X} (hz : z ∈ c₁.target) :
      -β < tubeHeight b (z.1, g z.2) ∧ tubeHeight b (z.1, g z.2) < -α := by
    rw [← c₁.image_source_eq_target, hc₁s] at hz
    obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hz
    rw [hc₁h ht]
    constructor <;> linarith [(hst ht).1, (hst ht).2]
  have hs₁ : {z : ℝ × X | tubeHeight b (z.1, g z.2) < -γ} ∪ c₁.target =
      {z | tubeHeight b (z.1, g z.2) < -α} := by
    refine subset_antisymm (union_subset (fun z (hz : _ < _) => hz.trans (neg_lt_neg hγ))
      fun z hz => (hc₁t hz).2) fun z (hz : tubeHeight b (z.1, g z.2) < -α) => ?_
    by_cases h4 : tubeHeight b (z.1, g z.2) < -γ
    · exact .inl h4
    · obtain ⟨t, ht, y, -, rfl⟩ := hc₁' (z := z) (by linarith) hz
      exact .inr (c₁.map_source (hc₁s.ge (hm ht y)))
  have hc₂t {x : M₂} (hx : x ∈ c₂.target) :
      ∃ q, α < tubeHeight b q ∧ tubeHeight b q < β ∧ q ∈ i.source ∧ i q = x := by
    rw [← c₂.image_source_eq_target, hc₂s] at hx
    obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hx
    refine ⟨_, ?_, ?_, hwi ht y, (hc₂ _).symm⟩ <;> rw [hh ht] <;> linarith [(hst ht).1, (hst ht).2]
  have hβ' : {p | β ≤ tubeHeight b p} ⊆ {p | γ ≤ tubeHeight b p} :=
    fun p (hp : β ≤ _) => by show γ ≤ _; linarith
  have hs₂ : (i '' {p | γ ≤ tubeHeight b p})ᶜ ∪ c₂.target = (i '' {p | β ≤ tubeHeight b p})ᶜ := by
    refine subset_antisymm (union_subset (compl_subset_compl.2 (image_mono hβ')) fun x hx h4 => ?_)
      fun x hx => or_iff_not_imp_left.2 fun h4 => ?_
    · obtain ⟨q, -, h5, hq, rfl⟩ := hc₂t hx
      exact h5.not_ge ((i.injOn.mem_image_iff (hβ'.trans h3) hq).1 h4)
    · obtain ⟨q, hq, rfl⟩ := not_not.1 h4
      obtain ⟨t, ht, y, rfl⟩ := hsurj (hγ.trans_le hq) (not_le.1 fun h5 => hx ⟨q, h5, rfl⟩)
      exact hc₂ (t, y) ▸ c₂.map_source (hc₂s.ge (hm ht y))
  obtain ⟨M, _, _, _, T, F, j₁, j₂, hj₁, hj₂, hF₁, hF₂, hM, hj, hF⟩ := h₁.exists_glued h₂ hc₁m hc₂m
    hUV₁ hUV₂ (fun C hC z hz => by
      have h4 := h𝒞₁ C hC z hz
      exact ⟨by show _ < -γ; linarith, fun h5 => (hc₁t h5).1.not_ge h4⟩) (fun C hC x hx => by
      have h4 := disjoint_left.1 (h𝒞₂ C hC) hx
      refine ⟨fun ⟨q, hq, hqx⟩ => h4 ⟨q, hγ.trans_le hq, hqx⟩, fun h5 => ?_⟩
      obtain ⟨q, hq, -, -, hqx⟩ := hc₂t h5
      exact h4 ⟨q, hq, hqx⟩) (fun V hV ⟨z, hz, hz'⟩ D hD => by
      rw [hs₁] at hV hz'
      exact not_subset_of_isCompact (fun z hz => hV z hz) hz hz' hD) hK
  refine ⟨M, _, ‹_›, _, T, F, j₁, j₂, hj₁.trans hs₁, hj₂.trans hs₂, hF₁, hF₂, hM,
    fun z hz y hy => (hj z hz y hy).trans ⟨?_, fun ⟨h4, h5⟩ => ?_⟩, hF⟩
  · rintro ⟨⟨t, y⟩, hp, rfl, rfl⟩
    have ht := (hc₁s.le hp).1
    exact ⟨(hc₁t (c₁.map_source hp)).1, by rw [hc₁g ht, (hee _ (hwe ht y)).2, hc₂]⟩
  · obtain ⟨t, ht, y', h6, h7⟩ := hc₁' h4 ((hj₁.trans hs₁).le hz)
    exact ⟨(t, y'), hc₁s.ge (hm ht y'), h7, by rw [hc₂, h6, h5]⟩

end Sum

end FurtherProofs.WebHomology
