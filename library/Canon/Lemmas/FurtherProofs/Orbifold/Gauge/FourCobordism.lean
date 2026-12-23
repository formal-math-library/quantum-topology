/-
Isomorphisms of bundles over cobordisms from local ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConstantEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FourConjugations
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueRelative

/-!
# Local isomorphisms glue over cobordisms

Let two bundles of quaternion algebras over a cobordism of orbifolds of dimension three be
isomorphic near each point.  Then they are isomorphic, up to an open set which meets the closed
components.  The isomorphism fits to given unit quaternions.  Before the cobordism it is a given
one, and after it does not depend on the time.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation_cobordism_of_forall`
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation_cobordism`
-/

open scoped Manifold Topology Quaternion
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {T : MetricFrame I X 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 4}

/-- The isomorphism `g` is continued until the time `3`. -/
private theorem exists_until (hd : IsLocallyDouble I X) (F : QuaternionBundle T)
    (F' : QuaternionBundle T') {j : OpenPartialHomeomorph X X'} (hjs : j.source = univ) {V : Set X}
    (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X)))
    (hF : ∀ x ∈ V, ∀ q, F.IsSmoothAt (fun _ => q) x) {κ : Type*} {P : κ → Set X}
    (hP : ∀ k, IsOpen (P k)) (hVP : V ⊆ ⋃ k, P k) {p : κ → X → ℍ[ℝ]} (hp0 : ∀ k x, p k x ≠ 0)
    (hFF' : ∀ x, ∃ (A : Set X) (hA : IsOpen A) (g : X → ℍ[ℝ]), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) V g ∧
        ∀ k, ContinuousOn (fun y => (p k y)⁻¹ * g y) (A ∩ P k ∩ V))
    {τ : X → ℝ} (hτ : IsSmoothFunction I τ) (hτc : ∀ a b, IsCompact (τ ⁻¹' Icc a b)) {Q : Set X}
    (hQ : IsOpen Q) (hτS : ∀ x, ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, y ∈ Q ∨ 3 < τ y) ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X)
    {A : Set X} {hA : IsOpen A} {g : X → ℍ[ℝ]} (hAτ : ∀ x, τ x < 0 → x ∈ A)
    (hg : F.IsConjugation F' (j.restrOpen A hA) V g)
    (hgp : ∀ k, ContinuousOn (fun y => (p k y)⁻¹ * g y) (A ∩ P k ∩ V)) :
    ∃ (O₁ : Set X) (hO₁ : IsOpen O₁) (f : X → ℍ[ℝ]), (∀ x ∉ Q, τ x ≤ 3 → x ∈ O₁) ∧
      F.IsConjugation F' (j.restrOpen O₁ hO₁) V f ∧
      (∀ k, ContinuousOn (fun y => (p k y)⁻¹ * f y) (O₁ ∩ P k ∩ V)) ∧
        ∃ a < 0, ∀ x ∈ V, τ x < a → f x = g x := by
  classical
  -- the isomorphism `g` and local ones
  choose A₁ hA₁ g₁ hxA₁ hg₁ hgp₁ using hFF'
  let A' (i : Option X) : Set X := i.elim A A₁
  let g' (i : Option X) : X → ℍ[ℝ] := i.elim g g₁
  have hA' : ∀ i, IsOpen (A' i) := by
    rintro (_ | x)
    exacts [hA, hA₁ x]
  have hg' : ∀ i, F.IsConjugation F' (j.restrOpen (A' i) (hA' i)) V (g' i) := by
    rintro (_ | x)
    exacts [hg, hg₁ x]
  have hg0 (i : Option X) (y : X) : g' i y ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [(hg' i).norm_eq_one y])
  have hgp' : ∀ i k, ContinuousOn (fun y => (p k y)⁻¹ * g' i y) (A' i ∩ P k ∩ V) := by
    rintro (_ | x)
    exacts [hgp, hgp₁ x]
  have hgg (i l : Option X) : ContinuousOn (fun x => (g' i x)⁻¹ * g' l x) (A' i ∩ A' l ∩ V) := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hVP hx.2)
    have h1 : A' i ∩ A' l ∩ P k ∩ V ∈ 𝓝[A' i ∩ A' l ∩ V] x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hP k).mem_nhds hk)]
        with y hy hyk using ⟨⟨hy.1, hyk⟩, hy.2⟩
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ h1
    have h2 := (hgp' i k x ⟨⟨hx.1.1, hk⟩, hx.2⟩).mono
      (show A' i ∩ A' l ∩ P k ∩ V ⊆ _ from fun y hy => ⟨⟨hy.1.1.1, hy.1.2⟩, hy.2⟩)
    have h3 := (hgp' l k x ⟨⟨hx.1.2, hk⟩, hx.2⟩).mono
      (show A' i ∩ A' l ∩ P k ∩ V ⊆ _ from fun y hy => ⟨⟨hy.1.1.2, hy.1.2⟩, hy.2⟩)
    exact ((h2.inv₀ (mul_ne_zero (inv_ne_zero (hp0 k _)) (hg0 i x))).mul h3).congr
      (fun y _ => by simp [hp0 k, mul_assoc]) (by simp [hp0 k, mul_assoc])
  -- the isomorphism `g` early
  let χ (x : X) : ℝ := Real.smoothTransition (-1 / 2 - τ x)
  have hχ : IsSmoothFunction I χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff.comp hτ
  have hχ0 {x : X} (hx : -1 / 2 ≤ τ x) : χ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 {x : X} (hx : τ x < -1 / 2) : 0 < χ x := Real.smoothTransition.pos_of_pos (by linarith)
  have hχA (x : X) (hx : x ∉ A) : χ =ᶠ[𝓝 x] 0 := by
    have h1 : -1 / 2 < τ x := lt_of_lt_of_le (by norm_num) (not_lt.1 (mt (hAτ x) hx))
    filter_upwards [hτ.continuous.continuousAt.eventually (lt_mem_nhds h1)] with y hy
      using hχ0 hy.le
  obtain ⟨O₁, hO₁, f, hQO, hf, hfc, C, hC, hfC⟩ := QuaternionBundle.exists_isConjugation_off hd F F'
    (j := j) (V := V) (A := A') (hA := hA') (g := g') (Q := Q ∪ {x | 3 < τ x}) hV hVr
    (fun x hx => hF x hx.2) (hjs ▸ eq_univ_of_forall fun x => mem_iUnion.2 ⟨some x, hxA₁ x⟩) hg' hgg
    (hQ.union (isOpen_lt continuous_const hτ.continuous))
    (fun x _ => (hτS x).imp fun C h => ⟨hjs ▸ subset_univ C, h⟩) (k₀ := none) hχ hχA
    (hτc (-1 / 2) 3) (hjs ▸ subset_univ _) fun x _ hx => by
      by_contra h
      simp only [mem_union, mem_preimage, mem_Icc, mem_ofPred_eq, not_or, not_and, not_lt] at h
      exact (hχ1 (not_le.1 fun h1 => h.1 h1 h.2.2)).ne' hx
  obtain ⟨a, ha⟩ := (hC.image hτ.continuous).bddBelow
  refine ⟨O₁, hO₁, f, fun x hxQ hx => hQO ⟨hjs ▸ mem_univ x, fun h => h.elim hxQ hx.not_gt⟩, hf,
    fun k x hx => ?_, min a (-1 / 2), min_lt_of_right_lt (by norm_num), fun x hx hxa => ?_⟩
  · have h1 : A' (some x) ∩ (O₁ ∩ P k ∩ V) ∈ 𝓝[O₁ ∩ P k ∩ V] x :=
      inter_mem (mem_nhdsWithin_of_mem_nhds ((hA' (some x)).mem_nhds (hxA₁ x))) self_mem_nhdsWithin
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ h1
    have h2 := (hgp' (some x) k x ⟨⟨hxA₁ x, hx.1.2⟩, hx.2⟩).mono
      (show A' (some x) ∩ (O₁ ∩ P k ∩ V) ⊆ _ from fun y hy => ⟨⟨hy.1, hy.2.1.2⟩, hy.2.2⟩)
    have h3 := (hfc (some x) x ⟨⟨hxA₁ x, hx.1.1⟩, hx.2⟩).mono
      (show A' (some x) ∩ (O₁ ∩ P k ∩ V) ⊆ _ from fun y hy => ⟨⟨hy.1, hy.2.1.1⟩, hy.2.2⟩)
    exact (h2.mul h3).congr (fun y _ => by simp [hg0 (some x), mul_assoc])
      (by simp [hg0 (some x), mul_assoc])
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 hxa
    exact hfC x hx (fun h3 => h1.not_ge (ha ⟨x, h3, rfl⟩)) (hχ1 h2)

variable {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {J : ModelWithCorners ℝ E₃ H₃} {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace J N] {S S' : MetricFrame J N 3} {B : QuaternionBundle S}
  {B' : QuaternionBundle S'}

/-- **Local isomorphisms glue over cobordisms**, up to an open set `Q` which meets all parts of the
singular set and of its complement that do not reach the late end.  They fit to the quaternions
`p k` over the sets `P k`, which late do not depend on the time.  The time is `τ`.  The isomorphism
`g` is given before the time `0`, and after the time `1` the bundles are cylinders along `c`. -/
theorem QuaternionBundle.exists_isConjugation_cobordism_of_forall (hd : IsLocallyDouble I X)
    (F : QuaternionBundle T) (F' : QuaternionBundle T') {j : OpenPartialHomeomorph X X'}
    (hjs : j.source = univ) {V : Set X} (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X)))
    (hF : ∀ x ∈ V, ∀ q, F.IsSmoothAt (fun _ => q) x) {κ : Type*} {P : κ → Set X}
    (hP : ∀ k, IsOpen (P k)) (hVP : V ⊆ ⋃ k, P k) {p : κ → X → ℍ[ℝ]} (hp0 : ∀ k x, p k x ≠ 0)
    (hFF' : ∀ x, ∃ (A : Set X) (hA : IsOpen A) (g : X → ℍ[ℝ]), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) V g ∧
        ∀ k, ContinuousOn (fun y => (p k y)⁻¹ * g y) (A ∩ P k ∩ V))
    {τ : X → ℝ} (hτ : IsSmoothFunction I τ) (hτc : ∀ a b, IsCompact (τ ⁻¹' Icc a b)) {Q : Set X}
    (hQ : IsOpen Q) (hQτ : ∀ x ∈ Q, τ x ≤ 1)
    (hτS : ∀ x, ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, y ∈ Q ∨ 1 < τ y) ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X)
    {A : Set X} {hA : IsOpen A} {g : X → ℍ[ℝ]} (hAτ : ∀ x, τ x < 0 → x ∈ A)
    (hg : F.IsConjugation F' (j.restrOpen A hA) V g)
    (hgp : ∀ k, ContinuousOn (fun y => (p k y)⁻¹ * g y) (A ∩ P k ∩ V))
    {c : OpenPartialHomeomorph (ℝ × N) X} (hc : c.source = Ioi 0 ×ˢ univ)
    (hct : c.target = {x | 1 < τ x}) (hcτ : ∀ t y, 0 < t → τ (c (t, y)) = 1 + t)
    (hB : B.cylinder.AgreesAlong F.toMetricBundle c)
    (hB' : B'.cylinder.AgreesAlong F'.toMetricBundle (c.trans j))
    (hcV : ∀ s t y, 0 < s → 0 < t → c (s, y) ∈ V → c (t, y) ∈ V)
    (hcp : ∀ k s t y, 1 / 2 < s → 1 / 2 < t → c (s, y) ∈ P k →
      c (t, y) ∈ P k ∧ p k (c (t, y)) = p k (c (s, y))) :
    ∃ (O : Set X) (hO : IsOpen O) (f : X → ℍ[ℝ]), Qᶜ ⊆ O ∧
      F.IsConjugation F' (j.restrOpen O hO) V f ∧
      (∀ k, ContinuousOn (fun y => (p k y)⁻¹ * f y) (O ∩ P k ∩ V)) ∧
      (∃ a < 0, ∀ x, τ x < a → f x = g x) ∧
        ∃ (b : ℝ) (h : N → ℍ[ℝ]), ∀ t y, b ≤ t → f (c (t, y)) = h y := by
  classical
  -- the points on the end
  have hcs {t : ℝ} (ht : 0 < t) (y : N) : (t, y) ∈ c.source := hc ▸ ⟨ht, mem_univ y⟩
  have hcS {t : ℝ} {y : N} (ht : 0 < t) : c (t, y) ∈ singularSet I X ↔ y ∈ singularSet J N := by
    obtain ⟨e, he, -⟩ := hB.isPositive _ (hcs ht y)
    rw [he.mem_singularSet_iff, singularSet_prod, mem_prod, and_iff_right (mem_univ _)]
  have hcx {x : X} (hx : 1 < τ x) : ∃ t z, 0 < t ∧ c (t, z) = x ∧ τ x = 1 + t := by
    obtain ⟨⟨t, z⟩, hz, rfl⟩ : ∃ q ∈ c.source, c q = x := c.surjOn (hct.superset hx)
    have ht : 0 < t := (hc.subset hz).1
    exact ⟨t, z, ht, rfl, hcτ t z ht⟩
  have hcc : c '' (Ici 1 ×ˢ univ) = {x | 2 ≤ τ x} := by
    ext x
    constructor
    · rintro ⟨⟨t, z⟩, ⟨ht : 1 ≤ t, -⟩, rfl⟩
      rw [mem_ofPred_eq, hcτ t z (by linarith)]
      linarith
    · intro (hx : 2 ≤ τ x)
      obtain ⟨t, z, -, rfl, h1⟩ := hcx (by linarith)
      exact ⟨(t, z), ⟨by rw [mem_Ici]; linarith, mem_univ z⟩, rfl⟩
  -- the isomorphism until the time `3`
  obtain ⟨O₁, hO₁, f₁, hτO, hf₁, hf₁p, a, ha0, ha⟩ := exists_until hd F F' hjs hV hVr hF hP hVP hp0
    hFF' hτ hτc hQ (fun x => by
      obtain ⟨C, hC, hxC, ⟨y, hyC, hy | hy⟩, hCS⟩ := hτS x
      · exact ⟨C, hC, hxC, ⟨y, hyC, .inl hy⟩, hCS⟩
      obtain ⟨t, z, ht, rfl, -⟩ := hcx hy
      refine ⟨C ∪ (fun s : ℝ => c (s, z)) '' Ici t, hC.union (c (t, z)) hyC
        ⟨t, self_mem_Ici, rfl⟩ (isPreconnected_Ici.image _ (c.continuousOn.comp (by fun_prop)
          fun s hs => hcs (ht.trans_le hs) z)), .inl hxC,
        ⟨c (t + 3, z), .inr ⟨t + 3, by simp, rfl⟩, .inr ?_⟩, ?_⟩
      · rw [hcτ _ _ (by linarith)]
        linarith
      · rintro _ (hy | ⟨s, hs, rfl⟩)
        exacts [hCS _ hy, (hcS (ht.trans_le hs)).trans ((hcS ht).symm.trans (hCS _ hyC))])
    hAτ hg hgp
  have hO₁' {x : X} (hx : 1 < τ x) (hx3 : τ x ≤ 3) : x ∈ O₁ :=
    hτO x (fun h => (hQτ x h).not_gt hx) hx3
  -- late it does not depend on the time
  have hW : IsOpen (O₁ ∪ {x | 1 < τ x}) := hO₁.union (isOpen_lt continuous_const hτ.continuous)
  obtain ⟨σ, f₂, hσ, hσ1, hσ2, hσ3, hf₂, hf₂1, hf₂2⟩ :=
    (hf₁.of_eqOn (i := (j.restrOpen _ hW).restrOpen O₁ hO₁) (fun x hx => ⟨hx.1.1, hx.2⟩)
      fun _ _ => rfl).exists_constant hc
    (by rw [hcc]; exact isClosed_le continuous_const hτ.continuous)
    (fun x hx => ⟨hjs ▸ mem_univ x, .inr (hct.subset hx)⟩) hB
    (hB'.of_eqOn (fun q hq => ⟨hq.1, hq.2.1⟩) fun _ _ => rfl) hcV fun x hx h => by
      refine hx.2.elim id fun h1 => ?_
      by_contra h2
      obtain ⟨t, z, -, rfl, h3⟩ := hcx h1
      exact h ⟨(t, z), ⟨by rw [mem_Ioi]; linarith [not_le.1 (mt (hO₁' h1) h2)], mem_univ z⟩, rfl⟩
  have hf₂1' {x : X} (hx : τ x ≤ 2) : f₂ x = f₁ x := hf₂1 x <| by
    rintro ⟨⟨t, z⟩, ⟨ht : 1 < t, -⟩, rfl⟩
    rw [hcτ t z (by linarith)] at hx
    linarith
  have hσ0 {t : ℝ} (ht : 1 / 2 < t) : 1 / 2 < σ t ∧ σ t ≤ 2 := by
    obtain h | h := le_total t 1
    · rw [hσ1 t h]
      exact ⟨ht, by linarith⟩
    · exact ⟨by linarith [(hσ2 t h).1], (hσ2 t h).2⟩
  let f (x : X) : ℍ[ℝ] := if τ x < a then g x else f₂ x
  have hfV {x : X} (hx : x ∈ V) : f x = f₂ x := by
    simp only [f]
    split_ifs with h
    · rw [hf₂1' (by linarith), ha x hx h]
    · rfl
  obtain ⟨U, hU, hUm, hUV⟩ := hf₂.exists_isCovered
  refine ⟨_, hW, f, fun x hx => (le_or_gt (τ x) 3).imp (hτO x hx) fun h => ?_, ⟨fun x => ?_, U, hU,
    hUm, fun x hx q => hfV hx.2 ▸ hUV x hx q⟩, fun k y hy => ?_, ⟨a, ha0, fun x hx => if_pos hx⟩, 2,
    fun z => f₁ (c (σ 2, z)), fun t z ht => ?_⟩
  · exact lt_trans (by norm_num) h
  · simp only [f]
    split_ifs
    exacts [hg.norm_eq_one x, hf₂.norm_eq_one x]
  · obtain h | h := lt_or_ge (τ y) 2
    · have hyO : y ∈ O₁ := hy.1.1.elim id fun h1 => hO₁' h1 (by linarith)
      have h1 := hf₁p k y ⟨⟨hyO, hy.1.2⟩, hy.2⟩
      have h2 : (O₁ ∩ {x | τ x < 2}) ∩ ((O₁ ∪ {x | 1 < τ x}) ∩ P k ∩ V) ∈
          𝓝[(O₁ ∪ {x | 1 < τ x}) ∩ P k ∩ V] y :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem (hO₁.mem_nhds hyO)
          (hτ.continuous.continuousAt.eventually (gt_mem_nhds h)))) self_mem_nhdsWithin
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ h2
      have h3 : ∀ x ∈ (O₁ ∩ {x | τ x < 2}) ∩ ((O₁ ∪ {x | 1 < τ x}) ∩ P k ∩ V),
          (p k x)⁻¹ * f x = (p k x)⁻¹ * f₁ x := fun x hx => by
        rw [hfV hx.2.2, hf₂1' (le_of_lt hx.1.2)]
      exact (h1.mono fun x hx => ⟨⟨hx.1.1, hx.2.1.2⟩, hx.2.2⟩).congr h3 (h3 y ⟨⟨hyO, h⟩, hy⟩)
    · obtain ⟨t, z, ht, rfl, h1⟩ := hcx (by linarith : 1 < τ y)
      let Φ (x : X) : X := c (σ (c.symm x).1, (c.symm x).2)
      have hΦ {s : ℝ} (hs : 0 < s) (u : N) : Φ (c (s, u)) = c (σ s, u) := by
        simp only [Φ, c.left_inv (hcs hs u)]
      have hσ0' {t : ℝ} (ht : 1 / 2 < t) : 0 < σ t := one_half_pos.trans (hσ0 ht).1
      have h2 : MapsTo Φ ({x | 3 / 2 < τ x} ∩ ((O₁ ∪ {x | 1 < τ x}) ∩ P k ∩ V)) (O₁ ∩ P k ∩ V) := by
        rintro x ⟨hx : 3 / 2 < τ x, hx'⟩
        obtain ⟨s, u, hs, rfl, h2⟩ := hcx (by linarith : 1 < τ x)
        have hs' : 1 / 2 < s := by linarith
        rw [hΦ hs]
        refine ⟨⟨hO₁' ?_ ?_, (hcp k s _ u hs' (hσ0 hs').1 hx'.1.2).1⟩,
          hcV s _ u hs (hσ0' hs') hx'.2⟩ <;> rw [hcτ _ u (hσ0' hs')]
        exacts [by linarith [hσ0' hs'], by linarith [(hσ0 hs').2]]
      have h3 : ContinuousAt Φ (c (t, z)) := by
        have h3 := c.continuousAt_symm (c.map_source (hcs ht z))
        refine ContinuousAt.comp (g := c) ?_ ((hσ.continuousAt.comp h3.fst).prodMk h3.snd)
        rw [c.left_inv (hcs ht z)]
        exact c.continuousAt (hcs (hσ0' (by linarith)) z)
      have h4 : {x | 3 / 2 < τ x} ∩ ((O₁ ∪ {x | 1 < τ x}) ∩ P k ∩ V) ∈
          𝓝[(O₁ ∪ {x | 1 < τ x}) ∩ P k ∩ V] (c (t, z)) :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (hτ.continuous.continuousAt.eventually
          (lt_mem_nhds (by linarith)))) self_mem_nhdsWithin
      have h5 : c (t, z) ∈ {x | 3 / 2 < τ x} ∩ ((O₁ ∪ {x | 1 < τ x}) ∩ P k ∩ V) :=
        ⟨show 3 / 2 < τ (c (t, z)) by linarith, hy⟩
      have h6 : ∀ x ∈ {x | 3 / 2 < τ x} ∩ ((O₁ ∪ {x | 1 < τ x}) ∩ P k ∩ V),
          (p k x)⁻¹ * f x = (p k (Φ x))⁻¹ * f₁ (Φ x) := by
        rintro x ⟨hx : 3 / 2 < τ x, hx'⟩
        obtain ⟨s, u, hs, rfl, h2⟩ := hcx (by linarith : 1 < τ x)
        have hs' : 1 / 2 < s := by linarith
        rw [hfV hx'.2, hf₂2 s u hs, hΦ hs, (hcp k s _ u hs' (hσ0 hs').1 hx'.1.2).2]
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ h4
      exact ((hf₁p k _ (h2 h5)).comp h3.continuousWithinAt h2).congr h6 (h6 _ h5)
  · have h1 : ¬ τ (c (t, z)) < a := by
      rw [hcτ t z (by linarith)]
      linarith
    simp only [f, if_neg h1]
    rw [hf₂2 t z (by linarith), hσ3 t ht]

/-- **Local isomorphisms with continuous ratios glue over cobordisms**, up to an open set `Q` which
meets all parts of the singular set and of its complement that do not reach the late end.  Early the
isomorphism is `g k₀`, which late does not depend on the time. -/
theorem QuaternionBundle.exists_isConjugation_cobordism {T' : MetricFrame I X 4}
    (hd : IsLocallyDouble I X) (F : QuaternionBundle T) (F' : QuaternionBundle T') {V : Set X}
    (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X)))
    (hF : ∀ x ∈ V, ∀ q, F.IsSmoothAt (fun _ => q) x) {κ : Type*} {A : κ → Set X}
    {hA : ∀ k, IsOpen (A k)} {g : κ → X → ℍ[ℝ]} (hAX : ⋃ k, A k = univ)
    (hg : ∀ k, F.IsConjugation F' (.ofSet (A k) (hA k)) V (g k))
    (hgg : ∀ k l, ContinuousOn (fun x => (g k x)⁻¹ * g l x) (A k ∩ A l ∩ V))
    {τ : X → ℝ} (hτ : IsSmoothFunction I τ) (hτc : ∀ a b, IsCompact (τ ⁻¹' Icc a b))
    {Q : Set X} (hQ : IsOpen Q) (hQτ : ∀ x ∈ Q, τ x ≤ 1)
    (hτS : ∀ x, ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, y ∈ Q ∨ 1 < τ y) ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X)
    {k₀ : κ} (hk₀ : ∀ x, τ x < 0 ∨ 1 < τ x → x ∈ A k₀)
    {c : OpenPartialHomeomorph (ℝ × N) X} (hc : c.source = Ioi 0 ×ˢ univ)
    (hct : c.target = {x | 1 < τ x}) (hcτ : ∀ t y, 0 < t → τ (c (t, y)) = 1 + t)
    (hB : B.cylinder.AgreesAlong F.toMetricBundle c)
    (hB' : B'.cylinder.AgreesAlong F'.toMetricBundle c)
    (hcV : ∀ s t y, 0 < s → 0 < t → c (s, y) ∈ V → c (t, y) ∈ V)
    (hcg : ∀ s t y, 0 < s → 0 < t → g k₀ (c (t, y)) = g k₀ (c (s, y))) :
    ∃ (O : Set X) (hO : IsOpen O) (f : X → ℍ[ℝ]), Qᶜ ⊆ O ∧ F.IsConjugation F' (.ofSet O hO) V f ∧
      (∀ k, ContinuousOn (fun x => (g k x)⁻¹ * f x) (A k ∩ O ∩ V)) ∧
        ∃ a < 0, ∀ x ∈ V, τ x < a → f x = g k₀ x := by
  have hg0 (k : κ) (x : X) : g k x ≠ 0 := (hg k).ne_zero x
  have hτ1 : IsOpen {x | 1 < τ x} := isOpen_lt continuous_const hτ.continuous
  have hτ2 : IsOpen {x | τ x < 3 / 2} := isOpen_lt hτ.continuous continuous_const
  -- the quaternions to which the isomorphism fits
  let P (i : Option κ) : Set X := i.elim {x | 1 < τ x} fun k => A k ∩ {x | τ x < 3 / 2}
  let p (i : Option κ) : X → ℍ[ℝ] := i.elim (g k₀) g
  have hgp (k : κ) : ∀ i, ContinuousOn (fun y => (p i y)⁻¹ * g k y) (A k ∩ P i ∩ V) := by
    rintro (_ | l)
    · exact (hgg k₀ k).mono fun x hx => ⟨⟨hk₀ x (.inr hx.1.2), hx.1.1⟩, hx.2⟩
    · exact (hgg l k).mono fun x hx => ⟨⟨hx.1.2.1, hx.1.1⟩, hx.2⟩
  have hg' (k : κ) : F.IsConjugation F' ((OpenPartialHomeomorph.refl X).restrOpen (A k) (hA k)) V
      (g k) := (hg k).of_eqOn (fun x hx => hx.2) fun _ _ => rfl
  obtain ⟨O, hO, f, hQO, hf, hfp, ⟨a, ha0, ha⟩, -⟩ := exists_isConjugation_cobordism_of_forall hd F
    F' (j := .refl X) rfl hV hVr hF (P := P) (by
      rintro (_ | k)
      exacts [hτ1, (hA k).inter hτ2]) (fun x _ => by
      obtain h | h := lt_or_ge 1 (τ x)
      · exact mem_iUnion.2 ⟨none, h⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (hAX.superset (mem_univ x))
        exact mem_iUnion.2 ⟨some k, hk, h.trans_lt (by norm_num)⟩)
    (p := p) (by
      rintro (_ | k) x
      exacts [hg0 k₀ x, hg0 k x])
    (fun x => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hAX.superset (mem_univ x))
      exact ⟨A k, hA k, g k, hk, hg' k, hgp k⟩) hτ hτc hQ hQτ hτS
    (fun x hx => hk₀ x (.inl hx)) (hg' k₀) (hgp k₀) hc hct hcτ hB
    (hB'.of_eqOn (fun q hq => hq.1) fun _ _ => rfl) hcV (by
      rintro (_ | k) s t y hs ht hy
      · exact ⟨show 1 < τ _ by rw [hcτ t y (by linarith)]; linarith,
          hcg s t y (by linarith) (by linarith)⟩
      · have h : τ (c (s, y)) < 3 / 2 := hy.2
        rw [hcτ s y (by linarith)] at h
        linarith)
  refine ⟨O, hO, f, hQO, hf.of_eqOn (fun x hx => ⟨mem_univ x, hx⟩) fun _ _ => rfl, fun k y hy => ?_,
    a, ha0, fun x _ => ha x⟩
  obtain h | h := lt_or_ge (τ y) (3 / 2)
  · refine (hfp (some k) y ⟨⟨hy.1.2, hy.1.1, h⟩, hy.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hτ2.mem_nhds h)] with x hx hx'
      using ⟨⟨hx.1.2, hx.1.1, hx'⟩, hx.2⟩
  · have h1 : 1 < τ y := lt_of_lt_of_le (by norm_num) h
    have h2 := ((hgg k k₀ y ⟨⟨hy.1.1, hk₀ y (.inr h1)⟩, hy.2⟩).mono
      (s := A k ∩ O ∩ V ∩ {x | 1 < τ x}) fun x hx => ⟨⟨hx.1.1.1, hk₀ x (.inr hx.2)⟩, hx.1.2⟩).mul
      ((hfp none y ⟨⟨hy.1.2, h1⟩, hy.2⟩).mono fun x hx => ⟨⟨hx.1.1.2, hx.2⟩, hx.1.2⟩)
    exact (h2.congr (fun x _ => by simp [p, mul_assoc, hg0 k₀])
      (by simp [p, mul_assoc, hg0 k₀])).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hτ1.mem_nhds h1)))

end FurtherProofs.Orbifold
