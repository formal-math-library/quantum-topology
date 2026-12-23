/-
Isomorphisms of bundles over two parts of an orbifold which are joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# Isomorphisms which are joined

Over two parts of a three-dimensional orbifold, or of its product with an interval, let isomorphisms
of bundles be given which differ by the conjugation with a section of unit quaternions.  They can be
joined near a compact set, or over a shorter interval: after a change the section is one on one
side, and its zeros are moved to other times.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isCovered_conj`: conjugations are automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_glue`,
  `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_union`: the joined isomorphisms, with
  the time and without it.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']

/-- The conjugation by a smooth section without zeros is an automorphism of the bundle. -/
theorem QuaternionBundle.isCovered_conj {T : MetricFrame I X n} (F : QuaternionBundle T) {O : Set X}
    (hO : IsOpen O) {w : X → ℍ[ℝ]} {K : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : ∀ x ∈ O, F.IsSmoothAt w x ∧ w x ≠ 0 ∧ ∀ q, K x q = w x * q * (w x)⁻¹) :
    F.IsCovered F.toMetricBundle (.ofSet O hO) K := fun x hx =>
  ⟨.ofSet (proj ⁻¹' O) (hO.preimage continuous_proj), K ∘ proj, isLift_ofSet hO hx,
    InstantonKnot.MetricBundle.isCovered_of_forall fun f y hy hf => by
      have h1 : F.cover.IsSmoothAt (w ∘ proj) y := MetricBundle.isSmoothAt_proj.1 (h _ hy).1
      refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
        (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
          (InstantonKnot.QuaternionBundle.isSmoothAt_inv (Q := F.onCover) h1 (h _ hy).2.1) hf)
            h1).congr_of_eventuallyEq ?_
      filter_upwards [(hO.preimage continuous_proj).mem_nhds hy] with z hz
      obtain ⟨-, h2, h3⟩ := h _ hz
      refine (K (proj z)).injective ?_
      rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, h3]
      simp [mul_assoc, h2], fun _ _ => rfl⟩

/-- **Isomorphisms are joined by a section** `f`: it is one where `χ` is small, and `s` where `χ` is
large, off the closed set `C`. -/
private theorem QuaternionBundle.exists_isCovered_of_section {T : MetricFrame I X n}
    {F : QuaternionBundle T} {T' : MetricFrame I' X' n} {F' : QuaternionBundle T'}
    {c : OpenPartialHomeomorph X X'} {A B : Set X} {hA : IsOpen A} {hB : IsOpen B}
    {U V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : F.IsCovered F'.toMetricBundle (c.restrOpen A hA) U)
    (hV : F.IsCovered F'.toMetricBundle (c.restrOpen B hB) V)
    (hUmul : ∀ x p q, U x (p * q) = U x p * U x q) (hVmul : ∀ x p q, V x (p * q) = V x p * V x q)
    {χ : X → ℝ} (hχ : Continuous χ) {O C : Set X} (hO : IsOpen O) (hχA : ∀ x ∈ O, χ x < 1 → x ∈ A)
    (hχB : ∀ x ∈ O, 0 < χ x → x ∈ B) (hC : IsClosed C) (hCχ : ∀ x ∈ C, χ x ∈ Ioo (0 : ℝ) 1)
    {f s : X → ℍ[ℝ]} (hf0 : ∀ x ∉ C, χ x < 1 / 3 → f x = 1)
    (hf1 : ∀ x ∉ C, 2 / 3 < χ x → f x = s x)
    (hf : ∀ x ∈ c.source ∩ O, χ x ∈ Ioo (0 : ℝ) 1 →
      F.IsSmoothAt f x ∧ f x ≠ 0 ∧ ∀ q, V x q = U x (s x * q * (s x)⁻¹)) :
    ∃ W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F.IsCovered F'.toMetricBundle (c.restrOpen O hO) W ∧
      ∀ x, (χ x ≤ 0 → W x = U x) ∧ (1 ≤ χ x → W x = V x) := by
  have hK (x : X) : ∃ K : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ a b, K (a * b) = K a * K b) ∧
      (f x ≠ 0 → ∀ q, K q = f x * q * (f x)⁻¹) := by
    by_cases hx : f x = 0
    · exact ⟨.refl ℝ ℍ[ℝ], fun _ _ => rfl, fun h1 => absurd hx h1⟩
    · have hx' : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      obtain ⟨K, hK⟩ := exists_forall_eq_mul_mul_inv (q := ‖f x‖⁻¹ • f x)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'])
      have h1 (q : ℍ[ℝ]) : K q = f x * q * (f x)⁻¹ := by
        rw [hK, smul_inv₀, smul_mul_assoc, smul_mul_smul_comm, inv_inv, inv_mul_cancel₀ hx',
          one_smul]
      exact ⟨K, fun a b => by simp [h1, mul_assoc, hx], fun _ => h1⟩
  choose K hKmul hK using hK
  have hC' {x : X} (hx : χ x ∉ Ioo (0 : ℝ) 1) : ∀ᶠ y in 𝓝 x, y ∉ C :=
    hC.isOpen_compl.mem_nhds fun h1 => hx (hCχ x h1)
  refine ⟨fun x => if 1 ≤ χ x then V x else (K x).trans (U x), fun x a b => ?_,
    .of_forall fun x hx => ?_, fun x => ⟨fun hx => ?_, fun hx => if_pos hx⟩⟩
  · beta_reduce
    split_ifs
    exacts [hVmul x a b, (congrArg (U x) (hKmul x a b)).trans (hUmul x _ _)]
  · obtain hx1 | hx1 := le_or_gt 1 (χ x)
    · refine ⟨V, ?_, c.restrOpen B hB, ⟨hx.1, hχB x hx.2 (one_pos.trans_le hx1)⟩, .rfl, hV⟩
      filter_upwards [hC' fun h1 => h1.2.not_ge hx1, (c.open_source.inter hO).mem_nhds hx,
        hχ.continuousAt.eventually_const_lt (show 2 / 3 < χ x by linarith)] with y hyC hy hy'
      split_ifs with hy1
      · rfl
      · obtain ⟨-, h1, h2⟩ := hf y hy ⟨by linarith, not_le.1 hy1⟩
        exact LinearIsometryEquiv.ext fun q =>
          (h2 q).trans (congrArg (U y) (hf1 y hyC hy' ▸ hK y h1 q).symm)
    · have hN : IsOpen (c.source ∩ O ∩ {y | χ y < 1}) :=
        (c.open_source.inter hO).inter (isOpen_lt hχ continuous_const)
      refine ⟨_, ?_, (OpenPartialHomeomorph.ofSet _ hN).trans (c.restrOpen A hA),
        ⟨⟨hx, hx1⟩, hx.1, hχA x hx.2 hx1⟩, .rfl,
        (F.isCovered_conj hN (w := f) (K := K) fun y hy => ?_).trans hU⟩
      · filter_upwards [hN.mem_nhds ⟨hx, hx1⟩] with y hy using (if_neg hy.2.not_ge).symm
      · obtain hy0 | hy0 := lt_or_ge 0 (χ y)
        · obtain ⟨h1, h2, -⟩ := hf y hy.1 ⟨hy0, hy.2⟩
          exact ⟨h1, h2, hK y h2⟩
        · have h1 : f =ᶠ[𝓝 y] fun _ => 1 := by
            filter_upwards [hC' fun h1 => h1.1.not_ge hy0,
              hχ.continuousAt.eventually_lt_const (show χ y < 1 / 3 by linarith)] with z using hf0 z
          have h2 : f y ≠ 0 := h1.eq_of_nhds.trans_ne one_ne_zero
          exact ⟨(isSmooth_one.isSmoothAt y).congr_of_eventuallyEq h1, h2, hK y h2⟩
  · have h1 : f x = 1 := hf0 x (fun h1 => (hCχ x h1).1.not_ge hx) (by linarith)
    exact (if_neg (by linarith)).trans (LinearIsometryEquiv.ext fun q =>
      congrArg (U x) ((hK x (h1.trans_ne one_ne_zero) q).trans (by simp [h1])))

variable [T2Space X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {χ : X → ℝ}

/-- A section over the cylinder which is one where `χ` is small, and `s` where `χ` is large, off a
compact set.  Its zeros are moved along the lines into the open set `Q`. -/
private theorem QuaternionBundle.exists_section (h : IsLocallyDouble I X)
    (hχ : IsSmoothFunction I χ) {s : ℝ × X → ℍ[ℝ]} (hs0 : ∀ p, s p ≠ 0) {D Q : Set (ℝ × X)}
    (hD : IsOpen D) (hQ : IsOpen Q) (hs : ∀ p ∈ D, F.cylinder.IsSmoothAt s p)
    (hDQ : ∀ p ∈ D, ∃ J, IsPreconnected J ∧ p.1 ∈ J ∧ J ×ˢ {p.2} ⊆ D ∧ (J ×ˢ {p.2} ∩ Q).Nonempty)
    (hK : IsCompact (Qᶜ ∩ {p | χ p.2 ∈ Icc (1 / 3) (2 / 3)}))
    (hKD : Qᶜ ∩ {p | χ p.2 ∈ Icc (1 / 3) (2 / 3)} ⊆ D) :
    ∃ (f : ℝ × X → ℍ[ℝ]) (C : Set (ℝ × X)), IsCompact C ∧ C ⊆ D ∧
      (∀ p ∈ D, F.cylinder.IsSmoothAt f p) ∧ (∀ p ∉ C, χ p.2 < 1 / 3 → f p = 1) ∧
      (∀ p ∉ C, 2 / 3 < χ p.2 → f p = s p) ∧ ∀ p, f p = 0 → p ∈ Q := by
  let ρ (p : ℝ × X) : ℝ := Real.smoothTransition (3 * χ p.2 - 1)
  let f₀ (p : ℝ × X) : ℍ[ℝ] := (1 - ρ p) • 1 + ρ p • s p
  have hρ {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × X) :
      IsSmoothFunctionAt (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × X => g (χ p.2)) p :=
    ContMDiffAt.comp (g := g ∘ χ ∘ proj) (p.1, (lift p.2 : Cover I X))
      ((hg.contMDiff.comp hχ) (lift p.2)) contMDiffAt_snd
  have hτ : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (3 * x - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf₀ (p : ℝ × X) (hp : p ∈ D) : F.cylinder.IsSmoothAt f₀ p :=
    (MetricBundle.IsSmoothAt.smul (hρ (contDiff_const.sub hτ) p) (isSmooth_one.isSmoothAt p)).add
      (.smul (hρ hτ p) (hs p hp))
  have hf0 {p : ℝ × X} (hp : χ p.2 < 1 / 3) : f₀ p = 1 := by
    simp [f₀, ρ, Real.smoothTransition.zero_of_nonpos (show 3 * χ p.2 - 1 ≤ 0 by linarith)]
  have hf1 {p : ℝ × X} (hp : 2 / 3 < χ p.2) : f₀ p = s p := by
    simp [f₀, ρ, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * χ p.2 - 1 by linarith)]
  have hD' : ⋃ _ : Unit, D = D := iUnion_const D
  obtain ⟨f, hf, ⟨C, hCD, hC, hfC⟩, h0⟩ := F.cylinder.exists_forall_zero_mem_of_iUnion
    (A := fun _ : Unit => D) (fun _ => hD) (fun _ p _ => h.prod.isDoubleAt (lift p))
    (g := fun _ _ => 1) (fun _ _ => one_ne_zero)
    (fun _ _ p _ => (isSmooth_one.isSmoothAt p).congr_of_eventuallyEq (.of_forall fun _ => by simp))
    hQ (fun p hp => by
      rw [hD'] at hp ⊢
      obtain ⟨J, hJ, hpJ, hJD, hJQ⟩ := hDQ p hp
      exact ⟨_, hJD, hJ.prod isPreconnected_singleton, ⟨hpJ, rfl⟩, hJQ, fun y hy => by
        rw [singularSet_prod, mem_prod, mem_prod, mem_singleton_iff.1 hy.2]; simp⟩)
    (f := f₀) (fun _ p hp => by simpa only [one_mul] using hf₀ p hp) hK (hD'.symm ▸ hKD)
    (fun p hp hp0 => by
      by_contra hpQ
      refine hp ⟨hpQ, ?_, ?_⟩
      · by_contra h1
        exact one_ne_zero ((hf0 (not_le.1 h1)).symm.trans hp0)
      · by_contra h1
        exact hs0 p ((hf1 (not_le.1 h1)).symm.trans hp0))
  exact ⟨f, C, hC, hD'.subst hCD, fun p hp => by simpa only [one_mul] using hf () p hp,
    fun p hp h1 => (hfC hp).trans (hf0 h1), fun p hp h1 => (hfC hp).trans (hf1 h1), h0⟩

/-- **Two isomorphisms are joined.**  The isomorphism `U` over the part `A`, where `χ < 1`, and `V`
over the part `B`, where `0 < χ`, differ by the conjugation with the section `s`.  The joined
isomorphism is `U` where `χ ≤ 0`, and `V` where `1 ≤ χ`. -/
theorem QuaternionBundle.exists_isCovered_glue [CompactSpace X] (h : IsLocallyDouble I X)
    {T' : MetricFrame I' X' 4} {F' : QuaternionBundle T'} {c : OpenPartialHomeomorph (ℝ × X) X'}
    {δ : ℝ} (hδ : 0 < δ) (hχ : IsSmoothFunction I χ) {A B : Set (ℝ × X)}
    (hA : IsOpen A) (hB : IsOpen B) (hχA : ∀ p, |p.1| < δ → (p ∈ A ↔ χ p.2 < 1))
    (hχB : ∀ p, |p.1| < δ → (p ∈ B ↔ 0 < χ p.2)) {U V : ℝ × X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : F.cylinder.IsCovered F'.toMetricBundle (c.restrOpen A hA) U)
    (hV : F.cylinder.IsCovered F'.toMetricBundle (c.restrOpen B hB) V)
    (hUmul : ∀ x p q, U x (p * q) = U x p * U x q) (hVmul : ∀ x p q, V x (p * q) = V x p * V x q)
    {s : ℝ × X → ℍ[ℝ]} (hs1 : ∀ p, ‖s p‖ = 1)
    (hs : ∀ p ∈ A ∩ B, |p.1| < δ → F.cylinder.IsSmoothAt s p ∧
      ∀ q, V p q = U p (s p * q * (s p)⁻¹)) :
    ∃ W : ℝ × X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F.cylinder.IsCovered F'.toMetricBundle (c.restrOpen {p | |p.1| < δ / 2}
        (isOpen_lt (by fun_prop) continuous_const)) W ∧
      ∀ p, |p.1| < δ / 2 → (χ p.2 ≤ 0 → W p = U p) ∧ (1 ≤ χ p.2 → W p = V p) := by
  have hχc : Continuous fun p : ℝ × X => χ p.2 := hχ.continuous.comp continuous_snd
  have hO (r : ℝ) : IsOpen {p : ℝ × X | |p.1| < r} := isOpen_lt (by fun_prop) continuous_const
  have hAB {p : ℝ × X} (hp : |p.1| < δ) (h0 : 0 < χ p.2) (h1 : χ p.2 < 1) : p ∈ A ∩ B :=
    ⟨(hχA p hp).2 h1, (hχB p hp).2 h0⟩
  obtain ⟨f, C, hC, hCD, hf, hf0, hf1, hz⟩ := exists_section (F := F) h hχ (s := s)
    (D := {p | |p.1| < δ ∧ χ p.2 ∈ Ioo (0 : ℝ) 1}) (Q := {p | δ / 2 < |p.1|})
    (fun p => norm_ne_zero_iff.1 (by simp [hs1])) ((hO δ).inter (isOpen_Ioo.preimage hχc))
    (isOpen_lt continuous_const (by fun_prop)) (fun p hp => (hs p (hAB hp.1 hp.2.1 hp.2.2) hp.1).1)
    (fun p hp => ⟨Ioo (-δ) δ, isPreconnected_Ioo, abs_lt.1 hp.1, fun q hq =>
      ⟨abs_lt.2 hq.1, mem_singleton_iff.1 hq.2 ▸ hp.2⟩, (3 * δ / 4, p.2),
        ⟨⟨by linarith, by linarith⟩, rfl⟩, by
          show δ / 2 < |3 * δ / 4|
          rw [abs_of_pos (by positivity)]
          linarith⟩)
    ((isCompact_Icc.prod isCompact_univ).of_isClosed_subset ((isOpen_lt continuous_const
      (by fun_prop)).isClosed_compl.inter (isClosed_Icc.preimage hχc))
        fun p hp => ⟨abs_le.1 (not_lt.1 hp.1), mem_univ _⟩)
    (fun p hp => ⟨lt_of_le_of_lt (not_lt.1 hp.1) (half_lt_self hδ), by linarith [hp.2.1],
      by linarith [hp.2.2]⟩)
  have hδ' {p : ℝ × X} (hp : |p.1| < δ / 2) : |p.1| < δ := hp.trans (half_lt_self hδ)
  obtain ⟨W, hmul, hW, h0⟩ := exists_isCovered_of_section hU hV hUmul hVmul hχc (hO (δ / 2))
    (fun p hp => (hχA p (hδ' hp)).2) (fun p hp => (hχB p (hδ' hp)).2) hC.isClosed
    (fun p hp => (hCD hp).2) hf0 hf1 fun p hp hp' => ⟨hf p ⟨hδ' hp.2, hp'⟩,
      fun h1 => (hz p h1).out.asymm hp.2, (hs p (hAB (hδ' hp.2) hp'.1 hp'.2) (hδ' hp.2)).2⟩
  exact ⟨W, hmul, hW, fun p _ => h0 p⟩

/-- **Isomorphisms over two open sets are joined** near a compact set, if they differ by the
conjugation with a section where the sets meet. -/
theorem QuaternionBundle.exists_isCovered_union (h : IsLocallyDouble I X) {T' : MetricFrame I' X' 3}
    {F' : QuaternionBundle T'} {e : OpenPartialHomeomorph X X'} (hχ : IsSmoothFunction I χ)
    (hA : IsOpen {x | χ x < 1}) (hB : IsOpen {x | 0 < χ x}) {U V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : F.IsCovered F'.toMetricBundle (e.restrOpen _ hA) U)
    (hV : F.IsCovered F'.toMetricBundle (e.restrOpen _ hB) V)
    (hUmul : ∀ x p q, U x (p * q) = U x p * U x q) (hVmul : ∀ x p q, V x (p * q) = V x p * V x q)
    {s : X → ℍ[ℝ]} (hs1 : ∀ x, ‖s x‖ = 1)
    (hs : ∀ x ∈ e.source, 0 < χ x → χ x < 1 →
      F.IsSmoothAt s x ∧ ∀ q, V x q = U x (s x * q * (s x)⁻¹))
    {K : Set X} (hK : IsCompact K) (hKe : K ⊆ e.source) :
    ∃ (O : Set X) (hO : IsOpen O) (W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), K ⊆ O ∧ O ⊆ e.source ∧
      (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F.IsCovered F'.toMetricBundle (e.restrOpen O hO) W ∧
      ∀ x ∈ O, (χ x ≤ 0 → W x = U x) ∧ (1 ≤ χ x → W x = V x) := by
  have hχc : Continuous χ := hχ.continuous
  have hS : IsOpen (e.source ∩ χ ⁻¹' Ioo 0 1) := e.open_source.inter (isOpen_Ioo.preimage hχc)
  have hK' : IsCompact ({0} ×ˢ K : Set (ℝ × X)) := isCompact_singleton.prod hK
  obtain ⟨f, C, hC, hCD, hf, hf0, hf1, hz⟩ := exists_section (F := F) h hχ (s := fun p => s p.2)
    (D := univ ×ˢ (e.source ∩ χ ⁻¹' Ioo 0 1)) (Q := ({0} ×ˢ K)ᶜ)
    (fun p => norm_ne_zero_iff.1 (by simp [hs1])) (isOpen_univ.prod hS) hK'.isClosed.isOpen_compl
    (fun p hp => (hs p.2 hp.2.1 hp.2.2.1 hp.2.2.2).1.comp_snd)
    (fun p hp => ⟨univ, isPreconnected_univ, mem_univ _,
      prod_mono subset_rfl (singleton_subset_iff.2 hp.2), (1, p.2), ⟨mem_univ _, rfl⟩, by simp⟩)
    (by
      rw [compl_compl]
      exact hK'.inter_right (isClosed_Icc.preimage (hχc.comp continuous_snd)))
    (fun p hp => by
      rw [compl_compl] at hp
      exact ⟨mem_univ _, hKe hp.1.2, by linarith [hp.2.1], by linarith [hp.2.2]⟩)
  have hi : Continuous fun x : X => ((0 : ℝ), x) := by fun_prop
  have hc : ContinuousOn (fun x => ‖f (0, x)‖) e.source := fun x hx => by
    by_cases hx' : χ x ∈ Ioo 0 1
    · exact (hf (0, x) ⟨mem_univ _, hx, hx'⟩).slice.continuousAt_norm.continuousWithinAt
    · refine ((continuousAt_const (y := (1 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [(hC.isClosed.preimage hi).isOpen_compl.mem_nhds fun h1 => hx' (hCD h1).2.2,
        (isClosed_Icc.preimage hχc).isOpen_compl.mem_nhds fun h1 : χ x ∈ Icc (1 / 3) (2 / 3) =>
          hx' ⟨by linarith [h1.1], by linarith [h1.2]⟩] with y hy hy'
      obtain h1 | h1 := lt_or_ge (χ y) (1 / 3)
      · rw [hf0 _ hy h1, norm_one]
      · rw [hf1 _ hy (not_le.1 fun h2 => hy' ⟨h1, h2⟩), hs1]
  have hO := hc.isOpen_inter_preimage e.open_source (isOpen_compl_singleton (x := 0))
  obtain ⟨W, hmul, hW, h0⟩ := exists_isCovered_of_section hU hV hUmul hVmul hχc hO
    (fun _ _ => id) (fun _ _ => id) (hC.isClosed.preimage hi) (fun x hx => (hCD hx).2.2)
    (fun x => hf0 (0, x)) (fun x => hf1 (0, x)) fun x hx hx' =>
      ⟨(hf (0, x) ⟨mem_univ _, hx.1, hx'⟩).slice, norm_ne_zero_iff.1 hx.2.2,
        (hs x hx.1 hx'.1 hx'.2).2⟩
  exact ⟨_, hO, W, fun x hx => ⟨hKe hx, fun h1 => hz (0, x) (norm_eq_zero.1 h1) ⟨rfl, hx⟩⟩,
    inter_subset_left, hmul, hW, fun x _ => h0 x⟩

end FurtherProofs.Orbifold
