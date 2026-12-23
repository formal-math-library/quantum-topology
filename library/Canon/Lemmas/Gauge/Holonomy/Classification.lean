/-
Flat `SU(2)`-connections up to gauge and their holonomies up to conjugation.
-/
import Canon.Lemmas.Gauge.Holonomy.Transport
import Canon.Lemmas.Gauge.CoverStabilizer
import Canon.Lemmas.Gauge.Irreducible

/-!
# Flat connections and their holonomies

Two flat `SU(2)`-connections on a connected manifold are gauge equivalent exactly when their
holonomies at a point are conjugate, and a flat connection is irreducible exactly when the image
of its holonomy is not abelian.

## Main results

* `Gauge.GaugeEquivalent.symm_specialUnitary`, `Gauge.GaugeEquivalent.trans_specialUnitary`:
  gauge equivalence is symmetric and transitive.
* `Gauge.IsTransport.gaugeEquivalent_iff`: gauge equivalence is conjugacy of the holonomies.
* `Gauge.IsTransport.isIrreducible_iff`: irreducibility is an image which is not abelian.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set SU2Rep

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

/-- An element of `SU(2)` that commutes with two elements which do not commute with each other is
central. -/
theorem eq_one_or_neg_one_of_commute_of_not_commute {c a b : specialUnitaryGroup (Fin 2) ℂ}
    (ha : Commute c a) (hb : Commute c b) (hab : ¬ Commute a b) :
    (c : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (c : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  refine (vecPart_eq_zero_iff c).1
    (eq_zero_of_mem_su2_of_commute_of_not_commute (vecPart_mem _) a.2 b.2 ?_ ?_ ?_)
  · exact ((commute_iff_commute_vecPart c a.1).1 (congrArg Subtype.val ha.eq)).symm
  · exact ((commute_iff_commute_vecPart c b.1).1 (congrArg Subtype.val hb.eq)).symm
  · exact fun h => hab (Subtype.ext h)

/-- An abelian subset of `SU(2)` commutes with some element which is not central. -/
theorem exists_not_central_commute {s : Set (specialUnitaryGroup (Fin 2) ℂ)}
    (hs : ∀ a ∈ s, ∀ b ∈ s, Commute a b) :
    ∃ c : specialUnitaryGroup (Fin 2) ℂ, (c : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 ∧
      (c : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 ∧ ∀ a ∈ s, Commute c a := by
  by_cases hc : ∃ a ∈ s, (a : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 ∧
      (a : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1
  · obtain ⟨a, has, h1, h2⟩ := hc
    exact ⟨a, h1, h2, fun b hb => hs a has b hb⟩
  · simp only [not_exists, not_and, ne_eq, not_not] at hc
    have hm : su2Mat 1 0 0 ∈ specialUnitaryGroup (Fin 2) ℂ :=
      su2Mat_mem_specialUnitaryGroup (by norm_num)
    have hne : vecPart (su2Mat 1 0 0) ≠ 0 := by
      rw [vecPart_of_mem_su2 (su2Mat_mem 1 0 0), ne_eq, su2Mat_eq_zero_iff]
      simp
    refine ⟨⟨_, hm⟩, fun h => hne ((vecPart_eq_zero_iff ⟨_, hm⟩).2 (Or.inl h)),
      fun h => hne ((vecPart_eq_zero_iff ⟨_, hm⟩).2 (Or.inr h)), fun a ha => Subtype.ext ?_⟩
    by_cases h1 : (a : Matrix (Fin 2) (Fin 2) ℂ) = 1
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, h1, mul_one, one_mul]
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, hc a ha h1, mul_neg_one, neg_one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A A' A'' : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ τ' : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- Gauge equivalence of `SU(2)`-connections is symmetric. -/
theorem GaugeEquivalent.symm_specialUnitary (h : GaugeEquivalent A A') :
    GaugeEquivalent A' A := by
  obtain ⟨g, hg⟩ := h
  have hd := (GaugeTransformation.carries_iff g A A' g.isUnit').mp hg
  let k : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun x => star (g x)
      smooth' :=
        (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp_contMDiff
          g.smooth'
      mem' := fun x => (star (⟨g x, g.mem' x⟩ : specialUnitaryGroup (Fin 2) ℂ)).2
      isUnit' := fun x => (g.isUnit' x).star
      inverse_mem' := fun x => (isUnit_and_inverse_mem_specialUnitaryGroup
        (star (⟨g x, g.mem' x⟩ : specialUnitaryGroup (Fin 2) ℂ)).2).2 }
  refine ⟨k, (GaugeTransformation.carries_iff k A' A k.isUnit').mpr fun x v => ?_⟩
  have h1 := (mfderiv_mul_star_apply (I := I) (x := x) ((g.smooth' x).mdifferentiableAt (by simp))
    (mdifferentiableAt_const (c := (1 : Matrix (Fin 2) (Fin 2) ℂ)))).2 v
  have he : (fun y => (1 : Matrix (Fin 2) (Fin 2) ℂ) * star (g y)) = k.toFun :=
    funext fun y => one_mul _
  rw [he, hd x v, mfderiv_const] at h1
  refine h1.trans ?_
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) * star (g x * A' x ![v] - A x ![v] * g x) +
    (0 : Matrix (Fin 2) (Fin 2) ℂ) * star (g x) = _
  rw [zero_mul, add_zero, one_mul, star_sub, star_mul, star_mul, star_connection_apply,
    star_connection_apply]
  change -A' x ![v] * star (g x) - star (g x) * -A x ![v] =
    star (g x) * A x ![v] - A' x ![v] * star (g x)
  rw [neg_mul, mul_neg]
  abel

/-- Gauge equivalence of `SU(2)`-connections is transitive. -/
theorem GaugeEquivalent.trans_specialUnitary (h : GaugeEquivalent A A')
    (h' : GaugeEquivalent A' A'') : GaugeEquivalent A A'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := h'
  have hdg := (GaugeTransformation.carries_iff g A A' g.isUnit').mp hg
  have hdk := (GaugeTransformation.carries_iff k A' A'' k.isUnit').mp hk
  let gk : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := g.toFun * k.toFun
      smooth' := contDiff_mul.comp_contMDiff (g.smooth'.prodMk_space k.smooth')
      mem' := fun x => mul_mem (g.mem' x) (k.mem' x)
      isUnit' := fun x => (g.isUnit' x).mul (k.isUnit' x)
      inverse_mem' := fun x =>
        (isUnit_and_inverse_mem_specialUnitaryGroup (mul_mem (g.mem' x) (k.mem' x))).2 }
  refine ⟨gk, (GaugeTransformation.carries_iff gk A A'' gk.isUnit').mpr fun x v => ?_⟩
  have hd := (((g.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt.mul'
    ((k.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) hd).trans ?_
  change g x * NormedSpace.fromTangentSpace (k x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k.toFun x v) +
    NormedSpace.fromTangentSpace (g x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) g.toFun x v) * k x = _
  rw [hdg x v, hdk x v]
  change _ = g x * k x * A'' x ![v] - A x ![v] * (g x * k x)
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

section Flat

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- If the gauge transform of the transport of `A` by a function `k` is the transport of `A'`, the
function is a gauge transformation which carries `A` to `A'`. -/
theorem IsTransport.exists_carries_of_gauge (hA : A.IsFlat) (hA' : A'.IsFlat)
    (hτ : IsTransport A τ) {k : M → specialUnitaryGroup (Fin 2) ℂ}
    (hτ' : IsTransport A' (τ.gauge k)) :
    ∃ g : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ),
      g.Carries A A' ∧ ∀ x, g x = k x := by
  have : LocallyPathConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  have key : ∀ y₀ : M, ∃ (W : Set M) (h h'' : M → specialUnitaryGroup (Fin 2) ℂ),
      IsOpen W ∧ y₀ ∈ W ∧ IsPrimitiveOn A W h ∧ IsPrimitiveOn A' W h'' ∧
        ∀ y ∈ W, k y = (h y)⁻¹ * h'' y := by
    intro y₀
    obtain ⟨U, h, hU, -, hyU, hh⟩ := exists_isPrimitiveOn A hA y₀
    obtain ⟨U', h', hU', -, hyU', hh'⟩ := exists_isPrimitiveOn A' hA' y₀
    have hy0 : y₀ ∈ U ∩ U' := ⟨hyU, hyU'⟩
    refine ⟨pathComponentIn (U ∩ U') y₀, h, fun y => h y₀ * k y₀ * (h' y₀)⁻¹ * h' y,
      (hU.inter hU').pathComponentIn y₀, mem_pathComponentIn_self hy0,
      hh.mono (pathComponentIn_subset.trans inter_subset_left),
      (hh'.mono (pathComponentIn_subset.trans inter_subset_right)).const_mul _, fun y hy => ?_⟩
    have e1 := hτ hU hh hy.somePath fun t => (hy.somePath_mem t).1
    have e2 := hτ' hU' hh' hy.somePath fun t => (hy.somePath_mem t).2
    rw [PathTransport.gauge_toFun, e1] at e2
    calc k y = (h y)⁻¹ * h y₀ * k y₀ * ((k y₀)⁻¹ * ((h y₀)⁻¹ * h y) * k y) := by group
      _ = (h y)⁻¹ * h y₀ * k y₀ * ((h' y₀)⁻¹ * h' y) := by rw [e2]
      _ = _ := by group
  have hsm : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      fun y => (k y : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro y
    obtain ⟨W, h, h'', hW, hy, hh, hh'', he⟩ := key y
    have hs : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        (fun z => star (h z : Matrix (Fin 2) (Fin 2) ℂ)) y :=
      (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp_contMDiffAt
        (hh.contMDiffAt y hy)
    refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp_contMDiffAt
      (hs.prodMk_space (hh''.contMDiffAt y hy))).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hy] with z hz
    rw [he z hz]
    rfl
  let g : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun y => (k y : Matrix (Fin 2) (Fin 2) ℂ)
      smooth' := hsm
      mem' := fun y => (k y).2
      isUnit' := fun y => isUnit_of_mem_specialUnitaryGroup (k y).2
      inverse_mem' := fun y => (isUnit_and_inverse_mem_specialUnitaryGroup (k y).2).2 }
  refine ⟨g, (GaugeTransformation.carries_iff g A A' g.isUnit').mpr fun y v => ?_, fun y => rfl⟩
  obtain ⟨W, h, h'', hW, hy, hh, hh'', he⟩ := key y
  have hev : ((fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ)) * g.toFun) =ᶠ[𝓝 y]
      fun z => (h'' z : Matrix (Fin 2) (Fin 2) ℂ) := by
    filter_upwards [hW.mem_nhds hy] with z hz
    change ((h z * k z : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [he z hz, mul_inv_cancel_left]
  have hd := ((hh.hasMFDerivAt hy).mul'
    ((g.smooth' y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [hev.mfderiv_eq] at hd
  have h1 := (congrArg (fun L : TangentSpace I y →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
    hd).symm.trans (hh''.deriv_eq y hy v)
  change (h y : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace (g y)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) g.toFun y v) +
    NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ)) y v) * g y = _ at h1
  rw [hh.deriv_eq y hy v, ← hev.eq_of_nhds, Pi.mul_apply, ← eq_sub_iff_add_eq,
    mul_assoc (h y : Matrix (Fin 2) (Fin 2) ℂ), mul_assoc (h y : Matrix (Fin 2) (Fin 2) ℂ),
    ← mul_sub] at h1
  have h2 : star (h y : Matrix (Fin 2) (Fin 2) ℂ) * (h y : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (h y).2.1
  have h3 := congrArg (fun X => star (h y : Matrix (Fin 2) (Fin 2) ℂ) * X) h1
  simpa only [← mul_assoc, h2, one_mul] using h3

/-- Conjugate holonomies give a gauge transformation with the conjugating element as its value
at the base point. -/
theorem IsTransport.exists_carries_of_conj [PathConnectedSpace M] (hA : A.IsFlat)
    (hA' : A'.IsFlat) (hτ : IsTransport A τ) (hτ' : IsTransport A' τ') (x₀ : M)
    (c : specialUnitaryGroup (Fin 2) ℂ)
    (hc : ∀ γ, τ'.holonomyHom x₀ γ = c⁻¹ * τ.holonomyHom x₀ γ * c) :
    ∃ g : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ),
      g.Carries A A' ∧ g x₀ = c := by
  obtain ⟨k, hk, hkτ⟩ := PathTransport.exists_eq_gauge_of_forall_loop
    (τ.gauge fun _ => c) τ' x₀ fun p => by
      have h1 := hc (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      rw [← PathTransport.holonomyHom_gauge τ (fun _ => c) x₀,
        PathTransport.holonomyHom_mk, PathTransport.holonomyHom_mk] at h1
      exact inv_injective h1
  rw [PathTransport.gauge_gauge] at hkτ
  obtain ⟨g, hg, hgk⟩ := hτ.exists_carries_of_gauge hA hA' (hkτ ▸ hτ')
  exact ⟨g, hg, by rw [hgk, hk, mul_one]⟩

/-- Gauge equivalent flat connections have conjugate holonomies. -/
theorem IsTransport.holonomyHom_of_carries (hA : A.IsFlat) (hA' : A'.IsFlat)
    (hτ : IsTransport A τ) (hτ' : IsTransport A' τ') (x₀ : M)
    (g : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ)) (hg : g.Carries A A')
    (γ : FundamentalGroup M x₀) :
    τ'.holonomyHom x₀ γ = (⟨g x₀, g.mem' x₀⟩ : specialUnitaryGroup (Fin 2) ℂ)⁻¹ *
      τ.holonomyHom x₀ γ * ⟨g x₀, g.mem' x₀⟩ := by
  rw [(hτ'.unique hA' (hτ.gauge hA g hg))]
  exact PathTransport.holonomyHom_gauge τ _ x₀ γ

/-- **Gauge classes are conjugacy classes of holonomies.**  Two flat connections on a connected
manifold are gauge equivalent exactly when their holonomies at a point are conjugate. -/
theorem IsTransport.gaugeEquivalent_iff [PathConnectedSpace M] (hA : A.IsFlat) (hA' : A'.IsFlat)
    (hτ : IsTransport A τ) (hτ' : IsTransport A' τ') (x₀ : M) :
    GaugeEquivalent A A' ↔ ∃ c : specialUnitaryGroup (Fin 2) ℂ,
      ∀ γ, τ'.holonomyHom x₀ γ = c⁻¹ * τ.holonomyHom x₀ γ * c := by
  refine ⟨fun ⟨g, hg⟩ => ⟨_, hτ.holonomyHom_of_carries hA hA' hτ' x₀ g hg⟩, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨g, hg, -⟩ := hτ.exists_carries_of_conj hA hA' hτ' x₀ c hc
  exact ⟨g, hg⟩

/-- **Irreducibility.**  A flat connection on a connected manifold is irreducible exactly when the
image of its holonomy at a point is not abelian. -/
theorem IsTransport.isIrreducible_iff [PathConnectedSpace M] (hA : A.IsFlat)
    (hτ : IsTransport A τ) (x₀ : M) :
    A.IsIrreducible ↔ ∃ γ δ, ¬ Commute (τ.holonomyHom x₀ γ) (τ.holonomyHom x₀ δ) := by
  rw [Connection.isIrreducible_su2_iff_forall_commute]
  constructor
  · intro hirr
    by_contra hab
    simp only [not_exists, not_not] at hab
    obtain ⟨c, hc1, hc2, hc⟩ := exists_not_central_commute
      (s := range (τ.holonomyHom x₀)) (by rintro _ ⟨γ, rfl⟩ _ ⟨δ, rfl⟩; exact hab γ δ)
    obtain ⟨g, hg, hgc⟩ := hτ.exists_carries_of_conj hA hA hτ x₀ c fun γ => by
      rw [mul_assoc, ← (hc _ ⟨γ, rfl⟩).eq, inv_mul_cancel_left]
    rcases (forall_commute_specialUnitaryGroup_iff (g.mem' x₀)).mp (hirr g hg x₀) with h | h
    · exact hc1 (hgc.symm.trans h)
    · exact hc2 (hgc.symm.trans h)
  · rintro ⟨γ, δ, hne⟩ g hg x
    refine (forall_commute_specialUnitaryGroup_iff (g.mem' x)).mpr ?_
    set k : M → specialUnitaryGroup (Fin 2) ℂ := fun y => ⟨g y, g.mem' y⟩ with hk
    have hcomm : ∀ η, Commute (k x₀) (τ.holonomyHom x₀ η) := fun η => by
      have h1 := hτ.holonomyHom_of_carries hA hA hτ x₀ g hg η
      rw [mul_assoc] at h1
      exact eq_inv_mul_iff_mul_eq.1 h1
    have h0 := eq_one_or_neg_one_of_commute_of_not_commute (hcomm γ) (hcomm δ) hne
    have e : (τ.gauge k).toFun (PathConnectedSpace.somePath x₀ x) =
        τ.toFun (PathConnectedSpace.somePath x₀ x) := by
      rw [← hτ.unique hA (hτ.gauge hA g hg)]
    set P := τ.toFun (PathConnectedSpace.somePath x₀ x)
    rw [PathTransport.gauge_toFun, mul_assoc, inv_mul_eq_iff_eq_mul] at e
    have hcen : Commute (k x₀) P := Subtype.ext (by
      rcases h0 with h | h <;> simp [h])
    have hx : k x = k x₀ := by
      rw [hcen.eq] at e
      exact mul_left_cancel e
    change ((k x : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
      ((k x : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1
    rw [hx]
    exact h0

end Flat

end

end Gauge
