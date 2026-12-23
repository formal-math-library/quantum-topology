/-
Borders of sections over `ℝ × S³` are moved in time.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.Shift

/-!
# Borders which are moved in time

A border of smooth sections with compact support is moved in time.  If the slices of a cobordism do
not change after some time, then borders over the cylinder over the last slice, moved far out, are
borders over the cobordism.

## Main results

* `SingularInstanton.SobolevData.IsTestBorder.eventually_transport`: **moved borders**.
* `SingularInstanton.classBorder_transport`, `SingularInstanton.classBorder_append`: their classes.
* `SingularInstanton.SobolevData.isTransportSign_iff_of_eventually`: transported signs.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Set MeasureTheory Filter

noncomputable section

namespace SingularInstanton

variable {b c : Border PairPath PairPath}

/-- The sections `η` and `u` are moved in time. -/
theorem integralAgainst_shift (c : ℝ) (η u : PairPath) :
    integralAgainst η (shift (-c) u) = integralAgainst (shift c η) u := by
  let f (p : ℝ × EuclideanSpace ℝ (Fin 4)) (w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ℝ :=
    ⟪(valueAt η p).1, w.1⟫ + ∑ a, ⟪(valueAt η p).2 a, w.2 a⟫
  have h := (measurePreserving_cylinderMeasure c).integral_comp
    ((measurableEmbedding_subRight c).prodMap .id) fun p => f p (valueAt (shift (-c) u) p)
  refine h.symm.trans (integral_congr_ae (.of_forall fun p => congrArg (f (p.1 - c, p.2)) ?_))
  exact congrArg (fun t => valueAt u (t, p.2)) (by ring : p.1 - c - -c = p.1)

/-- The border of classes of two borders, one after the other. -/
theorem classBorder_append :
    classBorder (b.append c) = (classBorder b).append (classBorder c) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := c
  have h : (fun j => toClass (Fin.append ψ ψ' j)) =
      Fin.append (fun j => toClass (ψ j)) fun j => toClass (ψ' j) :=
    funext (Fin.addCases (fun j => by simp) fun j => by simp)
  exact congrArg (fun φ => (⟨m + m', n + n', φ, _, _⟩ : Border SectionClass SectionClass)) h

section Cylinder

variable {V : Set ℍ[ℝ]} {G : Gram}

/-- Smooth sections are moved in time before or after their classes are taken. -/
theorem toClass_shift {φ : PairPath} (hφ : φ ∈ (cylinderData V G).testSections) (r : ℝ) :
    toClass (shift r φ) = mapClass (shift r) (toClass φ) := by
  refine AEEqFun.ext ?_
  filter_upwards [coeFn_toClass (SobolevData.aestronglyMeasurable_of_test
    (shift_mem_testSections r hφ)), coeFn_mapClass_shift r (toClass φ),
    (measurePreserving_cylinderMeasure r).quasiMeasurePreserving.ae
      (coeFn_toClass (SobolevData.aestronglyMeasurable_of_test hφ))] with p h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- The border of classes of a border which is moved in time. -/
theorem classBorder_transport (hb : (cylinderData V G).IsTestBorder b) (r r' : ℝ) :
    classBorder (b.transport (shift r) (shift r')) =
      (classBorder b).transport (mapClass (shift r)) (mapClass (shift r')) := by
  refine congrArg₂ (fun ψ Q => (⟨b.m, b.n, ψ, Q, b.M⟩ : Border SectionClass SectionClass))
    (funext fun j => toClass_shift (hb.1 j) r) (funext fun u => funext fun i => ?_)
  obtain ⟨η, -, hη⟩ := hb.2 i
  refine (congrFun hη _).symm.trans (Eq.trans (integral_congr_ae ?_) (congrFun hη _))
  filter_upwards [coeFn_mapClass_shift r' u] with p hp
  have h1 : valueAt (ofClass (mapClass (shift r') u)) p = valueAt (shift r' (ofClass u)) p :=
    (valueAt_ofClass _ p).trans (hp.trans (valueAt_ofClass u _).symm)
  rw [h1]

end Cylinder

namespace SobolevData

variable {S S' : SobolevData}

/-- Complex borders have an even number of unknowns and equations. -/
theorem IsComplexFraming.even {D J JT : PairPath → PairPath} (hb : S.IsComplexFraming D J JT b) :
    Even b.m ∧ Even b.n := by
  obtain ⟨ε, k, l, ψ, Q, M, h, -⟩ := hb.2.exists
  have h1 : b.m = k * 2 := congrArg (fun b : Border SectionClass SectionClass => b.m) h
  have h2 : b.n = l * 2 := congrArg (fun b : Border SectionClass SectionClass => b.n) h
  exact ⟨h1 ▸ even_two.mul_left k, h2 ▸ even_two.mul_left l⟩

/-- The functions of two borders side by side. -/
theorem append_mem_testForms (hb : ∀ i, (fun u => b.Q u i) ∈ S.testForms)
    (hc : ∀ i, (fun u => c.Q u i) ∈ S.testForms) (i : Fin (b.append c).n) :
    (fun u => (b.append c).Q u i) ∈ S.testForms :=
  i.addCases (fun j => (funext fun u => Fin.append_left (b.Q u) (c.Q u) j).symm ▸ hb j)
    fun j => (funext fun u => Fin.append_right (b.Q u) (c.Q u) j).symm ▸ hc j

section Moved

variable {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {V : Set ℍ[ℝ]} (hS : ∀ t, S.slice t = V)
  (h : ∀ C, ∀ᶠ i in l, ∀ t, |t| ≤ C → S'.slice (t + τ i) = V)

include hS h

/-- **Smooth sections with compact support** which are moved to times where the slices are the
same. -/
theorem eventually_shift_mem {φ : PairPath} (hφ : φ ∈ S.testSections) :
    ∀ᶠ i in l, shift (τ i) φ ∈ S'.testSections := by
  obtain ⟨h1, h2, h3, K, hK, hKV, h0⟩ := hφ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine (h C).mono fun i hi => ?_
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => (p.1 - τ i, p.2) := by fun_prop
  refine ⟨h1.comp hc.contDiffOn fun _ hp => hp, fun a => (h2 a).comp hc.contDiffOn fun _ hp => hp,
    fun t => h3 (t - τ i), (fun p => (p.1 + τ i, p.2)) '' K, hK.image (by fun_prop), ?_,
    fun t x hx => h0 _ x fun h4 => hx ⟨_, h4, by simp⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [hi p.1 (hC p hp), ← hS p.1]
  exact hKV p hp

/-- **Borders** which are moved to times where the slices are the same. -/
theorem IsTestBorder.eventually_transport (hb : S.IsTestBorder b) :
    ∀ᶠ i in l, S'.IsTestBorder (b.transport (shift (τ i)) (shift (-τ i))) := by
  choose η hη hη' using hb.2
  filter_upwards [eventually_all.2 fun j => eventually_shift_mem hS h (hb.1 j),
    eventually_all.2 fun j => eventually_shift_mem hS h (hη j)] with i h1 h2
  refine ⟨h1, fun j => ⟨_, h2 j, funext fun u => ?_⟩⟩
  exact (integralAgainst_shift (τ i) (η j) u).symm.trans (congrFun (hη' j) _)

end Moved

/-- **Transported signs** which are given for each small weight by late times. -/
theorem isTransportSign_iff_eventually {D : ℝ → ℝ → PairPath → PairPath} {U₀ : ℝ → Set SectionClass}
    {b b' : ℝ → Border PairPath PairPath} {s : ℤ} {σ : ℝ → ℤ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      (∀ r ∈ Icc (0 : ℝ) 1, S.domain (D T r) ε = U₀ ε) ∧ ∀ s, TransportSign
        (fun r => S.extend (D T r) ε) (U₀ ε) (S.values ε) S.forms (classBorder (b T))
          (classBorder (b' T)) s ↔ s = σ ε) :
    S.IsTransportSign D b b' s ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ), s = σ ε := by
  have h0 : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  have h' {ε T : ℝ} (hD : ∀ r ∈ Icc (0 : ℝ) 1, S.domain (D T r) ε = U₀ ε) :
      ⋂ r ∈ Icc (0 : ℝ) 1, S.domain (D T r) ε = U₀ ε := by
    rw [iInter₂_congr hD, biInter_const h0]
  refine eventually_congr (h.mono fun ε h1 => ⟨fun ⟨T₀, h2⟩ => ?_, ?_⟩)
  · obtain ⟨T, ⟨h3, h4⟩, h5⟩ := (h1.and (eventually_ge_atTop T₀)).exists
    have h6 := h2 T h5
    rw [h' h3] at h6
    exact (h4 s).1 h6
  · rintro rfl
    refine eventually_atTop.1 (h1.mono fun T h2 => ?_)
    rw [h' h2.1]
    exact (h2.2 _).2 rfl

/-- **Transported signs** are given by small weights and late times. -/
theorem isTransportSign_iff_of_eventually {D : ℝ → ℝ → PairPath → PairPath}
    {U₀ : ℝ → Set SectionClass} {b b' : ℝ → Border PairPath PairPath} {s σ : ℤ}
    (hD : ∀ T r ε, S.domain (D T r) ε = U₀ ε)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ s, TransportSign
      (fun r => S.extend (D T r) ε) (U₀ ε) (S.values ε) S.forms (classBorder (b T))
        (classBorder (b' T)) s ↔ s = σ) : S.IsTransportSign D b b' s ↔ s = σ :=
  (isTransportSign_iff_eventually (σ := fun _ => σ) (h.mono fun ε h1 => h1.mono fun T h2 =>
    ⟨fun r _ => hD T r ε, h2⟩)).trans eventually_const

end SobolevData

end SingularInstanton
