/-
The relation of the surgery triangle between data with two reflections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.LateClosed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Laws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.TwoModels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.OffData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.LateReflection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.LatitudeModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Reflections

/-!
# The relation of the triangle for all data

Two lines of the projective plane have reflections of the four-manifold of a surgery triangle.  On a
model which is joined along a thin circle of latitude the numbers of the paths from late data to
their images are known.  The numbers do not depend on the model, and paths between data are additive
up to homotopy.  So the relation of the triangle holds for all data.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsIsomorphism.symm`: the inverse of an isomorphism.
* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.eventually_exists_bijective`: **the relation**.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold Function
open Kirby (ProjectivePlane)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The inverse of an isomorphism** of bordisms. -/
theorem Bordism.IsIsomorphism.symm {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X X' : Bordism N N'} {j : OpenPartialHomeomorph X.Space X'.Space}
    {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : X.IsIsomorphism X' j U) :
    X'.IsIsomorphism X j.symm fun y => (U (j.symm y)).symm := by
  have h1 {x : X.Space} {y : X'.Space} (hx : j x = y ∧ U x = .refl ℝ ℍ[ℝ]) :
      j.symm y = x ∧ (U (j.symm y)).symm = .refl ℝ ℍ[ℝ] := by
    obtain ⟨rfl, hU⟩ := hx
    rw [j.left_inv (h.source_eq.ge (mem_univ x)), hU]
    exact ⟨rfl, rfl⟩
  exact {
    source_eq := h.target_eq
    target_eq := h.source_eq
    isPositive := h.isPositive.symm
    map_mul := fun y p q => (U (j.symm y)).injective (by simp [h.map_mul])
    isCovered := h.isCovered.symm h.isPositive.contMDiffOn_symm
    exists_incoming := fun i => (h.exists_incoming i).imp fun r hr p hp => h1 (hr p hp)
    exists_outgoing := fun k => (h.exists_outgoing k).imp fun r hr p hp => h1 (hr p hp) }

namespace Circuit

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} {hτ : IsTube τ}

/-- Where one of the three parts is small the imbalance is not zero. -/
private theorem imbalance_ne_zero_of_share_lt {p : ProjectivePlane} {i : Fin 3}
    (hp : share i p < 1 / 5) : imbalance p ≠ 0 := fun h => by
  have h1 := sum_share p
  rw [Finset.sum_congr rfl fun j _ => share_eq_of_imbalance_eq_zero h j i] at h1
  norm_num at h1
  linarith

/-- **Reflections correspond** if they are the same in the coordinates. -/
theorem IsReflection.apply_comm {M M' : Type*} {a : M → Circuit hτ} {i : Fin 3} {b : ℝ}
    {r : M → M} (h : IsReflection hτ a i b r) (ha : Injective a) {f : M' → M} {r' : M' → M'}
    (h' : IsReflection hτ (a ∘ f) i b r') (hb : 1 ≤ b) (x : M') : f (r' x) = r (f x) := by
  set u : ℝ → Circle := fun s => phase 1 (b * s)
  by_cases hq : ∃ q : planePart, a (f x) = plane hτ q ∧ b * share i q < 1 / 5
  · obtain ⟨q, h1, h2⟩ := hq
    have h3 : share i (planeTurn i u q) < 1 / 5 := by
      rw [share_planeTurn]
      exact (le_mul_of_one_le_left (share_nonneg i q) hb).trans_lt h2
    have h4 := imbalance_ne_zero_of_share_lt h3
    exact ha ((h'.apply_eq (q' := ⟨_, h4⟩) h1 rfl).trans (h.apply_eq h1 rfl).symm)
  · push Not at hq
    rw [h.apply_eq_self fun q hq' => hq q hq', h'.apply_eq_self fun q hq' => hq q hq']

end Circuit

/-- Terms which begin later. -/
private theorem lateData_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} {R R' : ℝ} (h : R ≤ R') : W.lateData R' ⊆ W.lateData R := fun _ hz =>
  ⟨hz.1, fun A x hx => hz.2.1 A x (hx.trans_le h), hz.2.2.mono fun _ hx => hx.trans_le h⟩

/-- The relation from that of multiples with the factor `c`. -/
private theorem exists_bijective_of_sub_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℂ}
    (hc : c * c = 1) {D B L L' n n' a : V →ₗ[ℂ] V} (hB : Bijective B)
    (h : c • n - c • n' = B + D ∘ₗ L - L ∘ₗ D) (ha : a = 2 • 0 + n - n' + (D ∘ₗ L' - L' ∘ₗ D)) :
    ∃ B L : V →ₗ[ℂ] V, Bijective B ∧ a = B + D ∘ₗ L - L ∘ₗ D := by
  refine ⟨c • B, L' + c • L, ⟨fun x y hxy => hB.1 ?_, fun y => ?_⟩, ?_⟩
  · have h1 := congrArg (c • ·) hxy
    simpa [smul_smul, hc] using h1
  · obtain ⟨x, hx⟩ := hB.2 (c • y)
    exact ⟨x, by simp [hx, smul_smul, hc]⟩
  · have h1 := congrArg (c • ·) h
    simp only [smul_sub, smul_add, smul_smul, hc, one_smul] at h1
    simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp]
    linear_combination (norm := module) ha + h1

namespace IsTriangle.IsBundle

open Circuit Join Bordism QuaternionBundle.Ends

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T₀ : MetricFrame (𝓡 4) (Circuit hτ) 4} {F₀ : QuaternionBundle T₀} {b : Fin 3 → ℝ}

/-- **The relation of the triangle** for late data `g l` and their images `g' l`. -/
theorem eventually_exists_bijective (hF : h.IsBundle F₀) (hb : h.IsTwisted b)
    {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ} {k : Fin 3}
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hσ : ∀ {X : Bordism (fun _ : Unit => N k) fun _ : Unit => N k} (m : X.Model)
      (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r'))
    {X : Bordism (fun _ : Unit => N k) fun _ : Unit => N k}
    {a : OpenPartialHomeomorph X.Space (Circuit hτ)}
    (hX : X.IsEmbedded F₀ (between hτ k (k + 3)) (fun _ => earlyEnd (neck hτ (h.isFilling k)))
      (fun _ => lateEnd (neck hτ (h.isFilling k))) a) :
    ∀ᶠ β : ℝ in atTop, ∀ (m : X.Model) {i : Fin 2 → Equiv.Perm X.Space}
      {U : Fin 2 → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Fin 2 → Set X.Space}
      (hi : ∀ l, m.bundle.IsSymmetry (fun _ : ℝ => i l) (fun _ => U l) (C l))
      (hC : ∀ l, IsCompact (C l)), (∀ l, ((hi l).isEquivalence 0 (hC l)).HasSign (-1)) →
      (∀ l, IsReflection hτ a (k + 1 + l.castSucc) β (i l)) →
      ∃ ρ, ∀ {R}, ρ < R → ∀ {Q : Perturbation m.bundle}, m.ends.IsLateTerm Q R →
        ∀ (σ : SignSystem m.ends Q o₀ r r') {R₁ : ℝ}, 0 < R₁ → R₁ ≤ R →
        ∀ {K : Fin 2 → Set X.Space}
          {𝒟 : Fin 2 → Set (m.frame.Stretch × ((X.Space → FormSpace) → X.Space → FormSpace))},
        (∀ l, C l ⊆ interior (K l)) → (∀ l, Disjoint Q.support (K l)) →
        (∀ l, m.ends.IsLateClosed (𝒟 l) R₁) →
        (∀ l, ∀ z ∈ 𝒟 l, m.bundle.IsTermOff (K l) z.2 ∧ (hi l).image z ∈ m.ends.slicedData R) →
        ∀ {g g' : Fin 2 → Family m.bundle Unit}
          {c : Fin 2 → Module.End ℂ ((N k).Generator →₀ ℂ)}
          {w : Module.End ℂ ((N k).Generator →₀ ℂ)},
          (∀ l, (g l).IsRegularIn m.ends Q (𝒟 l) 0) →
          (∀ l, ((g' l).metric (), (g' l).term ()) =
            (hi l).image ((g l).metric (), (g l).term ())) →
          (∀ l, IsPathMap σ (m.ends.slicedData R) (g l) (g' l) (c l)) →
          IsPathMap σ (m.ends.slicedData R) (g 0) (g 1) w →
          ∃ B L : Module.End ℂ ((N k).Generator →₀ ℂ), Function.Bijective B ∧
            c 0 - c 1 - 2 • w = B + (N k).orientation.differential ∘ₗ L -
              L ∘ₗ (N k).orientation.differential := by
  obtain ⟨X', j, U', m', hj, hL⟩ := hF.exists_latitudeModel hb (r := r) (r' := r') ho₀ hX
  filter_upwards [hL, eventually_ge_atTop 1] with β hL hβ m i U C hi hC hs hr
  obtain ⟨i', V', C', hi', hC', hr', ρ₁, h1⟩ := hL
  have ha : Injective a := fun x y hxy =>
    a.injOn (hX.source_eq.ge (mem_univ x)) (hX.source_eq.ge (mem_univ y)) hxy
  obtain ⟨ρ₂, h2⟩ := hj.symm.exists_isPathNumber m' m hi' hi hC
    fun l x => (hr l).apply_comm ha (hr' l) hβ x
  choose ρ₃ h3 using fun l => ((hC' l).image m'.ends.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max (max ρ₁ ρ₂) (max (max (ρ₃ 0) (ρ₃ 1)) 0), fun {R} hR {Q} hQ σ {R₁} hR₁ hR₁R {K 𝒟} hCK
    hQK h𝒟 h𝒟' {g g' c w} hg hg' hc hw => ?_⟩
  obtain ⟨⟨hR1, hR2⟩, ⟨hR3, hR4⟩, hR0⟩ : (ρ₁ < R ∧ ρ₂ < R) ∧ (ρ₃ 0 < R ∧ ρ₃ 1 < R) ∧ 0 < R := by
    simpa only [max_lt_iff] using hR
  -- one late datum on the two models
  obtain ⟨Q', hQ1, hQ2, hQ3, hQ4⟩ := m'.ends.exists_isLate hR0
  have hQ' : m'.ends.IsLateTerm Q' R := ⟨hQ1, hQ2, hQ3, _, hQ4⟩
  obtain ⟨σ'⟩ := hσ m' Q'
  obtain ⟨p', p, hp', hp, -, hp1, hpl', hpl, h4⟩ := h2 hR2 hQ' hQ
  obtain ⟨e, he⟩ := h4 σ' σ
  -- its images
  have h5 (l : Fin 2) : C' l ⊆ interior {x | m'.ends.time x < R} := fun x hx =>
    (isOpen_lt m'.ends.isEndSystem.contMDiff.continuous continuous_const).interior_eq.superset
      ((h3 l ⟨x, hx, rfl⟩).trans_lt (by fin_cases l; exacts [hR3, hR4]))
  have hp0 : p'.IsRegularIn m'.ends Q' {(p'.metric (), p'.term ())} 0 :=
    ⟨⟨hp'.toIsOver, fun _ => rfl⟩, hp'.isRegularTo⟩
  choose q' _ hq' using fun l => hp0.exists_image (𝒟' := univ) (hC' l) (h5 l)
    (disjoint_left.2 fun x hx hx' => (hQ1 x hx).not_gt hx') (hi' l) fun z hz =>
      ⟨hz ▸ isTermOff_of_mem_lateData (z := (1, p'.term ())) hpl' hR0 fun _ => id, mem_univ _⟩
  have hpD (l : Fin 2) : p.IsRegularIn m.ends Q (𝒟 l) 0 := ⟨⟨hp.toIsOver, fun _ =>
    (h𝒟 l).lateData_subset (lateData_subset hR₁R (hp1 ▸ hpl))⟩, hp.isRegularTo⟩
  choose q _ hq using fun l => (hpD l).exists_image (hC l) (hCK l) (hQK l) (hi l) (h𝒟' l)
  choose n hn hn' using fun l => he l (q' l) (q l) (hq' l ()) (hq l ())
  obtain ⟨B, L', hB, h6⟩ := h1 hR1 hQ' σ' hp' hpl' (fun l => hq' l ()) fun l => (hn' l).isPathMap
  -- the relation on the first model
  have hm := m.comparisonLaws ho₀ hQ.isLate σ
  obtain ⟨L₂, h7⟩ := hm.exists_eq_of_reflections (fun l => comparisonLaws_of_isLateClosed σ ho₀
    (by simp) (fun _ => m.exists_time_pos) (h𝒟 l) hR₁ (lateData_subset hR₁R ⟨fun _ _ => rfl,
      fun A x hx => Q.eq_zero fun h => (hQ.le_time x h).not_gt hx, hQ.isLate⟩)) hi hC hs hCK hQK
    (fun l z hz => ⟨slicedData_mono hR₁R
      (cylindricalData_subset hR₁ ((h𝒟 l).subset_cylindricalData hz)),
        h𝒟' l z hz⟩) hg hg' (p := fun _ => p) hpD (fun l => hq l ()) hc hw
          (fun l => (hn l).isPathMap) (hm.isPathMap_zero hp)
  have h8 (n : Entries (fun _ : Unit => N k) fun _ : Unit => N k) :
      ((e : ℤ) • n).chainMap = ((e : ℤ) : ℂ) • n.chainMap := by
    rw [← Entries.chainMap_smul, ← Int.cast_smul_eq_zsmul ℂ]
  rw [h8, h8] at h6
  exact exists_bijective_of_sub_eq (c := ((e : ℤ) : ℂ)) (by norm_cast; simp) hB h6 h7

end IsTriangle.IsBundle

end FurtherProofs.InstantonKnot
