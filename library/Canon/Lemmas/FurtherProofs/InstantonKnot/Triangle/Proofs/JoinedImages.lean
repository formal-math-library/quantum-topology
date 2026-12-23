/-
Data which are joined in long necks, and their images under reflections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.JoinedPaths

/-!
# Joined data and reflections

Metrics and terms on two halves are joined in long necks.  The ends of paths on a half are joined
with a datum on the other one.  A reflection of the four-manifold gives a path from a joined datum
to a late datum and its image, whose number makes the composite of the maps of the halves homotopic
to zero, up to a factor.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsPathMap.congr`: the map of a path only depends on its
  ends at connections.
* `FurtherProofs.InstantonKnot.Bordism.eventually_exists_isJoinedAt_unit`: **joined data**.
* `FurtherProofs.InstantonKnot.Bordism.eventually_exists_isJoinedAt_image`: **joined data with a
  reflection**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

open QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Q : Perturbation F}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {X : LongNeck T' s T'' s' T r}
  {N K N' : FloerSlice}
  {W' : F'.Ends (slice (fun _ : Unit => N) fun _ : Unit => K) (endSign Unit Unit)}
  {W'' : F''.Ends (slice (fun _ : Unit => K) fun _ : Unit => N') (endSign Unit Unit)}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {V' : F'.Ends (Sum.elim (fun _ : Unit => K.datum) fun _ : Unit => N.datum)
    (Sum.elim (fun _ => 1) fun _ => -1)}
  {V'' : F''.Ends (Sum.elim (fun _ : Unit => K.datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {V : F.Ends (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {Q' : Perturbation F'} {Q'' : Perturbation F''} {o₀ : ∀ N : FloerSlice, N.datum.Signs}
  {n m n₁ m₁ n₂ m₂ : Unit → ℕ} {σ : SignSystem W Q o₀ n m} {σ' : SignSystem W' Q' o₀ n₁ m₁}
  {σ'' : SignSystem W'' Q'' o₀ n₂ m₂} {hX : X.JoinsEnds F V' V''} {hX' : X.HasOuterEnds V' V'' V}
  {S : Slab r} {ι : Type*} {l : Filter ι} {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} {ρ ρ₀ ρ₁ : ℝ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- **The map of a path** only depends on its ends at connections. -/
theorem IsPathMap.congr (h : ComparisonLaws σ 𝒟)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    {p q p' q' : Family F Unit} {f : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ}
    (hf : IsPathMap σ 𝒟 p q f) (hp : p.CoincidesAt () p' ()) (hq : q.CoincidesAt () q' ())
    (hp' : p'.IsRegularIn W Q 𝒟 0) (hq' : q'.IsRegularIn W Q 𝒟 0) : IsPathMap σ 𝒟 p' q' f := by
  obtain ⟨_, ⟨P, hP, h1, h2, rfl⟩, K, rfl⟩ := hf
  exact (h.isPathMap h𝒟 hp' hq' hP.toIsIn
    (fun t ht => (h1 t ht).mono fun m hm => hm.coincidesAt.trans hp)
    (fun t ht => (h2 t ht).mono fun m hm => hm.coincidesAt.trans hq) (U := univ)
    (fun _ _ => trivial) fun x z hz L hL hF hk =>
      hP.isRegularTo x z ⟨hz.1, hz.2.1⟩ L hL hF (hk.trans zero_le_one)).add_sub K

section Families

variable (hV : V.IsReindexed W (Equiv.refl _)) (hV' : V'.IsReindexed W' (Equiv.sumComm Unit Unit))
  (hV'' : V''.IsReindexed W'' (Equiv.refl _)) (hl : Tendsto a l atTop) (hρ₀ : 0 < ρ₀)
  (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
  (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁)
include hV hV' hV'' hl hρ₀ hQ hQl hQ₁

/-- **Joined data** exist in all late necks. -/
theorem eventually_exists_isJoinedAt_unit (hρ : 0 < ρ) (hQ' : (1, Q'.toFun) ∈ W'.lateData ρ)
    (hQ'' : (1, Q''.toFun) ∈ W''.lateData ρ) {p : Family F' Unit} {q : Family F'' Unit}
    (hp : p.IsIn W' Q' (W'.cylindricalData ρ)) (hq : q.IsIn W'' Q'' (W''.cylindricalData ρ)) :
    ∀ᶠ i in l, ∃ d : Family F Unit, d.IsIn W Q (W.cylindricalData ρ) ∧
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () p () q () := by
  refine (eventually_exists_isJoinedAt hV hV' hV'' (hX := hX) (hX' := hX') (S := S) (ha := ha) hl
    hρ₀ hQ hQl hQ₁ hρ hQ' hQ'' hp hq).mono
    fun i ⟨P, hP, hPj⟩ => ?_
  have hf : ContDiff ℝ ∞ fun _ : Unit => ((), ()) := contDiff_const
  obtain ⟨d, hd, hdr, h1, h2⟩ := hPj ((), ())
  exact ⟨P.comp hf, ⟨hP.toIsOver.comp hf, fun _ => hP.mem _⟩, d, hd, hdr,
    ⟨h1.metric_eq, h1.term_eq⟩, ⟨h2.metric_eq, h2.term_eq⟩⟩

/-- **The ends of a path on the left half** are joined with data on the right half. -/
theorem IsPathMap.eventually_exists_isJoinedAt_left {σ' : SignSystem W' Q' o₀ n₁ m₁}
    {p q : Family F' Unit} {f : (N.Generator →₀ ℂ) →ₗ[ℂ] K.Generator →₀ ℂ}
    (hf : IsPathMap σ' (W'.cylindricalData ρ) p q f) (hρ : 0 < ρ)
    (hQ' : (1, Q'.toFun) ∈ W'.lateData ρ) (hQ'' : (1, Q''.toFun) ∈ W''.lateData ρ)
    {c : Family F'' Unit} (hc : c.IsIn W'' Q'' (W''.cylindricalData ρ)) :
    ∀ᶠ i in l, (∃ d : Family F Unit, d.IsIn W Q (W.cylindricalData ρ) ∧
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () p () c ()) ∧
        ∃ d : Family F Unit, d.IsIn W Q (W.cylindricalData ρ) ∧
          (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () q () c () := by
  obtain ⟨a, ha', -⟩ := hf
  obtain ⟨-, -, -, p₁, q₁, ⟨hp₁, hpp₁, -⟩, ⟨hq₁, hqq₁, -⟩, -⟩ := ha'.exists_isRegularOver
  have h1 {p : Family F' Unit} (hp : p.IsIn W' Q' (W'.cylindricalData ρ)) :=
    eventually_exists_isJoinedAt_unit (hX := hX) (hX' := hX') (S := S) (ha := ha) hV hV' hV'' hl hρ₀
      hQ hQl hQ₁ hρ hQ' hQ'' hp hc
  exact ((h1 hp₁.toIsIn).and (h1 hq₁.toIsIn)).mono fun i h => h.imp
    (fun ⟨d, hd, h⟩ => ⟨d, hd, h.congr_left hpp₁.symm.coincidesAt⟩)
    fun ⟨d, hd, h⟩ => ⟨d, hd, h.congr_left hqq₁.symm.coincidesAt⟩

/-- **The ends of a path on the right half** are joined with data on the left half. -/
theorem IsPathMap.eventually_exists_isJoinedAt_right {σ'' : SignSystem W'' Q'' o₀ n₂ m₂}
    {p q : Family F'' Unit} {f : (K.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ}
    (hf : IsPathMap σ'' (W''.cylindricalData ρ) p q f) (hρ : 0 < ρ)
    (hQ' : (1, Q'.toFun) ∈ W'.lateData ρ) (hQ'' : (1, Q''.toFun) ∈ W''.lateData ρ)
    {c : Family F' Unit} (hc : c.IsIn W' Q' (W'.cylindricalData ρ)) :
    ∀ᶠ i in l, (∃ d : Family F Unit, d.IsIn W Q (W.cylindricalData ρ) ∧
      (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () c () p ()) ∧
        ∃ d : Family F Unit, d.IsIn W Q (W.cylindricalData ρ) ∧
          (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () c () q () := by
  obtain ⟨a, ha', -⟩ := hf
  obtain ⟨-, -, -, p₁, q₁, ⟨hp₁, hpp₁, -⟩, ⟨hq₁, hqq₁, -⟩, -⟩ := ha'.exists_isRegularOver
  have h1 {p : Family F'' Unit} (hp : p.IsIn W'' Q'' (W''.cylindricalData ρ)) :=
    eventually_exists_isJoinedAt_unit (hX := hX) (hX' := hX') (S := S) (ha := ha) hV hV' hV'' hl hρ₀
      hQ hQl hQ₁ hρ hQ' hQ'' hc hp
  exact ((h1 hp₁.toIsIn).and (h1 hq₁.toIsIn)).mono fun i h => h.imp
    (fun ⟨d, hd, e, he, h2, h3, h4⟩ =>
      ⟨d, hd, e, he, h2, h3, h4.congr hpp₁.symm.coincidesAt⟩)
    fun ⟨d, hd, e, he, h2, h3, h4⟩ => ⟨d, hd, e, he, h2, h3, h4.congr hqq₁.symm.coincidesAt⟩

end Families

/-- **Joined data with a reflection** have paths to late data and from these to their images.  Their
numbers make the composite of the maps of the halves homotopic to zero, up to a factor. -/
theorem eventually_exists_isJoinedAt_image {hV : V.IsReindexed W (Equiv.refl _)}
    {hV' : V'.IsReindexed W' (Equiv.sumComm Unit Unit)}
    {hV'' : V''.IsReindexed W'' (Equiv.refl _)} {χ : ι → ℤ}
    (hχ : LongNeck.IsNeckSign hX hX' S l ha (incomingFirst σ hV) (outgoingFirst σ' hV')
      (incomingFirst σ'' hV'') χ) (hl : Tendsto a l atTop) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hρ : 0 < ρ)
    (hQ : ∀ x ∈ Q.support, ρ ≤ W.time x) (hQl : Q.IsLocalOver W.time) (hQ₀ : W.IsLate Q.toFun ρ)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁)
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N)) {C : Set M} (hC : IsCompact C)
    (hC0 : ∀ x ∈ C, W.time x ≤ 0) {j : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hj : F.IsSymmetry (fun _ : ℝ => j) (fun _ => U) C) (hs : (hj.isEquivalence 0 hC).HasSign (-1))
    (hQ' : (1, Q'.toFun) ∈ W'.lateData ρ) (hQ'' : (1, Q''.toFun) ∈ W''.lateData ρ)
    {c' : Family F' Unit} (hc' : c'.IsRegularIn W' Q' (W'.cylindricalData ρ) 0)
    {c'' : Family F'' Unit} (hc'' : c''.IsRegularIn W'' Q'' (W''.cylindricalData ρ) 0) :
    ∀ᶠ i in l, ∃ (d s t : Family F Unit) (u v : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ),
      (d.IsIn W Q (W.cylindricalData ρ) ∧
        (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hX' S (ha i) d) () c' () c'' ()) ∧
      (s.IsRegularIn W Q (W.lateData ρ) 0 ∧
        (t.metric (), t.term ()) = hj.image (s.metric (), s.term ())) ∧
      IsPathMap σ (W.cylindricalData ρ) d s u ∧ IsPathMap σ (W.cylindricalData ρ) s t v ∧
        N'.orientation.differential ∘ₗ (v + 2 • u) + (v + 2 • u) ∘ₗ N.orientation.differential =
          (χ i * (-2 * homotopySign Unit) : ℂ) •
            (Entries.chainMap fun x y => (σ''.number hc''.toIsOver univ (limits x y) : ℂ)) ∘ₗ
              Entries.chainMap fun x y => (σ'.number hc'.toIsOver univ (limits x y) : ℂ) := by
  filter_upwards [eventually_exists_isJoinedAt_unit hV hV' hV'' (hX := hX) (hX' := hX') (S := S)
      (ha := ha) hl hρ hQ hQl hQ₁ hρ hQ' hQ'' hc'.toIsIn hc''.toIsIn,
    eventually_exists_isPathMap_image hχ hl hE hE₁ hE₂ hM hL hR hρ hQ hQl hQ₁ ho₀
      (isLateClosed_cylindricalData hρ) ⟨fun _ _ => rfl, fun A x hx => Q.eq_zero fun h =>
        (hQ x h).not_gt hx, hQ₀⟩ hC hC0 hj hs hc' hc''] with i ⟨d, hd, hdj⟩ h
  obtain ⟨s, t, u, v, ⟨h1, -, h2⟩, h3⟩ := h d hd hdj
  exact ⟨d, s, t, u, v, ⟨hd, hdj⟩, ⟨h1, h2⟩, h3⟩

end FurtherProofs.InstantonKnot.Bordism
