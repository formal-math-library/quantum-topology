/-
The two halves of a join are inverse to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.AnnulusSum
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.CapSum
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.CollaredRing
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.MiddleSum
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FormPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LateCounts

/-!
# The halves of a join are inverse to each other

A closed three-orbifold `Y` is cut along two copies of the surface `S` and glued again crosswise.
The join of the cylinder over `Y` is a bordism from `Y` to the new three-orbifold, followed by one
back.  So the numbers of solutions on these bordisms, modulo automorphisms, are matrices which are
inverse to each other, up to a boundary.

The join is also the cylinder without two tubes, with an annulus, and this is the cylinder if the
annulus is replaced by two discs.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.sum_mul_sub_one_mem_range_boundary`: **the halves.**
-/

open scoped Manifold Quaternion
open Set Real Function Module

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far)
open OrbifoldSpace

/-- Numbers after given ones. -/
private theorem exists_later {ι κ : Type*} [Finite ι] [Finite κ] {ρ : ι → ℕ} (hρ : Injective ρ) :
    ∃ σ : κ → ℕ, Injective (Sum.elim ρ σ) ∧ ∀ i k, ρ i < σ k := by
  obtain ⟨n, hn⟩ := (finite_range ρ).bddAbove
  have hn (i : ι) : ρ i ≤ n := hn (mem_range_self i)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have h1 (i : ι) (k : κ) : ρ i < n + 1 + e k := by linarith [hn i, (e k : ℕ).zero_le]
  exact ⟨fun k => n + 1 + e k, hρ.sumElim (fun k l h => e.injective (Fin.ext (by simpa using h)))
    fun i k => (h1 i k).ne, h1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {S Y : Type}
  [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3}
  {TS : MetricFrame J S 2} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {ι η : Type} [Fintype ι] [Fintype η] [DecidableEq ι]
  [DecidableEq η] {N : ι → FloerSlice} {K : η → FloerSlice} {SN : ∀ j, (N j).Symmetry}
  {SK : ∀ j, (K j).Symmetry} {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {k : ∀ j, (K j).Space → S × Circle} {n : ∀ j, (K j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ} {ξ : S → ℍ[ℝ]} {b : ℝ} {ρ : ι → ℕ} {σ : η ⊕ η → ℕ}

omit [J.Boundaryless] [CompactSpace S] [T2Space Y] [CompactSpace Y] [Fintype ι] [DecidableEq ι] in
/-- There are slices. -/
private theorem IsCollared.nonempty (hu : IsCollared G F u SN y m α) : Nonempty ι :=
  have ⟨s⟩ := (inferInstance : Nonempty S)
  have ⟨p, _⟩ := hu.isDivision.bijective.2 (u true (0, s))
  ⟨p.1⟩

omit [J.Boundaryless] in
/-- The complement of two tubes, with the numbers of solutions on it. -/
private theorem IsCollared.exists_isOrbitCount (hu : IsCollared G F u SN y m α)
    (hK : IsRingSymmetry G SK k n) (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S)))
    (hρ : Injective (Sum.elim ρ σ)) (hb : far ≤ b) :
    ∃ (L : Bordism (Sum.elim N noSlice) (Sum.elim N (Sum.elim K K))) (a : _) (V : _)
      (w : L.OrientingForm (Sum.rec SN noSymmetry) (Sum.rec SN (Sum.rec SK SK))) (c : _),
      L.IsPart F.cylinder {x | ∀ o p, tube (u o) p = x → exp π < ‖toPlane p‖}
        (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
        (Sum.rec (fun j p => (p.1 + b, y j p.2))
          (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)))
            fun j p => tube (u true) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2))))
        (Sum.rec (fun j p => m j p.2) fun i => i.elim)
        (Sum.rec (fun j p => m j p.2) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)) a V ∧
      w.IsFrom T.cylinder a α ∧
      L.IsOrbitCount (Sum.elim ρ isEmptyElim) (Sum.elim ρ σ) w c := by
  have := hu.nonempty
  have hN (N : FloerSlice) : Nonempty (SliceType.datum N).Slice :=
    inferInstanceAs (Nonempty N.Space)
  obtain ⟨_, L, _, _, _, _, a, _, _, V, _, -, -, hL, -⟩ := exists_capsCut (𝒮 := FloerSlice)
    hu.isDivision.hasIndexStep hu.isDivision hu.isPair hu.agreesAlong hK.isRing hb
  have hτ {t : ℝ} (ht : 1 < t) : ContinuousAt (fun t : ℝ => (-(1 + t)⁻¹ - 1) / 2) t :=
    (((continuousAt_const.add continuousAt_id).inv₀ (by simp; linarith)).neg.sub
      continuousAt_const).div_const 2
  obtain ⟨w, hw⟩ := hL.exists_orientingForm (S := Sum.rec SN noSymmetry)
    (S' := Sum.rec SN (Sum.rec SK SK)) hu.isOrientingForm
    (Sum.rec (fun j => ⟨0, fun p _ => hu.isFormNear_add j (-b) p⟩) fun i => i.elim)
    (Sum.rec (fun j => ⟨0, fun p _ => hu.isFormNear_add j b p⟩)
      (Sum.rec (fun j => ⟨1, fun p hp => hu.isFormNear_polar hK hS (hτ hp) false false⟩)
        fun j => ⟨1, fun p hp => hu.isFormNear_polar hK hS (hτ hp) true false⟩))
  obtain ⟨c, hc⟩ := Bordism.exists_isOrbitCount (r := Sum.elim ρ isEmptyElim)
    (r' := Sum.elim ρ σ) w ((hρ.comp Sum.inl_injective).sumElim (injective_of_subsingleton _)
      fun _ => isEmptyElim) hρ
  exact ⟨L, a, V, w, c, hL, hw, hc⟩

omit [J.Boundaryless] [DecidableEq ι] in
/-- The product of `S` and a disc, with the number of solutions on it. -/
private theorem IsRingSymmetry.exists_isOrbitCount [Nonempty ι] (hu : IsCollared G F u SN y m α)
    (hK : IsRingSymmetry G SK k n) (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) :
    ∃ (C : Bordism (Sum.elim K noSlice) (Sum.elim noSlice noSlice : Empty ⊕ Empty → FloerSlice))
      (a : _) (V : _) (w : C.OrientingForm (Sum.rec SK noSymmetry) (Sum.rec noSymmetry noSymmetry))
      (s : _) (s' : _) (c : _), C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < exp π}
        (Sum.rec (fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)) fun i => i.elim)
        (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun i => i.elim)
        (Sum.rec (fun i => i.elim) fun i => i.elim) a V ∧
      w.IsFrom TS.cylinder.cylinder a (fun _ => areaForm) ∧ C.IsOrbitCount s s' w c := by
  have hN (N : FloerSlice) : Nonempty (SliceType.datum N).Slice :=
    inferInstanceAs (Nonempty N.Space)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, hC⟩ := exists_capsCut (𝒮 := FloerSlice)
    hu.isDivision.hasIndexStep hu.isDivision hu.isPair hu.agreesAlong hK.isRing le_rfl
  obtain ⟨_, C, _, _, _, _, _, _, a, _, _, V, _, -, -, -, -, hC, -⟩ :=
    exists_caps hu.isPair hu.agreesAlong hC
  obtain ⟨w, hw⟩ := hC.exists_orientingForm (S := Sum.rec SK noSymmetry)
    (S' := Sum.rec noSymmetry noSymmetry) (isOrientingForm_areaForm (TS := TS))
    (Sum.rec (fun j => ⟨0, fun p _ => hK.isFormNear_of_eq hS (.of_forall fun _ => rfl)⟩)
      fun i => i.elim) (Sum.rec (fun i => i.elim) fun i => i.elim)
  obtain ⟨s, hs⟩ := exists_injective_nat (η ⊕ Empty)
  obtain ⟨c, hc⟩ := Bordism.exists_isOrbitCount w hs (injective_of_subsingleton isEmptyElim)
  exact ⟨C, a, V, w, s, _, c, hC, hw, hc⟩

/-- The number of solutions on the product of `S` and a disc is a sign. -/
private theorem IsRingSymmetry.sq_eq_one [T2Space S] (hK : IsRingSymmetry G SK k n)
    (hE : finrank ℝ E = 2) (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0)
    {C : Bordism (Sum.elim K noSlice) (Sum.elim noSlice noSlice : Empty ⊕ Empty → FloerSlice)}
    {a V} (hC : C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < exp π}
      (Sum.rec (fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun i => i.elim) a V)
    {w : C.OrientingForm (Sum.rec SK noSymmetry) (Sum.rec noSymmetry noSymmetry)}
    (hw : w.IsFrom TS.cylinder.cylinder a fun _ => areaForm) {s s' c}
    (hc : C.IsOrbitCount s s' w c) (κ : ∀ j, (SK j).Orbit) :
    c (Sum.rec κ isEmptyElim) isEmptyElim ^ 2 = 1 := by
  obtain ⟨_, T, F, v, α, hu⟩ := hK.exists_isCollared hE hS
  obtain ⟨σ, hσ, hσ'⟩ := exists_later (κ := η ⊕ η) (hc.1.comp Sum.inl_injective)
  obtain ⟨L, a', V', w', c', hL, hw', hc'⟩ := hu.exists_isOrbitCount hK hS hσ le_rfl
  obtain ⟨h, hh⟩ := hu.sub_mem_range_boundary hK hS hξ h1 le_rfl hL hC hw' hw hσ' hc' hc κ
  have h3 (j : η) : (SK j).differential = 0 := (SK j).differential_eq_zero (hK.degree_eq j)
  have h4 : OrbitEntries.boundary (s ∘ Sum.inl) (s ∘ Sum.inl) h κ κ = 0 := by
    simp [OrbitEntries.boundary, OrbitEntries.differentialRight, OrbitEntries.differentialLeft,
      signedSum, h3]
  have h5 := h4.symm.trans (congrFun (congrFun hh κ) κ)
  simp only [Pi.sub_apply, if_true] at h5
  exact Int.isUnit_sq ((isUnit_pow_iff two_ne_zero).1
    (.of_mul_eq_one_right _ (sub_eq_zero.1 h5.symm)))

variable {Y' Z : Type} [TopologicalSpace Y'] [T2Space Y'] [OrbifoldSpace (𝓡 3) Y']
  [TopologicalSpace Z] [T2Space Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z]
  {T' : MetricFrame (𝓡 3) Y' 3} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4}
  {F' : QuaternionBundle T'} {F₀ : QuaternionBundle T₀}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {c : OpenPartialHomeomorph (ℝ × Y') Z}
  {κ : Type} [Fintype κ] [DecidableEq κ] {N' : κ → FloerSlice} {SN' : ∀ j, (N' j).Symmetry}
  {y' : ∀ j, (N' j).Space → Y'} {m' : ∀ j, (N' j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ρ' : κ → ℕ}

/-- **The two halves of the join** have numbers of solutions which are inverse to each other, up to
a boundary.  Their signs are given by a two-form on the join, and this is the beginning of a path to
the two-form which is the area form along the ring. -/
theorem IsJoin.sum_mul_sub_one_mem_range_boundary [T2Space S] (h : IsJoin u i r t)
    (hΨ : IsCrossing G F F' u v Ψ) (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hu : IsCollared G F u SN y m α)
    (hy' : IsDivision N' F' y' m')
    (hS' : ∀ k, (SN' k).group = (N' k).bundle.innerOver {x | ∀ o s, v o (0, s) ≠ y' k x})
    (hK : IsRingSymmetry G SK k n) (hE : finrank ℝ E = 2)
    (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (hcs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hct : c.target = {z | |t z| < 1}) (hca : F'.cylinder.AgreesAlong F₀.toMetricBundle c)
    (hcp : ∀ q ∈ c.source, t (c q) = q.1)
    (hc : ∀ s x, |s| < 1 → (∀ o z, u o (0, z) ≠ x) → c (s, Ψ x) = i (s, x)) (hb : 1 ≤ b)
    {Q : Set Z} {ω : ℝ → Z → Matrix (Fin 4) (Fin 4) ℝ} (hQ : IsCompact Q) (hω : T₀.IsFormPath Q ω)
    (h0 : T₀.IsOrientingForm (ω 0)) (h1' : T₀.IsOrientingForm (ω 1))
    (hαi : ∀ p ∈ i.source, IsPulledBackAt T.cylinder T₀ i (ω 1) p (α p))
    (hαr : ∀ p ∈ r.source, IsPulledBackAt TS.cylinder.cylinder T₀ r (ω 1) p areaForm)
    {L : Bordism N N'} {R : Bordism N' N} {a₁ a₂ V₁ V₂}
    (hL : L.IsPart F₀ {z | t z < 0} (fun j p => i (p.1 - b, y j p.2))
      (fun k p => c (-(1 + p.1)⁻¹, y' k p.2)) (fun j p => m j p.2) (fun k p => m' k p.2) a₁ V₁)
    (hR : R.IsPart F₀ {z | 0 < t z} (fun k p => c ((1 - p.1)⁻¹, y' k p.2))
      (fun j p => i (p.1 + b, y j p.2)) (fun k p => m' k p.2) (fun j p => m j p.2) a₂ V₂)
    {w₁ : L.OrientingForm SN SN'} {w₂ : R.OrientingForm SN' SN} (hw₁ : w₁.IsFrom T₀ a₁ (ω 0))
    (hw₂ : w₂.IsFrom T₀ a₂ (ω 0)) {c₁ c₂} (hc₁ : L.IsOrbitCount ρ ρ' w₁ c₁)
    (hc₂ : R.IsOrbitCount ρ' ρ w₂ c₂) :
    (fun s t => ∑ x, c₁ s x * c₂ x t) - (fun s t => if s = t then 1 else 0) ∈
      (OrbitEntries.boundary ρ ρ).range := by
  have := hu.nonempty
  have hN (N : FloerSlice) : Nonempty (SliceType.datum N).Slice :=
    inferInstanceAs (Nonempty N.Space)
  obtain ⟨X, _, _, _, _, a, _, _, V, -, hX, -, -⟩ := h.exists_middleCut hu.isPair hu.agreesAlong hi
    hr hu.isDivision.hasIndexStep hu.isDivision hy' hcs hct hca hcp hb
  let x (j : η) : (SK j).Orbit := (hK.nonempty j).some
  -- the join
  set X' : Bordism N N := X.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.emptySum Empty ι).symm
  have hX' : X'.IsPart F₀ univ (fun j p => i (p.1 - b, y j p.2)) (fun j p => i (p.1 + b, y j p.2))
      (fun j p => m j p.2) (fun j p => m j p.2) a fun x => V (a x) := hX.reindex _ _
  have hib (p : ℝ × Y) (hp : 1 < |p.1|) : p ∈ i.source :=
    h.source_left.ge fun hs => (hs.1.trans_lt hp).false
  obtain ⟨w₀, hw₀⟩ := hX'.exists_orientingForm (S := SN) (S' := SN) h0
    (hw₁.isFormNear_incoming hL) (hw₂.isFormNear_outgoing hR)
  obtain ⟨w, hw⟩ := hX'.exists_orientingForm (S := SN) (S' := SN) h1'
    (fun j => ⟨0, fun p hp => hu.isFormNear_comp hi.isPositive hαi (c := -b) (hib _
      (lt_abs.2 (.inr (by simp only; linarith))))⟩)
    fun j => ⟨0, fun p hp => hu.isFormNear_comp hi.isPositive hαi (hib _
      (lt_abs.2 (.inl (by simp only; linarith))))⟩
  obtain ⟨n₀, hn₀⟩ := Bordism.exists_isOrbitCount w₀ hc₁.1 hc₁.1
  have hn₁ := hn₀.of_isFormPath hω hQ hX'.isPositive hX'.source_eq (hX'.target_eq ▸ subset_univ Q)
    hw₀ hw
  -- the join with longer ends
  obtain ⟨d, hd, hbd⟩ : ∃ d ≥ 0, far ≤ b + d := ⟨max 0 (far - b), le_max_left _ _, by
    linarith [le_max_right 0 (far - b)]⟩
  obtain ⟨n₂, hn₂, hn₃⟩ := Bordism.exists_isOrbitCount_late hc₁.1 hc₁.1 w hd
  have hX₃ : (X'.late hd).IsPart F₀ univ (fun j p => i (p.1 - (b + d), y j p.2))
      (fun j p => i (p.1 + (b + d), y j p.2)) (fun j p => m j p.2) (fun j p => m j p.2) a
        fun x => V (a x) :=
    (hX'.late hd).congr rfl (fun j p _ => by ring_nf) (fun j p _ => by ring_nf) (fun _ _ => rfl)
      fun _ _ => rfl
  -- the complement of two tubes and the tubes
  obtain ⟨σ, hσ, hσ'⟩ := exists_later (κ := η ⊕ η) hc₁.1
  obtain ⟨L', a', V', w', c', hL', hw', hc'⟩ := hu.exists_isOrbitCount hK hS hσ hbd
  obtain ⟨C, a'', V'', w'', s, s', c'', hC, hw'', hc''⟩ := hK.exists_isOrbitCount hu hS
  have h2 := h.sum_mul_sub_mem_range_boundary hΨ hi hr hu hy' hS' hξ h1 hcs hct hca hcp hc h0 hb hL
    hR hX' hw₁ hw₂ hw₀ hc₁ hc₂ hn₀
  have h3 := hX'.sub_mem_range_boundary hX' h1' hw hw hn₂ hn₁
  have h4 := h.sub_mem_range_boundary hu hK hS hξ h1 hi hr h1' hαi hαr hbd hX₃ hL' (w := w.late hd)
    hw hw' hσ' hn₃ hc' x
  have h5 := hu.sub_mem_range_boundary hK hS hξ h1 hbd hL' hC hw' hw'' hσ' hc' hc'' x
  simp only [hK.sq_eq_one hE hS hξ h1 hC hw'' hc'' x, mul_one] at h5
  have h6 := add_mem (add_mem (add_mem h2 h3) h4) h5
  rwa [sub_add_sub_cancel, sub_add_sub_cancel, sub_add_sub_cancel] at h6

end FurtherProofs.Orbifold.Join
