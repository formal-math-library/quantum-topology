/-
Sweeps inside of a neck, in two four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.LiesIn
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.SmallerParts
import Canon.Lemmas.FurtherProofs.SkeinTriangle.SweepMaps

/-!
# Sweeps inside of a neck are carried

A part of a four-orbifold is found in another one, and both have a neck around it.  If the maps
which count solutions outside of the necks have the same coefficients, then sweeps inside of them
are isomorphisms of the homology in both orbifolds or in none.

## Main definition

* `FurtherProofs.SkeinTriangle.CarriesSweeps i A K K' L L'`: the sweeps in `A` are carried.

## Main result

* `FurtherProofs.SkeinTriangle.HasNeckAction.carriesSweeps`
-/

open Set Manifold Function
open scoped Manifold ContDiff Quaternion Topology
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold OrbifoldSpace Bordism SingularCube

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {M' : Type} [TopologicalSpace M'] [T2Space M'] [MeasurableSpace M']
  [BorelSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r : ℝ}
  {N N' : FloerSlice}

/-- **Sweeps are carried** along `i`: a sweep in the set `A`, between the walls `K` and `K'`, is an
isomorphism if its copy between the walls `L` and `L'` is one. -/
def CarriesSweeps (i : OpenPartialHomeomorph M M') (A : Set M) (K K' : Wall F N.datum r)
    (L L' : Wall F' N'.datum r) : Prop :=
  ∀ ⦃H H' : FloerSlice⦄ ⦃v : Wall F H.datum r⦄ ⦃v' : Wall F H'.datum r⦄ ⦃v₁ : Wall F' H.datum r⦄
    ⦃v₁' : Wall F' H'.datum r⦄, v.LiesIn A → v'.LiesIn A → v₁.LiesIn (i '' A) →
    v₁'.LiesIn (i '' A) → v.IsReplica v₁ i ∅ → v'.IsReplica v₁' i ∅ →
    ∀ {I : WallPart (fun _ : Unit => v) fun _ => 1} {I' : WallPart (fun _ : Unit => v') fun _ => 1}
      {I₁ : WallPart (fun _ : Unit => v₁) fun _ => 1}
      {I₁' : WallPart (fun _ : Unit => v₁') fun _ => 1} {V : Family I.bundle Unit}
      {V' : Family I'.bundle Unit} {V₁ : Family I₁.bundle Unit} {V₁' : Family I₁'.bundle Unit},
      I.IsComplete V 7 → I'.IsComplete V' 7 → I₁.IsComplete V₁ 7 → I₁'.IsComplete V₁' 7 →
      V₁.HasDimensionsAlong I₁.ends ⊤ 1 → V₁'.HasDimensionsAlong I₁'.ends ⊤ 1 →
      WallPart.IsCopy i V V₁ → WallPart.IsCopy i V' V₁' → ∀ {S : Slab r}, 21 ≤ S.lower →
      S.upper + 21 ≤ 2 * r → ∀ {q : Passage L L'} {b : q.toWallPart.Inner I₁}
        {b' : q.toWallPart.Inner I₁'}, IsIsoSweep b b' S V₁ V₁' 19 → ∀ {p : Passage K K'}
          (a : p.toWallPart.Inner I) (a' : p.toWallPart.Inner I'), IsIsoSweep a a' S V V' 19

section Inside

variable {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F₁ : QuaternionBundle T₁} {D A : Set M}
  {hD : IsOpen D} {i : OpenPartialHomeomorph M M'} {H : SliceDatum (𝓡 3)}

/-- Corresponding walls of another bundle bound a part as well. -/
private theorem nonempty_wallPart {κ : Type} [Finite κ] [Nonempty κ] {N : κ → SliceDatum (𝓡 3)}
    [∀ k, Nonempty (N k).Slice] {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ} (X : WallPart w ε)
    {w' : ∀ k, Wall F₁ (N k) r} {C : Set M} (h : ∀ k, (w k).IsReplica (w' k) (.refl M) C)
    (hr : 0 ≤ r) : Nonempty (WallPart w' ε) := by
  have h1 (k : κ) (x : M) : ε k * (w' k).place x = ε k * (w k).place x ∨
      r + 4 ≤ (w k).place x ∧ r + 4 ≤ (w' k).place x := by
    have h2 : min ((w' k).place x) (r + 4) = min ((w k).place x) (r + 4) :=
      (h k).min_place (mem_univ x)
    rcases lt_or_ge ((w k).place x) (r + 4) with h3 | h3 <;>
      rcases lt_or_ge ((w' k).place x) (r + 4) with h4 | h4
    · rw [min_eq_left h3.le, min_eq_left h4.le] at h2
      exact .inl (by rw [h2])
    · rw [min_eq_left h3.le, min_eq_right h4] at h2
      exact (h3.ne' h2).elim
    · rw [min_eq_right h3, min_eq_left h4.le] at h2
      exact (h4.ne h2).elim
    · exact .inr ⟨h3, h4⟩
  have hε (k : κ) : ε k = 1 ∨ ε k = -1 := mul_self_eq_one_iff.1 (X.ends.sign_mul_self k)
  refine X.nonempty_of_place w' hr X.ends.sign_mul_self (fun k l hkl => ?_)
    (fun k l x hkl hx => ?_) fun k => ⟨k, fun x hx => ?_⟩
  · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (X.isPiece.disjoint_core hkl)
      (((h k).mem_core_iff (mem_univ x)).1 hx) (((h l).mem_core_iff (mem_univ x)).1 hx')
  · have h2 := X.isPiece.place_le hkl (((h k).mem_core_iff (mem_univ x)).1 hx)
    rcases h1 l x with h3 | h3
    · exact h3.trans_le h2
    · rcases hε l with h4 | h4 <;> rw [h4] at h2 ⊢ <;> linarith
  · rcases h1 k x with h3 | h3
    · exact .inr h3.symm
    · rcases hε k with h4 | h4 <;> rw [h4] at hx ⊢
      · linarith
      · exact .inl (by linarith)

/-- The wall `v`, its inside and the data there are found in the changed bundle. -/
private theorem exists_wall [Nonempty H.Slice] (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hH : H.IsMorse) (hFD : F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet D hD))
    (hi : F₁.toMetricBundle.IsIdentification F'.toMetricBundle i) (hAD : A ⊆ D)
    (hAi : A ⊆ i.source) (hr : 0 ≤ r) {v : Wall F H r} {v₁ : Wall F' H r} (hv : v.LiesIn A)
    (hv₁ : v₁.LiesIn (i '' A))
    (hvv : v.IsReplica v₁ ((OpenPartialHomeomorph.ofSet D hD).trans i) ∅)
    {I : WallPart (fun _ : Unit => v) fun _ => 1} {I₁ : WallPart (fun _ : Unit => v₁) fun _ => 1}
    {V : Family I.bundle Unit} {V₁ : Family I₁.bundle Unit} (hV₁ : I₁.IsComplete V₁ 7)
    (hVd : V₁.HasDimensionsAlong I₁.ends ⊤ 1)
    (hVV : WallPart.IsCopy ((OpenPartialHomeomorph.ofSet D hD).trans i) V V₁) :
    ∃ (v₂ : Wall F₁ H r) (I₂ : WallPart (fun _ : Unit => v₂) fun _ => 1)
      (V₂ : Family I₂.bundle Unit), v₂.LiesIn A ∧ v.IsReplica v₂ (.refl M) Dᶜ ∧
        v₂.IsReplica v₁ i ∅ ∧ I₂.IsComplete V₂ 7 ∧ V₂.HasDimensionsAlong I₂.ends ⊤ 1 ∧
          WallPart.IsCopy i V₂ V₁ ∧ WallPart.IsCopy (OpenPartialHomeomorph.refl M) V V₂ := by
  obtain ⟨v₂, h1, h2, h3, h4, h5⟩ := v.exists_isReplica_refl hFD (hv.core_subset.trans hAD)
  have hv₂ : v₂.LiesIn A := ⟨h1 ▸ hv.core_subset, fun hx => hv.mem (h2 ▸ hx)⟩
  have hiA {x : M} (hx : x ∈ i.source) (hxA : i x ∈ i '' A) : x ∈ A := by
    obtain ⟨y, hy, hxy⟩ := hxA
    exact i.injOn (hAi hy) hx hxy ▸ hy
  have h6 : v₂.IsReplica v₁ i ∅ := by
    refine ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun {p} hp hx => ?_, fun {x} hx => ?_,
      empty_disjoint _⟩
    · by_cases hxD : x ∈ D
      · exact h1 ▸ hvv.mem_core_iff ⟨hxD, hx⟩
      · exact iff_of_false (fun h => hxD (hAD (hiA hx (hv₁.core_subset h))))
          fun h => hxD (hAD (hv₂.core_subset h))
    · by_cases hxD : x ∈ D
      · exact (hvv.metric_eq ⟨hxD, hx⟩).trans (h4 x).symm
      · rw [v₁.metric_eq_one fun h => hxD (hAD (hiA hx (hv₁.core_subset h))),
          v₂.metric_eq_one fun h => hxD (hAD (hv₂.core_subset h))]
    · have hxD := hAD (hv₂.core_subset (v₂.target_subset (v₂.map.map_source hp)))
      rw [h3] at hx hxD ⊢
      exact hvv.map_eq (by rwa [v.source_eq, ← v₂.source_eq]) ⟨hxD, hx⟩
    · by_cases hxD : x ∈ D
      · exact h2 ▸ hvv.min_place ⟨hxD, hx⟩
      · rw [min_eq_right (not_lt.1 fun h => hxD (hAD (hiA hx (hv₁.mem h)))),
          min_eq_right (not_lt.1 fun h => hxD (hAD (hv₂.mem h)))]
  obtain ⟨I₂⟩ := nonempty_wallPart I (w' := fun _ => v₂) (fun _ => h5) hr
  have hI₀ {x : M} (hx : x ∈ I.part) : x ∈ A := hv.mem (by
    have := I.isPiece.mem_iff.1 hx ()
    linarith)
  have hI {x : M} (hx : x ∈ I₂.part) : x ∈ A := hv₂.mem (by
    have := I₂.isPiece.mem_iff.1 hx ()
    linarith)
  have hI₁ {y : M'} (hy : y ∈ I₁.part) : y ∈ i '' A := hv₁.mem (by
    have := I₁.isPiece.mem_iff.1 hy ()
    linarith)
  have h7 : I₂.IsReplica I₁ i ∅ := ⟨fun _ => h6, fun x => hAi (hI x.2), fun y => by
    obtain ⟨x, hx, hxy⟩ := hI₁ y.2
    exact hxy ▸ i.map_source (hAi hx)⟩
  have h8 := QuaternionBundle.isReplica_of_isIdentification hi
  obtain ⟨V₂, h9, h10⟩ := h7.exists_isCopy h8 hM (fun _ => hH) hr (fun _ h => h.elim)
    (by norm_num) hV₁
  refine ⟨v₂, I₂, V₂, hv₂, h5, h6, h9, h10.hasDimensionsAlong h7 h8 hM (fun _ => hH) hr
    (fun _ h => h.elim) hV₁ h9 hVd, h10, hVV.trans (h10.symm h7.mem_source) (K := ∅)
      ⟨fun _ => hvv, fun x => ?_, fun y => ?_⟩
      (QuaternionBundle.isReplica_of_isIdentification (hFD.trans hi)) hr (fun _ h => h.elim)
      fun x hx => (i.left_inv (hAi (hI₀ hx))).symm⟩
  · exact ⟨hAD (hI₀ x.2), hAi (hI₀ x.2)⟩
  · obtain ⟨x, hx, hxy⟩ := hI₁ y.2
    exact hxy ▸ ((OpenPartialHomeomorph.ofSet D hD).trans i).map_source ⟨hAD hx, hAi hx⟩

end Inside

/-- **Sweeps inside of a neck are carried.**  Off the neck the bundle `F₁` is the given bundle `F`,
and near the neck and inside of it `F₁` is the bundle `F'`.  In both the maps which count solutions
outside of the neck have the same coefficients. -/
theorem HasNeckAction.carriesSweeps {hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
    {hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M'}
    -- the bundle with the neck
    {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F₁ : QuaternionBundle T₁}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {D : Set M} {hD : IsOpen D} {G : T.Stretch}
    (hF : F.IsReplica F₁ (.refl M) U Dᶜ G)
    (hFD : F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet D hD))
    {i : OpenPartialHomeomorph M M'} (hi : F₁.toMetricBundle.IsIdentification F'.toMetricBundle i)
    -- the neck
    {J : FloerSlice} (hJ : J.IsEven) {w : Wall F₁ J.datum r} {w' : Wall F' J.datum r}
    (hw : w.IsReplica w' i ∅) (hws : ∀ x, w.place x < r + 4 → x ∈ i.source)
    (hwt : ∀ x, w'.place x < r + 4 → x ∈ i.target) {A : Set M} (hAD : A ⊆ D)
    (hA : ∀ x ∈ A, x ∉ w.core ∧ w.place x ≤ -(r + 4))
    -- the walls outside of the neck
    {K K' : Wall F N.datum r} {K₁ K₁' : Wall F₁ N.datum r} {L L' : Wall F' N'.datum r}
    (hK : K.IsReplica K₁ (.refl M) Dᶜ) (hK' : K'.IsReplica K₁' (.refl M) Dᶜ)
    (hwK : w.AreApart K₁ 1 (-1)) (hwK' : w.AreApart K₁' 1 1) (hwL : w'.AreApart L 1 (-1))
    (hwL' : w'.AreApart L' 1 1)
    -- the maps
    {u : J.Generator → ℤ} {q : J.Generator → J.Generator → J.Generator → ℤ}
    (hB : HasNeckAction hM w K₁ K₁' u q) (hB' : HasNeckAction hM' w' L L' u q)
    (htr : ∀ {s : J.Generator → ℤ} {m m'}, IsNeckAction u q N'.boundary m →
      IsHomologyIso N'.boundary N'.boundary (∑ θ, s θ • m θ : AddMonoid.End N'.Chain) →
      IsNeckAction u q N.boundary m' →
        IsHomologyIso N.boundary N.boundary (∑ θ, s θ • m' θ : AddMonoid.End N.Chain))
    (hr : 23 ≤ r) :
    CarriesSweeps ((OpenPartialHomeomorph.ofSet D hD).trans i) A K K' L L' := by
  intro H H' v v' v₁ v₁' hv hv' hv₁ hv₁' hvv hvv' I I' I₁ I₁' V V' V₁ V₁' hV hV' hV₁ hV₁' hVd hVd'
    hVV hVV' S hS hS' q b b' hb p a a'
  have h0 (N : FloerSlice) : Nonempty N.datum.Slice := N.connectedSpace.toNonempty
  have hAi : A ⊆ i.source := fun x hx => hws x (by linarith [(hA x hx).2])
  obtain ⟨v₂, I₂, V₂, hv₂, hvv₂, hv₂₁, hV₂, hVd₂, hV₂₁, hVV₂⟩ := exists_wall hM H.isMorse hFD hi hAD
    hAi (by linarith) hv hv₁ hvv hV₁ hVd hVV
  obtain ⟨v₂', I₂', V₂', hv₂', hvv₂', hv₂₁', hV₂', hVd₂', hV₂₁', hVV₂'⟩ := exists_wall hM H'.isMorse
    hFD hi hAD hAi (by linarith) hv' hv₁' hvv' hV₁' hVd' hVV'
  -- the part between the walls of the changed bundle
  have hKK : ∀ k, (Sum.rec (fun _ => K) (fun _ => K') k :
      Wall F (slice (fun _ : Unit => N) (fun _ : Unit => N) k) r).IsReplica
        (Sum.rec (fun _ => K₁) (fun _ => K₁') k :
          Wall F₁ (slice (fun _ : Unit => N) (fun _ : Unit => N) k) r) (.refl M) Dᶜ :=
    Sum.rec (fun _ => hK) fun _ => hK'
  have h0' (k) : Nonempty (slice (fun _ : Unit => N) (fun _ : Unit => N) k).Slice := by
    rcases k with k | k <;> exact h0 N
  obtain ⟨X⟩ := nonempty_wallPart p.toWallPart hKK (by linarith)
  obtain ⟨σ⟩ := Bordism.nonempty_signSystem X.ends X.late (r := fun _ => 0) (r' := fun _ => 0)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  let p₁ : Passage K₁ K₁' := ⟨X, σ⟩
  have hAK (x) (hx : x ∈ A) : x ∉ K₁.core ∧ -1 * K₁.place x ≤ -(r + 4) :=
    ⟨fun h => by linarith [hwK.le_place_of_mem_core h, (hA x hx).2],
      hwK.place_le (by linarith [(hA x hx).2])⟩
  have hAK' (x) (hx : x ∈ A) : x ∉ K₁'.core ∧ 1 * K₁'.place x ≤ -(r + 4) :=
    ⟨fun h => by linarith [hwK'.le_place_of_mem_core h, (hA x hx).2],
      hwK'.place_le (by linarith [(hA x hx).2])⟩
  obtain ⟨a₁⟩ := p₁.toWallPart.nonempty_inner I₂ (by linarith)
    (Sum.rec (fun _ => hv₂.areApart hAK) fun _ => hv₂.areApart hAK')
  obtain ⟨a₁'⟩ := p₁.toWallPart.nonempty_inner I₂' (by linarith)
    (Sum.rec (fun _ => hv₂'.areApart hAK) fun _ => hv₂'.areApart hAK')
  -- the sweep in the changed bundle
  have hAw' (y) (hy : y ∈ i '' A) : y ∉ w'.core ∧ 1 * w'.place y ≤ -(r + 4) := by
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨fun h => (hA x hx).1 ((hw.mem_core_iff (hAi hx)).1 h), ?_⟩
    have h1 := hw.min_place (hAi hx)
    have h2 := (hA x hx).2
    rw [min_eq_left (a := w.place x) (by linarith)] at h1
    rcases min_choice (w'.place (i x)) (r + 4) with h3 | h3 <;> linarith
  have hAw (x) (hx : x ∈ A) : x ∉ w.core ∧ 1 * w.place x ≤ -(r + 4) :=
    ⟨(hA x hx).1, (one_mul _).trans_le (hA x hx).2⟩
  rw [show (19 : ℝ) = 7 + 12 by norm_num] at hb
  have h1 : IsIsoSweep a₁ a₁' S V₂ V₂' (7 + 12) := hb.of_isReplica hB' hB htr hJ hwL hwL'
    (hv₁.areApart hAw') (hv₁'.areApart hAw') hwK hwK' (hv₂.areApart hAw) (hv₂'.areApart hAw)
    (QuaternionBundle.isReplica_of_isIdentification hi) hw hv₂₁ hv₂₁'
    (fun x hx => hws x (by linarith)) (fun x hx => hwt x (by linarith)) (fun _ h => h.elim)
    (fun _ h => h.elim) (by norm_num) (by linarith) (by linarith) (by linarith) hV₁ hVd hV₁' hVd'
    hV₂ hVd₂ hV₂' hVd₂' hV₂₁ hV₂₁'
  -- the sweep in the given one
  rw [add_comm] at h1
  rw [show (19 : ℝ) = 12 + 7 by norm_num]
  have hD {H : FloerSlice} {v : Wall F H.datum r} (hv : v.LiesIn A)
      (I : WallPart (fun _ : Unit => v) fun _ => 1) (x) (hx : x ∈ Dᶜ) : x ∉ I.part := fun h => by
    have h2 := I.isPiece.mem_iff.1 h ()
    exact hx (hAD (hv.mem (by linarith)))
  exact isIsoSweep_of_isReplica hM hM (p := p₁) (a := a₁) (a' := a₁')
    ⟨hKK, fun _ => mem_univ _, fun _ => mem_univ _⟩ hF hvv₂ hvv₂' (hD hv I) (hD hv' I')
    (by norm_num) (by linarith) (by linarith) (by linarith) (hV₂.mono (by norm_num))
    (hV₂'.mono (by norm_num)) (hV.mono (by norm_num)) (hV'.mono (by norm_num)) hVV₂ hVV₂'
    fun hP => h1.isHomologyIso hM (by norm_num) (by linarith) (by linarith) (by linarith)
      (hV₂.mono (by norm_num)) hVd₂ (hV₂'.mono (by norm_num)) hVd₂' hP

end FurtherProofs.SkeinTriangle
