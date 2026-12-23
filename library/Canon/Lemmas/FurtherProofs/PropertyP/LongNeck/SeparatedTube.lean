/-
Tubes which separate a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClopenParts
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest

/-!
# Tubes which separate a twisted space

A twisted space is the union of a tube and a half with two ends.  If the middle of the tube
separates the space, then the half is the disjoint union of two halves with one end each.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isSum_sides`: for the union with a tube.
* `FurtherProofs.PropertyP.TwistedHalf.IsRest.exists_isSum_sides`: for a space without a neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {M N K E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace K] [ChartedSpace H' K]
  [MulAction (Fin 2 → ℤˣ) M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) K]
  {f : Fin 3 → (y : N) → TangentSpace J y} {g g' : Fin 3 → (y : K) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {B B' : K → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {b : K → ℍ[ℝ]} {O : TwistedHalf g B b} {R : TwistedHalf g' B' b} {φ : ℤˣ → N → K}
  {τ : R.toPiece → ℝ} {w : OpenPartialHomeomorph (ℝ × N) R.toPiece} {X : TwistedSpace}
  {i : OpenPartialHomeomorph O.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}
  {e : ℤˣ → Fin 3 → (y : M) → TangentSpace J y} {D : ℤˣ → M → Matrix (Fin 4) (Fin 4) ℝ}
  {d : ℤˣ → M → ℍ[ℝ]} {χ : ℤˣ → M → K} {U : Set X}

/-- The two ends of a tube have no slice in common. -/
theorem IsTube.eq_of_end_eq (h : R.IsTube f A c φ τ w) {s s' : ℤˣ} {z z' : N}
    (hz : φ s z = φ s' z') : s = s' := by
  have h1 := h.neck_eq s 1 z one_pos
  rw [hz, h.neck_eq s' 1 z' one_pos] at h1
  have h2 := congrArg (fun x => (w.symm x).1) h1
  simp only [h.symm_coord] at h2
  refine Units.ext (Int.cast_injective (α := ℝ) ?_)
  linarith

/-- **The rest of a space which is separated by a tube** is the disjoint union of two sides: `U` is
the side of the start of the tube. -/
theorem IsUnion.exists_isSum_sides [Nonempty M] (h : O.IsUnion R X i k T)
    (hR : R.IsTube f A c φ τ w) (hχ : ∀ s, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e s) g (χ s))
    (hχφ : ∀ s, range (χ s) = range (φ s)) (hB : ∀ s y, B (χ s y) = D s y)
    (hb : ∀ s y, b (χ s y) = d s y) (hU : IsOpen U) (hUG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U)
    (hUc : IsClosed (U ∪ range fun y => k (w (0, y)))) (hU1 : ∀ y, k (w (-1, y)) ∈ U)
    (hU2 : ∀ y, k (w (1, y)) ∉ U) :
    ∃ (M : ∀ s, TwistedHalf (e s) (D s) (d s)) (j : ∀ s, (M s).toPiece → O.toPiece),
      O.IsSum M χ j := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hi (x) : x ∈ i.source ↔ O.neckTime x < 2 * T := hσ.left.mem_source_iff
  have hkw (t : ℝ) (y) : w (t, y) ∈ k.source ↔ |t| < 2 * T + 2 := by
    rw [hσ.right.mem_source_iff, hR.neckTime_coord, lineEndTime_lt_iff (by linarith)]
  have hinj {t t' : ℝ} {y y' : N} (ht : |t| < 2 * T + 2) (ht' : |t'| < 2 * T + 2)
      (h1 : k (w (t, y)) = k (w (t', y'))) : t = t' := by
    have h2 := congrArg w.symm (k.injOn ((hkw t y).2 ht) ((hkw t' y').2 ht') h1)
    rw [hR.symm_coord, hR.symm_coord] at h2
    exact congrArg Prod.fst h2
  -- the middle slice
  set Z := range fun y => k (w (0, y))
  have hZ (t : ℝ) (ht : |t| < 2 * T + 2) (ht0 : t ≠ 0) (y) : k (w (t, y)) ∉ Z := by
    rintro ⟨z, hz⟩
    exact ht0 (hinj ht (by rw [abs_zero]; linarith) hz.symm)
  have hZi (x) (hx : x ∈ i.source) : i x ∉ Z := by
    rintro ⟨y, hy⟩
    obtain ⟨t, ht, z, -, hz⟩ := h.exists_neck_eq ((hi x).1 hx)
      (hσ.right.mem_source_iff.1 ((hkw 0 y).2 (by rw [abs_zero]; linarith))) hy.symm
    obtain ⟨s, v, rfl⟩ := hR.exists_end_eq z
    rw [hR.neck_eq _ _ _ (by linarith [ht.2])] at hz
    have h1 := congrArg (fun x => |(w.symm x).1|) hz
    simp only [hR.symm_coord] at h1
    rw [abs_zero, abs_eq_zero] at h1
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num at h1 <;> linarith [ht.2]
  have hside (s : ℤˣ) (t : ℝ) (ht : t ∈ Ioo 0 (2 * T + 2)) (y) :
      k (w (-((s : ℤ) : ℝ) * t, y)) ∈ U ↔ s = 1 := by
    have habs (r : ℝ) (hr : r ∈ Ioo 0 (2 * T + 2)) : |-((s : ℤ) : ℝ) * r| < 2 * T + 2 := by
      rw [abs_mul, abs_neg, show |((s : ℤ) : ℝ)| = 1 by
        rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num, one_mul, abs_of_pos hr.1]
      exact hr.2
    have h1 : IsPreconnected ((fun r => k (w (-((s : ℤ) : ℝ) * r, y))) '' Ioo 0 (2 * T + 2)) :=
      isPreconnected_Ioo.image _ (k.continuousOn.comp (t := k.source)
        (hR.isProductPart.contMDiffOn.continuousOn.comp (t := w.source)
          (f := fun r => (-((s : ℤ) : ℝ) * r, y)) (by fun_prop) fun r _ =>
            hR.isProductPart.mem_source (mem_univ _)) fun r hr => (hkw _ y).2 (habs r hr))
    have h2 : (fun r => k (w (-((s : ℤ) : ℝ) * r, y))) '' Ioo 0 (2 * T + 2) ⊆ U ∪ (U ∪ Z)ᶜ := by
      rintro _ ⟨r, hr, rfl⟩
      by_cases h3 : k (w (-((s : ℤ) : ℝ) * r, y)) ∈ U
      · exact .inl h3
      · exact .inr fun h4 => h4.elim h3 (hZ _ (habs r hr)
          (mul_ne_zero (neg_ne_zero.2 (Int.cast_ne_zero.2 s.ne_zero)) hr.1.ne') y)
    have h3 : Disjoint U (U ∪ Z)ᶜ := disjoint_compl_right.mono_left subset_union_left
    have h4 : (1 : ℝ) ∈ Ioo 0 (2 * T + 2) := ⟨one_pos, by linarith⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact iff_of_true (h1.subset_left_of_subset_union hU hUc.isOpen_compl h3 h2
        ⟨_, ⟨1, h4, rfl⟩, by simpa using hU1 y⟩ ⟨t, ht, rfl⟩) rfl
    · refine iff_of_false (fun h5 => hU2 y ?_) (by decide)
      simpa using h1.subset_left_of_subset_union hU hUc.isOpen_compl h3 h2 ⟨_, ⟨t, ht, rfl⟩, h5⟩
        ⟨1, h4, rfl⟩
  -- the two sides of the half
  let W (s : ℤˣ) : Set O.toPiece :=
    {x | x ∈ i.source ∧ (i x ∈ U ↔ s = 1)} ∪ O.neck '' (Ioi 0 ×ˢ range (φ s))
  have hW (s : ℤˣ) (x) (hx : x ∈ i.source) : x ∈ W s ↔ (i x ∈ U ↔ s = 1) := by
    refine ⟨?_, fun h1 => .inl ⟨hx, h1⟩⟩
    rintro (h1 | ⟨⟨t, _⟩, ⟨ht, z, rfl⟩, rfl⟩)
    · exact h1.2
    · have ht' : t < 2 * T := by
        have h2 := (hi _).1 hx
        rwa [O.isProductEnd.height (t, φ s z) ht] at h2
      rw [h.apply_neck t _ ht ht', hR.neck_eq _ _ _ (by linarith)]
      exact hside s _ ⟨by linarith, by linarith [mem_Ioi.1 ht]⟩ z
  have hWn (s s' : ℤˣ) (t : ℝ) (ht : 0 < t) (z) : O.neck (t, φ s z) ∈ W s' ↔ s' = s := by
    have h1 (s) (z) : O.neck (t, φ s z) ∈ W s := .inr ⟨(t, φ s z), ⟨mem_Ioi.2 ht, z, rfl⟩, rfl⟩
    refine ⟨?_, fun h2 => h2 ▸ h1 s z⟩
    rintro (h2 | ⟨⟨t', _⟩, ⟨ht', z', rfl⟩, h2⟩)
    · have h3 : ∀ s s' : ℤˣ, (s = 1 ↔ s' = 1) → s' = s := by decide
      exact h3 s s' (((hW s _ h2.1).1 (h1 s z)).symm.trans h2.2)
    · exact hR.eq_of_end_eq (congrArg Prod.snd (O.neck.injOn
        (O.isProductEnd.mem_source (p := (t', φ s' z')) ht') (O.isProductEnd.mem_source ht) h2))
  have hUg (g : Fin 2 → ℤˣ) (x : X) : g • x ∈ U ↔ x ∈ U :=
    ⟨fun h1 => inv_smul_smul g x ▸ hUG g⁻¹ _ h1, hUG g x⟩
  have hWo (s : ℤˣ) : IsOpen (W s) := by
    refine .union ?_ (O.neck.isOpen_image_of_subset_source (isOpen_Ioi.prod
      (hχφ s ▸ (hχ s).isLocalDiffeomorph.isOpen_range)) fun p hp => O.isProductEnd.mem_source hp.1)
    rcases Int.units_eq_one_or s with rfl | rfl
    · convert i.isOpen_inter_preimage hU using 1
      ext x
      simp
    · convert i.isOpen_inter_preimage hUc.isOpen_compl using 1
      ext x
      have h1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [mem_ofPred_eq, h1, iff_false, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_union, not_or]
      exact ⟨fun h2 => ⟨h2.1, h2.2, hZi x h2.1⟩, fun h2 => ⟨h2.1, h2.2.1⟩⟩
  have hWG (s : ℤˣ) (g : Fin 2 → ℤˣ) (x) (hx : x ∈ W s) : g • x ∈ W s := by
    rcases hx with hx | ⟨⟨t, _⟩, ⟨ht, z, rfl⟩, rfl⟩
    · refine .inl ⟨(hi _).2 ((O.isNeckTimeFunction.smul g x).trans_lt ((hi x).1 hx.1)), ?_⟩
      rw [hσ.left.map_smul g x ((hi x).1 hx.1), hUg]
      exact hx.2
    · obtain ⟨v, hv⟩ := (hχφ s).superset ⟨z, rfl⟩
      refine .inr ⟨(t, g • φ s z), ⟨ht, (hχφ s).subset ⟨g • v, ?_⟩⟩, O.isProductEnd.smul g t _ ht⟩
      rw [(hχ s).map_smul, hv]
  have hWe (x) : ∃! s, x ∈ W s := by
    by_cases hx : x ∈ i.source
    · by_cases h1 : i x ∈ U
      · exact ⟨1, (hW _ x hx).2 (iff_of_true h1 rfl), fun s hs => ((hW s x hx).1 hs).1 h1⟩
      · exact ⟨-1, (hW _ x hx).2 (iff_of_false h1 (by decide)), fun s hs =>
          (Int.units_eq_one_or s).resolve_left fun h2 => h1 (((hW s x hx).1 hs).2 h2)⟩
    · have h1 : 0 < O.neckTime x := by linarith [not_lt.1 (mt (hi x).2 hx)]
      obtain ⟨y, hy⟩ := O.isProductEnd.isNeckEnd.exists_eq x h1
      obtain ⟨s, z, rfl⟩ := hR.exists_end_eq y
      exact ⟨s, hy ▸ (hWn s s _ h1 z).2 rfl, fun s' hs' => (hWn s s' _ h1 z).1 (hy.symm ▸ hs')⟩
  have hχW (s) (z) : O.neck (1, χ s z) ∈ W s := by
    obtain ⟨v, hv⟩ := (hχφ s).subset ⟨z, rfl⟩
    exact hv ▸ (hWn s s 1 one_pos v).2 rfl
  have hχs (y) : ∃ s z, χ s z = y := by
    obtain ⟨s, v, rfl⟩ := hR.exists_end_eq y
    exact ⟨s, (hχφ s).superset ⟨v, rfl⟩⟩
  obtain ⟨M, j, hM, -⟩ := O.exists_isSum_of_isOpen hχ hχs hB hb hWo hWG hWe hχW
  exact ⟨M, j, hM⟩

/-- **The rest of a space without a separating neck** is the disjoint union of two sides. -/
theorem IsRest.exists_isSum_sides [Nonempty M] {Ψ : ℝ × N → X.toPiece} {i : O.toPiece → X.toPiece}
    {ε : ℤˣ} (h : O.IsRest f A c φ X Ψ i ε)
    (hχ : ∀ s, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e s) g (χ s))
    (hχφ : ∀ s, range (χ s) = range (φ s)) (hB : ∀ s y, B (χ s y) = D s y)
    (hb : ∀ s y, b (χ s y) = d s y) (hU : IsOpen U) (hUG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U)
    (hUc : IsClosed (U ∪ range fun y => Ψ (0, y))) (hU1 : ∀ y, Ψ (-1, y) ∈ U)
    (hU2 : ∀ y, Ψ (1, y) ∉ U) :
    ∃ (M : ∀ s, TwistedHalf (e s) (D s) (d s)) (j : ∀ s, (M s).toPiece → O.toPiece),
      O.IsSum M χ j := by
  obtain ⟨R, τ, w, X', i, k, F, hR, hX', ⟨hF, -, -⟩, -, -, hFΨ⟩ := h
  have h1 : F ⁻¹' U ∪ range (fun y => k (w (0, y))) = F ⁻¹' (U ∪ range fun y => Ψ (0, y)) := by
    ext x
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, (hFΨ 0 y (by norm_num)).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, hF.injective ((hFΨ 0 y (by norm_num)).trans hy)⟩
  have hFc : Continuous F := hF.contMDiff.continuous
  refine hX'.exists_isSum_sides hR hχ hχφ hB hb (hU.preimage hFc) (fun g x hx => ?_)
    (h1 ▸ hUc.preimage hFc) (fun y => ?_) fun y hy => hU2 y ?_
  · exact (congrArg (· ∈ U) (hF.map_smul g x)).mpr (hUG g _ hx)
  · exact (congrArg (· ∈ U) (hFΨ (-1) y (by norm_num))).mpr (hU1 y)
  · exact (congrArg (· ∈ U) (hFΨ 1 y (by norm_num))).mp hy

end FurtherProofs.PropertyP.TwistedHalf
