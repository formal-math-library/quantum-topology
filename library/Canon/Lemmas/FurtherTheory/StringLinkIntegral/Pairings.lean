/-
The pairings of a product of string links.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Slab
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Stack

/-!
# Pairings of a product

The term of degree `d` of the Kontsevich integral is an integral over `d` levels of sums over the
pairings, the choices of a chord at each level. If `k` of the levels lie in the upper factor of a
product of string links and the others in the lower factor, then a pairing of the product is a
pairing of each factor, its chord diagram is the product of theirs, and its form is the product of
their forms.

## Main definitions and results

* `FurtherTheory.StringLinkIntegral.pairingSum`: the sum over the pairings with a given diagram.
* `FurtherTheory.StringLinkIntegral.pairingSum_stackFeet`: the sum for a product of diagrams.
* `FurtherTheory.StringLinkIntegral.pairingSum_eq_zero`: it vanishes for the other diagrams.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Set Kontsevich Kontsevich.stringLinkIntegral Kontsevich.Invariance TangleB

variable {m d : ℕ} {k : Fin (d + 1)}

/-- The sum, over the pairings of a tangle at given levels whose chord diagram has the feet `W`, of
the products of the forms of their chords, with the signs of their feet. -/
def pairingSum (T : TangleB m 0) (W : Fin m → List (Fin d × Bool)) (τ : Fin d → ℝ) : ℂ :=
  ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
      (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
    ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))

/-- The pairing of a product that consists of a pairing of its upper factor, with `k` chords, and
a pairing of its lower factor. -/
def gluePairing (φ ψ : Fin m → ℝ → ℝ)
    (P : (Fin k → (Fin m × ℝ) × (Fin m × ℝ)) × (Fin (d - k) → (Fin m × ℝ) × (Fin m × ℝ))) :
    Fin d → (Fin m × ℝ) × (Fin m × ℝ) :=
  fun j => Sum.elim (moveChord φ ∘ P.1) (moveChord ψ ∘ P.2) ((cutEquiv d k).symm j)

variable {φ ψ : Fin m → ℝ → ℝ}
  {P : (Fin k → (Fin m × ℝ) × (Fin m × ℝ)) × (Fin (d - k) → (Fin m × ℝ) × (Fin m × ℝ))}

theorem gluePairing_inl (j : Fin k) :
    gluePairing φ ψ P (cutEquiv d k (Sum.inl j)) = moveChord φ (P.1 j) := by
  simp [gluePairing]

theorem gluePairing_inr (j : Fin (d - k)) :
    gluePairing φ ψ P (cutEquiv d k (Sum.inr j)) = moveChord ψ (P.2 j) := by
  simp [gluePairing]

theorem foot_gluePairing_inl (f : Fin k × Bool) :
    foot (gluePairing φ ψ P) (footEquiv d k (Sum.inl f)) =
      ((foot P.1 f).1, φ (foot P.1 f).1 (foot P.1 f).2) := by
  obtain ⟨j, b⟩ := f
  rw [footEquiv_inl]
  cases b <;> simp [foot, gluePairing_inl, moveChord]

theorem foot_gluePairing_inr (f : Fin (d - k) × Bool) :
    foot (gluePairing φ ψ P) (footEquiv d k (Sum.inr f)) =
      ((foot P.2 f).1, ψ (foot P.2 f).1 (foot P.2 f).2) := by
  obtain ⟨j, b⟩ := f
  rw [footEquiv_inr]
  cases b <;> simp [foot, gluePairing_inr, moveChord]

variable {U : Fin m → List (Fin k × Bool)} {V : Fin m → List (Fin (d - k) × Bool)}

/-- If along every strand the feet of the upper pairing come before those of the lower one, then
the chord diagram of the pairing of the product is the product of the two diagrams. -/
theorem isFeetOf_gluePairing_iff (hφ : ∀ i, StrictMono (φ i)) (hψ : ∀ i, StrictMono (ψ i))
    (hlt : ∀ i f g, (foot P.1 f).1 = i → (foot P.2 g).1 = i →
      φ i (foot P.1 f).2 < ψ i (foot P.2 g).2) :
    IsFeetOf (gluePairing φ ψ P) (stackFeet U V) ↔ IsFeetOf P.1 U ∧ IsFeetOf P.2 V := by
  unfold IsFeetOf
  rw [← forall_and]
  refine forall_congr' fun i => ?_
  have hmem : (∀ f, f ∈ stackFeet U V i ↔ (foot (gluePairing φ ψ P) f).1 = i) ↔
      (∀ f, f ∈ U i ↔ (foot P.1 f).1 = i) ∧ ∀ f, f ∈ V i ↔ (foot P.2 f).1 = i := by
    rw [← (footEquiv d k).forall_congr_right, Sum.forall]
    simp only [footEquiv_mem_stackFeet, foot_gluePairing_inl, foot_gluePairing_inr, Sum.elim_inl,
      Sum.elim_inr]
  rw [hmem, and_and_and_comm]
  refine and_congr_left fun ⟨hU, hV⟩ => ?_
  rw [stackFeet, List.pairwise_map, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  simp only [foot_gluePairing_inl, foot_gluePairing_inr, List.mem_map]
  rw [List.Pairwise.iff_of_mem (S := fun f g => (foot P.1 f).2 < (foot P.1 g).2)
      fun {f g} hf hg => by rw [(hU f).1 hf, (hU g).1 hg]; exact (hφ i).lt_iff_lt,
    List.Pairwise.iff_of_mem (S := fun f g => (foot P.2 f).2 < (foot P.2 g).2)
      fun {f g} hf hg => by rw [(hV f).1 hf, (hV g).1 hg]; exact (hψ i).lt_iff_lt]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  rw [foot_gluePairing_inl, foot_gluePairing_inr, (hU f).1 hf, (hV g).1 hg]
  exact hlt i f g ((hU f).1 hf) ((hV g).1 hg)

/-- If along every strand the feet of the upper pairing come before those of the lower one, then
the chord diagram of the pairing of the product is a product of two diagrams. -/
theorem exists_of_isFeetOf_gluePairing
    (hlt : ∀ i f g, (foot P.1 f).1 = i → (foot P.2 g).1 = i →
      φ i (foot P.1 f).2 < ψ i (foot P.2 g).2)
    {W : Fin m → List (Fin d × Bool)} (hW : IsFeetOf (gluePairing φ ψ P) W) :
    ∃ U V, stackFeet (k := k) U V = W := by
  have hk : ∀ x : (Fin k × Bool) ⊕ (Fin (d - k) × Bool),
      (k : ℕ) ≤ (footEquiv d k x).1 ↔ x.isRight := by
    rintro (f | f)
    · simp [footEquiv_inl, cutEquiv_inl]
    · simp [footEquiv_inr, cutEquiv_inr]
  refine exists_eq_stackFeet k fun i => (hW i).1.imp_of_mem fun {f g} hf hg hfg hkf => ?_
  obtain ⟨x, rfl⟩ := (footEquiv d k).surjective f
  obtain ⟨y, rfl⟩ := (footEquiv d k).surjective g
  have h1 := ((hW i).2 _).1 hf
  have h2 := ((hW i).2 _).1 hg
  rw [hk] at hkf ⊢
  rcases x with f | f
  · exact absurd hkf Bool.false_ne_true
  · rcases y with g | g
    · rw [foot_gluePairing_inr, foot_gluePairing_inl] at hfg
      rw [foot_gluePairing_inr] at h1
      rw [foot_gluePairing_inl] at h2
      have h3 := hlt i g f h2 h1
      simp only at h1 h2 hfg
      rw [h1, h2] at hfg
      exact absurd hfg h3.asymm
    · rfl

section Slabs

variable {T₁ T₂ T : TangleB m 0} {δ : ℝ} {t : Fin k → ℝ} {t' : Fin (d - k) → ℝ}

/-- Along every strand the points of the upper factor come before those of the lower one. -/
theorem lt_of_isSlab (hφ : IsSlab T₁ T δ φ) (hψ : IsSlab T₂ T 0 ψ) (hm : ∀ i, φ i 1 = ψ i 0)
    (ht : ∀ j, t j ∈ Ioo 0 T₁.height) (h₁ : ∀ j, IsChord T₁ (t j) (P.1 j))
    (h₂ : ∀ j, IsChord T₂ (t' j) (P.2 j)) (i : Fin m) (f : Fin k × Bool)
    (g : Fin (d - k) × Bool) : φ i (foot P.1 f).2 < ψ i (foot P.2 g).2 := by
  obtain ⟨j, b⟩ := f
  obtain ⟨j', b'⟩ := g
  have h3 : (foot P.1 (j, b)).2 < 1 := by
    have hj := h₁ j
    cases b
    · exact (T₁.mem_Ioo_of_arcHeight_mem_Ioo _ hj.1 (hj.2.2.1 ▸ ht j)).2
    · exact (T₁.mem_Ioo_of_arcHeight_mem_Ioo _ hj.2.1 (hj.2.2.2.1 ▸ ht j)).2
  have h4 : 0 ≤ (foot P.2 (j', b')).2 := by
    cases b'
    · exact (h₂ j').1.1
    · exact (h₂ j').2.1.1
  exact ((hφ.diffeo i).strictMono h3).trans_le
    ((hm i).trans_le ((hψ.diffeo i).strictMono.monotone h4))

/-- The pairings of a product of string links at levels of which `k` lie in the upper factor and
the others in the lower one are the pairs of pairings of the factors. -/
theorem isChord_cutGlue_iff (hφ : IsSlab T₁ T δ φ) (hψ : IsSlab T₂ T 0 ψ)
    (ht : ∀ j, t j ∈ Ioo 0 T₁.height) (ht' : ∀ j, t' j ∈ Ioo 0 T₂.height)
    {Q : Fin d → (Fin m × ℝ) × (Fin m × ℝ)} :
    (∀ j, IsChord T (cutGlue d k (fun j => t j + δ, t') j) (Q j)) ↔
      ∃ P : (Fin k → (Fin m × ℝ) × (Fin m × ℝ)) × (Fin (d - k) → (Fin m × ℝ) × (Fin m × ℝ)),
        ((∀ j, IsChord T₁ (t j) (P.1 j)) ∧ ∀ j, IsChord T₂ (t' j) (P.2 j)) ∧
          gluePairing φ ψ P = Q := by
  have h1 : (∀ j, IsChord T (cutGlue d k (fun j => t j + δ, t') j) (Q j)) ↔
      (∀ j, ∃ r, IsChord T₁ (t j) r ∧ moveChord φ r = Q (cutEquiv d k (Sum.inl j))) ∧
        ∀ j, ∃ r, IsChord T₂ (t' j) r ∧ moveChord ψ r = Q (cutEquiv d k (Sum.inr j)) := by
    rw [← (cutEquiv d k).forall_congr_right, Sum.forall]
    refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
    · rw [cutGlue_apply_cutEquiv]
      exact hφ.isChord_iff (ht j)
    · rw [cutGlue_apply_cutEquiv, ← hψ.isChord_iff (ht' j), add_zero]
      rfl
  rw [h1]
  constructor
  · rintro ⟨h2, h3⟩
    choose P₁ hP₁ e₁ using h2
    choose P₂ hP₂ e₂ using h3
    refine ⟨(P₁, P₂), ⟨hP₁, hP₂⟩, funext fun j => ?_⟩
    obtain ⟨x, rfl⟩ := (cutEquiv d k).surjective j
    rcases x with j | j
    · rw [gluePairing_inl, ← e₁]
    · rw [gluePairing_inr, ← e₂]
  · rintro ⟨P, ⟨h2, h3⟩, rfl⟩
    exact ⟨fun j => ⟨P.1 j, h2 j, (gluePairing_inl j).symm⟩,
      fun j => ⟨P.2 j, h3 j, (gluePairing_inr j).symm⟩⟩

/-- **The sum over pairings is multiplicative.** At levels of which `k` lie in the upper factor of
a product of string links and the others in the lower one, the sum for a product of chord diagrams
is the product of the sums. -/
theorem pairingSum_stackFeet (hφ : IsSlab T₁ T δ φ) (hψ : IsSlab T₂ T 0 ψ)
    (hm : ∀ i, φ i 1 = ψ i 0) (ht : ∀ j, t j ∈ Ioo 0 T₁.height)
    (ht' : ∀ j, t' j ∈ Ioo 0 T₂.height) (hf₁ : ∀ j, {q | IsChord T₁ (t j) q}.Finite)
    (hf₂ : ∀ j, {q | IsChord T₂ (t' j) q}.Finite) :
    pairingSum T (stackFeet U V) (cutGlue d k (fun j => t j + δ, t')) =
      pairingSum T₁ U t * pairingSum T₂ V t' := by
  set S₁ := {P : Fin k → (Fin m × ℝ) × (Fin m × ℝ) |
    (∀ j, IsChord T₁ (t j) (P j)) ∧ IsFeetOf P U}
  set S₂ := {P : Fin (d - k) → (Fin m × ℝ) × (Fin m × ℝ) |
    (∀ j, IsChord T₂ (t' j) (P j)) ∧ IsFeetOf P V}
  have h₁ : S₁.Finite := (Set.Finite.pi' hf₁).subset fun P hP => hP.1
  have h₂ : S₂.Finite := (Set.Finite.pi' hf₂).subset fun P hP => hP.1
  have hiff : ∀ P : (Fin k → (Fin m × ℝ) × (Fin m × ℝ)) × (Fin (d - k) → (Fin m × ℝ) × (Fin m × ℝ)),
      (∀ j, IsChord T₁ (t j) (P.1 j)) → (∀ j, IsChord T₂ (t' j) (P.2 j)) →
        (IsFeetOf (gluePairing φ ψ P) (stackFeet U V) ↔ IsFeetOf P.1 U ∧ IsFeetOf P.2 V) :=
    fun P h3 h4 => isFeetOf_gluePairing_iff (fun i => (hφ.diffeo i).strictMono)
      (fun i => (hψ.diffeo i).strictMono) fun i f g _ _ => lt_of_isSlab hφ hψ hm ht h3 h4 i f g
  have hbij : BijOn (gluePairing (d := d) φ ψ) (S₁ ×ˢ S₂)
      {P | (∀ j, IsChord T (cutGlue d k (fun j => t j + δ, t') j) (P j)) ∧
        IsFeetOf P (stackFeet U V)} := by
    refine ⟨fun P hP => ⟨(isChord_cutGlue_iff hφ hψ ht ht').2 ⟨P, ⟨hP.1.1, hP.2.1⟩, rfl⟩,
      (hiff P hP.1.1 hP.2.1).2 ⟨hP.1.2, hP.2.2⟩⟩, fun P _ P' _ h => ?_, fun Q hQ => ?_⟩
    · have hinj : ∀ {χ : Fin m → ℝ → ℝ}, (∀ i, StrictMono (χ i)) →
          Function.Injective (moveChord χ) := by
        rintro χ hχ ⟨⟨a, x⟩, b, y⟩ ⟨⟨a', x'⟩, b', y'⟩ e
        simp only [moveChord, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, e1⟩, rfl, e2⟩ := e
        rw [(hχ _).injective e1, (hχ _).injective e2]
      refine Prod.ext (funext fun j => hinj (fun i => (hφ.diffeo i).strictMono) ?_)
        (funext fun j => hinj (fun i => (hψ.diffeo i).strictMono) ?_)
      · rw [← gluePairing_inl, h, gluePairing_inl]
      · rw [← gluePairing_inr, h, gluePairing_inr]
    · obtain ⟨P, ⟨h3, h4⟩, rfl⟩ := (isChord_cutGlue_iff hφ hψ ht ht').1 hQ.1
      exact ⟨P, ⟨⟨h3, ((hiff P h3 h4).1 hQ.2).1⟩, ⟨h4, ((hiff P h3 h4).1 hQ.2).2⟩⟩, rfl⟩
  unfold pairingSum
  rw [← finsum_mem_eq_of_bijOn (f := fun P => (∏ j, (sign T₁ (P.1 j).1 * sign T₁ (P.1 j).2 *
      chordForm T₁ (P.1 j))) * ∏ j, (sign T₂ (P.2 j).1 * sign T₂ (P.2 j).2 * chordForm T₂ (P.2 j)))
      _ hbij fun P hP => ?_]
  · rw [finsum_mem_eq_finite_toFinset_sum _ (h₁.prod h₂), finsum_mem_eq_finite_toFinset_sum _ h₁,
      finsum_mem_eq_finite_toFinset_sum _ h₂, Finset.sum_mul_sum, ← Finset.sum_product',
      Set.Finite.toFinset_prod]
  · rw [← Equiv.prod_comp (cutEquiv d k), Fintype.prod_sum_type]
    refine congrArg₂ _ (Finset.prod_congr rfl fun j _ => ?_) (Finset.prod_congr rfl fun j _ => ?_)
    · rw [gluePairing_inl, hφ.sign_mul_chordForm_eq (ht j) (hP.1.1 j)]
    · rw [gluePairing_inr, hψ.sign_mul_chordForm_eq (ht' j) (hP.2.1 j)]

/-- At levels of which `k` lie in the upper factor of a product of string links and the others in
the lower one, only products of chord diagrams occur. -/
theorem pairingSum_eq_zero (hφ : IsSlab T₁ T δ φ) (hψ : IsSlab T₂ T 0 ψ)
    (hm : ∀ i, φ i 1 = ψ i 0) (ht : ∀ j, t j ∈ Ioo 0 T₁.height)
    (ht' : ∀ j, t' j ∈ Ioo 0 T₂.height) {W : Fin m → List (Fin d × Bool)}
    (hW : ∀ U V, stackFeet (k := k) U V ≠ W) :
    pairingSum T W (cutGlue d k (fun j => t j + δ, t')) = 0 := by
  unfold pairingSum
  refine (finsum_mem_congr (Set.eq_empty_of_forall_notMem ?_) fun _ _ => rfl).trans finsum_mem_empty
  rintro Q ⟨hQ, hQW⟩
  obtain ⟨P, ⟨h3, h4⟩, rfl⟩ := (isChord_cutGlue_iff hφ hψ ht ht').1 hQ
  obtain ⟨U, V, e⟩ := exists_of_isFeetOf_gluePairing
    (fun i f g _ _ => lt_of_isSlab hφ hψ hm ht h3 h4 i f g) hQW
  exact hW U V e

end Slabs

end FurtherTheory.StringLinkIntegral

end
