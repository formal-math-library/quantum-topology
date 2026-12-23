/-
Disjoint unions of disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSlicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumInsertions

/-!
# Groups of the parts of a disjoint union

The parts of a disjoint union of halves of twisted spaces are divided into groups.  Then the union
is the disjoint union of the unions of these groups, with the perturbations and the insertions.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_group`: the groups as parts.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.group`,
  `FurtherProofs.PropertyP.Perturbation.IsSum.group`,
  `FurtherProofs.PropertyP.Insertions.IsSum.exists_group`.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {α β : Type} {γ : β → Type} {θ : ∀ b, γ b → α}

section Pieces

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P : α → Piece G q} {X : Piece G q}
  {Y : β → Piece G q} {j : ∀ a, P a → X} {i : ∀ b c, P (θ b c) → Y b} {l : ∀ b, Y b → X}

/-- **Groups of parts** of a disjoint union are parts. -/
theorem Piece.exists_group (hθ : Bijective fun p : Σ b, γ b => θ p.1 p.2)
    (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, P a => j p.1 p.2)
    (hi : ∀ b c, IsEmbedding (i b c))
    (hib : ∀ b, Bijective fun p : Σ c, P (θ b c) => i b p.1 p.2) :
    ∃ l : ∀ b, Y b → X, (∀ b c x, l b (i b c x) = j (θ b c) x) ∧ (∀ b, IsEmbedding (l b)) ∧
      Bijective fun p : Σ b, Y b => l p.1 p.2 := by
  let l : ∀ b, Y b → X := fun b => sigmaElim (hib b) fun c => j (θ b c)
  have hl : ∀ b c x, l b (i b c x) = j (θ b c) x := fun b c x => sigmaElim_apply (hib b) _ c x
  have h1 : Bijective fun p : Σ b, Y b => l p.1 p.2 := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨b, y⟩ ⟨b', y'⟩ h
      obtain ⟨c, x, rfl⟩ := exists_eq_of_sigma (hib b) y
      obtain ⟨c', x', rfl⟩ := exists_eq_of_sigma (hib b') y'
      dsimp only at h
      rw [hl, hl] at h
      have h2 := hθ.1 (a₁ := ⟨b, c⟩) (a₂ := ⟨b', c'⟩) (eq_of_sigma_eq hb h)
      cases h2
      rw [(hj _).injective h]
    · obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
      obtain ⟨⟨b, c⟩, rfl⟩ := hθ.2 a
      exact ⟨⟨b, i b c x⟩, hl b c x⟩
  refine ⟨l, hl, fun b => ⟨fun y y' h => ?_, ?_, fun g y => ?_, fun n y => ?_⟩, h1⟩
  · exact eq_of_heq (Sigma.mk.inj (h1.1 (a₁ := ⟨b, y⟩) (a₂ := ⟨b, y'⟩) h)).2
  · refine contMDiff_of_sigma (hi b) (hib b) fun c => ?_
    simp only [hl]
    exact (hj _).contMDiff
  · obtain ⟨c, x, rfl⟩ := exists_eq_of_sigma (hib b) y
    rw [← (hi b c).map_smul, hl, hl, (hj _).map_smul]
  · obtain ⟨c, x, rfl⟩ := exists_eq_of_sigma (hib b) y
    have h2 : ContMDiff (𝓡 4) (𝓡 4) ∞ (l b) := contMDiff_of_sigma (hi b) (hib b) fun c => by
      simp only [hl]
      exact (hj _).contMDiff
    have h3 := mfderiv_comp_apply x ((h2 _).mdifferentiableAt (by simp))
      (((hi b c).contMDiff x).mdifferentiableAt (by simp)) ((P (θ b c)).frame n x)
    rw [(hi b c).mfderiv_frame] at h3
    refine h3.symm.trans ?_
    rw [show l b ∘ i b c = j (θ b c) from funext (hl b c), (hj _).mfderiv_frame, hl]

variable (hl : ∀ b c x, l b (i b c x) = j (θ b c) x)

include hl

/-- **Groups of perturbations.** -/
theorem Perturbation.IsSum.group [Fintype α] [Fintype β] [∀ b, Fintype (γ b)]
    [∀ a, MeasurableSpace (P a)] [∀ a, BorelSpace (P a)] [MeasurableSpace X] [BorelSpace X]
    [∀ b, MeasurableSpace (Y b)] [∀ b, BorelSpace (Y b)]
    {R : Perturbation (I := 𝓡 4) X.frame q} {S : ∀ b, Perturbation (I := 𝓡 4) (Y b).frame q}
    {Q : ∀ a, Perturbation (I := 𝓡 4) (P a).frame q}
    (hθ : Bijective fun p : Σ b, γ b => θ p.1 p.2)
    (hib : ∀ b, Bijective fun p : Σ c, P (θ b c) => i b p.1 p.2) (h : R.IsSum Q j)
    (h' : ∀ b, (S b).IsSum (fun c => Q (θ b c)) (i b)) : R.IsSum S l where
  toFun_eq b A n y := by
    obtain ⟨c, x, rfl⟩ := Piece.exists_eq_of_sigma (hib b) y
    simp only [hl, h.toFun_eq, (h' b).toFun_eq]
  deriv_eq b A a n y := by
    obtain ⟨c, x, rfl⟩ := Piece.exists_eq_of_sigma (hib b) y
    simp only [hl, h.deriv_eq, (h' b).deriv_eq]
  majorant_eq b f y := by
    obtain ⟨c, x, rfl⟩ := Piece.exists_eq_of_sigma (hib b) y
    simp only [hl, h.majorant_eq, (h' b).majorant_eq]
  support_eq := by
    rw [h.support_eq, ← hθ.2.iUnion_comp, iUnion_sigma]
    refine iUnion_congr fun b => ?_
    rw [(h' b).support_eq, image_iUnion]
    refine iUnion_congr fun c => ?_
    rw [image_image]
    exact image_congr fun x _ => (hl b c x).symm
  bound_eq := by
    rw [h.bound_eq, ← (Equiv.ofBijective _ hθ).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun b _ => (h' b).bound_eq.symm
  majorant_bound_eq := by
    rw [h.majorant_bound_eq, ← (Equiv.ofBijective _ hθ).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun b _ => (h' b).majorant_bound_eq.symm

/-- **Groups of insertions.** -/
theorem Insertions.IsSum.exists_group {ι : α → Type*} {ι' : Type*} {μ : β → Type*} {κ : Type*}
    {Φ : Type} {D : Insertions X.frame G ι' κ Φ} {E : ∀ b, Insertions (Y b).frame G (μ b) κ Φ}
    {C : ∀ a, Insertions (P a).frame G (ι a) κ Φ} {g : (Σ a, ι a) ≃ ι'}
    {k : ∀ b, (Σ c, ι (θ b c)) ≃ μ b} (hθ : Bijective fun p : Σ b, γ b => θ p.1 p.2)
    (hlb : ∀ b, Injective (l b)) (h : D.IsSum C g j)
    (h' : ∀ b, (E b).IsSum (fun c => C (θ b c)) (k b) (i b)) :
    ∃ f : (Σ b, μ b) ≃ ι', (∀ b c n, f ⟨b, k b ⟨c, n⟩⟩ = g ⟨θ b c, n⟩) ∧ D.IsSum E f l := by
  let f : (Σ b, μ b) ≃ ι' := (Equiv.sigmaCongrRight fun b => (k b).symm).trans
    ((Equiv.sigmaAssoc fun b c => ι (θ b c)).symm.trans
      ((Equiv.sigmaCongrLeft (β := ι) (Equiv.ofBijective _ hθ)).trans g))
  have hf : ∀ b c n, f ⟨b, k b ⟨c, n⟩⟩ = g ⟨θ b c, n⟩ := fun b c n =>
    congrArg (fun p : Σ c, ι (θ b c) => g ⟨θ b p.1, p.2⟩) ((k b).symm_apply_apply ⟨c, n⟩)
  have himg : ∀ b c (U : Set (P (θ b c))), l b '' (i b c '' U) = j (θ b c) '' U := fun b c U => by
    rw [image_image]
    exact image_congr fun x _ => hl b c x
  have hmem : ∀ b c (y : Y b), y ∉ range (i b c) → l b y ∉ range (j (θ b c)) := by
    rintro b c y hy ⟨x, hx⟩
    rw [← hl] at hx
    exact hy ⟨x, hlb b hx⟩
  have hmem' : ∀ b c, range (j (θ b c)) ⊆ range (l b) := by
    rintro b c _ ⟨x, rfl⟩
    exact ⟨i b c x, hl b c x⟩
  refine ⟨f, hf, fun b => ⟨fun m s => ⟨?_, fun {y} hy t => ?_, fun {y} hy n t => ?_⟩,
    fun m s y hy => ?_, fun m y hy => ?_, fun m => ?_, fun m => ?_⟩, fun b m s => ?_,
    fun b m s t y => ?_, fun b m s n t y => ?_, fun b m => ?_, fun b m s t z hz => ?_,
    fun b m s n t z hz => ?_⟩
  all_goals
    obtain ⟨⟨c, n'⟩, rfl⟩ := (k b).surjective m
    rw [hf]
  · rw [((h.isImage _).path n' s).element_eq, (((h' b).isImage c).path n' s).element_eq]
  · obtain ⟨x, hx, rfl⟩ := ((h' b).source_eq c n' s).subset hy
    rw [hl, h.point_eq, (h' b).point_eq, hl]
  · obtain ⟨x, hx, rfl⟩ := ((h' b).source_eq c n' s).subset hy
    rw [hl, h.velocity_eq, (h' b).velocity_eq]
  · obtain ⟨x, hx, rfl⟩ := (((h' b).isImage c).region_eq n').subset hy
    rw [hl, (h.isImage _).weight_eq n' s hx, ((h' b).isImage c).weight_eq n' s hx]
  · obtain ⟨x, hx, rfl⟩ := (((h' b).isImage c).region_eq n').subset hy
    rw [hl, (h.isImage _).place_eq n' hx, ((h' b).isImage c).place_eq n' hx]
  · rw [(h.isImage _).region_eq, ((h' b).isImage c).region_eq, himg]
  · rw [(h.isImage _).domain_eq, ((h' b).isImage c).domain_eq, himg]
  · rw [h.source_eq, (h' b).source_eq, himg]
  · by_cases hy : y ∈ range (i b c)
    · obtain ⟨x, rfl⟩ := hy
      rw [hl, h.point_eq, (h' b).point_eq, hl]
    · rw [h.point_of_notMem _ _ _ _ _ (hmem b c y hy), (h' b).point_of_notMem _ _ _ _ _ hy, hl]
  · by_cases hy : y ∈ range (i b c)
    · obtain ⟨x, rfl⟩ := hy
      rw [hl, h.velocity_eq, (h' b).velocity_eq]
    · rw [h.velocity_of_notMem _ _ _ _ _ _ (hmem b c y hy),
        (h' b).velocity_of_notMem _ _ _ _ _ _ hy]
  · rw [h.base_eq, (h' b).base_eq, hl]
  · have h1 := (h' b).point_eq c n' s t ((C (θ b c)).base n')
    rw [← (h' b).base_eq] at h1
    rw [h.point_of_notMem _ _ _ _ _ fun hz' => hz (hmem' b c hz'), h1, hl]
  · have h1 := (h' b).velocity_eq c n' s n t ((C (θ b c)).base n')
    rw [← (h' b).base_eq] at h1
    rw [h.velocity_of_notMem _ _ _ _ _ _ fun hz' => hz (hmem' b c hz'), h1]

end Pieces

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {K' : β → Type} [∀ a, TopologicalSpace (K' a)] [∀ a, ChartedSpace H' (K' a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K' a)] {e' : ∀ a, Fin 3 → (y : K' a) → TangentSpace J y}
  {B' : ∀ a, K' a → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ a, K' a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {P : ∀ a, TwistedHalf (e a) (B a) (b a)}
  {M : ∀ a, TwistedHalf (e' a) (B' a) (b' a)} {φ : ∀ a, K a → N}
  {φ' : ∀ b c, K (θ b c) → K' b} {ψ : ∀ b, K' b → N}

/-- **Groups of halves.** -/
theorem TwistedHalf.IsSum.exists_group {j : ∀ a, (P a).toPiece → L.toPiece}
    {i : ∀ b c, (P (θ b c)).toPiece → (M b).toPiece} (hθ : Bijective fun p : Σ b, γ b => θ p.1 p.2)
    (h : L.IsSum P φ j) (h' : ∀ b, (M b).IsSum (fun c => P (θ b c)) (φ' b) (i b))
    (hψ : ∀ b, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e' b) f (ψ b))
    (hφ : ∀ b c y, ψ b (φ' b c y) = φ (θ b c) y) :
    ∃ l : ∀ b, (M b).toPiece → L.toPiece, (∀ b c x, l b (i b c x) = j (θ b c) x) ∧
      L.IsSum M ψ l := by
  obtain ⟨l, hl, h1, h2⟩ := Piece.exists_group hθ h.isEmbedding h.bijective
    (fun b => (h' b).isEmbedding) fun b => (h' b).bijective
  refine ⟨l, hl, hψ, h1, h2, fun b y => ?_, fun b y => ?_, fun b y => ?_, fun b t y ht => ?_⟩
  · obtain ⟨c, x, rfl⟩ := Piece.exists_eq_of_sigma (h' b).bijective y
    rw [hl, h.time_eq, (h' b).time_eq]
  · obtain ⟨c, x, rfl⟩ := Piece.exists_eq_of_sigma (h' b).bijective y
    rw [hl, h.neckTime_eq, (h' b).neckTime_eq]
  · obtain ⟨c, x, rfl⟩ := Piece.exists_eq_of_sigma (h' b).bijective y
    rw [hl, h.complexField_eq, (h' b).complexField_eq]
  · obtain ⟨⟨c, z⟩, rfl⟩ := (h' b).bijective_slices.2 y
    dsimp only
    rw [hφ, h.neck_eq _ t z ht, (h' b).neck_eq c t z ht, hl]

end FurtherProofs.PropertyP
