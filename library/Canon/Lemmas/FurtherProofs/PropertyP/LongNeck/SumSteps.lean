/-
Disjoint unions of disjoint unions of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedSum

/-!
# Disjoint unions in two steps

A half of a twisted space is the disjoint union of halves which are disjoint unions themselves, and
so are its data and its solution.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.of_group`
* `FurtherProofs.PropertyP.SolvedHalf.IsSum.exists_of_group`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

theorem IsFrameEmbedding.comp {ι E₁ H₁ E₂ H₂ E₃ H₃ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃} {N₁ N₂ N₃ : Type*}
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
    [TopologicalSpace N₃] [ChartedSpace H₃ N₃] [Group G] [MulAction G N₁] [MulAction G N₂]
    [MulAction G N₃] {e₁ : ι → (y : N₁) → TangentSpace I₁ y} {e₂ : ι → (y : N₂) → TangentSpace I₂ y}
    {e₃ : ι → (y : N₃) → TangentSpace I₃ y} {φ : N₁ → N₂} {ψ : N₂ → N₃}
    (hψ : IsFrameEmbedding I₂ I₃ G e₂ e₃ ψ) (hφ : IsFrameEmbedding I₁ I₂ G e₁ e₂ φ) :
    IsFrameEmbedding I₁ I₃ G e₁ e₃ (ψ ∘ φ) where
  isLocalDiffeomorph y := (hφ.isLocalDiffeomorph y).comp _ _ (hψ.isLocalDiffeomorph (φ y))
  injective := hψ.injective.comp hφ.injective
  map_smul g y := (congrArg ψ (hφ.map_smul g y)).trans (hψ.map_smul g _)
  mfderiv_eq i y := by
    rw [mfderiv_comp_apply y ((hψ.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hφ.isLocalDiffeomorph y).mdifferentiableAt (by simp)), hφ.mfderiv_eq, hψ.mfderiv_eq]
    rfl

namespace TwistedHalf

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {α β : Type}
  {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {K' : β → Type} [∀ a, TopologicalSpace (K' a)] [∀ a, ChartedSpace H' (K' a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K' a)] {e' : ∀ a, Fin 3 → (y : K' a) → TangentSpace J y}
  {B' : ∀ a, K' a → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ a, K' a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {P : ∀ a, TwistedHalf (e a) (B a) (b a)}
  {M : ∀ a, TwistedHalf (e' a) (B' a) (b' a)}

/-- **Disjoint unions in two steps**: the halves `M b` are disjoint unions of the halves
`P (θ b c)`. -/
theorem IsSum.of_group {γ : β → Type} {θ : ∀ b, γ b → α}
    (hθ : Bijective fun p : Σ b, γ b => θ p.1 p.2)
    {φ : ∀ a, K a → N} {φ' : ∀ b c, K (θ b c) → K' b} {ψ : ∀ b, K' b → N}
    {j : ∀ a, (P a).toPiece → L.toPiece} {i : ∀ b c, (P (θ b c)).toPiece → (M b).toPiece}
    {l : ∀ b, (M b).toPiece → L.toPiece} (h : L.IsSum M ψ l)
    (h' : ∀ b, (M b).IsSum (fun c => P (θ b c)) (φ' b) (i b))
    (hφ : ∀ b c y, φ (θ b c) y = ψ b (φ' b c y)) (hj : ∀ b c x, j (θ b c) x = l b (i b c x)) :
    L.IsSum P φ j := by
  have h1 : ∀ b c, φ (θ b c) = ψ b ∘ φ' b c := fun b c => funext (hφ b c)
  have h2 : ∀ b c, j (θ b c) = l b ∘ i b c := fun b c => funext (hj b c)
  have key : ∀ {p : α → Prop}, (∀ b c, p (θ b c)) → ∀ a, p a := fun {p} hp a => by
    obtain ⟨⟨b, c⟩, rfl⟩ := hθ.2 a
    exact hp b c
  refine ⟨key fun b c => ?_, key fun b c => ?_, ⟨?_, fun z => ?_⟩, key fun b c x => ?_,
    key fun b c x => ?_, key fun b c x => ?_, key fun b c t y ht => ?_⟩
  · rw [h1]
    exact (h.isFrameEmbedding b).comp ((h' b).isFrameEmbedding c)
  · rw [h2]
    exact (h.isEmbedding b).comp ((h' b).isEmbedding c)
  · rintro ⟨a, x⟩ ⟨a', x'⟩ hx
    obtain ⟨⟨b, c⟩, rfl⟩ := hθ.2 a
    obtain ⟨⟨b', c'⟩, rfl⟩ := hθ.2 a'
    have h3 := h.bijective.1 (a₁ := ⟨b, i b c x⟩) (a₂ := ⟨b', i b' c' x'⟩)
      ((hj b c x).symm.trans (hx.trans (hj b' c' x')))
    obtain rfl : b = b' := congrArg Sigma.fst h3
    have h4 := (h' b).bijective.1 (a₁ := ⟨c, x⟩) (a₂ := ⟨c', x'⟩) (eq_of_heq (Sigma.ext_iff.1 h3).2)
    cases h4
    rfl
  · obtain ⟨⟨b, y⟩, rfl⟩ := h.bijective.2 z
    obtain ⟨⟨c, x⟩, rfl⟩ := (h' b).bijective.2 y
    exact ⟨⟨θ b c, x⟩, hj b c x⟩
  · rw [hj, h.time_eq, (h' b).time_eq]
  · rw [hj, h.neckTime_eq, (h' b).neckTime_eq]
  · rw [hj, h.complexField_eq, (h' b).complexField_eq]
  · rw [hφ, hj, h.neck_eq b t _ ht, (h' b).neck_eq c t y ht]

end TwistedHalf

section Steps

variable {α β : Type} {γ : β → Type} {θ : ∀ b, γ b → α}
  (hθ : Bijective fun p : Σ b, γ b => θ p.1 p.2)

section Pieces

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P : α → Piece G q} {X : Piece G q}
  {Y : β → Piece G q} {j : ∀ a, P a → X} {i : ∀ b c, P (θ b c) → Y b} {l : ∀ b, Y b → X}
  (hj : ∀ b c x, j (θ b c) x = l b (i b c x))

include hθ hj

/-- **Perturbations on disjoint unions in two steps.** -/
theorem Perturbation.IsSum.of_group [Fintype α] [Fintype β] [∀ b, Fintype (γ b)]
    [∀ a, MeasurableSpace (P a)] [∀ a, BorelSpace (P a)] [MeasurableSpace X] [BorelSpace X]
    [∀ b, MeasurableSpace (Y b)] [∀ b, BorelSpace (Y b)]
    {R : Perturbation (I := 𝓡 4) X.frame q} {S : ∀ b, Perturbation (I := 𝓡 4) (Y b).frame q}
    {Q : ∀ a, Perturbation (I := 𝓡 4) (P a).frame q} (h : R.IsSum S l)
    (h' : ∀ b, (S b).IsSum (fun c => Q (θ b c)) (i b)) : R.IsSum Q j where
  toFun_eq a A n x := by
    obtain ⟨⟨b, c⟩, rfl⟩ := hθ.2 a
    simp only [hj, h.toFun_eq, (h' b).toFun_eq]
  deriv_eq a A w n x := by
    obtain ⟨⟨b, c⟩, rfl⟩ := hθ.2 a
    simp only [hj, h.deriv_eq, (h' b).deriv_eq]
  majorant_eq a f x := by
    obtain ⟨⟨b, c⟩, rfl⟩ := hθ.2 a
    simp only [hj, h.majorant_eq, (h' b).majorant_eq]
  support_eq := by
    rw [h.support_eq, ← hθ.2.iUnion_comp, iUnion_sigma]
    refine iUnion_congr fun b => ?_
    rw [(h' b).support_eq, image_iUnion]
    refine iUnion_congr fun c => ?_
    rw [image_image]
    exact image_congr fun x _ => (hj b c x).symm
  bound_eq := by
    rw [h.bound_eq, ← (Equiv.ofBijective _ hθ).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun b _ => (h' b).bound_eq
  majorant_bound_eq := by
    rw [h.majorant_bound_eq, ← (Equiv.ofBijective _ hθ).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun b _ => (h' b).majorant_bound_eq

/-- **Insertions on disjoint unions in two steps.** -/
theorem Insertions.IsSum.exists_of_group {ι : α → Type*} {ι' : Type*} {μ : β → Type*} {κ : Type*}
    {Φ : Type} {D : Insertions X.frame G ι' κ Φ} {E : ∀ b, Insertions (Y b).frame G (μ b) κ Φ}
    {C : ∀ a, Insertions (P a).frame G (ι a) κ Φ} {f : (Σ b, μ b) ≃ ι'}
    {k : ∀ b, (Σ c, ι (θ b c)) ≃ μ b} (h : D.IsSum E f l)
    (h' : ∀ b, (E b).IsSum (fun c => C (θ b c)) (k b) (i b)) :
    ∃ g : (Σ a, ι a) ≃ ι', (∀ b c n, g ⟨θ b c, n⟩ = f ⟨b, k b ⟨c, n⟩⟩) ∧ D.IsSum C g j := by
  let g : (Σ a, ι a) ≃ ι' := ((Equiv.sigmaCongrLeft (β := ι) (Equiv.ofBijective _ hθ)).symm.trans
    ((Equiv.sigmaAssoc fun b c => ι (θ b c)).trans (Equiv.sigmaCongrRight k))).trans f
  have hg : ∀ b c n, g ⟨θ b c, n⟩ = f ⟨b, k b ⟨c, n⟩⟩ := fun b c n =>
    congrArg (fun p : Σ p : Σ b, γ b, ι (θ p.1 p.2) => f ⟨p.1.1, k p.1.1 ⟨p.1.2, p.2⟩⟩)
      ((Equiv.sigmaCongrLeft (β := ι) (Equiv.ofBijective _ hθ)).symm_apply_apply ⟨⟨b, c⟩, n⟩)
  have himg : ∀ b c (U : Set (P (θ b c))), j (θ b c) '' U = l b '' (i b c '' U) := fun b c U => by
    rw [image_image]
    exact image_congr fun x _ => hj b c x
  have hmem : ∀ b c (y : Y b), l b y ∉ range (j (θ b c)) → y ∉ range (i b c) := by
    rintro b c _ hy ⟨x, rfl⟩
    exact hy ⟨x, hj b c x⟩
  refine ⟨g, hg, fun a => ⟨fun n s => ⟨?_, fun {x} hx t => ?_, fun {x} hx m t => ?_⟩,
    fun n s x hx => ?_, fun n x hx => ?_, fun n => ?_, fun n => ?_⟩, fun a n s => ?_,
    fun a n s t x => ?_, fun a n s m t x => ?_, fun a n => ?_, fun a n s t z hz => ?_,
    fun a n s m t z hz => ?_⟩
  all_goals
    obtain ⟨⟨b, c⟩, rfl⟩ := hθ.2 a
    dsimp only
    rw [hg]
  · rw [((h.isImage _).path _ s).element_eq, (((h' b).isImage c).path n s).element_eq]
  · rw [hj, h.point_eq, (h' b).point_eq, hj]
  · rw [hj, h.velocity_eq, (h' b).velocity_eq]
  · have hx' := ((h' b).isImage c).region_eq n ▸ mem_image_of_mem (i b c) hx
    rw [hj, (h.isImage _).weight_eq _ s hx', ((h' b).isImage c).weight_eq n s hx]
  · have hx' := ((h' b).isImage c).region_eq n ▸ mem_image_of_mem (i b c) hx
    rw [hj, (h.isImage _).place_eq _ hx', ((h' b).isImage c).place_eq n hx]
  · rw [(h.isImage _).region_eq, ((h' b).isImage c).region_eq, himg]
  · rw [(h.isImage _).domain_eq, ((h' b).isImage c).domain_eq, himg]
  · rw [h.source_eq, (h' b).source_eq, himg]
  · rw [hj, h.point_eq, (h' b).point_eq, hj]
  · rw [hj, h.velocity_eq, (h' b).velocity_eq]
  · rw [h.base_eq, (h' b).base_eq, hj]
  · by_cases hy : z ∈ range (l b)
    · obtain ⟨y, rfl⟩ := hy
      rw [h.point_eq, (h' b).point_of_notMem _ _ _ _ _ (hmem b c y hz), hj]
    · have h1 := (h' b).point_eq c n s t ((C (θ b c)).base n)
      rw [← (h' b).base_eq] at h1
      rw [h.point_of_notMem _ _ _ _ _ hy, h1, hj]
  · by_cases hy : z ∈ range (l b)
    · obtain ⟨y, rfl⟩ := hy
      rw [h.velocity_eq, (h' b).velocity_of_notMem _ _ _ _ _ _ (hmem b c y hz)]
    · have h1 := (h' b).velocity_eq c n s m t ((C (θ b c)).base n)
      rw [← (h' b).base_eq] at h1
      rw [h.velocity_of_notMem _ _ _ _ _ _ hy, h1]

end Pieces

variable {ϑ N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} [Fintype α] [Fintype β]
  {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {K' : β → Type} [∀ a, TopologicalSpace (K' a)] [∀ a, ChartedSpace H' (K' a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K' a)] {e' : ∀ a, Fin 3 → (y : K' a) → TangentSpace J y}
  {B' : ∀ a, K' a → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ a, K' a → ℍ[ℝ]}
  {L : SolvedHalf ϑ f A c} {P : ∀ a, SolvedHalf ϑ (e a) (B a) (b a)}
  {M : ∀ a, SolvedHalf ϑ (e' a) (B' a) (b' a)} [∀ b, Fintype (γ b)]
  {φ : ∀ a, K a → N} {φ' : ∀ b c, K (θ b c) → K' b} {ψ : ∀ b, K' b → N}
  {j : ∀ a, (P a).toPiece → L.toPiece} {i : ∀ b c, (P (θ b c)).toPiece → (M b).toPiece}
  {l : ∀ b, (M b).toPiece → L.toPiece}
  {k : (Σ b, Fin (M b).places.length) ≃ Fin L.places.length}
  {g' : ∀ b, (Σ c, Fin (P (θ b c)).places.length) ≃ Fin (M b).places.length}

include hθ in
/-- **Disjoint unions of halves with solutions in two steps.** -/
theorem SolvedHalf.IsSum.exists_of_group (h : L.IsSum M ψ l k)
    (h' : ∀ b, (M b).IsSum (fun c => P (θ b c)) (φ' b) (i b) (g' b))
    (hφ : ∀ b c y, φ (θ b c) y = ψ b (φ' b c y)) (hj : ∀ b c x, j (θ b c) x = l b (i b c x)) :
    ∃ g : (Σ a, Fin (P a).places.length) ≃ Fin L.places.length, L.IsSum P φ j g := by
  obtain ⟨g, hg, h2⟩ := Insertions.IsSum.exists_of_group (C := fun a => (P a).insertions) hθ hj
    h.insertions fun b => (h' b).insertions
  refine ⟨g, .of_group hθ h.isSum (fun b => (h' b).isSum) hφ hj,
    .of_group hθ hj h.perturbation fun b => (h' b).perturbation, h2, fun a m x => ?_,
    fun a m x => ?_, fun a n => ?_, fun a y => ?_⟩
  all_goals obtain ⟨⟨b, c⟩, rfl⟩ := hθ.2 a
  · rw [hj, h.form_eq, (h' b).form_eq]
  · rw [hj, h.limit_eq, (h' b).limit_eq]
  · rw [hg, h.point_eq, (h' b).point_eq, hj]
  · rw [hφ, h.gauge_eq, (h' b).gauge_eq]

end Steps

end FurtherProofs.PropertyP
