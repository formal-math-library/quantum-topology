/-
The form of a face at a component on a block of legs.
-/
import Canon.Lemmas.Jacobi.Invariance.BlockCoordinates
import Canon.Lemmas.Jacobi.Invariance.FaceVanish

/-!
# The form of a face at a component

When a component whose legs follow one another runs together, the form of the face is the
product of the form of the component alone running together and the form of the other part at
its configuration.

## Main results

* `Jacobi.Invariance.Face.density_insertBlock`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace Jacobi.Invariance

open Diagram
open Convergence (Config configBasis pairForm pairForm_apply pairForm_tails pairForm_rename
  pairForm_split partPair partPair_involutive partPair_tails edgeVelocity)

/-- The product only depends on the values of the maps on the vectors. -/
theorem pairForm_congr_values {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H}
    {M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M']
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) {y y' : H → Convergence.Space}
    {L : H → M →ₗ[ℝ] Convergence.Space} {w : H → M} {L' : H → M' →ₗ[ℝ] Convergence.Space}
    {w' : H → M'} (hy : ∀ a, y a = y' a) (h : ∀ a b, L a (w b) = L' a (w' b)) :
    pairForm hp hT y L w = pairForm hp hT y' L' w' := by
  simp only [pairForm_apply, hy, h]

namespace Face

variable {t s t₁ t₂ m s₂ : ℕ} {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀)
  (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin (m + 2) ⊕ Fin s₂ ≃ Fin s)
  (F : Face t s) (F₁ : Face t₁ (m + 2))

/-- The face of `F₁` put on a block. -/
structure IsBlockFace : Prop where
  mem_iff : ∀ v, Sum.map e b v ∈ F.A ↔ ∃ a, v = Sum.map Sum.inl Sum.inl a
  anchor : F.a = Sum.inr (b (Sum.inl 0))
  univ : F₁.A = Finset.univ
  anchor₁ : F₁.a = Sum.inr 0

variable {e b F F₁}

theorem IsBlockFace.inl_mem (h : IsBlockFace e b F F₁) (a : Fin t₁ ⊕ Fin (m + 2)) :
    Sum.map e b (Sum.map Sum.inl Sum.inl a) ∈ F.A :=
  (h.mem_iff _).2 ⟨a, rfl⟩

theorem IsBlockFace.inr_notMem (h : IsBlockFace e b F F₁) (a : Fin t₂ ⊕ Fin s₂) :
    Sum.map e b (Sum.map Sum.inr Sum.inr a) ∉ F.A := fun hm => by
  obtain ⟨a', ha'⟩ := (h.mem_iff _).1 hm
  rcases a with a | a <;> rcases a' with a' | a' <;> simp at ha'

theorem IsBlockFace.moving_iff (h : IsBlockFace e b F F₁) (a : Fin t₁ ⊕ Fin (m + 2)) :
    Sum.map e b (Sum.map Sum.inl Sum.inl a) ∈ F.moving ↔ a ∈ F₁.moving := by
  rw [mem_moving, mem_moving, h.anchor, h.anchor₁, h.univ]
  simp only [h.inl_mem a, Finset.mem_univ, true_and]
  rcases a with v | l <;> simp

theorem IsBlockFace.baseParam_eq (h : IsBlockFace e b F F₁) (c : Config t s) :
    F.baseParam c = F₁.baseParam (blockPart e b c) := by
  simp [baseParam, h.anchor, h.anchor₁]

theorem IsBlockFace.basePoint_eq (h : IsBlockFace e b F F₁) (γ : ℝ → Convergence.Space)
    (c : Config t s) : F.basePoint γ c = F₁.basePoint γ (blockPart e b c) := by
  simp [basePoint, knotPosition, h.anchor, h.anchor₁]

theorem IsBlockFace.screen_eq (h : IsBlockFace e b F F₁) (γ : ℝ → Convergence.Space)
    (c : Config t s) (a : Fin t₁ ⊕ Fin (m + 2)) :
    F.screen γ c (Sum.map e b (Sum.map Sum.inl Sum.inl a)) =
      F₁.screen γ (blockPart e b c) a := by
  simp only [screen, h.moving_iff, h.baseParam_eq]
  rcases a with v | l <;> simp

theorem IsBlockFace.collapsed_eq (h : IsBlockFace e b F F₁) (γ : ℝ → Convergence.Space)
    (c : Config t s) (a : Fin t₂ ⊕ Fin s₂) :
    F.collapsed γ c (Sum.map e b (Sum.map Sum.inr Sum.inr a)) =
      knotPosition γ (restPart e b c) a := by
  rw [collapsed, if_neg (h.inr_notMem a)]
  rcases a with v | l <;> simp [knotPosition]

variable (D₁ : Diagram (Fin t₁) (Fin (m + 2))) (D₂ : Diagram (Fin t₂) (Fin s₂))

/-- The differences of the edges of the block. -/
theorem IsBlockFace.edgeDiff_inl (h : IsBlockFace e b F F₁)
    (y : HalfEdge (Fin t₁) (Fin (m + 2))) :
    F.edgeDiff V (insertBlock e b D₁ D₂) (sumHalfEdge e b (Sum.inl y)) =
      fun q => F₁.edgeDiff V D₁ y (q.1, blockPart e b q.2) := by
  funext q
  simp only [edgeDiff, insertBlock_pair_inl, vertexOf_sumHalfEdge_inl, h.inl_mem, h.univ,
    Finset.mem_univ, and_self, if_true, h.screen_eq, h.basePoint_eq]

/-- The differences of the edges of the rest. -/
theorem IsBlockFace.edgeDiff_inr (h : IsBlockFace e b F F₁)
    (y : HalfEdge (Fin t₂) (Fin s₂)) :
    F.edgeDiff V (insertBlock e b D₁ D₂) (sumHalfEdge e b (Sum.inr y)) =
      fun q => V.move q.1 (knotPosition (Γ.curve u₀) (restPart e b q.2)
          (vertexOf (D₂.pair y))) -
        V.move q.1 (knotPosition (Γ.curve u₀) (restPart e b q.2) (vertexOf y)) := by
  funext q
  simp only [edgeDiff, insertBlock_pair_inr, vertexOf_sumHalfEdge_inr, h.inr_notMem, false_and,
    if_false, h.collapsed_eq]

variable (F) in
/-- The form of a face does not depend on the tails. -/
theorem density_tails {D : Diagram (Fin t) (Fin s)}
    {T T' : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (hT' : D.IsEdgeDirection T') (ρ : Config t s → ℝ) (c : Config t s) :
    F.density V D hT ρ c = F.density V D hT' ρ c := by
  have hneg : ∀ h, F.edgeDiff V D (D.pair h) = -F.edgeDiff V D h := fun h =>
    funext fun q => F.edgeDiff_pair V D h q
  rw [density, density, formValue, formValue, card_edgeDirection hT hT']
  congr 1
  exact pairForm_tails _ _ _ (fun h => by rw [hneg]; rfl)
    (fun h => by rw [hneg, fderiv_neg]; rfl) _

/-- **The form of a face at a component is the product of the forms of the two parts.** -/
theorem density_insertBlock (h : IsBlockFace e b F F₁)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : (insertBlock e b D₁ D₂).IsEdgeDirection T)
    {T₁ : Finset (HalfEdge (Fin t₁) (Fin (m + 2)))} (hT₁ : D₁.IsEdgeDirection T₁)
    (ρ₁ : Config t₁ (m + 2) → ℝ) (c : Config t s)
    (hρ : DifferentiableAt ℝ ρ₁ (blockPart e b c)) :
    F.density V (insertBlock e b D₁ D₂) hT (fun c => ρ₁ (blockPart e b c)) c =
      F₁.density V D₁ hT₁ ρ₁ (blockPart e b c) *
        D₂.knotConfigurationDensity D₂.edgeTails (Γ.curve u₀) (restPart e b c) := by
  classical
  set D := insertBlock e b D₁ D₂
  set E := sumHalfEdge e b
  set T₁' := Finset.univ.filter fun y => E (Sum.inl y) ∈ T
  set T₂' := Finset.univ.filter fun y => E (Sum.inr y) ∈ T
  have hT₁' : D₁.IsEdgeDirection T₁' := fun y => by
    simp only [T₁', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hT (E (Sum.inl y)), insertBlock_pair_inl]
  have hT₂' : D₂.IsEdgeDirection T₂' := fun y => by
    simp only [T₂', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hT (E (Sum.inr y)), insertBlock_pair_inr]
  have hcard : T.card = T₂'.card + T₁'.card := by
    have : T = (T₁'.disjSum T₂').map E.toEmbedding := by
      ext x
      obtain ⟨y | y, rfl⟩ := E.surjective x <;> simp [T₁', T₂']
    rw [this, Finset.card_map, Finset.card_disjSum, add_comm]
  set Q : HalfEdge (Fin t) (Fin s) → Prop := fun x => vertexOf x ∉ F.A
  have hQl : ∀ y, ¬Q (E (Sum.inl y)) := fun y hy => by
    simp only [Q, E, vertexOf_sumHalfEdge_inl] at hy
    exact hy (h.inl_mem _)
  have hQr : ∀ y, Q (E (Sum.inr y)) := fun y => by
    simp only [Q, E, vertexOf_sumHalfEdge_inr]
    exact h.inr_notMem _
  have hQ : ∀ x, Q x → Q (D.pair x) := fun x hx => by
    obtain ⟨y | y, rfl⟩ := E.surjective x
    · exact absurd hx (hQl y)
    · rw [insertBlock_pair_inr]
      exact hQr _
  let g₁ : HalfEdge (Fin t₁) (Fin (m + 2)) ≃ {x // ¬Q x} :=
    Equiv.ofBijective (fun y => ⟨E (Sum.inl y), hQl y⟩)
      ⟨fun a a' e' => Sum.inl_injective (E.injective (congrArg Subtype.val e')), fun ⟨x, hx⟩ => by
        obtain ⟨y | y, rfl⟩ := E.surjective x
        · exact ⟨y, rfl⟩
        · exact absurd (hQr y) hx⟩
  let g₂ : HalfEdge (Fin t₂) (Fin s₂) ≃ {x // Q x} :=
    Equiv.ofBijective (fun y => ⟨E (Sum.inr y), hQr y⟩)
      ⟨fun a a' e' => Sum.inr_injective (E.injective (congrArg Subtype.val e')), fun ⟨x, hx⟩ => by
        obtain ⟨y | y, rfl⟩ := E.surjective x
        · exact absurd hx (hQl y)
        · exact ⟨y, rfl⟩⟩
  have hg₁ : ∀ y, (g₁ y : HalfEdge (Fin t) (Fin s)) = E (Sum.inl y) := fun _ => rfl
  have hg₂ : ∀ y, (g₂ y : HalfEdge (Fin t) (Fin s)) = E (Sum.inr y) := fun _ => rfl
  set γ := Γ.curve u₀ with hγ
  set ρ := fun c : Config t s => ρ₁ (blockPart e b c) with hρdef
  have hρd : ∀ x, fderiv ℝ ρ c x = fderiv ℝ ρ₁ (blockPart e b c) (blockPart e b x) := fun x => by
    rw [hρdef, show (fun c : Config t s => ρ₁ (blockPart e b c)) = ρ₁ ∘ blockPart e b from rfl,
      (hρ.hasFDerivAt.comp c (blockPart e b).hasFDerivAt).fderiv]
    rfl
  set π : ℝ × Config t s →L[ℝ] ℝ × Config t₁ (m + 2) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (blockPart e b) with hπ
  set w : HalfEdge (Fin t) (Fin s) → ℝ × Config t s :=
    fun a => (fderiv ℝ ρ c (configBasis a), configBasis a) with hw
  have hinl : ∀ y (x : ℝ × Config t s),
      fderiv ℝ (F.edgeDiff V D (E (Sum.inl y))) (u₀, c) x =
        fderiv ℝ (F₁.edgeDiff V D₁ y) (u₀, blockPart e b c) (π x) := fun y x => by
    rw [h.edgeDiff_inl V D₁ D₂ y, show (fun q : ℝ × Config t s =>
      F₁.edgeDiff V D₁ y (q.1, blockPart e b q.2)) = F₁.edgeDiff V D₁ y ∘ π from rfl,
      (((F₁.contDiff_edgeDiff (V := V) (D := D₁) y).differentiable (by simp) _).hasFDerivAt.comp (u₀, c)
        π.hasFDerivAt).fderiv]
    rfl
  have hwl : ∀ a, π (w (E (Sum.inl a))) =
      (fderiv ℝ ρ₁ (blockPart e b c) (configBasis a), configBasis a) := fun a => by
    simp [hπ, hw, hρd, E, blockPart_configBasis_inl]
  have hwr : ∀ a, π (w (E (Sum.inr a))) = 0 ∧ (w (E (Sum.inr a))).1 = 0 := fun a => by
    simp [hπ, hw, hρd, E, blockPart_configBasis_inr]
  have hinr : ∀ y a, fderiv ℝ (F.edgeDiff V D (E (Sum.inr y))) (u₀, c) (w (E (Sum.inr a))) =
      edgeVelocity D₂ y (knotCoordinateVector γ (restPart e b c) a) := by
    intro y a
    have hG : DifferentiableAt ℝ (F.edgeDiff V D (E (Sum.inr y))) (u₀, c) :=
      (F.contDiff_edgeDiff (V := V) (D := D) _).differentiable (by simp) _
    have hin : HasFDerivAt (fun c' : Config t s => (u₀, c'))
        (ContinuousLinearMap.inr ℝ ℝ (Config t s)) c := hasFDerivAt_prodMk_right u₀ c
    have h1 := hG.hasFDerivAt.comp c hin
    have h2 : HasFDerivAt (fun c' : Config t s => knotPosition γ (restPart e b c')
          (vertexOf (D₂.pair y)) - knotPosition γ (restPart e b c') (vertexOf y))
        ((Convergence.velocity γ (restPart e b c) (vertexOf (D₂.pair y))).comp (restPart e b) -
          (Convergence.velocity γ (restPart e b c) (vertexOf y)).comp (restPart e b)) c :=
      ((Convergence.hasFDerivAt_knotPosition (Γ.contDiff_curve u₀) _ _).comp c
        (restPart e b).hasFDerivAt).sub ((Convergence.hasFDerivAt_knotPosition
          (Γ.contDiff_curve u₀) _ _).comp c (restPart e b).hasFDerivAt)
    have he : (F.edgeDiff V D (E (Sum.inr y)) ∘ fun c' : Config t s => (u₀, c')) =
        fun c' => knotPosition γ (restPart e b c') (vertexOf (D₂.pair y)) -
          knotPosition γ (restPart e b c') (vertexOf y) := by
      funext c'
      simp [E, D, h.edgeDiff_inr V D₁ D₂ y, V.move_center, hγ]
    rw [he] at h1
    have h3 := DFunLike.congr_fun (h1.unique h2) (configBasis (E (Sum.inr a)))
    have hwa : w (E (Sum.inr a)) = ((0 : ℝ), configBasis (E (Sum.inr a))) :=
      Prod.ext (hwr a).2 rfl
    rw [hwa]
    simpa [E, restPart_configBasis_inr, edgeVelocity, Convergence.velocity_configBasis] using h3
  rw [density, formValue,
    pairForm_split (Q := Q) (Convergence.pair_involutive D) (Convergence.mem_iff_pair_notMem hT)
      _ _ _ hQ (fun x _ hx a ha => ?_), hcard, pow_add, mul_inv, mul_mul_mul_comm]
  · rw [mul_comm (F₁.density V D₁ hT₁ ρ₁ _), F₁.density_tails V hT₁ hT₁',
      ← knotConfigurationDensity_eq D₂ hT₂', knotConfigurationDensity,
      Convergence.directionFormValue_eq_pairForm D₂ hT₂', density, formValue]
    congr 2
    · rw [pairForm_rename (Convergence.pair_involutive D₂) (Convergence.mem_iff_pair_notMem hT₂')
        _ _ g₂ (fun y => Subtype.ext (insertBlock_pair_inr e b D₁ D₂ y))
        (by ext ⟨x, hx⟩
            obtain ⟨y, hy⟩ := g₂.surjective ⟨x, hx⟩
            rw [← hy]
            simp [T₂', hg₂])]
      refine pairForm_congr_values _ _ (fun y => ?_) fun y a => hinr y a
      simp [hg₂, E, h.edgeDiff_inr V D₁ D₂ y, V.move_center, hγ]
    · rw [pairForm_rename (Convergence.pair_involutive D₁) (Convergence.mem_iff_pair_notMem hT₁')
        _ _ g₁ (fun y => Subtype.ext (insertBlock_pair_inl e b D₁ D₂ y))
        (by ext ⟨x, hx⟩
            obtain ⟨y, hy⟩ := g₁.surjective ⟨x, hx⟩
            rw [← hy]
            simp [T₁', hg₁])]
      refine pairForm_congr_values _ _ (fun y => ?_) fun y a => ?_
      · simp [hg₁, E, h.edgeDiff_inl V D₁ D₂ y]
      · show fderiv ℝ (F.edgeDiff V D (E (Sum.inl y))) (u₀, c) (w (E (Sum.inl a))) = _
        rw [hinl, hwl]
        rfl
  · obtain ⟨y | y, rfl⟩ := E.surjective x
    · obtain ⟨a | a, rfl⟩ := E.surjective a
      · exact absurd ha (hQl a)
      · show fderiv ℝ (F.edgeDiff V D (E (Sum.inl y))) (u₀, c) (w (E (Sum.inr a))) = 0
        rw [hinl, (hwr a).1, map_zero]
    · exact absurd (hQr y) hx

end Face

end Jacobi.Invariance
