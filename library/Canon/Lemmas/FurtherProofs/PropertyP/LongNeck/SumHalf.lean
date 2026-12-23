/-
Disjoint unions of halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SumPiece

/-!
# Disjoint unions of halves

Finitely many halves of twisted spaces are one half, whose slices are the disjoint union of theirs.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsSum L M φ j`: the half `L` is the disjoint union of the
  halves `M a`.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isSum`: the disjoint union.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Function Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*}

/-- **Finite disjoint unions** of pieces. -/
theorem exists_sigma [Finite α] [Nonempty α] (P : α → Piece G q) :
    ∃ (X : Piece G q) (j : ∀ a, P a → X), (∀ a, IsEmbedding (j a)) ∧
      Bijective fun p : Σ a, P a => j p.1 p.2 := by
  refine Finite.induction_empty_option (P := fun α => Nonempty α → ∀ P : α → Piece G q,
    ∃ (X : Piece G q) (j : ∀ a, P a → X), (∀ a, IsEmbedding (j a)) ∧
      Bijective fun p : Σ a, P a => j p.1 p.2) (fun {α β} e h _ P => ?_)
    (fun h => (not_isEmpty_iff.2 h inferInstance).elim) (fun {α} _ h _ P => ?_) α ‹_› P
  · obtain ⟨X, j, hj, hb⟩ := h e.nonempty fun a => P (e a)
    refine ⟨X, e.piCongrLeft (fun b => P b → X) j, e.surjective.forall.2 fun a => ?_, ?_⟩
    · rw [Equiv.piCongrLeft_apply_apply]
      exact hj a
    · refine ((Equiv.sigmaCongrLeft e).bijective.of_comp_iff _).1 ?_
      convert hb using 1
      funext p
      simp [Equiv.sigmaCongrLeft]
  · rcases isEmpty_or_nonempty α with hα | hα
    · refine ⟨P none, fun | none => id | some a => hα.elim a,
        fun | none => .id | some a => hα.elim a, ?_, fun x => ⟨⟨none, x⟩, rfl⟩⟩
      rintro ⟨_ | a, x⟩ ⟨_ | b, y⟩ h1
      exacts [congrArg _ h1, (hα.false b).elim, (hα.false a).elim, (hα.false a).elim]
    · obtain ⟨Y, j, hj, hb⟩ := h hα fun a => P (some a)
      obtain ⟨X, l, r, h1⟩ := exists_sum (P none) Y
      refine ⟨X, fun | none => l | some a => r ∘ j a,
        fun | none => h1.left | some a => h1.right.comp (hj a), ?_, fun z => ?_⟩
      · rintro ⟨_ | a, x⟩ ⟨_ | b, y⟩ h2
        · exact congrArg _ (h1.left.injective h2)
        · exact (disjoint_range_iff.1 h1.disjoint _ _ h2).elim
        · exact (disjoint_range_iff.1 h1.disjoint _ _ h2.symm).elim
        · have h3 := hb.1 (a₁ := ⟨a, x⟩) (a₂ := ⟨b, y⟩) (h1.right.injective h2)
          cases h3
          rfl
      · rcases h1.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact ⟨⟨none, x⟩, rfl⟩
        · obtain ⟨⟨a, x⟩, rfl⟩ := hb.2 y
          exact ⟨⟨some a, x⟩, rfl⟩

section Functions

variable {P : α → Piece G q} {X : Piece G q} {j : ∀ a, P a → X} (hj : ∀ a, IsEmbedding (j a))
  (hb : Bijective fun p : Σ a, P a => j p.1 p.2)

include hj hb

/-- Functions on a disjoint union. -/
theorem exists_sigma_function {Q F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace Q] [ChartedSpace H Q]
    {g : ∀ a, P a → Q} (hg : ∀ a, ContMDiff (𝓡 4) J ∞ (g a)) :
    ∃ g' : X → Q, ContMDiff (𝓡 4) J ∞ g' ∧ ∀ a x, g' (j a x) = g a x := by
  let E := Equiv.ofBijective _ hb
  have h1 : ∀ a x, g (E.symm (j a x)).1 (E.symm (j a x)).2 = g a x := fun a x =>
    congrArg (fun p : Σ a, P a => g p.1 p.2) (E.symm_apply_apply ⟨a, x⟩)
  refine ⟨fun z => g (E.symm z).1 (E.symm z).2, fun z => ?_, h1⟩
  obtain ⟨⟨a, x⟩, rfl⟩ := hb.2 z
  exact ((hj a).isLocalDiffeomorph x).contMDiffAt_comp_iff.1
    ((hg a x).congr_of_eventuallyEq (.of_forall (h1 a)))

end Functions

/-- The derivative of a function at the points of an embedded piece. -/
theorem IsEmbedding.frameDeriv_comp {X Y : Piece G q} {j : X → Y} (hj : IsEmbedding j) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {w : Y → V} (hw : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ w)
    (i : Fin 4) (x : X) :
    frameDeriv Y.frame i w (j x) = frameDeriv X.frame i (fun x => w (j x)) x := by
  rw [frameDeriv, frameDeriv, ← hj.mfderiv_frame]
  exact (mfderiv_comp_apply x ((hw _).mdifferentiableAt (by simp))
    ((hj.contMDiff _).mdifferentiableAt (by simp)) _).symm

end Piece

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type*} {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}

namespace TwistedHalf

/-- The half `L` is the disjoint union of the halves `M a`, and the slices of `M a` are the part
`φ a` of the slices of `L`. -/
structure IsSum (L : TwistedHalf f A c) (M : ∀ a, TwistedHalf (e a) (B a) (b a))
    (φ : ∀ a, K a → N) (j : ∀ a, (M a).toPiece → L.toPiece) : Prop where
  isFrameEmbedding (a : α) : IsFrameEmbedding J J (Fin 2 → ℤˣ) (e a) f (φ a)
  isEmbedding (a : α) : Piece.IsEmbedding (j a)
  bijective : Bijective fun p : Σ a, (M a).toPiece => j p.1 p.2
  time_eq (a : α) (x : (M a).toPiece) : L.time (j a x) = (M a).time x
  neckTime_eq (a : α) (x : (M a).toPiece) : L.neckTime (j a x) = (M a).neckTime x
  complexField_eq (a : α) (x : (M a).toPiece) : L.complexField (j a x) = (M a).complexField x
  neck_eq (a : α) (t : ℝ) (y : K a) : 0 < t → L.neck (t, φ a y) = j a ((M a).neck (t, y))

/-- **Disjoint unions** of halves. -/
theorem exists_isSum [Finite α] [Nonempty α] [Nonempty N]
    (M : ∀ a, TwistedHalf (e a) (B a) (b a)) {φ : ∀ a, K a → N}
    (hφ : ∀ a, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e a) f (φ a))
    (hb : Bijective fun p : Σ a, K a => φ p.1 p.2) (hA : ∀ a y, A (φ a y) = B a y)
    (hc : ∀ a y, c (φ a y) = b a y) :
    ∃ (L : TwistedHalf f A c) (j : ∀ a, (M a).toPiece → L.toPiece), L.IsSum M φ j := by
  obtain ⟨X, j, hj, hjb⟩ := Piece.exists_sigma fun a => (M a).toPiece
  obtain ⟨τ, hτ, hτj⟩ := Piece.exists_sigma_function hj hjb fun a => (M a).contMDiff_time
  obtain ⟨σ, hσ, hσj⟩ := Piece.exists_sigma_function hj hjb fun a =>
    (M a).isNeckTimeFunction.contMDiff
  obtain ⟨v, hv, hvj⟩ := Piece.exists_sigma_function hj hjb fun a => (M a).contMDiff_complexField
  have hX : ∀ z, ∃ a x, j a x = z := fun z => by
    obtain ⟨⟨a, x⟩, hx⟩ := hjb.2 z
    exact ⟨a, x, hx⟩
  -- the neck
  let Eφ := Equiv.ofBijective _ hb
  let Φ : ℝ × N → X := fun p => j (Eφ.symm p.2).1 ((M _).neck (p.1, (Eφ.symm p.2).2))
  have hΦ : ∀ t a y, Φ (t, φ a y) = j a ((M a).neck (t, y)) := fun t a y =>
    congrArg (fun p : Σ a, K a => j p.1 ((M p.1).neck (t, p.2))) (Eφ.symm_apply_apply ⟨a, y⟩)
  have hN : ∀ y, ∃ a z, φ a z = y := fun y => by
    obtain ⟨⟨a, z⟩, hz⟩ := hb.2 y
    exact ⟨a, z, hz⟩
  have hid : ∀ a t y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (Prod.map id (φ a)) (t, y) := fun a t y => IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t) ((hφ a).isLocalDiffeomorph y)
  have hneck : ∀ a t y, 0 < t → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓡 4) ∞ (M a).neck (t, y) :=
    fun a t y ht => isLocalDiffeomorphAt_of_symm_contMDiffOn _ (M a).isProductEnd.contMDiffOn
      (M a).isProductEnd.contMDiffOn_symm ((M a).isProductEnd.isProductPart.mem_source ht)
  have hΦl : ∀ p : ℝ × N, 0 < p.1 → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓡 4) ∞ Φ p := by
    rintro ⟨t, y⟩ ht
    obtain ⟨a, y, rfl⟩ := hN y
    refine isLocalDiffeomorphAt_of_comp_right (j := Prod.map id (φ a)) (w := (t, y)) (hid a t y) ?_
    have h1 : Φ ∘ Prod.map id (φ a) = j a ∘ (M a).neck := funext fun p => hΦ p.1 a p.2
    rw [h1]
    exact (hneck a t y ht).comp _ _ ((hj a).isLocalDiffeomorph _)
  have hinj : InjOn Φ {p | 0 < p.1} := by
    rintro ⟨t, y⟩ ht ⟨t', y'⟩ ht' h1
    obtain ⟨a, y, rfl⟩ := hN y
    obtain ⟨a', y', rfl⟩ := hN y'
    rw [hΦ, hΦ] at h1
    have h2 := hjb.1 (a₁ := ⟨a, _⟩) (a₂ := ⟨a', _⟩) h1
    obtain rfl : a = a' := congrArg Sigma.fst h2
    have h3 := (M a).neck.injOn
      ((M a).isProductEnd.isProductPart.mem_source (p := (t, y)) ht)
      ((M a).isProductEnd.isProductPart.mem_source (p := (t', y')) ht')
      (eq_of_heq (Sigma.mk.inj h2).2)
    rw [Prod.mk.injEq] at h3 ⊢
    exact ⟨h3.1, congrArg _ h3.2⟩
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod J) (J := 𝓡 4) (n := ∞) (isOpen_lt continuous_const continuous_fst) hinj hΦl
  have hkj : ∀ a t y, k (t, φ a y) = j a ((M a).neck (t, y)) := fun a t y => by rw [hk3, hΦ]
  have hkσ : ∀ p : ℝ × N, 0 < p.1 → σ (k p) = p.1 := fun ⟨t, y⟩ ht => by
    obtain ⟨a, y, rfl⟩ := hN y
    rw [hkj, hσj]
    exact (M a).isProductEnd.height (t, y) ht
  have hkm : ∀ (p : ℝ × N) i, 0 < p.1 → mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) k p (cylinderFrame f i p) =
      ∑ l, A p.2 i l • X.frame l (k p) := fun ⟨t, y⟩ i ht => by
    obtain ⟨a, y, rfl⟩ := hN y
    have h1 := mfderiv_comp_apply (t, y) (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓘(ℝ, ℝ).prod J) (I'' := 𝓡 4)
      (g := k) (f := Prod.map id (φ a)) (by
        rw [hk3]
        exact (hΦl _ ht).contMDiffAt.mdifferentiableAt (by simp))
      ((hid a t y).contMDiffAt.mdifferentiableAt (by simp)) (cylinderFrame (e a) i (t, y))
    have h2 : mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (Prod.map id (φ a)) (t, y)
        (cylinderFrame (e a) i (t, y)) = cylinderFrame f i (t, φ a y) := by
      rw [mfderiv_prodMap mdifferentiableAt_id
        (((hφ a).isLocalDiffeomorph y).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_id]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Prod.ext rfl (map_zero (mfderiv J J (φ a) y))
      · exact Prod.ext rfl ((hφ a).mfderiv_eq i y)
    have h3 : k ∘ Prod.map id (φ a) = j a ∘ (M a).neck := funext fun p => hkj a p.1 p.2
    rw [h2, h3] at h1
    refine h1.symm.trans ((mfderiv_comp_apply (t, y) ((hj a).contMDiff.mdifferentiableAt (by simp))
      ((hneck a t y ht).contMDiffAt.mdifferentiableAt (by simp)) _).trans ?_)
    rw [(M a).isProductEnd.mfderiv_eq (t, y) i ht, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, (hj a).mfderiv_frame, hA, hkj]
  have hkp : IsProductEnd (Fin 2 → ℤˣ) f X.frame σ A k := by
    refine ⟨hk1.trans ?_, hk2.trans ?_, hk4, hk5, fun i l z => ?_, fun z => ?_, hkm, hkσ,
      fun g t y ht => ?_⟩
    · ext p
      simp
    · ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨p, hp, rfl⟩
        have h1 := hkσ p hp
        rw [hk3] at h1
        exact hp.trans_eq h1.symm
      · obtain ⟨a, x, rfl⟩ := hX z
        have hz' : 0 < (M a).neckTime x := (hσj a x).subst hz
        obtain ⟨y, hy⟩ := (M a).isProductEnd.isNeckEnd.exists_eq x hz'
        exact ⟨(_, φ a y), hz', (hΦ _ a y).trans (congrArg (j a) hy)⟩
    · obtain ⟨a, y, rfl⟩ := hN z
      refine ((hφ a).isLocalDiffeomorph y).contMDiffAt_comp_iff.1
        (((M a).isProductEnd.contMDiff_turn i l y).congr_of_eventuallyEq (.of_forall fun y => ?_))
      exact congrFun (congrFun (hA a y) i) l
    · obtain ⟨a, y, rfl⟩ := hN z
      rw [hA]
      exact (M a).isProductEnd.turn_mem y
    · obtain ⟨a, y, rfl⟩ := hN y
      rw [← (hφ a).map_smul, hkj, hkj, (M a).isProductEnd.smul g t y ht, (hj a).map_smul]
  have hends : ∀ p : Σ a, Fin (M a).card, ∃ Ψ : TorusEnd X.frame (Fin 2 → ℤˣ),
      ∀ q, Ψ.toFun q = j p.1 (((M p.1).ends p.2).toFun q) := fun ⟨a, m⟩ => by
    have : Nonempty (M a).toPiece := ⟨((M a).ends m).toFun 0⟩
    obtain ⟨i, hi, his, -, hi'⟩ := (hj a).exists_identification
    refine ⟨((M a).ends m).map hi' (fun g x _ => by rw [hi, (hj a).map_smul]) fun t x _ => ?_,
      fun q => congrFun hi _⟩
    rw [his]
    trivial
  choose Ψ hΨ using hends
  have := Fintype.ofFinite α
  let E := Fintype.equivFin (Σ a, Fin (M a).card)
  let L : TwistedHalf f A c :=
    { toPiece := X
      time := τ
      card := _
      ends := fun m => Ψ (E.symm m)
      neckTime := σ
      neck := k
      complexField := v
      isProductEnd := hkp
      isNeckTimeFunction := ⟨hσ, fun g z => by
          obtain ⟨a, x, rfl⟩ := hX z
          rw [← (hj a).map_smul, hσj, hσj, (M a).isNeckTimeFunction.smul], fun i z => by
          obtain ⟨a, x, rfl⟩ := hX z
          rw [(hj a).frameDeriv_comp hσ]
          simp only [hσj]
          exact (M a).isNeckTimeFunction.abs_frameDeriv_le i x⟩
      contMDiff_time := hτ
      time_smul := fun g z => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [← (hj a).map_smul, hτj, hτj, (M a).time_smul]
      time_toFun := fun m t x ht => by rw [hΨ, hτj, (M _).time_toFun _ _ _ ht]
      exists_toFun_eq := fun z hz => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [hτj] at hz ⊢
        obtain ⟨m, y, hy⟩ := (M a).exists_toFun_eq x hz
        refine ⟨E ⟨a, m⟩, y, ?_⟩
        rw [E.symm_apply_apply, hΨ]
        exact congrArg (j a) hy
      eq_of_toFun_eq := fun m n t x y ht h1 => by
        refine E.symm.injective ?_
        rw [hΨ, hΨ] at h1
        generalize E.symm m = p at h1 ⊢
        generalize E.symm n = p' at h1 ⊢
        obtain ⟨a, m⟩ := p
        obtain ⟨a', m'⟩ := p'
        have h2 := hjb.1 (a₁ := ⟨a, _⟩) (a₂ := ⟨a', _⟩) h1
        obtain rfl : a = a' := congrArg Sigma.fst h2
        exact congrArg _ ((M a).eq_of_toFun_eq m m' t x y ht (eq_of_heq (Sigma.mk.inj h2).2))
      time_eq_of_neckTime := fun z hz => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [hσj] at hz
        rw [hτj, (M a).time_eq_of_neckTime x hz]
      neckTime_eq_of_time := fun z hz => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [hτj] at hz
        rw [hσj, (M a).neckTime_eq_of_time x hz]
      isCompact_le := fun r => by
        have h1 : {z | τ z ≤ r ∧ σ z ≤ r} =
            ⋃ a, j a '' {x | (M a).time x ≤ r ∧ (M a).neckTime x ≤ r} := by
          ext z
          simp only [mem_iUnion, mem_image, mem_ofPred_eq]
          refine ⟨fun hz => ?_, ?_⟩
          · obtain ⟨a, x, rfl⟩ := hX z
            rw [hτj, hσj] at hz
            exact ⟨a, x, hz, rfl⟩
          · rintro ⟨a, x, hx, rfl⟩
            rwa [hτj, hσj]
        rw [h1]
        exact isCompact_iUnion fun a => ((M a).isCompact_le r).image (hj a).contMDiff.continuous
      contMDiff_complexField := hv
      complexField_mul_self := fun z => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [hvj, (M a).complexField_mul_self]
      complexField_smul := fun g z => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [← (hj a).map_smul, hvj, hvj, (M a).complexField_smul]
      complexField_neck := fun t y ht => by
        obtain ⟨a, y, rfl⟩ := hN y
        rw [hkj, hvj, (M a).complexField_neck t y ht, hc]
      exists_bound := by
        choose C hC using fun a => (M a).exists_bound
        obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
        refine ⟨D, fun i z => ?_⟩
        obtain ⟨a, x, rfl⟩ := hX z
        rw [(hj a).frameDeriv_comp hv]
        simp only [hvj]
        exact (hC a i x).trans (hD ⟨a, rfl⟩)
      exists_leftCommutator_eq_zero := by
        choose r hr using fun a => (M a).exists_leftCommutator_eq_zero
        obtain ⟨D, hD⟩ := (Set.finite_range r).bddAbove
        refine ⟨D, fun z hz => ?_⟩
        obtain ⟨a, x, rfl⟩ := hX z
        have : Nonempty (M a).toPiece := ⟨x⟩
        obtain ⟨i, hi, his, -, hi'⟩ := (hj a).exists_identification
        have h1 := leftCommutator_comp (he := X.isLocalFrameOn)
          (he' := (M a).toPiece.isLocalFrameOn) hi' hv
          (fun x _ => (congrArg v (congrFun hi x)).trans (hvj a x)) (x := x) (by
            rw [his]
            trivial)
        rw [hi] at h1
        rw [h1]
        rw [hτj] at hz
        exact hr a x ((hD ⟨a, rfl⟩).trans_lt hz) }
  exact ⟨L, j, hφ, hj, hjb, hτj, hσj, hvj, fun a t y _ => hkj a t y⟩

end TwistedHalf

end FurtherProofs.PropertyP
