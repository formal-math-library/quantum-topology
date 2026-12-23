/-
Slicings of disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumPerturbation

/-!
# Slicings of disjoint unions

Slicings of finitely many framed four-manifolds are a slicing of their disjoint union.  A
perturbation which depends on the connection along the slices of each part does so on the union.

## Main definition

* `FurtherProofs.PropertyP.Slicing.sigma`: the slicing.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_isSlicedBy`: disjoint unions of halves.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The points of a union of subsets of disjoint parts. -/
theorem mem_iUnion_image_iff {α X : Type*} {M : α → Type*} {j : ∀ a, M a → X}
    (hj : Injective fun p : Σ a, M a => j p.1 p.2) {W : ∀ a, Set (M a)} {a : α} {x : M a} :
    j a x ∈ ⋃ a, j a '' W a ↔ x ∈ W a := by
  refine ⟨fun h => ?_, fun hx => mem_iUnion.2 ⟨a, x, hx, rfl⟩⟩
  obtain ⟨b, y, hy, h1⟩ := mem_iUnion.1 h
  cases hj (a₁ := ⟨b, y⟩) (a₂ := ⟨a, x⟩) h1
  exact hy

section Slicing

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type} {M : α → Piece G q} {X : Piece G q}
  {j : ∀ a, M a → X} (hj : ∀ a, Piece.IsEmbedding (j a))
  (hb : Bijective fun p : Σ a, M a => j p.1 p.2) {τ : ∀ a, M a → ℝ} {σ : X → ℝ} {r : α → ℝ} {s : ℝ}

/-- **The slicing of a disjoint union** by the slicings of the parts. -/
def Slicing.sigma (S : ∀ a, Slicing G (M a).isLocalFrameOn (τ a) (r a))
    (hσ : ∀ a x, σ (j a x) = τ a x) (hs : ∀ a, r a ≤ s) : Slicing G X.isLocalFrameOn σ s where
  index := Σ a, (S a).index
  free := ⋃ a, j a '' (S a).free
  time p := extend (j p.1) ((S p.1).time p.2) 0
  neck p := j p.1 '' (S p.1).neck p.2
  times p := (S p.1).times p.2
  isNeckSystem :=
    { isOpen := isOpen_iUnion fun a =>
        (hj a).isOpenEmbedding.isOpenMap _ (S a).isNeckSystem.isOpen
      isNeck := fun ⟨a, k⟩ => by
        have h1 := (S a).isNeckSystem.isNeck k
        rcases isEmpty_or_nonempty (M a) with hM | hM
        · have h2 : j a '' (S a).neck k = ∅ := by simp [eq_empty_of_isEmpty]
          dsimp only
          rw [h2]
          exact ⟨isOpen_empty, contMDiffOn_empty, fun _ h => h.elim, fun _ _ _ h => h.elim,
            h1.isOpen_times, h1.ordConnected, fun _ h => h.elim, fun _ _ _ => by simp⟩
        · obtain ⟨i, hi, hi', -, hij⟩ := (hj a).exists_identification
          have h2 := h1.image (he := X.isLocalFrameOn) hij (hi'.superset.trans' (subset_univ _))
            (u := extend (j a) ((S a).time k) 0) (T' := (S a).times k) (.inl rfl) (c := 0)
            (fun x _ => by rw [hi, (hj a).injective.extend_apply]; ring) fun t => by simp
          rwa [hi] at h2
      mem_or_exists_mem := fun z => by
        obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb z
        exact ((S a).isNeckSystem.mem_or_exists_mem x).imp
          (fun h => mem_iUnion.2 ⟨a, x, h, rfl⟩) fun ⟨k, hk⟩ => ⟨⟨a, k⟩, x, hk, rfl⟩
      eq_of_mem := by
        rintro ⟨a, k⟩ ⟨a', k'⟩ _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
        obtain rfl := Piece.eq_of_sigma_eq hb h
        obtain rfl := (hj _).injective h
        rw [(S _).isNeckSystem.eq_of_mem k k' _ hx hx']
      smul_mem := fun g z hz => by
        obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨a, g • x, (S a).isNeckSystem.smul_mem g x hx, (hj a).map_smul g x⟩
      smul_mem_neck := by
        rintro ⟨a, k⟩ g _ ⟨x, hx, rfl⟩
        exact ⟨g • x, (S a).isNeckSystem.smul_mem_neck k g x hx, (hj a).map_smul g x⟩
      exists_inter_eq := fun ⟨a, k⟩ => by
        obtain ⟨O, hO, h⟩ := (S a).isNeckSystem.exists_inter_eq k
        refine ⟨O, hO, ?_⟩
        ext z
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hz⟩
          refine ⟨⟨_, hx, rfl⟩, ?_⟩
          rw [mem_preimage, (hj _).injective.extend_apply]
          exact (h.subset ⟨hx, (mem_iUnion_image_iff hb.1).1 hz⟩).2
        · rintro ⟨⟨x, hx, rfl⟩, hz⟩
          rw [mem_preimage, (hj _).injective.extend_apply] at hz
          exact ⟨⟨_, hx, rfl⟩, mem_iUnion.2 ⟨a, x, (h.superset ⟨hx, hz⟩).2, rfl⟩⟩
      isPreconnected := fun ⟨a, k⟩ O hO hO' hOk => by
        have h1 : j a '' (S a).neck k ∩ extend (j a) ((S a).time k) 0 ⁻¹' O =
            j a '' ((S a).neck k ∩ (S a).time k ⁻¹' O) := by
          ext z
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hz⟩
            rw [mem_preimage, (hj _).injective.extend_apply] at hz
            exact ⟨x, ⟨hx, hz⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
            refine ⟨⟨x, hx, rfl⟩, ?_⟩
            rwa [mem_preimage, (hj _).injective.extend_apply]
        dsimp only
        rw [h1]
        rcases isEmpty_or_nonempty (M a) with hM | hM
        · simp [eq_empty_of_isEmpty, isPreconnected_empty]
        · obtain ⟨i, hi, hi', -, -⟩ := (hj a).exists_identification
          rw [← hi]
          exact isPreconnected_image_mk_image ((S a).isNeckSystem.isPreconnected k O hO hO' hOk)
            (fun g x _ => ⟨hi'.superset trivial, by rw [hi, (hj a).map_smul]⟩)
            (hi'.superset.trans' (subset_univ _)) }
  time_smul := by
    rintro ⟨a, k⟩ g _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← (hj a).map_smul, (hj a).injective.extend_apply, (hj a).injective.extend_apply,
      (S a).time_smul k g x hx]
  mem_free z hz := by
    obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb z
    rw [hσ] at hz
    exact mem_iUnion.2 ⟨a, x, (S a).mem_free x ((hs a).trans_lt hz), rfl⟩
  notMem_neck := by
    rintro ⟨a, k⟩ _ hz ⟨x, hx, rfl⟩
    rw [hσ] at hz
    exact (S a).notMem_neck k x ((hs a).trans_lt hz) hx

end Slicing

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece}

namespace TwistedHalf.IsSum

variable (h : L.IsSum M φ j)

include h

/-- **The slices of a disjoint union** are the disjoint union of the slices. -/
theorem bijective_slices : Bijective fun p : Σ a, K a => φ p.1 p.2 := by
  constructor
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h1
    have h2 : j a ((M a).neck (1, y)) = j a' ((M a').neck (1, y')) := by
      rw [← h.neck_eq a 1 y one_pos, ← h.neck_eq a' 1 y' one_pos]
      exact congrArg (fun z => L.neck (1, z)) h1
    obtain rfl := Piece.eq_of_sigma_eq h.bijective h2
    exact congrArg _ ((h.isFrameEmbedding a).injective h1)
  · intro z
    obtain ⟨a, x, hx⟩ := Piece.exists_eq_of_sigma h.bijective (L.neck (1, z))
    have h1 : (M a).neckTime x = 1 := by
      rw [← h.neckTime_eq, hx]
      exact L.isProductEnd.height (1, z) one_pos
    obtain ⟨y, hy⟩ := (M a).isProductEnd.isNeckEnd.exists_eq x (h1 ▸ one_pos)
    rw [h1] at hy
    have h2 := (h.neck_eq a 1 y one_pos).trans ((congrArg (j a) hy).trans hx)
    exact ⟨⟨a, y⟩, congrArg Prod.snd (L.neck.injOn (L.isProductEnd.mem_source one_pos)
      (L.isProductEnd.mem_source one_pos) h2)⟩

variable [Fintype α] [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece]
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}

/-- **Perturbations along the slices of the parts** are perturbations along the slices of the
disjoint union. -/
theorem exists_isSlicedBy (hP : P.IsSum Q j) (hQ : ∀ a, ∃ (r : ℝ)
      (S : Slicing (Fin 2 → ℤˣ) (M a).toPiece.isLocalFrameOn (M a).time r) (n : K a → S.index),
      S.IsEnd (M a).neckTime (M a).neck n ∧ (Q a).IsSlicedBy S) :
    ∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) L.toPiece.isLocalFrameOn L.time r) (n : N → S.index),
      S.IsEnd L.neckTime L.neck n ∧ P.IsSlicedBy S := by
  choose r S n hn hS using hQ
  obtain ⟨s, hs⟩ := (finite_range r).bddAbove
  have hj := h.isEmbedding
  have hb := h.bijective
  let E := Equiv.ofBijective _ h.bijective_slices
  let T := Slicing.sigma hj hb S h.time_eq fun a => hs ⟨a, rfl⟩
  let m : N → T.index := fun z => ⟨(E.symm z).1, n _ (E.symm z).2⟩
  have hm : ∀ a y, m (φ a y) = ⟨a, n a y⟩ := fun a y =>
    congrArg (fun p : Σ a, K a => (⟨p.1, n _ p.2⟩ : Σ a, (S a).index)) (E.symm_apply_apply ⟨a, y⟩)
  have hN : ∀ z, ∃ a y, φ a y = z := fun z => ⟨_, _, E.apply_symm_apply z⟩
  have hT : ∀ a (k : (S a).index) x, T.time ⟨a, k⟩ (j a x) = (S a).time k x := fun a k x =>
    (hj a).injective.extend_apply _ _ x
  refine ⟨s, T, m, ⟨fun {t} z ht => ?_, fun {t} z ht => ?_, fun {x} z hx hx' => ?_,
    fun z => (hn _).Ioi_subset _⟩, ⟨⟨fun {B b} hB hb' hb0 => ?_, fun {B b χ} hB hb' hχ => ?_⟩,
      fun x hx => ?_⟩⟩
  · obtain ⟨a, y, rfl⟩ := hN z
    rw [hm, h.neck_eq a t y ht]
    exact ⟨_, (hn a).mem_neck y ht, rfl⟩
  · obtain ⟨a, y, rfl⟩ := hN z
    rw [hm, h.neck_eq a t y ht, hT]
    exact (hn a).time_eq y ht
  · obtain ⟨a, y, rfl⟩ := hN z
    rw [hm] at hx hx'
    obtain ⟨x, hx, rfl⟩ := hx
    rw [hT] at hx'
    rw [h.neckTime_eq]
    exact (hn a).pos y hx hx'
  · funext i z
    obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb z
    rw [hP.deriv_eq, (hS a).isSliced.deriv_eq_zero ((hj a).isConnection_comp hB)
      ((hj a).isConnection_comp hb') fun i x hx => hb0 i _ fun h' =>
        hx ((mem_iUnion_image_iff hb.1).1 h')]
    rfl
  · funext i z
    obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb z
    have h1 := (hS a).isSliced.deriv_smul (φ := fun x => χ (j a x)) ((hj a).isConnection_comp hB)
      ((hj a).isConnection_comp hb') ⟨hχ.contMDiff.comp (hj a).contMDiff, fun g x => by
        rw [(hj a).map_smul, hχ.smul], fun k x y hx hy hxy => hχ.eq_of_mem ⟨a, k⟩ _ _ ⟨x, hx, rfl⟩
          ⟨y, hy, rfl⟩ (by rw [hT, hT, hxy])⟩
    rw [hP.deriv_eq, hP.deriv_eq, h1]
  · rw [hP.support_eq] at hx
    obtain ⟨a, x, hx', rfl⟩ := mem_iUnion.1 hx
    rw [h.time_eq]
    exact ((hS a).le_of_mem x hx').trans (hs ⟨a, rfl⟩)

end TwistedHalf.IsSum

end FurtherProofs.PropertyP
