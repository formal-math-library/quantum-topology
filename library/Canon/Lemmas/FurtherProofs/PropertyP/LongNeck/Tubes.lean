/-
Plain tubes which join given ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LineHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumHalf

/-!
# Tubes with given ends

The product of the line with a three-manifold `M` is a half of a twisted space.  Its two ends are
put at given places of the slices.

## Main definitions

* `FurtherProofs.PropertyP.sheetsTurn ε A`: rotations of the frame `sheetsFrame ε f`.
* `FurtherProofs.PropertyP.TwistedHalf.IsTube f A c φ R τ j`: the half `R` is a tube with the ends
  `φ`.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_isTube`: tubes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι κ N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace M] [ChartedSpace H' M] {f : Fin 3 → (y : M) → TangentSpace J y}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}

/-- The rotations `A` on copies of a three-manifold, with the sign `ε a` on the copy `a`. -/
def sheetsTurn (ε : ι → ℤˣ) (A : M → Matrix (Fin 4) (Fin 4) ℝ) (y : Sheets ι M) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ((ε (Sheets.index y) : ℤ) : ℝ) • A (Sheets.proj y)

/-- The product of an interval and a three-manifold in an isomorphic piece. -/
theorem IsProductPart.exists_comp [Nonempty M] {G : Type} [Group G] {q : G → ℍ[ℝ]} [MulAction G M]
    {X Y : Piece G q} {S : Set ℝ} {τ : X → ℝ} {j : OpenPartialHomeomorph (ℝ × M) X}
    (h : IsProductPart G f X.frame S τ A j) {l : X → Y} (hl : Piece.IsEmbedding l)
    (hl' : Surjective l) : ∃ (τ' : Y → ℝ) (j' : OpenPartialHomeomorph (ℝ × M) Y),
      IsProductPart G f Y.frame S τ' A j' ∧ (∀ p, j' p = l (j p)) ∧ ∀ x, τ' (l x) = τ x := by
  let E := Equiv.ofBijective l ⟨hl.injective, hl'⟩
  have hE : ∀ x, E.symm (l x) = x := E.symm_apply_apply
  have : Nonempty X := ⟨j (0, Classical.arbitrary M)⟩
  obtain ⟨i, hi, his, hit, hi'⟩ := hl.exists_identification
  have hjs : (j.trans i).source = j.source := by
    rw [OpenPartialHomeomorph.trans_source, his, preimage_univ, inter_univ]
  refine ⟨fun y => τ (E.symm y), j.trans i, ⟨hjs.trans h.source_eq, ?_, ?_, ?_, h.contMDiff_turn,
    h.turn_mem, fun p k hp => ?_, fun p hp => ?_, fun g t y ht => ?_⟩,
    fun p => congrFun hi (j p), fun x => congrArg τ (hE x)⟩
  · rw [OpenPartialHomeomorph.trans_target, hit, hl'.range_eq, univ_inter]
    ext y
    obtain ⟨x, rfl⟩ := hl' y
    have h1 : i.symm (l x) = x := hi ▸ i.left_inv (his.superset trivial)
    rw [mem_preimage, h1, h.target_eq]
    exact (congrArg (fun x => τ x ∈ S) (hE x)).symm.to_iff
  · rw [hjs]
    exact hi'.contMDiffOn.comp h.contMDiffOn fun p _ => his.superset trivial
  · exact h.contMDiffOn_symm.comp (hi'.contMDiffOn_symm.mono fun y hy => hy.1) fun y hy => hy.2
  · have h1 : ⇑(j.trans i) = l ∘ j := funext fun p => congrFun hi (j p)
    rw [h1]
    refine (mfderiv_comp_apply p ((hl.contMDiff _).mdifferentiableAt (by simp))
      ((h.contMDiffAt hp).mdifferentiableAt (by simp)) _).trans ?_
    rw [h.mfderiv_eq p k hp, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hl.mfderiv_frame, comp_apply]
  · exact (congrArg τ ((congrArg E.symm (congrFun hi (j p))).trans (hE _))).trans (h.height p hp)
  · show i (j (t, g • y)) = g • i (j (t, y))
    rw [h.smul g t y ht, hi, hl.map_smul]

variable [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M]
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}

namespace TwistedHalf

variable (f A c) in
/-- The half `R` is the product of the line with `M`, with the coordinates `j` and the time `τ`.
The slices at its start are `φ 1`, and those at its end are `φ (-1)`. -/
structure IsTube (φ : ℤˣ → M → N) (R : TwistedHalf g B b) (τ : R.toPiece → ℝ)
    (j : OpenPartialHomeomorph (ℝ × M) R.toPiece) : Prop where
  isProductPart : IsProductPart (Fin 2 → ℤˣ) f R.toPiece.frame univ τ A j
  card_eq : R.card = 0
  neckTime_eq (x : R.toPiece) : R.neckTime x = lineEndTime (τ x)
  neck_eq (s : ℤˣ) (t : ℝ) (y : M) : 0 < t → R.neck (t, φ s y) = j (-((s : ℤ) : ℝ) * (t + 2), y)
  complexField_eq (p : ℝ × M) : R.complexField (j p) = c p.2

variable [IsManifold J ∞ M] [FiniteDimensional ℝ E'] [J.Boundaryless] [CompactSpace M] [T2Space M]
  [Nonempty M]

/-- **Tubes** with given ends. -/
theorem exists_isTube (hE : Module.finrank ℝ E' = 3) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht : IsTwist f pairTwist) (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    {φ : ℤˣ → M → N} (hφ : ∀ s : ℤˣ, IsFrameEmbedding J J (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f i y) g (φ s)) (hφb : Bijective fun p : ℤˣ × M => φ p.1 p.2)
    (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y) (hb : ∀ s y, b (φ s y) = c y) :
    ∃ (R : TwistedHalf g B b) (τ : R.toPiece → ℝ) (j : OpenPartialHomeomorph (ℝ × M) R.toPiece),
      R.IsTube f A c φ τ j := by
  obtain ⟨R₀, τ₀, j₀, h₀⟩ := exists_isLine hE hf ht hA hA' hAg hc hc' hcg
  have h1 : IsFrameEmbedding J J (Fin 2 → ℤˣ) (fun i y => -sheetsFrame id f i y) g
      fun y : Sheets ℤˣ M => φ (Sheets.index y) (Sheets.proj y) := by
    have h2 : ∀ y : Sheets ℤˣ M, (fun y : Sheets ℤˣ M => φ (Sheets.index y) (Sheets.proj y)) =ᶠ[𝓝 y]
        φ (Sheets.index y) ∘ Sheets.proj := fun y => by
      filter_upwards [(Sheets.isOpen_index (N := M) (Sheets.index y)).mem_nhds rfl] with z hz
      rw [show Sheets.index z = Sheets.index y from hz, comp_apply]
    have h3 : IsLocalDiffeomorph J J ∞ (Sheets.proj : Sheets ℤˣ M → M) :=
      Sheets.isLocalDiffeomorph_proj
    refine ⟨fun y => ?_, fun y z hyz => ?_, fun k y => (hφ _).map_smul k _, fun i y => ?_⟩
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((h3 y).comp _ _ ((hφ (Sheets.index y)).isLocalDiffeomorph _)) (h2 y).symm
    · have h4 := Prod.ext_iff.1 (hφb.1 (a₁ := (Sheets.index y, Sheets.proj y))
        (a₂ := (Sheets.index z, Sheets.proj z)) hyz)
      exact Sigma.ext h4.1 (heq_of_eq h4.2)
    · rw [(h2 y).mfderiv_eq]
      refine (mfderiv_comp_apply y (((hφ _).isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt
        (by simp)) ((h3 y).contMDiffAt.mdifferentiableAt (by simp)) _).trans ?_
      rw [map_neg, mfderiv_proj_sheetsFrame, ← neg_smul]
      exact (hφ _).mfderiv_eq i _
  have h2 : Bijective fun p : Σ _ : Unit, Sheets ℤˣ M => φ (Sheets.index p.2) (Sheets.proj p.2) :=
    ⟨fun p q hpq => Sigma.ext rfl (heq_of_eq (h1.injective hpq)), fun y => by
      obtain ⟨⟨s, z⟩, rfl⟩ := hφb.2 y
      exact ⟨⟨(), Sheets.mk s z⟩, rfl⟩⟩
  have : Nonempty N := ⟨φ 1 (Classical.arbitrary M)⟩
  obtain ⟨R, l, hR⟩ := exists_isSum (A := B) (c := b) (fun _ : Unit => R₀) (fun _ => h1) h2
    (fun _ y => (hB _ _).trans (neg_smul _ _)) fun _ y => hb _ _
  have h2 : ∀ x, ∃ y, l () y = x := fun x => by
    obtain ⟨⟨_, y⟩, hy⟩ := hR.bijective.2 x
    exact ⟨y, hy⟩
  obtain ⟨τ, j, h3, h4, h5⟩ := h₀.isProductPart.exists_comp (hR.isEmbedding ()) h2
  refine ⟨R, τ, j, h3, ?_, fun x => ?_, fun s t y ht => ?_, fun p => ?_⟩
  · by_contra h6
    have h7 := R.time_toFun ⟨0, Nat.pos_of_ne_zero h6⟩ 1 0 one_pos
    obtain ⟨x, hx⟩ := h2 ((R.ends ⟨0, Nat.pos_of_ne_zero h6⟩).toFun (1, 0))
    rw [← hx, hR.time_eq] at h7
    obtain ⟨m, -⟩ := R₀.exists_toFun_eq x (h7.symm ▸ one_pos)
    exact (Fin.cast h₀.card_eq m).elim0
  · obtain ⟨x, rfl⟩ := h2 x
    rw [hR.neckTime_eq, h₀.neckTime_eq, h5]
  · rw [h4, ← h₀.neck_mk]
    exact hR.neck_eq () t (Sheets.mk s y) ht
  · rw [h4, hR.complexField_eq, h₀.complexField_eq]

end TwistedHalf

end FurtherProofs.PropertyP
