/-
Two pieces of a net which are joined to a ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SumExchange
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.HalfConnected
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClosedRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RingWords
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderField

/-!
# Rings of two pieces

Two pieces of a net with two ends each are joined to a ring by two tubes.  This is a twisted space
with two necks, and the rest of it is the disjoint union of the two pieces.

## Main definition

* `FurtherProofs.PropertyP.NetPiece.IsRing Φ p φ l i e`: the ring of the pieces `p`.

## Main results

* `FurtherProofs.PropertyP.NetPiece.IsRing.exists_isRest`: the rest of a ring.
* `FurtherProofs.PropertyP.NetPiece.IsRing.isConnected_cut`: a ring which is cut is connected.
* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_isRing`: the ring of two pieces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N K : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {M : SurfaceNeck} {Φ : ℝ × N → M.piece}
  {p : Bool → NetPiece ϑ N ℤˣ K}

section Ring

variable {O : TwistedHalf (sheetsFrame Prod.snd f)
    (fun y => (((Sheets.index y).2 : ℤ) : ℝ) • A (Sheets.proj y))
    fun y : Sheets (Bool × ℤˣ) N => c (Sheets.proj y)}
  {φ : ∀ a, (p a).slices → Sheets (Bool × ℤˣ) N} {l : ∀ a, (p a).half.toPiece → O.toPiece}
  {X : TwistedSpace} {i : OpenPartialHomeomorph O.toPiece X} {e : Bool → M.piece → X.toPiece}

variable (Φ p φ l i e) in
/-- **The ring of two pieces**: the space `X` consists of the pieces `p false` and `p true`, whose
disjoint union is the half `O`, and of two tubes `e`, which join their ends.  The tube `a` leads
from the late end of the piece `p a` to the early end of the other one. -/
structure NetPiece.IsRing : Prop where
  isConnected : X.IsConnected
  isPart (a : Bool) : Piece.IsPart (e a)
  disjoint : Pairwise (Disjoint on fun a => range (e a))
  isSum : O.IsSum (fun a => (p a).half) φ l
  apply_copy (a : Bool) (s : ℤˣ) (y : N) : φ a ((p a).copy s y) = Sheets.mk (ringJoint ⟨a, s⟩) y
  exists_isUnion : ∃ (R : TwistedHalf (fun i y => -sheetsFrame Prod.snd f i y)
      (fun y => -((((Sheets.index y).2 : ℤ) : ℝ) • A (Sheets.proj y)))
      fun y : Sheets (Bool × ℤˣ) N => c (Sheets.proj y)) (τ : R.toPiece → ℝ)
    (j : OpenPartialHomeomorph (ℝ × Sheets Bool N) R.toPiece)
    (k : OpenPartialHomeomorph R.toPiece X), R.IsTube (sheetsFrame (fun _ => 1) f)
      (fun y => A (Sheets.proj y)) (fun y => c (Sheets.proj y))
      (fun s y => Sheets.mk (Sheets.index y, s) (Sheets.proj y)) τ j ∧ O.IsUnion R X i k 1 ∧
      ∀ a t y, e a (Φ (t, y)) = k (j (tubeTime t, Sheets.mk a y))

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N]
  [MeasurableSpace (Sheets (Bool × ℤˣ) N)] [BorelSpace (Sheets (Bool × ℤˣ) N)]
  [Nonempty (Sheets (Bool × ℤˣ) N)] [MeasurableSpace O.toPiece] [BorelSpace O.toPiece]

/-- **The rest of a ring** is the disjoint union of the two pieces, with any data. -/
theorem NetPiece.IsRing.exists_isRest (h : IsRing Φ p φ l i e)
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (sheetsFrame Prod.snd f) univ)
    {n : List (Place O.toPiece)} (hn : ∀ q ∈ n, q.region ⊆ {x | O.neckTime x < 1 / 2})
    (P : Perturbation (I := 𝓡 4) O.toPiece.frame pairTwist)
    (C : Insertions O.toPiece.frame (Fin 2 → ℤˣ) (Fin n.length) ϑ ℂ) {Z : Type} [Fintype Z]
    (k : Z → Bool × ℤˣ → K) (z : Z → (Fin 4 → O.toPiece → ℍ[ℝ]) × (Fin n.length → O.toPiece))
    (ξ : Z → Fin 4 → O.toPiece → ℍ[ℝ]) (w : Z → Sheets (Bool × ℤˣ) N → ℍ[ℝ]) :
    ∃ ε : ℤˣ, (O.netPiece hg Sheets.mk P C k z ξ w).IsRest f (fun _ => A) (fun _ => c)
      (Equiv.refl _) Φ e i ε := by
  obtain ⟨R, τ, j, k', hR, hU, hk⟩ := h.exists_isUnion
  obtain ⟨ε, hε⟩ := hU.exists_isRest hR h.isConnected
  have hb (ι : Type) : Bijective fun z : ι × N => Sheets.mk z.1 z.2 :=
    ⟨fun _ _ hz => Prod.ext (congrArg Sheets.index hz) (congrArg Sheets.proj hz),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩
  have h1 (a : Bool) : IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) f (sheetsFrame (fun _ => 1) f)
      (Sheets.mk a) := by
    simpa using isFrameEmbedding_sheetsMk (f := f) (fun _ : Bool => (1 : ℤˣ)) a
  exact ⟨ε, h.isConnected, h.isPart, h.disjoint, ⟨isFrameEmbedding_sheetsMk Prod.snd, hb _,
    fun e y => rfl, fun e y => rfl⟩, hn, Sheets Bool N, inferInstance, inferInstance, inferInstance,
    _, _, _, Sheets.mk, _, _, h1, hb _, fun a y => rfl, fun a y => rfl,
    fun t a y => (hk a t y).symm, hε, fun e y => rfl⟩

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N]
  [MeasurableSpace (Sheets (Bool × ℤˣ) N)] [BorelSpace (Sheets (Bool × ℤˣ) N)]
  [Nonempty (Sheets (Bool × ℤˣ) N)] [MeasurableSpace O.toPiece] [BorelSpace O.toPiece] in
/-- The pieces of a ring hang together as soon as the ends of one tube do. -/
private theorem eq_univ_of_neck_mem (hO : O.IsSum (fun a => (p a).half) φ l)
    (hφ : ∀ a s y, φ a ((p a).copy s y) = Sheets.mk (ringJoint ⟨a, s⟩) y)
    (hp : ∀ a, (p a).half.toPiece.IsConnected) {U : Set O.toPiece} (hU : IsClopen U)
    (hUg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) (hne : U.Nonempty) {a : Bool} {y : N}
    (h : O.neck (1, Sheets.mk (a, 1) y) ∈ U ↔ O.neck (1, Sheets.mk (a, -1) y) ∈ U) : U = univ := by
  have h1 (a : Bool) (s : ℤˣ) : O.neck (1, Sheets.mk (ringJoint ⟨a, s⟩) y) =
      l a ((p a).half.neck (1, (p a).copy s y)) := by
    rw [← hφ, hO.neck_eq a 1 _ one_pos]
  cases a
  · exact hO.eq_univ_of_isClopen hp hU hUg hne (h1 false (-1) ▸ h1 true 1 ▸ h)
  · exact hO.eq_univ_of_isClopen hp hU hUg hne (h1 true (-1) ▸ h1 false 1 ▸ h.symm)

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N]
  [MeasurableSpace (Sheets (Bool × ℤˣ) N)] [BorelSpace (Sheets (Bool × ℤˣ) N)]
  [MeasurableSpace O.toPiece] [BorelSpace O.toPiece] in
/-- **A ring of connected pieces without the middle of a tube** is connected. -/
theorem NetPiece.IsRing.isConnected_cut (h : IsRing Φ p φ l i e) (hM : M.IsCylinder Φ f)
    (hp : ∀ a, (p a).half.toPiece.IsConnected) (a : Bool) :
    (M.cut (h.isPart a)).IsConnected := fun U hU hUg hne => by
  obtain ⟨R, τ, j, k, hR, hk, hek⟩ := h.exists_isUnion
  obtain ⟨c, θ, hc, hθ, hΦ⟩ := hM.exists_plane_eq
  have ho {V : Set (M.cut (h.isPart a))} (hV : IsOpen V) : IsOpen (Subtype.val '' V : Set X) :=
    (M.outside (h.isPart a)).isOpen.isOpenMap_subtype_val _ hV
  have h0 : tubeTime 0 = 0 := tubeTime_eq_self (by simp)
  have h1 : k ∘ j '' ({0} ×ˢ {y | Sheets.index y = a}) = e a '' {x | ‖M.plane x‖ = 1} := by
    have h1 (t : ℝ) (y : N) : ‖M.plane (Φ (t, y))‖ = 1 ↔ t = 0 := by
      rw [hΦ, norm_mul, hθ, mul_one, Complex.norm_real, Real.norm_of_nonneg (neckRadius_pos _).le,
        ← neckRadius_zero, injective_neckRadius.eq_iff, mul_eq_zero_iff_left hc]
    ext z
    constructor
    · rintro ⟨⟨t, y⟩, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨Φ (0, Sheets.proj y), (h1 0 _).2 rfl, (hek _ _ _).trans (by rw [h0]; rfl)⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨t, y⟩, rfl⟩ := hM.surjective x
      obtain rfl := (h1 _ _).1 hx
      exact ⟨(0, Sheets.mk a y), ⟨rfl, rfl⟩, ((hek _ _ _).trans (by rw [h0]; rfl)).symm⟩
  refine compl_empty_iff.1 (image_eq_empty.1 (hk.eq_empty_of_isTube hR
    (D := {y | Sheets.index y = a}) (fun V hV hVg hne h2 => ?_) (ho hU.isOpen) (ho hU.compl.isOpen)
    ?_ ?_ ?_ (hne.image _)))
  · exact eq_univ_of_neck_mem h.isSum h.apply_copy hp hV hVg hne (h2 (Sheets.mk (!a)
      (Sheets.proj (Classical.arbitrary (Sheets (Bool × ℤˣ) N)))) (Bool.not_ne_self a))
  · exact (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right
  · rw [h1]
    exact (image_union _ _ _).symm.trans
      ((congrArg _ (union_compl_self U)).trans (image_univ.trans Subtype.range_val))
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hUg g x hx, rfl⟩

end Ring

/-- Tubes over the slices of a neck are connected. -/
theorem SurfaceNeck.IsCylinder.isConnected_of_isTube (hM : M.IsCylinder Φ f) {Q : Type}
    [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [MulAction (Fin 2 → ℤˣ) Q]
    {g : Fin 3 → (y : Q) → TangentSpace (𝓡 3) y} {B : Q → Matrix (Fin 4) (Fin 4) ℝ} {b : Q → ℍ[ℝ]}
    {R : TwistedHalf g B b} {φ : ℤˣ → N → Q} {τ : R.toPiece → ℝ}
    {j : OpenPartialHomeomorph (ℝ × N) R.toPiece} (hR : R.IsTube f A c φ τ j) :
    R.toPiece.IsConnected := fun U hU hUg hne => by
  have h1 := hM.isCylinderMap.isPart_comp_symm hR.isProductPart hM.exists_matrix
  obtain ⟨G, hG, hGl, hGr⟩ := h1.exists_symm fun x => by
    obtain ⟨p, rfl⟩ := hM.surjective x
    exact ⟨j p, congrArg Φ (hR.symm_coord p)⟩
  refine eq_univ_of_forall fun x => ?_
  rw [← hGl x]
  refine (SurfaceNeck.isConnected_piece M (G ⁻¹' U) (hU.preimage hG.contMDiff.continuous)
    (fun g y hy => ?_) ?_).superset (mem_univ _)
  · rw [mem_preimage, hG.map_smul]
    exact hUg g _ hy
  · obtain ⟨y, hy⟩ := hne
    exact ⟨_, (hGl y).symm ▸ hy⟩

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N]

/-- **The ring of two pieces**, which are connected.  One of them has a torus end. -/
theorem SurfaceNeck.IsCylinder.exists_isRing (hM : M.IsCylinder Φ f)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (ht : IsTwist f pairTwist)
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) {u : M.piece → ℍ[ℝ]}
    (hu : ∀ ⦃R : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : R → ℝ⦄
      ⦃k : OpenPartialHomeomorph (ℝ × N) R⦄, IsProductPart (Fin 2 → ℤˣ) f R.frame univ τ A k →
        Piece.IsPart (fun x => Φ (k.symm x)) ∧
          Piece.CarriesField (fun x => Φ (k.symm x)) (fun x => c (k.symm x).2) u)
    (hp : ∀ a, (p a).HasEnds f (fun s => -s) (fun _ => A) fun _ => c)
    (hpc : ∀ a, (p a).half.toPiece.IsConnected) (hcard : ∃ a, 0 < (p a).half.card) :
    ∃ (O : TwistedHalf (sheetsFrame Prod.snd f)
        (fun y => (((Sheets.index y).2 : ℤ) : ℝ) • A (Sheets.proj y))
        fun y : Sheets (Bool × ℤˣ) N => c (Sheets.proj y))
      (φ : ∀ a, (p a).slices → Sheets (Bool × ℤˣ) N) (l : ∀ a, (p a).half.toPiece → O.toPiece)
      (X : TwistedSpace) (i : OpenPartialHomeomorph O.toPiece X) (e : Bool → M.piece → X.toPiece),
      NetPiece.IsRing Φ p φ l i e ∧ ∀ a, Piece.CarriesField (e a) u X.complexField := by
  have : Nonempty (Sheets (Bool × ℤˣ) N) := ⟨Sheets.mk (false, 1) (Classical.arbitrary N)⟩
  have hs := isFrameEmbedding_sheetsMk (f := f) (J := 𝓡 3) (G := Fin 2 → ℤˣ)
    (Prod.snd : Bool × ℤˣ → ℤˣ)
  obtain ⟨O, φ, l, hO, hφ⟩ := TwistedHalf.exists_isSum_of_ends (u := sheetsFrame Prod.snd f)
    (U := fun y => (((Sheets.index y).2 : ℤ) : ℝ) • A (Sheets.proj y))
    (v := fun y : Sheets (Bool × ℤˣ) N => c (Sheets.proj y)) (fun a => (p a).half)
    (fun a => (hp a).isFrameEmbedding) (fun a => (hp a).bijective)
    (fun a s => hs (ringJoint ⟨a, s⟩))
    ⟨fun ⟨a, s, y⟩ ⟨a', s', y'⟩ h => by
      cases ringJoint.injective (a₁ := ⟨a, s⟩) (a₂ := ⟨a', s'⟩) (congrArg Sheets.index h)
      exact congrArg (fun y => (⟨a, s, y⟩ : Σ _ : Bool, ℤˣ × N)) (congrArg Sheets.proj h),
      fun y => ⟨⟨_, _, Sheets.proj y⟩, congrArg (Sheets.mk · (Sheets.proj y))
        (ringJoint.apply_symm_apply (Sheets.index y))⟩⟩
    (fun a s y => ((hp a).turn_eq s y).symm) fun a s y => ((hp a).field_eq s y).symm
  obtain ⟨R, τ, j, X, i, k, hR, hU⟩ := TwistedHalf.exists_isUnion_tubes (ι := Bool) (by simp) hf ht
    hA hA' hAg hc hc' hcg O (χ := fun k => Sheets.mk k) hs
    ⟨fun _ _ h => Prod.ext (congrArg Sheets.index h) (congrArg Sheets.proj h),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩ (fun k y => rfl) fun k y => rfl
  have hX : X.IsConnected := by
    refine hU.isConnected_of_isTube hR ?_ fun U hU hUg hne h => ?_
    · obtain ⟨a, ha⟩ := hcard
      have h1 : 0 < O.time (l a (((p a).half.ends ⟨0, ha⟩).toFun (1, 0))) := by
        rw [hO.time_eq, (p a).half.time_toFun _ _ _ one_pos]
        exact one_pos
      exact (O.exists_toFun_eq _ h1).choose.pos
    · exact eq_univ_of_neck_mem hO hφ hpc hU hUg hne (h (Sheets.mk false (Classical.arbitrary N)))
  obtain ⟨e, he, hed, hek⟩ := hU.exists_necks (by simp) hf ht hA hA' hAg hc hc' hcg hR hM.surjective
    hu
  exact ⟨O, φ, l, X, i, e, ⟨hX, fun a => (he a).1, hed, hO, hφ, R, τ, j, k, hR, hU, hek⟩,
    fun a => (he a).2⟩

end FurtherProofs.PropertyP
