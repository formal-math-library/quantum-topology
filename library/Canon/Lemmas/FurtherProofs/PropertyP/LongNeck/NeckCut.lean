/-
Twisted spaces which are cut along necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CarriedExcision
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Chain
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ComplementParts
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutOut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.EndTubes
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SheetsField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckPaths

/-!
# Twisted spaces which are cut along necks

Several necks over the same three-manifold are taken out of a twisted space, and the rest of the
space falls into parts.  Then the space is, up to its frame, the union of tubes and of a disjoint
union of halves.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isUnion_cut`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} [IsManifold J ∞ N] [FiniteDimensional ℝ E']
  [J.Boundaryless] [CompactSpace N] [T2Space N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  [Finite ι] [Nonempty ι]

/-- **A twisted space is cut along the middles of necks**, and the rest falls into the parts `V a`.
Up to its frame it is the union of the necks and another half, which is the disjoint union of halves
with the ends `g a`.  The end `(a, 1)` is where the time of the neck `a` is negative, and the end
`(a, -1)` is where it is positive. -/
theorem TwistedSpace.exists_isUnion_cut (X : TwistedSpace) (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    {A : ι → N → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ a i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A a y i k)
    (hA' : ∀ a y, A a y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ a (g : Fin 2 → ℤˣ) y, A a (g • y) = A a y) {b : ι → N → ℍ[ℝ]}
    (hb : ∀ a, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) (hb' : ∀ a y, b a y * b a y = -1)
    (hbg : ∀ a (g : Fin 2 → ℤˣ) y, b a (g • y) = b a y) {Φ : ι → ℝ × N → X.toPiece}
    (hΦ : ∀ a, IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ (Φ a))
    (hd : ∀ a a' p p', Φ a p = Φ a' p' → a = a')
    (hΦA : ∀ a ⦃P : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : P → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) P⦄,
      IsProductPart (Fin 2 → ℤˣ) f P.frame univ τ (A a) k →
        Piece.IsPart (fun x => Φ a (k.symm x)) ∧
        Piece.CarriesField (fun x => Φ a (k.symm x)) (fun x => b a (k.symm x).2) X.complexField)
    {α : Type*} {T : α → Type} [∀ a, Nonempty (T a)] {g : ∀ a, T a → ι × ℤˣ}
    (hg : ∀ a, Injective (g a)) (hgs : ∀ k, ∃ a l, g a l = k) {V : α → Set X.toPiece}
    (hV : ∀ a, IsOpen (V a)) (hVG : ∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ V a, g • x ∈ V a)
    (hVd : ∀ a a' x, x ∈ V a → x ∈ V a' → a = a')
    (hVe : ∀ x, (∀ a, x ∉ V a) ↔ ∃ c y, Φ c (0, y) = x)
    (hend : ∀ a, ∀ x ∈ V a, ∀ t, ∃ y, t < X.time y ∧ JoinedIn (V a) x y)
    (hgV : ∀ a l, ∀ t : ℝ, 0 < t → ∀ y, Φ (g a l).1 (-(((g a l).2 : ℤ) : ℝ) * t, y) ∈ V a) :
    ∃ (R : TwistedHalf (fun i y => -sheetsFrame Prod.snd f i y)
        (fun y => -turnAtEnd Prod.snd (fun k : ι × ℤˣ => A k.1) y)
        fun y => b (Sheets.index y).1 (Sheets.proj y)) (τ : R.toPiece → ℝ)
      (j : OpenPartialHomeomorph (ℝ × Sheets ι N) R.toPiece)
      (L : TwistedHalf (sheetsFrame Prod.snd f) (turnAtEnd Prod.snd fun k : ι × ℤˣ => A k.1)
        fun y => b (Sheets.index y).1 (Sheets.proj y))
      (M : ∀ a, TwistedHalf (sheetsFrame (fun l => (g a l).2) f)
        (turnAtEnd (fun l => (g a l).2) fun l => A (g a l).1)
        fun y => b (g a (Sheets.index y)).1 (Sheets.proj y)) (m : ∀ a, (M a).toPiece → L.toPiece)
      (X' : TwistedSpace) (F : X'.toPiece → X.toPiece) (i : OpenPartialHomeomorph L.toPiece X')
      (k : OpenPartialHomeomorph R.toPiece X'),
      R.IsTube (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.index y) (Sheets.proj y))
        (fun y => b (Sheets.index y) (Sheets.proj y)) (fun s => Sheets.map (fun a => (a, s)) id)
        τ j ∧ L.IsSum M (fun a => Sheets.map (g a) id) m ∧ L.IsUnion R X' i k 1 ∧
      (Piece.IsPart F ∧ Surjective F ∧ ∃ K, IsCompact K ∧ ∀ x ∉ K, Piece.IsRotationAt F x) ∧
      (∀ t y, |t| < 5 / 2 → F (k (j (t, y))) = Φ (Sheets.index y) (t, Sheets.proj y)) ∧
      (∀ a, (M a).IsCutOut (V a) (fun l p => Φ (g a l).1 (-(((g a l).2 : ℤ) : ℝ) * p.1, p.2))
        fun x => F (i (m a x))) ∧
      ∀ x ∉ ⋃ a, range (Φ a), ∃ z, L.neckTime z = -1 ∧ F (i z) = x := by
  obtain ⟨R, τ, j, hR⟩ := TwistedHalf.exists_isTube_ends hE hf ht hA hA' hAg hb hb' hbg
    (Equiv.refl (ι × ℤˣ)) (ε := Prod.snd) (fun _ => rfl) (B := fun k => A k.1) (fun _ => rfl)
    (c := fun k => b k.1) fun _ => rfl
  let Ψ (p : ℝ × Sheets ι N) : X.toPiece := Φ (Sheets.index p.2) (p.1, Sheets.proj p.2)
  have hΨ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Ψ :=
    IsCylinderMap.sheets hΦ isOpen_univ fun a a' p p' _ _ h => hd a a' p p' h
  have h1 := isPart_sheets hE hf ht hA hA' hAg hR.isProductPart hd fun a _ _ _ hk => (hΦA a hk).1
  have h2 := carriesField_sheets hE hf ht hA hA' hAg hR.isProductPart hΦA
  have h3 (p) : Ψ (j.symm (j p)) = Ψ p := congrArg Ψ (hR.symm_coord p)
  have h4 {r : ℝ} (hr : 0 < r) :
      (fun x => Ψ (j.symm x)) '' {x | R.neckTime x ≤ r} = Ψ '' {p | |p.1| ≤ r + 2} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, y, rfl⟩ := hR.coord_surjective z
      exact ⟨(t, y), (lineEndTime_le_iff hr).1 ((hR.neckTime_coord t y).symm.trans_le hz),
        (h3 _).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨j p, (hR.neckTime_coord p.1 p.2).trans_le ((lineEndTime_le_iff hr).2 hp), h3 p⟩
  have h5 (x) : x ∈ Ψ '' {p | p.1 = 0} ↔ ∀ a, x ∉ V a := by
    rw [hVe]
    constructor
    · rintro ⟨⟨t, y⟩, rfl, rfl⟩
      exact ⟨Sheets.index y, Sheets.proj y, rfl⟩
    · rintro ⟨a, y, rfl⟩
      exact ⟨(0, Sheets.mk a y), rfl, rfl⟩
  have h6 : R.complexField = fun x => b (Sheets.index (j.symm x).2) (Sheets.proj (j.symm x).2) := by
    funext x
    obtain ⟨t, y, rfl⟩ := hR.coord_surjective x
    rw [hR.complexField_eq, hR.symm_coord]
  obtain ⟨Y, g', φ', L, l, hg', hgs', ⟨K, hK, hKg⟩, hgφ, hL⟩ :=
    X.exists_isComplement_of_carriesField R hR.card_eq h1 (h6 ▸ h2) (by
      rw [h4 (by norm_num)]
      refine X.exists_joinedIn_compl hΨ (fun x hx t => ?_) _
      obtain ⟨a, ha⟩ := not_forall_not.1 fun h => hx ((h5 x).2 h)
      obtain ⟨y, hy, hxy⟩ := hend a x ha t
      exact ⟨y, hy, hxy.mono fun z hz hz' => (h5 z).1 hz' a hz⟩)
  have h0 (p) : g' (φ' (j p)) = Ψ p := (hgφ _).trans (h3 p)
  have h7 : ∀ y ∉ φ' '' {x | R.neckTime x ≤ 1 / 4}, ∃ a, g' y ∈ V a := fun y hy => by
    by_contra! h8
    obtain ⟨p, hp, h8⟩ := (h5 _).2 h8
    refine hy ⟨j p, (hR.neckTime_coord p.1 p.2).trans_le ((lineEndTime_le_iff (by norm_num)).2 ?_),
      hg'.injective ((h0 p).trans h8)⟩
    rw [show p.1 = 0 from hp, abs_zero]
    norm_num
  obtain ⟨M, m, X', F, i, k, hM, hX', ⟨hF, hFs, KF, hKF, hFf⟩, hFi, hFk, hFV⟩ :=
    hL.exists_isSum (K := fun a => Sheets (T a) N) (χ := fun a => Sheets.map (g a) id)
      (fun a => isFrameEmbedding_sheetsMap (f := f) (hg a) Prod.snd)
      (fun y => by
        obtain ⟨a, l, h8⟩ := hgs (Sheets.index y)
        exact ⟨a, Sheets.mk l (Sheets.proj y), congrArg (Sheets.mk · (Sheets.proj y)) h8⟩)
      (B := fun a => turnAtEnd (fun l => (g a l).2) fun l => A (g a l).1)
      (b := fun a y => b (g a (Sheets.index y)).1 (Sheets.proj y)) (fun a y => rfl)
      (fun a y => rfl) (V := fun a => g' ⁻¹' V a)
      (fun a => (hV a).preimage hg'.contMDiff.continuous)
      (fun a k x hx => by
        rw [mem_preimage, hg'.map_smul]
        exact hVG a k _ hx) (fun x hx => existsUnique_of_exists_of_unique (h7 x hx)
        fun a a' h h' => hVd a a' _ h h') fun a t ht y => by
          have h8 : R.neck (t, Sheets.map (g a) id y) =
              j (-(((g a (Sheets.index y)).2 : ℤ) : ℝ) * (t + 2),
                Sheets.mk (g a (Sheets.index y)).1 (Sheets.proj y)) :=
            hR.neck_eq (g a (Sheets.index y)).2 t
              (Sheets.mk (g a (Sheets.index y)).1 (Sheets.proj y)) (by linarith [ht.1])
          rw [mem_preimage, h8, h0]
          exact hgV a (Sheets.index y) (t + 2) (by linarith [ht.1]) (Sheets.proj y)
  have h8 (t y) (ht : |t| < 5 / 2) :
      (g' ∘ F) (k (j (t, y))) = Φ (Sheets.index y) (t, Sheets.proj y) :=
    (congrArg g' (hFk _ ((hR.neckTime_coord t y).trans_lt ((lineEndTime_lt_iff
      (by norm_num)).2 (ht.trans_eq (by norm_num)))))).trans (h0 (t, y))
  have h9 : ∃ K, IsCompact K ∧ ∀ x ∉ K, Piece.IsRotationAt (g' ∘ F) x := by
    refine ⟨KF ∪ F ⁻¹' K, hKF.union ((hF.isOpenEmbedding.isInducing.isCompact_preimage_iff
      (by simp [hFs.range_eq])).2 hK), fun x hx => (Piece.isRotationAt_comp_iff
        (hg'.contMDiff.mdifferentiable (by simp) _) (hF.contMDiff.mdifferentiable (by simp) _)
          (hFf x fun h => hx (.inl h))).2 (hKg (F x) fun h => hx (.inr h))⟩
  refine ⟨R, τ, j, L, M, m, X', g' ∘ F, i, k, hR, hM, hX', ⟨hg'.comp hF, hgs'.comp hFs, h9⟩, h8,
    hX'.isCutOut hM hR (hg'.comp hF) (hgs'.comp hFs) h9 h8 hFV hgs hVd
      (fun a c y => (hVe _).2 ⟨c, y, rfl⟩ a) hgV, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hgs' x
  have h10 : y ∉ range φ' := by
    rintro ⟨z, rfl⟩
    rw [hgφ] at hx
    exact hx (mem_iUnion_of_mem _ (mem_range_self _))
  obtain ⟨z, rfl⟩ := hL.compl_subset h10
  exact ⟨z, hL.neckTime_eq z h10, congrArg g' (hFi z h10)⟩

end FurtherProofs.PropertyP
