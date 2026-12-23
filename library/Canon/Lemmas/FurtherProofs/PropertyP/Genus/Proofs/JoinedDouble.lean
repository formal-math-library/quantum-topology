/-
The double of the product of pants and a surface contains two joined copies of this product.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.HalfConnected
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ContinuedPants
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubeMembers
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.DoubleHalf

/-!
# The joined copies in the double

Two copies of the product of the pants and a surface are joined to three parts in the middle by long
tubes.  An odd torus is missing in each of these parts.  The tori at the ends one and infinity are
filled.  Then both copies are continued along these ends until they meet, and along the end zero up
to the part without a torus.

## Main result

* `FurtherProofs.PropertyP.exists_isJoinedPants_double`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {hn : IsStableFrame 𝓘(ℝ, ℂ) n u}
  -- the parts in the middle
  {W L : ∀ l : Fin 3, TwistedHalf (fun i y => -sheetsFrame id ((circleProductRoots α l).liftFrame
    (circleProductFrame n u)) i y) (fun y => -lineEndTurn (circleRotation α l n) y)
    fun y => circleNormal α l n (Sheets.proj y)} {τ : ∀ l, (W l).toPiece → ℝ}
  {κ : ∀ l, OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) (W l).toPiece}
  {m : Fin 3 → Fin 2 → ℤ} {φ : ∀ l, (torusHalf (.whole 1) (m l)).toPiece → (W l).toPiece}
  {j : ∀ l, (L l).toPiece → (W l).toPiece}
  {ψ : ∀ l, (torusHalf .punctured (m l)).toPiece → (L l).toPiece}
  {M : ∀ l : Fin 3, TwistedHalf (doubleFrame α n u (.inr l)) (doubleTurn α n (.inr l))
    (doubleField α n (.inr l))} {ι : ∀ l, (M l).toPiece → (L l).toPiece} {b : ℝ≥0}
  -- the double
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {f₀ : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {A₀ : N → Matrix (Fin 4) (Fin 4) ℝ} {c₀ : N → ℍ[ℝ]} {O : TwistedHalf f₀ A₀ c₀}
  {χ : ∀ a, DoubleSlices α a → N} {i : ∀ a, (doubleHalf hn M a).toPiece → O.toPiece}
  {V : TwistedHalf (fun i y => -f₀ i y) (fun y => -A₀ y) c₀} {σ : V.toPiece → ℝ}
  {f₁ : Fin 3 → (y : Sheets ℤˣ (endRoots α).Cover) → TangentSpace (𝓡 3) y}
  {A₁ : Sheets ℤˣ (endRoots α).Cover → Matrix (Fin 4) (Fin 4) ℝ}
  {c₁ : Sheets ℤˣ (endRoots α).Cover → ℍ[ℝ]} {ξ : ℤˣ → Sheets ℤˣ (endRoots α).Cover → N}
  {w : OpenPartialHomeomorph (ℝ × Sheets ℤˣ (endRoots α).Cover) V.toPiece} {X : TwistedSpace}
  {p : OpenPartialHomeomorph O.toPiece X} {q : OpenPartialHomeomorph V.toPiece X} {T : ℝ}

/-- **The double contains two joined copies of the product of pants and a surface** when the odd
tori at the ends one and infinity are filled.  This changes the numbers of solutions by a sign only,
if the places belong to the tubes. -/
theorem exists_isJoinedPants_double [PreconnectedSpace (circleProductRoots α 0).Cover]
    (hL : ∀ l, TwistedHalf.IsHoledLine (circleNormal α l n) (W l) (τ l) (κ l) (φ l) (L l) (j l)
      (ψ l))
    (hM : ∀ l, (L l).IsTurned (M l) (copyDiffeomorph (coverReflection α l) (-1)) b (ι l))
    (hO : O.IsSum (doubleHalf hn M) χ i) (hV : V.IsTube f₁ A₁ c₁ ξ σ w)
    (hξ : ∀ s y, ξ 1 (Sheets.mk s y) = χ (.inl s) y)
    (hξ' : ∀ s l y, ξ (-1) (Sheets.mk s (endInclusion α l y)) = χ (.inr l) (Sheets.mk s y))
    (hX : O.IsUnion V X p q T) (hXc : X.IsConnected) :
    ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece) (ψ : ℤˣ → pantsPiece α hn → Y.toPiece) (Λ : ℝ),
      Y.IsConnected ∧ Piece.IsPart F ∧ IsJoinedPants hn Y ψ Λ ∧
      (∀ s l t y, 0 < t → t ≤ 1 → ψ s ((pantsHalf α hn).neck (t, endInclusion α l y)) =
        F (q (w (t - (2 * T + 2), Sheets.mk s (endInclusion α l y))))) ∧
      ∃ ε : ℤˣ, ∀ (a : List (Place X.toPiece)) a', IsSeparated a →
        List.Forall₂ (Place.IsImage F) a a' →
        (∀ P ∈ a, P.zeros ⊆ q '' (w '' {z | |z.1| < 2 * T + 2})) →
        number X a = ε * number Y a' := by
  have hT := hX.one_le
  set D : ℝ := 2 * T + 2 with hD
  -- the tori of the edges one and two are filled
  have hφ (l : Fin 3) (x) : ((W l).later 0).neckTime (φ l x) = -1 := by
    refine lateTime_of_nonpos ?_
    rw [NNReal.coe_zero, sub_zero, (hL l).isLine.neckTime_eq]
    exact not_lt.1 fun h3 => by linarith [lineEndTime_pos_iff.1 h3, (hL l).abs_time_le x]
  have hW (l : Fin 3) : ((W l).later 0).IsWithoutTorus (M l) (b + 2) (j l ∘ ι l) :=
    TwistedHalf.IsTurned.isWithoutTorus (R := (W l).later 0) (hL l).isLine.card_eq (hL l).isPart
      (hL l).carriesField (hφ l) (hL l).isHoled (hM l)
      (copyDiffeomorph (coverReflection α l) (-1)).surjective
  obtain ⟨Y, F, e, hY, hF⟩ := hX.exists_isFilledIn (β := Fin 2) hXc hO
    (R := fun l => (W l.succ).later 0) (m := fun l => Sum.inr l.succ)
    (Sum.inr_injective.comp (Fin.succ_injective _))
    (d := fun _ => b + 2) (fun _ => by positivity) (γ := fun l => j l.succ ∘ ι l.succ)
    (fun l => hW l.succ) (a := .inr 0) (by simp [Fin.succ_ne_zero]) (by
      show 0 < (M 0).card
      rw [(hM 0).card_eq, (hL 0).card_eq]
      exact one_pos)
  have hFi := hF.isPart.injective
  -- the tubes
  let G (s : ℤˣ) (l : Fin 3) (z : ℝ × (circleProductRoots α l).Cover) : Y.toPiece :=
    F (q (w (z.1, Sheets.mk s (endInclusion α l z.2))))
  have hG (s : ℤˣ) (l : Fin 3) :
      IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo (-D) D) (G s l) := by
    have h1 := isFrameEmbedding_endInclusion (n := n) (u := u) α l
    have h2 := isFrameEmbedding_sheetsMk (J := 𝓡 3) (G := Fin 2 → ℤˣ)
      (f := (endRoots α).liftFrame (endSlicesFrame n u)) (fun _ : ℤˣ => 1) s
    have h3 (y : (circleProductRoots α l).Cover) :=
      (h1.isLocalDiffeomorph y).comp (𝓡 3) _ (h2.isLocalDiffeomorph (endInclusion α l y))
    have h4 := (hX.isCylinderMap hV).comp_slices isOpen_Ioo (g := id) (S' := Ioo (-D) D) contDiff_id
      (by simp) injective_id.injOn (fun t ht => ht) (fun y => (h3 y).contMDiffAt)
      (fun y => ((h3 y).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (h2.injective.comp h1.injective) fun g y => by
        rw [comp_apply, h1.map_smul, h2.map_smul, comp_apply]
    exact (Piece.isPartOn_univ.2 hF.isPart).isCylinderMap_comp (X := X.toPiece) (Y := Y.toPiece) h4
      isOpen_Ioo fun _ _ => trivial
  have hGG {s s' : ℤˣ} {l l' : Fin 3} {t t' : ℝ} {y : (circleProductRoots α l).Cover}
      {y' : (circleProductRoots α l').Cover} (ht : |t| < D) (ht' : |t'| < D)
      (h : G s l (t, y) = G s' l' (t', y')) : s = s' ∧ l = l' := by
    have h1 := congrArg Prod.snd (hX.eq_of_coord_eq hV ht ht' (hFi h))
    exact ⟨congrArg Sheets.index h1, congrArg Sigma.fst (bijective_endInclusion.1 (a₁ := ⟨l, y⟩)
      (a₂ := ⟨l', y'⟩) (congrArg Sheets.proj h1))⟩
  -- the parts
  have hKG {a : ℤˣ ⊕ Fin 3} {x : (doubleHalf hn M a).toPiece} {s : ℤˣ} {l : Fin 3} {t : ℝ}
      {y : (circleProductRoots α l).Cover} (hx : (doubleHalf hn M a).neckTime x < 2 * T)
      (ht : |t| < D) (h : F (p (i a x)) = G s l (t, y)) :
      0 < (doubleHalf hn M a).neckTime x ∧ (a = .inl s ∨ a = .inr l ∧ D - 2 * T < t) := by
    obtain ⟨s', r, y', h1, h3, h2, rfl, h4⟩ := hX.exists_neck_eq_of_isSum hO hV hx ht (hFi h)
    refine ⟨((doubleHalf hn M a).isProductEnd.height (r, y') h1).symm ▸ h1, ?_⟩
    rcases Int.units_eq_one_or s' with rfl | rfl
    · exact .inl (hO.eq_of_slice_eq (h2.trans (hξ s _)))
    · refine .inr ⟨hO.eq_of_slice_eq (h2.trans (hξ' s l y)), ?_⟩
      rw [h4]
      push_cast
      linarith
  have hKK {a a' : ℤˣ ⊕ Fin 3} {x : (doubleHalf hn M a).toPiece}
      {x' : (doubleHalf hn M a').toPiece} (hx : (doubleHalf hn M a).neckTime x < 2 * T)
      (hx' : (doubleHalf hn M a').neckTime x' < 2 * T) (h : F (p (i a x)) = F (p (i a' x'))) :
      a = a' :=
    congrArg Sigma.fst (hO.bijective.injective (a₁ := ⟨a, x⟩) (a₂ := ⟨a', x'⟩)
      (hX.isInside.isPartOn.injOn ((hO.neckTime_eq a x).trans_lt hx)
        ((hO.neckTime_eq a' x').trans_lt hx') (hFi h)))
  -- the edges one and two
  set B : ℝ := 2 * T + b + 6 with hB
  let E (l : Fin 2) (z : ℝ × (circleProductRoots α l.succ).Cover) : Y.toPiece := e l (κ l.succ z)
  have hET (l : Fin 2) {z : ℝ × (circleProductRoots α l.succ).Cover} :
      ((W l.succ).later 0).neckTime (κ l.succ z) < 2 * T + (b + 2) ↔ |z.1| < B := by
    refine (lateTime_lt_iff (by positivity)).trans ?_
    rw [(hL l.succ).isLine.neckTime_eq, (hL l.succ).isLine.isProductPart.height z (mem_univ _),
      NNReal.coe_zero, sub_zero, lineEndTime_lt_iff (by positivity), hB]
    constructor <;> intro <;> linarith
  have hE (l : Fin 2) : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo (-B) B) (E l) :=
    (hF.isInside l trivial).isPartOn.isCylinderMap_comp (X := (W l.succ).toPiece) (Y := Y.toPiece)
      ((hL l.succ).isLine.isProductPart.isCylinderMap.mono (subset_univ _)) isOpen_Ioo
      fun z hz => (hET l).2 (abs_lt.2 hz)
  have hFE {x : X.toPiece} {l : Fin 2} {z : ℝ × (circleProductRoots α l.succ).Cover}
      (hz : |z.1| < B) (h : F x = E l z) : ∃ x' : (doubleHalf hn M (.inr l.succ)).toPiece,
        (doubleHalf hn M (.inr l.succ)).neckTime x' < 2 * T ∧ p (i (.inr l.succ) x') = x := by
    obtain ⟨x', h1, -, h2⟩ := hF.exists_eq (mem_univ l) (hW l.succ) (by linarith) ((hET l).2 hz) h
    exact ⟨x', h1, h2⟩
  have hEE {l l' : Fin 2} {z : ℝ × (circleProductRoots α l.succ).Cover}
      {z' : ℝ × (circleProductRoots α l'.succ).Cover} (hz : |z.1| < B) (hz' : |z'.1| < B)
      (h : E l z = E l' z') : l = l' := by
    have h1 (l : Fin 2) {z : ℝ × (circleProductRoots α l.succ).Cover} (hz : |z.1| < B)
        (h : ∀ x, F x ≠ E l z) : κ l.succ z ∈ (range (j l.succ ∘ ι l.succ))ᶜ := fun ⟨x, hx⟩ => by
      refine h (p (i (.inr l.succ) x)) ((hF.apply_eq l x trivial ?_).trans (congrArg (e l) hx))
      exact ((hW l.succ).neckTime_lt_iff x (by linarith)).1 (hx ▸ (hET l).2 hz)
    by_cases h2 : ∃ x, F x = E l z
    · obtain ⟨x, hx⟩ := h2
      obtain ⟨x', h3, h4⟩ := hFE hz hx
      obtain ⟨x'', h5, h6⟩ := hFE hz' (hx.trans h)
      exact Fin.succ_injective _ (Sum.inr_injective (hKK h3 h5 (congrArg F (h4.trans h6.symm))))
    · push Not at h2
      by_contra h3
      exact disjoint_left.1 (hF.pairwiseDisjoint trivial trivial h3) ⟨_, h1 l hz h2, rfl⟩
        ⟨_, h1 l' hz' fun x => h ▸ h2 x, h.symm⟩
  -- the ends of the parts in the middle
  have hGK {s : ℤˣ} {l : Fin 3} {t : ℝ} (ht : 0 < t) (htT : t < 2 * T)
      (y : (circleProductRoots α l).Cover) :
      F (p (i (.inr l) ((M l).neck (t, Sheets.mk s y)))) = G s l (D - t, y) := by
    have h1 := hX.apply_neck_eq hV ht htT (-1) (Sheets.mk s (endInclusion α l y))
    rw [hξ'] at h1
    refine congrArg F (((congrArg p (hO.neck_eq (.inr l) t (Sheets.mk s y) ht)).symm.trans h1).trans
      ?_)
    rw [hD]
    push_cast
    ring_nf
  have hGE {s : ℤˣ} {l : Fin 2} {t : ℝ} (ht : 0 < t) (htT : t < 2 * T)
      {y y' : (circleProductRoots α l.succ).Cover}
      (hy : copyDiffeomorph (coverReflection α l.succ) (-1) (Sheets.mk s y) = Sheets.mk s y') :
      G s l.succ (D - t, y) = E l (-((s : ℤ) : ℝ) * (t + b + 6), y') := by
    rw [← hGK ht htT]
    refine (hF.apply_eq l ((M l.succ).neck (t, Sheets.mk s y)) trivial ?_).trans
      (congrArg (e l) ((hL l.succ).apply_neck (hM l.succ) ht hy))
    exact ((M l.succ).isProductEnd.height (t, _) ht).trans_lt htT
  have hb : (0 : ℝ) ≤ b := b.2
  have hne {s : ℤˣ} {l : Fin 2} {t : ℝ} {y : (circleProductRoots α l.succ).Cover}
      {z : ℝ × (circleProductRoots α l.succ).Cover} (ht : |t| < D) (ht' : t ≤ D - 2 * T)
      (hz : |z.1| < B) : G s l.succ (t, y) ≠ E l z := fun h => by
    obtain ⟨x, hx, h1⟩ := hFE hz h
    rcases (hKG hx ht (congrArg F h1)).2 with h2 | ⟨-, h2⟩
    · simp at h2
    · exact h2.not_ge ht'
  -- the copies are joined along the edges one and two
  set Λ : ℝ := 2 * (2 * D - 2 * T + B) with hΛ
  have hshift (s : ℤˣ) (l : Fin 3) : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 (2 * D))
      fun z => G s l (z.1 - D, z.2) := by
    refine ((hG s l).comp_add isOpen_Ioo (-D)).mono fun t ht => ?_
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΘ (l : Fin 2) : ∃ Θ : ℝ × (circleProductRoots α l.succ).Cover → Y.toPiece,
      IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 Λ) Θ ∧
      (∀ t y, t < 2 * D → Θ (t, y) = G 1 l.succ (t - D, y)) ∧
      (∀ t y, t < 2 * D →
        Θ (Λ - t, y) = G (-1) l.succ (t - D, (coverReflection α l.succ).symm y)) ∧
      ∀ t y, |t - (2 * D - 2 * T + B)| < B → Θ (t, y) = E l (t - (2 * D - 2 * T + B), y) := by
    set ρ := coverReflection α l.succ with hρ
    refine IsCylinderMap.exists_join (hshift 1 l.succ)
      (Φ' := fun z => G (-1) l.succ (z.1 - D, ρ.symm z.2)) ?_ (hE l) (r := 2 * T) (by linarith)
      (by linarith) (fun t y ht htD => ?_) (fun t y ht htD => ?_)
      (fun t y t' y' ht htD ht' => hne (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith) ht')
      (fun t y t' y' ht htD ht' => hne (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith) ht')
      (fun t y t' y' ht ht' h => ?_)
    · exact (hshift (-1) l.succ).comp_slices isOpen_Ioo (g := id) contDiff_id (by simp)
        injective_id.injOn (fun t ht => ht) ρ.symm.contMDiff (fun y =>
          ((ρ.symm.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).bijective)
        ρ.symm.injective (RootData.coverMap_smul (circleProductRoots_flip α l.succ))
    · have h1 := hGE (s := 1) (l := l) (t := 2 * D - t) (y := y) (y' := y) (by linarith)
        (by linarith) (by simpa using copyDiffeomorph_mk_neg ρ (-1) y)
      convert h1 using 3
      · ring
      · rw [hB]
        push_cast
        ring
    · have h1 := hGE (s := -1) (l := l) (t := 2 * D - t) (by linarith) (by linarith)
        (copyDiffeomorph_mk ρ (-1) (ρ.symm y))
      rw [ρ.apply_symm_apply] at h1
      convert h1 using 3
      · ring
      · rw [hB]
        push_cast
        ring
    · exact absurd (hGG (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (abs_lt.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩) h).1 (by decide)
  -- the parts of the space over the three ends
  let S (l : Fin 3) : Set Y.toPiece := {v | (∃ s z, |z.1| < D ∧ G s l z = v) ∨
    (∃ x : (doubleHalf hn M (.inr l)).toPiece,
      (doubleHalf hn M (.inr l)).neckTime x < 2 * T ∧ F (p (i (.inr l) x)) = v) ∨
    ∃ (l' : Fin 2) (z : ℝ × (circleProductRoots α l'.succ).Cover), l'.succ = l ∧ |z.1| < B ∧
      E l' z = v}
  have hKS {l l' : Fin 3} {x : (doubleHalf hn M (.inr l)).toPiece} {s : ℤˣ}
      {z : ℝ × (circleProductRoots α l').Cover} (hx : (doubleHalf hn M (.inr l)).neckTime x < 2 * T)
      (hz : |z.1| < D) (h : F (p (i (.inr l) x)) = G s l' z) : l = l' := by
    rcases (hKG hx hz h).2 with h1 | ⟨h1, -⟩
    · simp at h1
    · exact Sum.inr_injective h1
  have hS {l l' : Fin 3} {v : Y.toPiece} (h : v ∈ S l) (h' : v ∈ S l') : l = l' := by
    rcases h with ⟨s, z, hz, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨k, z, rfl, hz, rfl⟩ <;>
      rcases h' with ⟨s', z', hz', h⟩ | ⟨x', hx', h⟩ | ⟨k', z', rfl, hz', h⟩
    · exact (hGG hz hz' h.symm).2
    · exact (hKS hx' hz h).symm
    · obtain ⟨x', h1, h2⟩ := hFE hz' h.symm
      exact (hKS h1 hz (congrArg F h2)).symm
    · exact hKS hx hz' h.symm
    · exact Sum.inr_injective (hKK hx hx' h.symm)
    · obtain ⟨x', h1, h2⟩ := hFE hz' h.symm
      exact Sum.inr_injective (hKK hx h1 (congrArg F h2.symm))
    · obtain ⟨x', h1, h2⟩ := hFE hz h
      exact hKS h1 hz' (congrArg F h2)
    · obtain ⟨x'', h1, h2⟩ := hFE hz h
      exact Sum.inr_injective (hKK h1 hx' (congrArg F h2))
    · exact congrArg Fin.succ (hEE hz hz' h.symm)
  have hcore {s : ℤˣ} {l : Fin 3} {x : (doubleHalf hn M (.inl s)).toPiece}
      (hx : (doubleHalf hn M (.inl s)).neckTime x ≤ 0) : F (p (i (.inl s) x)) ∉ S l := by
    have hx' : (doubleHalf hn M (.inl s)).neckTime x < 2 * T := by linarith
    rintro (⟨s', z, hz, h⟩ | ⟨x', h1, h⟩ | ⟨l', z, rfl, hz, h⟩)
    · exact (hKG hx' hz h.symm).1.not_ge hx
    · exact absurd (hKK h1 hx' h) (by simp)
    · obtain ⟨x', h1, h2⟩ := hFE hz h.symm
      exact absurd (hKK h1 hx' (congrArg F h2)) (by simp)
  -- the continuation of the copies
  have hD4 : 4 ≤ D := by linarith
  have hB0 : 0 < B := by linarith
  have hΞ (l : Fin 3) : ∃ Ξ : ℤˣ → ℝ × (circleProductRoots α l).Cover → Y.toPiece,
      (∀ s, IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 Λ) (Ξ s)) ∧
      (∀ s t y, 0 < t → t ≤ 1 → Ξ s (t, y) = G s l (t - D, y)) ∧
      (l ≠ 0 → ∀ y, ∃ y', (circleProductRoots α l).proj y' =
        (((circleProductRoots α l).proj y).1⁻¹, ((circleProductRoots α l).proj y).2) ∧
          ∀ t, Ξ (-1) (Λ - t, y') = Ξ 1 (t, y)) ∧
      (∀ s t y, t ∈ Ioo 0 Λ → Ξ s (t, y) ∈ S l ∧ (l = 0 → ∃ z, |z.1| < D ∧ G s l z = Ξ s (t, y))) ∧
      (l ≠ 0 → ∀ v ∈ S l, ∃ s t y, t ∈ Ioo 0 Λ ∧ Ξ s (t, y) = v) := by
    refine Fin.cases ?_ (fun l => ?_) l
    · have h1 {t : ℝ} (ht : 0 < t) : |tubeTime t - D| < D := by
        have h2 := strictMono_tubeTime ht
        rw [tubeTime_eq_self (by norm_num)] at h2
        have h3 := abs_lt.1 (abs_tubeTime_lt t)
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      refine ⟨fun s z => G s 0 (tubeTime z.1 - D, z.2), fun s => ?_, fun s t y ht ht1 => ?_,
        fun h => absurd rfl h, fun s t y ht => ⟨.inl ⟨s, _, h1 ht.1, rfl⟩, fun _ =>
          ⟨_, h1 ht.1, rfl⟩⟩, fun h => absurd rfl h⟩
      · refine (hG s 0).comp_slices isOpen_Ioo (g := fun t => tubeTime t - D)
          (contDiff_tubeTime.sub contDiff_const) (fun t _ => ?_)
          (fun t _ t' _ h => strictMono_tubeTime.injective (sub_left_inj.1 h))
          (fun t ht => abs_lt.1 (h1 ht.1)) (δ := id) contMDiff_id (fun y => ?_) injective_id
          fun _ _ => rfl
        · rw [deriv_sub_const]
          exact (deriv_tubeTime_pos t).ne'
        · rw [mfderiv_id]
          exact bijective_id
      · show G s 0 (tubeTime t - D, y) = _
        rw [tubeTime_eq_self (abs_le.2 ⟨by linarith, by linarith⟩)]
    · obtain ⟨Θ, h1, h2, h3, h4⟩ := hΘ l
      set ρ := coverReflection α l.succ with hρ
      have hv {t : ℝ} (y) (ht : t ∈ Ioo 0 Λ) : Θ (t, y) ∈ S l.succ := by
        rcases lt_or_ge t (2 * D) with h5 | h5
        · exact .inl ⟨1, (t - D, y), abs_lt.2 ⟨by linarith [ht.1], by linarith⟩, (h2 t y h5).symm⟩
        · rcases lt_or_ge (Λ - t) (2 * D) with h6 | h6
          · refine .inl ⟨-1, (Λ - t - D, ρ.symm y), abs_lt.2 ⟨by linarith [ht.2], by linarith⟩, ?_⟩
            rw [← h3 _ y h6, sub_sub_cancel]
          · have h7 : |t - (2 * D - 2 * T + B)| < B := abs_lt.2 ⟨by linarith, by linarith⟩
            exact .inr (.inr ⟨l, _, rfl, h7, (h4 t y h7).symm⟩)
      let Ξ (s : ℤˣ) (z : ℝ × (circleProductRoots α l.succ).Cover) : Y.toPiece :=
        if s = 1 then Θ z else Θ (Λ - z.1, ρ z.2)
      have h5 (z) : Ξ 1 z = Θ z := if_pos rfl
      have h6 (z) : Ξ (-1) z = Θ (Λ - z.1, ρ z.2) := if_neg (by decide)
      have h7 {t : ℝ} (ht : t ∈ Ioo 0 Λ) : Λ - t ∈ Ioo 0 Λ :=
        ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
      have h8 (s : ℤˣ) (t y) (ht : t < 2 * D) : Ξ s (t, y) = G s l.succ (t - D, y) := by
        rcases Int.units_eq_one_or s with rfl | rfl
        · rw [h5, h2 t y ht]
        · rw [h6, h3 t _ ht, ρ.symm_apply_apply]
      refine ⟨Ξ, fun s => ?_, fun s t y _ ht => h8 s t y (by linarith), fun _ y =>
        ⟨ρ.symm y, rfl, fun t => ?_⟩, fun s t y ht => ⟨?_, fun h => absurd h (Fin.succ_ne_zero l)⟩,
        fun _ v hv => ?_⟩
      · rcases Int.units_eq_one_or s with rfl | rfl
        · exact funext h5 ▸ h1
        · refine funext h6 ▸ h1.comp_slices isOpen_Ioo (g := fun t => Λ - t)
            (contDiff_const.sub contDiff_id) (fun t _ => ?_) sub_right_injective.injOn
            (fun t ht => h7 ht) ρ.contMDiff (fun y =>
              ((ρ.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).bijective)
            ρ.injective (RootData.coverMap_smul (circleProductRoots_flip α l.succ))
          rw [deriv_const_sub]
          simp
      · rw [h5, h6, sub_sub_cancel, ρ.apply_symm_apply]
      · rcases Int.units_eq_one_or s with rfl | rfl
        · exact h5 _ ▸ hv y ht
        · exact h6 _ ▸ hv _ (h7 ht)
      · have key (z) (hz : |z.1| < B) : ∃ s t y, t ∈ Ioo 0 Λ ∧ Ξ s (t, y) = E l z := by
          obtain ⟨h9, h10⟩ := abs_lt.1 hz
          refine ⟨1, z.1 + (2 * D - 2 * T + B), z.2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [h5, h4 _ _ (by rwa [add_sub_cancel_right]), add_sub_cancel_right]
        rcases hv with ⟨s, z, hz, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨l', z, hl, hz, rfl⟩
        · obtain ⟨h9, h10⟩ := abs_lt.1 hz
          refine ⟨s, z.1 + D, z.2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [h8 _ _ _ (by linarith), add_sub_cancel_right]
        · have h9 := (κ l.succ).right_inv (x := j l.succ (ι l.succ x))
            ((hL l.succ).isLine.isProductPart.target_eq ▸ mem_univ _)
          obtain ⟨s, t, y, ht, h10⟩ := key ((κ l.succ).symm (j l.succ (ι l.succ x))) <|
            (hET l).1 (h9.symm ▸ ((hW l.succ).neckTime_lt_iff x (by linarith)).2 hx)
          exact ⟨s, t, y, ht, (h10.trans (congrArg (e l) h9)).trans
            (hF.apply_eq l x trivial hx).symm⟩
        · obtain rfl := Fin.succ_injective _ hl
          exact key z hz
  choose Ξ hΞ hΞ1 hΞr hΞS hΞE using hΞ
  have hκ (a) := hX.isInside.sum (by linarith) hO a
  have hGκ {s : ℤˣ} {l : Fin 3} {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
      (y : (circleProductRoots α l).Cover) :
      Ξ l s (t, y) = F (p (i (.inl s) ((pantsHalf α hn).neck (t, endInclusion α l y)))) := by
    have h1 := hX.apply_neck_eq hV ht (by linarith) 1 (Sheets.mk s (endInclusion α l y))
    rw [hξ] at h1
    rw [hΞ1 l s t y ht ht1.le]
    have h2 : t - D = -(((1 : ℤˣ) : ℤ) : ℝ) * (2 * T + 2 - t) := by
      push_cast
      rw [hD]
      ring
    exact congrArg F ((congrArg (fun r => q (w (r, Sheets.mk s (endInclusion α l y)))) h2).trans
      (h1.symm.trans (congrArg p (hO.neck_eq (.inl s) t (endInclusion α l y) ht))))
  -- the rest
  have hmk (s : ℤˣ) := isFrameEmbedding_sheetsMk (J := 𝓡 3) (G := Fin 2 → ℤˣ)
    (f := (circleProductRoots α 0).liftFrame (circleProductFrame n u)) (fun _ : ℤˣ => 1) s
  have hDt {t : ℝ} (ht : t ∈ Ioo 0 (2 * D)) : |D - t| < D :=
    abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨Ψ, hΨ, hΨG⟩ := IsCylinderMap.exists_sigma (I := 𝓡 4) (M := Y.toPiece)
    (fun s => (hmk s).isLocalDiffeomorph) (fun s => (hmk s).map_smul)
    ⟨fun x x' h => Sigma.ext (congrArg Sheets.index h) (heq_of_eq (congrArg Sheets.proj h)),
      fun y => ⟨⟨Sheets.index y, Sheets.proj y⟩, rfl⟩⟩ isOpen_Ioo
    (Φ := fun s z => G s 0 (D - z.1, z.2)) (S := Ioo 0 (2 * D)) (fun s => by
      refine (hG s 0).comp_slices isOpen_Ioo (g := fun t => D - t) (contDiff_const.sub contDiff_id)
        (fun t _ => ?_) sub_right_injective.injOn (fun t ht => abs_lt.1 (hDt ht)) (δ := id)
        contMDiff_id (fun y => ?_) injective_id fun _ _ => rfl
      · rw [deriv_const_sub]
        simp
      · rw [mfderiv_id]
        exact bijective_id) fun s s' z z' hz hz' h => (hGG (hDt hz) (hDt hz') h).1
  obtain ⟨ζ, hζ, hζM, hζΨ⟩ := TwistedHalf.exists_isPartOn_neck (L := M 0) (b := 2 * T) (by linarith)
    ((Piece.isPartOn_univ.2 hF.isPart).comp (hκ (.inr 0)).isPartOn (mapsTo_univ _ _)) hΨ
    (fun t y ht htT => (hΨG _ t (Sheets.proj y)).trans (hGK ht htT (Sheets.proj y)).symm)
    (fun x t y hx ht htD h => (hKG (a := .inr 0) (x := x) (hx.trans_lt (by linarith))
      (hDt ⟨by linarith, htD⟩) (h.trans (hΨG _ t (Sheets.proj y)))).1.not_ge hx) (by linarith)
  let U : Opens (M 0).toPiece := ⟨{x | (M 0).neckTime x < 2 * D},
    isOpen_lt (M 0).isNeckTimeFunction.contMDiff.continuous continuous_const⟩
  have hU (g : Fin 2 → ℤˣ) : ∀ x ∈ U, g • x ∈ U := fun x hx =>
    ((M 0).isNeckTimeFunction.smul g x).trans_lt hx
  have hζS : range (fun x : U => ζ x.1) = S 0 := by
    ext v
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rcases lt_or_ge ((M 0).neckTime x) (2 * T) with h1 | h1
      · exact .inr (.inl ⟨x, h1, (hζM x h1).symm⟩)
      · have h2 : 0 < (M 0).neckTime x := by linarith
        obtain ⟨y, hy⟩ := (M 0).isProductEnd.isNeckEnd.exists_eq x h2
        exact .inl ⟨Sheets.index y, (D - (M 0).neckTime x, Sheets.proj y), hDt ⟨h2, hx⟩,
          (hΨG _ _ (Sheets.proj y)).symm.trans ((hζΨ _ y h2 hx).symm.trans (congrArg ζ hy))⟩
    · rintro (⟨s, z, hz, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨l, z, h, -⟩)
      · obtain ⟨h1, h2⟩ := abs_lt.1 hz
        have h3 : 0 < D - z.1 := by linarith
        refine ⟨⟨(M 0).neck (D - z.1, Sheets.mk s z.2), ?_⟩, ?_⟩
        · exact ((M 0).isProductEnd.height (D - z.1, _) h3).trans_lt (by linarith)
        · refine (hζΨ _ _ h3 (by linarith)).trans ((hΨG s _ z.2).trans ?_)
          rw [sub_sub_cancel]
      · exact ⟨⟨x, hx.trans (by linarith)⟩, hζM x hx⟩
      · exact absurd h (Fin.succ_ne_zero l)
  have hM0 : (M 0).toPiece.IsConnected := by
    have := (hL 0).preconnectedSpace
    let f := (hM 0).isPart.isOpenEmbedding.isEmbedding.toHomeomorphOfSurjective (hM 0).surjective
    have := f.symm.surjective.denseRange.preconnectedSpace f.symm.continuous
    exact fun V hV _ hne => hV.eq_univ hne
  have hcover (v : Y.toPiece) : (∃ s x, (pantsHalf α hn).neckTime x < 1 ∧
      F (p (i (.inl s) x)) = v) ∨ ∃ l, v ∈ S l := by
    by_cases hv : v ∈ range F
    · obtain ⟨z, rfl⟩ := hv
      rcases hX.exists_eq_or_coord hV one_pos (by linarith) z with ⟨x, hx, rfl⟩ | ⟨t, y, ht, rfl⟩
      · obtain ⟨⟨a, x⟩, rfl⟩ := hO.bijective.surjective x
        have h1 := (hO.neckTime_eq a x).symm.trans_lt hx
        rcases a with s | l
        · exact .inl ⟨s, x, h1, rfl⟩
        · exact .inr ⟨l, .inr (.inl ⟨x, h1.trans (by linarith), rfl⟩)⟩
      · obtain ⟨⟨l, y'⟩, hy⟩ := bijective_endInclusion.2 (Sheets.proj y)
        exact .inr ⟨l, .inl ⟨Sheets.index y, (t, y'), ht.trans_lt (by linarith),
          congrArg (fun y' => F (q (w (t, Sheets.mk (Sheets.index y) y')))) hy⟩⟩
    · rw [hF.range_eq, notMem_compl_iff] at hv
      obtain ⟨l, -, x, hx, rfl⟩ := mem_iUnion₂.1 hv
      have h1 : x ∉ range (j l.succ) := fun ⟨x', hx'⟩ => by
        obtain ⟨x', rfl⟩ := (hM l.succ).surjective x'
        exact hx ⟨x', hx'⟩
      rw [(hL l.succ).isHoled.range_eq, notMem_compl_iff] at h1
      obtain ⟨x', -, rfl⟩ := h1
      have h2 := (κ l.succ).right_inv (x := φ l.succ x')
        ((hL l.succ).isLine.isProductPart.target_eq ▸ mem_univ _)
      have h3 := (hL l.succ).isLine.isProductPart.height ((κ l.succ).symm (φ l.succ x'))
        (mem_univ _)
      rw [h2] at h3
      exact .inr ⟨l.succ, .inr (.inr ⟨l, _, rfl,
        h3 ▸ ((hL l.succ).abs_time_le x').trans_lt (by linarith), congrArg (e l) h2⟩)⟩
  obtain ⟨ψ, hψ, hψΞ⟩ := exists_isJoinedPants (hn := hn) (r := 2 * T) (Λ := Λ)
    (κ := fun s x => F (p (i (.inl s) x))) (Ξ := fun s l => Ξ l s) (by linarith) (by linarith)
    (fun s => (hκ (.inl s)).comp_of_card_eq_zero rfl hF.isPart hF.carriesField)
    (fun s l => hΞ l s) (fun s l t y ht ht1 => hGκ ht ht1 y) (fun l hl y => by
      obtain ⟨y', h1, h2⟩ := hΞr l hl y
      exact ⟨y', h1, fun t _ => h2 t⟩) (fun s l s' l' t t' y y' ht ht' h => by
      obtain rfl := hS (hΞS l s t y ht).1 (h ▸ (hΞS l' s' t' y' ht').1)
      refine ⟨rfl, ?_⟩
      rintro rfl
      obtain ⟨z, hz, h1⟩ := (hΞS 0 s t y ht).2 rfl
      obtain ⟨z', hz', h2⟩ := (hΞS 0 s' t' y' ht').2 rfl
      exact (hGG hz hz' (h1.trans (h.trans h2.symm))).1)
    (fun s s' l x t y hx ht h => hcore (s := s) hx (h ▸ (hΞS l s' t y ht).1))
    (fun x x' hx hx' h => absurd (hKK (a := .inl 1) (a' := .inl (-1)) (x := x) (x' := x')
      (hx.trans_lt (by linarith)) (hx'.trans_lt (by linarith)) h) (by decide))
    (Z := (M 0).toPiece.restrict U hU) (ζ := fun x => ζ x.1)
    ((M 0).isConnected_restrict hM0 (by linarith) rfl hU) (Piece.isPartOn_iff_isPart_restrict.1 hζ)
    (fun s x hx => hζS ▸ hcore hx) (fun s l t y ht => hζS ▸ ⟨fun h => hS (hΞS l s t y ht).1 h, by
      rintro rfl
      exact (hΞS 0 s t y ht).1⟩) (fun v hv => (hcover v).imp_right fun ⟨l, hl⟩ => by
      have hl0 : l ≠ 0 := by
        rintro rfl
        exact hv (hζS ▸ hl)
      obtain ⟨s, t, y, ht, h1⟩ := hΞE l hl0 v hl
      exact ⟨s, l, t, y, ht, h1⟩)
  refine ⟨Y, F, ψ, Λ, hY, hF.isPart, hψ, fun s l t y ht ht1 => ?_, ?_⟩
  · exact (hψΞ s l t y ⟨ht, by linarith⟩).trans (hΞ1 l s t y ht ht1)
  · obtain ⟨ε, hε⟩ := hF.exists_number
    refine ⟨ε, fun a a' ha haa had => hε a a' ha haa fun P' hP' l _ => disjoint_left.2 ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hP'
    rw [(haa.get (k.2.trans_eq haa.length_eq.symm) k.2).zeros_eq]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h1⟩
    obtain ⟨_, ⟨⟨t, y⟩, ht, rfl⟩, rfl⟩ := had _ (List.get_mem ..) hx
    obtain ⟨x'', h2, rfl, h3⟩ := hF.exists_eq (mem_univ l) (hW l.succ) (by linarith)
      (lt_of_le_of_lt hx' (by linarith)) h1.symm
    obtain ⟨⟨l', y'⟩, hy⟩ := bijective_endInclusion.2 (Sheets.proj y)
    have h4 := (hKG h2 ht (s := Sheets.index y) (y := y') (congrArg F (h3.trans
      (congrArg (fun y' => q (w (t, Sheets.mk (Sheets.index y) y'))) hy.symm)))).1
    exact lt_irrefl _ (((hW l.succ).neckTime_lt_iff x'' h4).1 (lt_of_le_of_lt hx' (by linarith)))

end FurtherProofs.PropertyP
