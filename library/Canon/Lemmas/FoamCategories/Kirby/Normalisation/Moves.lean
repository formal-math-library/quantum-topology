/-
The steps of movies between towers with more degrees.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionMoves
import Canon.Lemmas.FoamCategories.Kirby.Moves.MoveLifts
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Writhe

/-!
# The steps of movies between towers with more degrees

The map of an isotopy, of a birth, saddle or death or of a dot stays such a map when the same
degrees are added to the lowest stages of its two towers.  So do the composites of the maps of the
steps in the movie of an annulus, which are thus the same for all normalisations.

## Main results

* `FoamCat.IsIsotopyMove.headHom`, `FoamCat.IsMorseMove.headHom`, `FoamCat.IsDotMap.headHom`: the
  steps.
* `FoamCat.TangleMarking.IsGeneratorMap.headHom`: **the maps of generators**.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k]

/-- More degrees leave the words as they are. -/
theorem IsHeadShift.flatMap_word {h q : ℤ} {S S₁ : List TowerStage} (H : IsHeadShift h q S S₁)
    (pos l : ℕ) : ((S₁.drop pos).take l).flatMap TowerStage.word =
      ((S.drop pos).take l).flatMap TowerStage.word := by
  obtain ⟨hS, rfl⟩ := H
  obtain ⟨x, R, rfl⟩ := List.exists_cons_of_ne_nil hS
  cases pos <;> cases l <;> rfl

/-- More degrees leave the numbers of strands as they are. -/
theorem IsHeadShift.towerAfter_take {h q : ℤ} {S S₁ : List TowerStage} (H : IsHeadShift h q S S₁)
    (n pos : ℕ) : towerAfter n (S₁.take pos) = towerAfter n (S.take pos) := by
  obtain ⟨hS, rfl⟩ := H
  obtain ⟨x, R, rfl⟩ := List.exists_cons_of_ne_nil hS
  cases pos with
  | zero => rfl
  | succ p => exact towerAfter_addShift n h q x (R.take p)

section Steps

variable {n b pos : ℕ} {h q : ℤ} {S S' S₁ S₁' : List TowerStage} (H : IsHeadShift h q S S₁)
  (H' : IsHeadShift h q S' S₁') {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {hS₁ : towerAfter n S₁ = b} {hS₁' : towerAfter n S₁' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- **Isomorphisms of windows** keep their windows. -/
theorem IsWindowIso.headHom {l l' : ℕ} (hf : IsWindowIso pos l l' f) (hl : 0 < l) (hl' : 0 < l') :
    IsWindowIso pos l l' (FoamCat.headHom H H' (hS₁ := hS₁) (hS₁' := hS₁') f) := by
  obtain ⟨m, c, B, B', hB, hB', G, rfl, rfl, hG, lift⟩ := hf
  rcases Nat.eq_zero_or_pos pos with rfl | hpos
  · have K : IsHeadShift h q B _ := ⟨List.ne_nil_of_length_pos hl, rfl⟩
    have K' : IsHeadShift h q B' _ := ⟨List.ne_nil_of_length_pos hl', rfl⟩
    refine ⟨m, c, _, _, K.towerAfter_eq.trans hB, K'.towerAfter_eq.trans hB', _,
      List.length_modifyHead, List.length_modifyHead, ?_, lift.headHom_zero H H' K K'⟩
    rw [headHom_apply]
    infer_instance
  · exact ⟨m, c, B, B', hB, hB', G, rfl, rfl, hG, lift.headHom H H' hpos⟩

/-- **Isotopies** stay isotopies. -/
theorem IsIsotopyMove.headHom (hf : IsIsotopyMove pos f) :
    IsIsotopyMove pos (FoamCat.headHom H H' (hS₁ := hS₁) (hS₁' := hS₁') f) := by
  obtain ⟨hi, hw⟩ := isIsotopyMove_iff.1 hf
  refine isIsotopyMove_iff.2 ⟨hi.headHom H H' three_pos three_pos, ?_⟩
  unfold AreIsotopic at hw ⊢
  rwa [H.flatMap_word, H'.flatMap_word, H.towerAfter_take]

/-- **Births, saddles and deaths** above the lowest stage stay such. -/
theorem IsMorseMove.headHom {w w' : List PlanarPiece} (hf : IsMorseMove pos w w' f)
    (hpos : 0 < pos) :
    IsMorseMove pos w w' (FoamCat.headHom H H' (hS₁ := hS₁) (hS₁' := hS₁') f) := by
  obtain ⟨pre, post, x, x', e, Ψ, hl, hw, hw', hΨ, L⟩ := hf
  have lift := L.isLift.headHom H H' (hS₁ := hS₁) (hS₁' := hS₁') (hl ▸ hpos)
  obtain ⟨hpost, rfl, rfl, -⟩ := isLocalMove_iff.1 L
  obtain ⟨y, pre, rfl⟩ := List.exists_cons_of_length_pos (hl ▸ hpos)
  obtain ⟨-, rfl⟩ := id H
  obtain ⟨-, rfl⟩ := id H'
  obtain ⟨pre₁, post₁, hpre₁, hpost₁, e₁, e₁', hl₁, hf₁⟩ := lift
  obtain ⟨rfl, rfl⟩ : y.addShift h q :: pre = pre₁ ∧ post = post₁ :=
    cut_unique (B := [x]) e₁ hl₁.symm
  cases pre with
  | nil => exact ⟨[y.addShift h q], post, x, x', e, Ψ, hl, hw, hw', hΨ,
      isLocalMove_iff.2 ⟨hpost, rfl, rfl, hf₁⟩⟩
  | cons z pre => exact ⟨y.addShift h q :: z :: pre, post, x, x', e, Ψ, hl, hw, hw', hΨ,
      isLocalMove_iff.2 ⟨hpost, rfl, rfl, hf₁⟩⟩

/-- **The map of a dot** above the lowest stage stays one. -/
theorem IsDotMap.headHom {p : ℕ} (hf : IsDotMap p pos S S' hS hS' f) (hpos : 0 < pos) :
    IsDotMap p pos S₁ S₁' hS₁ hS₁' (FoamCat.headHom H H' f) := by
  obtain ⟨pre, post, a, t, hp, rfl, rfl, e, -, hl, -⟩ := id hf
  obtain ⟨y, pre, rfl⟩ := List.exists_cons_of_length_pos (hl ▸ hpos)
  obtain ⟨-, rfl⟩ := id H
  obtain ⟨-, rfl⟩ := id H'
  have hy := towerAfter_addShift n h q y pre
  obtain ⟨F, hF⟩ : ∃ F, IsDotMap (k := k) p pos _ _ hS₁ hS₁' F :=
    ⟨_, y.addShift h q :: pre, post, a, t, hy ▸ hp, rfl, rfl, hy ▸ e, hS₁'.trans hS₁.symm, hl, rfl⟩
  obtain ⟨P, R, c, s, m, hP, _, _, _, hl₀, e₀, l⟩ := hf.exists_isLift
  obtain ⟨P₁, R₁, c₁, s₁, m₁, hP₁, _, _, _, hl₁, e₁, l₁⟩ := hF.exists_isLift
  obtain ⟨rfl, e, -⟩ := cut_stage (x := (a, t, [])) e₀ (hl.trans hl₀.symm)
  obtain ⟨rfl, e', -⟩ := cut_stage (pre := y.addShift h q :: pre) (x := (a, t, [])) e₁
    (hl.trans hl₁.symm)
  simp only [Prod.mk.injEq, and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, rfl⟩ := e'
  obtain rfl : m = m₁ := by rw [← hP, ← hP₁, hy]
  obtain rfl : F = FoamCat.headHom H H' f := l₁.eq (l.headHom H H' hpos)
  exact hF

end Steps

section Movies

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {ν ν' : Option (ℤ → ℤ × ℤ)} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} {i : Fin r} {a : ℕ}
  {h q w : ℤ}

/-- The lowest level has no marked points. -/
theorem TangleMarking.point_pos (M : TangleMarking T) (i : Fin r) : 0 < (M.point i).1 := by
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h, levelWord, List.getElem?_map] at hd
  simp at hd

/-- **The stretching of a small circle**, in another normalisation. -/
theorem IsStretching.headHom {δ : ℤ}
    (K : ∀ p, IsHeadShift h q (M.movieTower t m i a δ p ν) (M.movieTower t m i a δ p ν'))
    {hp : ∀ p, towerAfter u.length (M.movieTower t m i a δ p ν) = v.length}
    {φ : ∀ p, towerObj k u.length _ (hp 0) ≅ towerObj k u.length _ (hp p)}
    (hφ : IsStretching (M.path i) hp φ) :
    IsStretching (M.path i) (fun p => (K p).towerAfter_eq.trans (hp p))
      fun p => headHomIso (K 0) (K p) (φ p) :=
  ⟨(congrArg (headHomIso (k := k) (K 0) (K 0)) hφ.1).trans (Iso.ext (headHom_id (K 0))),
    fun p hp => (congrArg (IsIsotopyMove _) (headHom_comp (k := k) (K p) (K 0) (K (p + 1)) _ _)).mp
      ((hφ.2 p hp).headHom (K p) (K (p + 1)))⟩

variable (hw : cableWrithe T.layers m = w) (hw' : cableWrithe T.layers m' = w)
  {hX : towerAfter u.length (M.colourTower t m ν) = v.length}
  {hY : towerAfter u.length (M.colourTower t' m' ν) = v.length}
  {hX' : towerAfter u.length (M.colourTower t m ν') = v.length}
  {hY' : towerAfter u.length (M.colourTower t' m' ν') = v.length}

/-- **The map of an annulus that is born**, in another normalisation. -/
theorem IsAnnulusBirth.headHom {f : towerArrow k u.length (M.colourTower t m ν) hX ⟶
      towerArrow k u.length (M.colourTower t' m' ν) hY}
    (hf : IsAnnulusBirth M t t' m m' i a hX hY f) :
    IsAnnulusBirth M t t' m m' i a hX' hY' (FoamCat.headHom
      (M.isHeadShift_colourTower ν ν' t hw) (M.isHeadShift_colourTower ν ν' t' hw') f) := by
  obtain ⟨ha, ht, hm, h, φ, b, s, ⟨g, hb⟩, hφ, ⟨g', hs⟩, rfl⟩ := hf
  have H := M.isHeadShift_colourTower ν ν' t hw
  have H' := M.isHeadShift_colourTower ν ν' t' hw'
  have K := fun p => M.isHeadShift_movieTower ν ν' t hw i a (-1) p
  have hpos := Nat.mul_pos two_pos (M.point_pos i)
  exact ⟨ha, ht, hm, _, _, FoamCat.headHom H (K 0) b, FoamCat.headHom (K _) H' s,
    ⟨g, hb.headHom H (K 0) hpos⟩, hφ.headHom K, ⟨g', hs.headHom (K _) H' hpos⟩,
    (headHom_comp H (K 0) H' _ _).trans (congrArg (_ ≫ ·) (headHom_comp (K 0) (K _) H' _ _))⟩

/-- **The map of an annulus that dies**, in another normalisation. -/
theorem IsAnnulusDeath.headHom {f : towerArrow k u.length (M.colourTower t' m' ν) hY ⟶
      towerArrow k u.length (M.colourTower t m ν) hX}
    (hf : IsAnnulusDeath M t' t m' m i a hY hX f) :
    IsAnnulusDeath M t' t m' m i a hY' hX' (FoamCat.headHom
      (M.isHeadShift_colourTower ν ν' t' hw') (M.isHeadShift_colourTower ν ν' t hw) f) := by
  obtain ⟨ha, ht, hm, h, φ, s, d, ⟨g, hs⟩, hφ, ⟨g', hd⟩, rfl⟩ := hf
  have H := M.isHeadShift_colourTower ν ν' t hw
  have H' := M.isHeadShift_colourTower ν ν' t' hw'
  have K := fun p => M.isHeadShift_movieTower ν ν' t hw i a 1 p
  have hpos := Nat.mul_pos two_pos (M.point_pos i)
  exact ⟨ha, ht, hm, _, _, FoamCat.headHom H' (K _) s, FoamCat.headHom (K 0) H d,
    ⟨g, hs.headHom H' (K _) hpos⟩, hφ.headHom K, ⟨g', hd.headHom (K 0) H hpos⟩,
    (headHom_comp H' (K _) H _ _).trans (congrArg (_ ≫ ·) (headHom_comp (K _) (K 0) H _ _))⟩

/-- **The map of a generator**, in another normalisation. -/
theorem TangleMarking.IsGeneratorMap.headHom {g : DottedTLGen}
    {f : towerArrow k u.length (M.colourTower t m ν) hX ⟶
      towerArrow k u.length (M.colourTower t' m' ν) hY}
    (hf : M.IsGeneratorMap g t t' m m' i a hX hY f) :
    M.IsGeneratorMap g t t' m m' i a hX' hY' (FoamCat.headHom
      (M.isHeadShift_colourTower ν ν' t hw) (M.isHeadShift_colourTower ν ν' t' hw') f) := by
  rcases g with ⟨⟩ | _ | _
  · exact IsDotMap.headHom _ _ hf (Nat.mul_pos two_pos (M.point_pos i))
  · exact IsAnnulusBirth.headHom hw hw' hf
  · exact IsAnnulusDeath.headHom hw' hw hf

end Movies

end FoamCat

end
