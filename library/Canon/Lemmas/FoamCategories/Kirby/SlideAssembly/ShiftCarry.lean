/-
A shift carried up a tower and absorbed by one of its windows.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.StraightHops
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow

/-!
# Shifts carried into blocks

The lowest stage of a tower gives up a shift, which hops over the stages above it and is absorbed
where some stages, moved by it, are isomorphic to a block.  This carry commutes with the maps of
windows that see neither end: above exactly, below if they pass straight strands, which one stage
does exactly and a free window up to a unit.  Across the block a map is carried to a map of the
window of the block.

## Main definitions

* `FoamCat.IsCarryStep`: a carry, as three lifts.
* `FoamCat.HopsPast`: a map of a window that passes straight strands up to a scalar.
* `FoamCat.IsWindowCarry`: a carry seen in the window of the block.

## Main results

* `FoamCat.exists_isCarryStep`: carries exist and are isomorphisms.
* `FoamCat.IsCarryStep.comm_above`, `FoamCat.IsCarryStep.comm_below`: maps off the block.
* `FoamCat.HopsPast.single`, `FoamCat.exists_hopsPast`: maps that pass straight strands.
* `FoamCat.exists_isWindowCarry`, `FoamCat.IsCarryStep.comm_across`: maps across the block.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

section Step

variable {n n₁ m e b : ℕ} {s s' : TowerStage} {d : ℤ} {L Bk pre post : List TowerStage}
  {hs : towerAfter n [s] = n₁} {hs' : towerAfter n [s', straightStage d d] = n₁}
  {hL : towerAfter m (straightStage d d :: L) = e} {hBk : towerAfter m Bk = e}
  (σ : towerArrow k n [s] hs ⟶ towerArrow k n [s', straightStage d d] hs')
  (ι : towerArrow k m (straightStage d d :: L) hL ⟶ towerArrow k m Bk hBk)
  {S T : List TowerStage} {hS : towerAfter n S = b} {hT : towerAfter n T = b}

/-- **A carry**: the lowest stage gives up a shift, which hops over `pre` and is absorbed. -/
def IsCarryStep (pre post : List TowerStage) (hpre : towerAfter n₁ pre = m)
    (θ : towerArrow k n S hS ⟶ towerArrow k n T hT) : Prop :=
  ∃ (M M' : List TowerStage) (hM : towerAfter n M = b) (hM' : towerAfter n M' = b)
    (f₁ : towerArrow k n S hS ⟶ towerArrow k n M hM)
    (f₂ : towerArrow k n M hM ⟶ towerArrow k n M' hM')
    (f₃ : towerArrow k n M' hM' ⟶ towerArrow k n T hT),
    S = s :: (pre ++ (L ++ post)) ∧ M = s' :: straightStage d d :: (pre ++ (L ++ post)) ∧
      M' = s' :: (pre ++ straightStage d d :: (L ++ post)) ∧ T = s' :: (pre ++ (Bk ++ post)) ∧
      IsLift 0 σ f₁ ∧ IsLift 1 (hopIso n₁ pre hpre d d).hom f₂ ∧
      IsLift (1 + pre.length) ι f₃ ∧ θ = f₁ ≫ f₂ ≫ f₃

variable {σ ι}

/-- The strands above the lowest stage after the split. -/
theorem towerAfter_split (hs' : towerAfter n [s', straightStage d d] = n₁) :
    towerAfter n [s'] = n₁ :=
  hs'

/-- **Carries exist.** -/
theorem exists_isCarryStep [IsIso σ] [IsIso ι] (hpre : towerAfter n₁ pre = m)
    (hpost : towerAfter e post = b) (eS : S = s :: (pre ++ (L ++ post)))
    (eT : T = s' :: (pre ++ (Bk ++ post))) :
    ∃ θ : towerArrow k n S hS ≅ towerArrow k n T hT, IsCarryStep σ ι pre post hpre θ.hom := by
  subst eS eT
  have hs₁ := towerAfter_split hs'
  have hLp : towerAfter m (L ++ post) = b := by
    have hL' : towerAfter m L = e := by rw [← hL, towerAfter_stage_cons m (straightStage d d)]; rfl
    exact towerAfter_window hL' hpost
  have hrest : towerAfter n₁ (pre ++ (L ++ post)) = b := towerAfter_window hpre hLp
  have hM : towerAfter n (s' :: straightStage d d :: (pre ++ (L ++ post))) = b :=
    towerAfter_window hs' hrest
  have hM' : towerAfter n (s' :: (pre ++ straightStage d d :: (L ++ post))) = b :=
    towerAfter_window hs₁ (towerAfter_window hpre (towerAfter_window hL hpost))
  obtain ⟨f₁, h₁⟩ := exists_isLift σ (S := s :: (pre ++ (L ++ post)))
    (S' := s' :: straightStage d d :: (pre ++ (L ++ post))) (hS := hS) (hS' := hM) (pre := [])
    (post := pre ++ (L ++ post)) (by simp) (by simp) rfl hrest
  obtain ⟨f₂, h₂⟩ := exists_isLift (hopIso (k := k) n₁ pre hpre d d).hom
    (S := s' :: straightStage d d :: (pre ++ (L ++ post)))
    (S' := s' :: (pre ++ straightStage d d :: (L ++ post))) (hS := hM) (hS' := hM') (pre := [s'])
    (post := L ++ post) (by simp) (by simp) hs₁ hLp
  obtain ⟨f₃, h₃⟩ := exists_isLift ι (S := s' :: (pre ++ straightStage d d :: (L ++ post)))
    (S' := s' :: (pre ++ (Bk ++ post))) (hS := hM') (hS' := hT) (pre := s' :: pre) (post := post)
    (by simp) (by simp) (towerAfter_window hs₁ hpre) hpost
  have := h₁.isIso
  have := h₂.isIso
  have := h₃.isIso
  exact ⟨asIso (f₁ ≫ f₂ ≫ f₃), _, _, hM, hM', f₁, f₂, f₃, rfl, rfl, rfl, rfl, h₁, h₂,
    by rwa [Nat.add_comm, ← List.length_cons], rfl⟩

variable {hpre : towerAfter n₁ pre = m} {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}

/-- **Maps above the block** commute with carries. -/
theorem IsCarryStep.comm_above (hθ : IsCarryStep σ ι pre post hpre θ) {post' : List TowerStage}
    {S' T' : List TowerStage} {hS' : towerAfter n S' = b} {hT' : towerAfter n T' = b}
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
    (hθ' : IsCarryStep σ ι pre post' hpre θ') {p q : ℕ} {D D' v w : List TowerStage}
    (ev : post = v ++ (D ++ w)) (ev' : post' = v ++ (D' ++ w)) (hv : towerAfter e v = p)
    (hw : towerAfter q w = b) {hD : towerAfter p D = q} {hD' : towerAfter p D' = q}
    {g : towerArrow k p D hD ⟶ towerArrow k p D' hD'}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'}
    (hf : IsLift (1 + pre.length + L.length + v.length) g f)
    (hf' : IsLift (1 + pre.length + Bk.length + v.length) g f') :
    f ≫ θ' = θ ≫ f' := by
  obtain ⟨M, M', hM, hM', f₁, f₂, f₃, rfl, rfl, rfl, rfl, h₁, h₂, h₃, rfl⟩ := hθ
  obtain ⟨N, N', hN, hN', e₁, e₂, e₃, rfl, rfl, rfl, rfl, k₁, k₂, k₃, rfl⟩ := hθ'
  subst ev ev'
  have hs₁ := towerAfter_split hs'
  have hL' : towerAfter m L = e := by rw [← hL, towerAfter_stage_cons m (straightStage d d)]; rfl
  obtain ⟨F, hF⟩ := exists_isLift g
    (S := s' :: straightStage d d :: (pre ++ (L ++ (v ++ (D ++ w)))))
    (S' := s' :: straightStage d d :: (pre ++ (L ++ (v ++ (D' ++ w))))) (hS := hM) (hS' := hN)
    (pre := [s', straightStage d d] ++ (pre ++ (L ++ v))) (post := w) (by simp) (by simp)
    (towerAfter_window hs' (towerAfter_window hpre (towerAfter_window hL' hv))) hw
  obtain ⟨G, hG⟩ := exists_isLift g
    (S := s' :: (pre ++ straightStage d d :: (L ++ (v ++ (D ++ w)))))
    (S' := s' :: (pre ++ straightStage d d :: (L ++ (v ++ (D' ++ w))))) (hS := hM') (hS' := hN')
    (pre := [s'] ++ (pre ++ ((straightStage d d :: L) ++ v))) (post := w) (by simp) (by simp)
    (towerAfter_window hs₁ (towerAfter_window hpre (towerAfter_window hL hv))) hw
  have c₁ : f₁ ≫ F = f ≫ e₁ := h₁.comm_shift hF hf k₁
    (by simp; omega) (by simp; omega)
  have c₂ : f₂ ≫ G = F ≫ e₂ := h₂.comm_shift hG hF k₂
    (by simp; omega) (by simp; omega)
  have c₃ : f₃ ≫ f' = G ≫ e₃ := h₃.comm_shift hf' hG k₃
    (by simp; omega) (by simp; omega)
  rw [← reassoc_of% c₁, ← reassoc_of% c₂, ← c₃]
  simp

end Step

/-! ### Maps that pass straight strands -/

section Hops

variable {n m : ℕ} {W W' : List TowerStage} {hW : towerAfter n W = m} {hW' : towerAfter n W' = m}

/-- A map of a window passes straight strands up to the scalar `a`. -/
def HopsPast (d : ℤ) (a : k) (g : towerArrow k n W hW ⟶ towerArrow k n W' hW') : Prop :=
  extendBelow [straightStage d d] (rfl : towerAfter n [straightStage d d] = n) hW hW'
      (towerAfter_hop W d d hW).1 (towerAfter_hop W' d d hW').1 g ≫ (hopIso n W' hW' d d).hom =
    a • ((hopIso n W hW d d).hom ≫ extendAbove [straightStage d d] hW hW'
      (rfl : towerAfter m [straightStage d d] = m) (towerAfter_hop W d d hW).2
      (towerAfter_hop W' d d hW').2 g)

/-- The hop over one stage is the swap. -/
theorem hopIso_single {X : TowerStage} (hX : towerAfter n [X] = m) (h q : ℤ) :
    (hopIso (k := k) n [X] hX h q).hom = (straightSwapIso hX h q).hom := by
  obtain ⟨f, f', hf, hf', e⟩ := exists_hopIso_cons (k := k) X hX (rfl : towerAfter m [] = m) hX h q
    (towerAfter_swap hX h q).2
  have h₁ := IsLift.id_lift (k := k) (B := [straightStage h q])
    (hB := (rfl : towerAfter m [straightStage h q] = m))
    (hS := (towerAfter_swap hX h q).2) (pre := [X]) (post := []) rfl hX rfl
  have e' : (hopIso (k := k) m [] (rfl : towerAfter m [] = m) h q).hom = 𝟙 _ := by simp [hopIso]
  rw [e'] at hf'
  obtain ⟨F, hF⟩ := exists_isLift (straightSwapIso (k := k) hX h q).hom
    (S := [straightStage h q, X]) (S' := [X, straightStage h q])
    (hS := (towerAfter_swap hX h q).1) (hS' := (towerAfter_swap hX h q).2) (pre := []) (post := [])
    (by simp) (by simp) rfl rfl
  erw [e, hf'.eq h₁, Category.comp_id, hf.eq hF]
  obtain ⟨pre, post, hpre, hpost, eS, eS', hl, rfl⟩ := hF
  obtain rfl : pre = [] := List.length_eq_zero_iff.1 hl
  obtain rfl : post = [] := by simpa using eS
  simp [windowMap, extendBelow_nil, extendAbove_nil_right]

/-- **A map of one stage passes straight strands exactly.** -/
theorem HopsPast.single {X X' : TowerStage} {hX : towerAfter n [X] = m}
    {hX' : towerAfter n [X'] = m} (d : ℤ) (g : towerArrow k n [X] hX ⟶ towerArrow k n [X'] hX') :
    HopsPast d 1 g := by
  rw [HopsPast, hopIso_single, hopIso_single, one_smul]
  exact straightSwapIso_naturality hX hX' d d g

/-- **A nonzero map of a free window passes straight strands up to a unit.** -/
theorem exists_hopsPast {k : Type} [Field k] {hW : towerAfter n W = m}
    {hW' : towerAfter n W' = m}
    (hfree : HasFreeHom (k := k) (towerArrow k n W hW) (towerArrow k n W' hW'))
    {g : towerArrow k n W hW ⟶ towerArrow k n W' hW'} (hg : g ≠ 0) (d : ℤ) :
    ∃ a : kˣ, HopsPast d (a : k) g := by
  obtain ⟨c, hc⟩ := hopIso_eqUpToUnit hW hW' d d (rfl : towerAfter n [straightStage d d] = n)
    (rfl : towerAfter m [straightStage d d] = m) (by obtain ⟨D, hD, -⟩ := hfree; exact ⟨D, hD⟩) hg
  exact ⟨c⁻¹, ((congrArg (((c⁻¹ : kˣ) : k) • ·) hc).trans
    ((smul_smul _ _ _).trans (by rw [Units.inv_mul, one_smul]; rfl))).symm⟩

end Hops

/-- **Lifted hops over two groups of stages** compose. -/
theorem IsLift.hop_append {n₀ n m l b pos : ℕ} {A B S S' S'' : List TowerStage} {h q : ℤ}
    {hS : towerAfter n₀ S = b} {hS' : towerAfter n₀ S' = b} {hS'' : towerAfter n₀ S'' = b}
    {hA : towerAfter n A = l} {hB : towerAfter l B = m} {hAB : towerAfter n (A ++ B) = m}
    {F : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S'' hS''}
    {f : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S' hS'}
    {g : towerArrow k n₀ S' hS' ⟶ towerArrow k n₀ S'' hS''}
    (hF : IsLift pos (hopIso n (A ++ B) hAB h q).hom F)
    (hf : IsLift pos (hopIso n A hA h q).hom f)
    (hg : IsLift (pos + A.length) (hopIso l B hB h q).hom g) : F = f ≫ g := by
  have hM : towerAfter n (A ++ straightStage h q :: B) = m :=
    towerAfter_window hA (towerAfter_hop B h q hB).1
  obtain ⟨a, c, ha, hc, e⟩ := exists_hopIso_append (k := k) hA hB hAB h q hM
  obtain ⟨pre, post, hpre, hpost, eS, eS'', hl, -⟩ := id hF
  obtain ⟨pre₁, post₁, -, -, eS₁, eS', hl₁, -⟩ := id hf
  obtain ⟨rfl, rfl⟩ : pre = pre₁ ∧ B ++ post = post₁ := cut_unique
    (B := straightStage h q :: A) (by simpa [List.append_assoc] using eS.symm.trans eS₁)
    (hl.trans hl₁.symm)
  obtain ⟨X, hX⟩ := exists_isLift a (S := S) (S' := S') (hS := hS) (hS' := hS') eS
    (by simpa [List.append_assoc] using eS') hpre hpost
  obtain ⟨Y, hY⟩ := exists_isLift c (S := S') (S' := S'') (hS := hS') (hS' := hS'')
    (by simpa [List.append_assoc] using eS') eS'' hpre hpost
  rw [hl] at hX hY
  rw [e] at hF
  rw [hF.eq (hX.comp hY), (hX.trans ha).eq hf, (hY.trans hc).eq hg]

section Below

variable {n n₁ m e b : ℕ} {s s' : TowerStage} {d : ℤ} {L Bk post : List TowerStage}
  {hs : towerAfter n [s] = n₁} {hs' : towerAfter n [s', straightStage d d] = n₁}
  {hL : towerAfter m (straightStage d d :: L) = e} {hBk : towerAfter m Bk = e}
  {σ : towerArrow k n [s] hs ⟶ towerArrow k n [s', straightStage d d] hs'}
  {ι : towerArrow k m (straightStage d d :: L) hL ⟶ towerArrow k m Bk hBk}
  {S T S' T' : List TowerStage} {hS : towerAfter n S = b} {hT : towerAfter n T = b}
  {hS' : towerAfter n S' = b} {hT' : towerAfter n T' = b}

/-- **Maps below the block that pass straight strands** commute with carries up to their
scalar. -/
theorem IsCarryStep.comm_below {p q : ℕ} {u v D D' : List TowerStage}
    {hpre : towerAfter n₁ (u ++ (D ++ v)) = m} {hpre' : towerAfter n₁ (u ++ (D' ++ v)) = m}
    {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
    (hθ : IsCarryStep σ ι (u ++ (D ++ v)) post hpre θ)
    (hθ' : IsCarryStep σ ι (u ++ (D' ++ v)) post hpre' θ') (hu : towerAfter n₁ u = p)
    (hv : towerAfter q v = m) {hD : towerAfter p D = q} {hD' : towerAfter p D' = q} {a : k}
    {g : towerArrow k p D hD ⟶ towerArrow k p D' hD'} (ha : HopsPast d a g)
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'} (hf : IsLift (1 + u.length) g f)
    (hf' : IsLift (1 + u.length) g f') (hpost : towerAfter e post = b) :
    f ≫ θ' = a • (θ ≫ f') := by
  obtain ⟨M, M', hM, hM', f₁, f₂, f₃, rfl, rfl, rfl, rfl, h₁, h₂, h₃, rfl⟩ := hθ
  obtain ⟨N, N', hN, hN', e₁, e₂, e₃, rfl, rfl, rfl, rfl, k₁, k₂, k₃, rfl⟩ := hθ'
  have hs₁ := towerAfter_split hs'
  set t := straightStage d d with ht
  have hLp : towerAfter m (L ++ post) = b := by
    have hL' : towerAfter m L = e := by rw [← hL, towerAfter_stage_cons m t]; rfl
    exact towerAfter_window hL' hpost
  have htv : towerAfter q (t :: v) = m := (towerAfter_hop v d d hv).1
  have hDtv : towerAfter p (D ++ t :: v) = m := towerAfter_window hD htv
  have hDtv' : towerAfter p (D' ++ t :: v) = m := towerAfter_window hD' htv
  -- the towers with the strands below and above the window
  let R₁ := fun D : List TowerStage => s' :: (u ++ t :: (D ++ (v ++ (L ++ post))))
  let R₂ := fun D : List TowerStage => s' :: (u ++ (D ++ t :: (v ++ (L ++ post))))
  have hR₁ : ∀ {D : List TowerStage}, towerAfter p D = q → towerAfter n (R₁ D) = b := fun h =>
    towerAfter_window hs₁ (towerAfter_window hu
      (towerAfter_hop _ d d (towerAfter_window h (towerAfter_window hv hLp))).1)
  have hR₂ : ∀ {D : List TowerStage}, towerAfter p D = q → towerAfter n (R₂ D) = b := fun h =>
    towerAfter_window hs₁ (towerAfter_window hu (towerAfter_window h
      (towerAfter_hop _ d d (towerAfter_window hv hLp)).1))
  -- the pieces of the hops
  have pieces : ∀ {D : List TowerStage} (hD : towerAfter p D = q),
      ∃ (a₁ : towerArrow k n (s' :: t :: (u ++ (D ++ v) ++ (L ++ post)))
          (towerAfter_window hs' (towerAfter_window (towerAfter_window hu (towerAfter_window hD hv))
            hLp)) ⟶ towerArrow k n (R₁ D) (hR₁ hD))
        (a₂ : towerArrow k n (R₁ D) (hR₁ hD) ⟶ towerArrow k n (R₂ D) (hR₂ hD))
        (a₃ : towerArrow k n (R₂ D) (hR₂ hD) ⟶
          towerArrow k n (s' :: (u ++ (D ++ v) ++ t :: (L ++ post)))
            (towerAfter_window hs₁ (towerAfter_window (towerAfter_window hu
              (towerAfter_window hD hv)) (towerAfter_hop _ d d hLp).1))),
        IsLift 1 (hopIso n₁ u hu d d).hom a₁ ∧
          IsLift (1 + u.length) (hopIso p D hD d d).hom a₂ ∧
          IsLift (1 + u.length + D.length) (hopIso q v hv d d).hom a₃ := by
    intro D hD
    obtain ⟨a₁, h₁⟩ := exists_isLift (hopIso (k := k) n₁ u hu d d).hom
      (S := s' :: t :: (u ++ (D ++ v) ++ (L ++ post))) (S' := R₁ D) (hS := _) (hS' := hR₁ hD)
      (pre := [s']) (post := D ++ (v ++ (L ++ post))) (by simp [t]) (by simp [R₁, t]) hs₁
      (towerAfter_window hD (towerAfter_window hv hLp))
    obtain ⟨a₂, h₂⟩ := exists_isLift (hopIso (k := k) p D hD d d).hom (S := R₁ D) (S' := R₂ D)
      (hS := hR₁ hD) (hS' := hR₂ hD) (pre := s' :: u) (post := v ++ (L ++ post)) (by simp [R₁, t])
      (by simp [R₂, t]) (towerAfter_window hs₁ hu) (towerAfter_window hv hLp)
    obtain ⟨a₃, h₃⟩ := exists_isLift (hopIso (k := k) q v hv d d).hom (S := R₂ D)
      (S' := s' :: (u ++ (D ++ v) ++ t :: (L ++ post))) (hS := hR₂ hD) (hS' := _)
      (pre := s' :: (u ++ D)) (post := L ++ post) (by simp [R₂, t]) (by simp [t])
      (towerAfter_window hs₁ (towerAfter_window hu hD)) hLp
    refine ⟨a₁, a₂, a₃, h₁, ?_, ?_⟩
    · rwa [List.length_cons, Nat.add_comm] at h₂
    · rwa [List.length_cons, List.length_append, Nat.add_comm (u.length + _), ← Nat.add_assoc]
        at h₃
  obtain ⟨a₁, a₂, a₃, l₁, l₂, l₃⟩ := pieces hD
  obtain ⟨b₁, b₂, b₃, m₁, m₂, m₃⟩ := pieces hD'
  obtain ⟨x, hx⟩ := exists_isLift (hopIso (k := k) p (D ++ v) (towerAfter_window hD hv) d d).hom
    (S := R₁ D) (S' := s' :: (u ++ (D ++ v) ++ t :: (L ++ post))) (hS := hR₁ hD) (hS' := hM')
    (pre := s' :: u) (post := L ++ post) (by simp [R₁, t]) (by simp [t]) (towerAfter_window hs₁ hu)
    hLp
  obtain ⟨y, hy⟩ := exists_isLift (hopIso (k := k) p (D' ++ v) (towerAfter_window hD' hv) d d).hom
    (S := R₁ D') (S' := s' :: (u ++ (D' ++ v) ++ t :: (L ++ post))) (hS := hR₁ hD') (hS' := hN')
    (pre := s' :: u) (post := L ++ post) (by simp [R₁, t]) (by simp [t]) (towerAfter_window hs₁ hu)
    hLp
  rw [List.length_cons, Nat.add_comm u.length 1] at hx hy
  obtain rfl : f₂ = a₁ ≫ x := h₂.hop_append l₁ hx
  obtain rfl : e₂ = b₁ ≫ y := k₂.hop_append m₁ hy
  obtain rfl : x = a₂ ≫ a₃ := hx.hop_append l₂ l₃
  obtain rfl : y = b₂ ≫ b₃ := hy.hop_append m₂ m₃
  -- the map at the intermediate places
  obtain ⟨F₁, hF₁⟩ := exists_isLift g (S := s' :: t :: (u ++ (D ++ v) ++ (L ++ post)))
    (S' := s' :: t :: (u ++ (D' ++ v) ++ (L ++ post))) (hS := hM) (hS' := hN)
    (pre := [s', t] ++ u) (post := v ++ (L ++ post)) (by simp) (by simp) (towerAfter_window hs' hu)
    (towerAfter_window hv hLp)
  obtain ⟨F₂, hF₂⟩ := exists_isLift (extendBelow [t] (rfl : towerAfter p [t] = p) hD hD'
      (towerAfter_hop D d d hD).1 (towerAfter_hop D' d d hD').1 g)
    (S := R₁ D) (S' := R₁ D') (hS := hR₁ hD) (hS' := hR₁ hD')
    (pre := s' :: u) (post := v ++ (L ++ post)) (by simp [R₁, t]) (by simp [R₁, t])
    (towerAfter_window hs₁ hu) (towerAfter_window hv hLp)
  obtain ⟨F₃, hF₃⟩ := exists_isLift (extendAbove [t] hD hD' (rfl : towerAfter q [t] = q)
      (towerAfter_hop D d d hD).2 (towerAfter_hop D' d d hD').2 g)
    (S := R₂ D) (S' := R₂ D') (hS := hR₂ hD) (hS' := hR₂ hD')
    (pre := s' :: u) (post := v ++ (L ++ post)) (by simp [R₂, t]) (by simp [R₂, t])
    (towerAfter_window hs₁ hu) (towerAfter_window hv hLp)
  obtain ⟨F₄, hF₄⟩ := exists_isLift g (S := s' :: (u ++ (D ++ v) ++ t :: (L ++ post)))
    (S' := s' :: (u ++ (D' ++ v) ++ t :: (L ++ post))) (hS := hM') (hS' := hN')
    (pre := s' :: u) (post := v ++ t :: (L ++ post)) (by simp) (by simp)
    (towerAfter_window hs₁ hu) (towerAfter_window hv (towerAfter_hop _ d d hLp).1)
  have i₂ := hF₂.of_extendBelow (g := g) (rfl : towerAfter p [t] = p) rfl rfl (by simp)
  have i₃ := hF₃.of_extendAbove (g := g) (rfl : towerAfter q [t] = q) rfl rfl (by simp)
  simp only [List.length_cons, List.length_append, List.length_nil] at hF₁ hF₂ hF₃ hF₄ i₂ i₃
  rw [Nat.add_comm u.length 1] at hF₄ i₃
  have c₁ : f₁ ≫ F₁ = f ≫ e₁ := h₁.comm_shift hF₁ hf k₁ (by simp; omega) (by simp)
  have c₂ : a₁ ≫ F₂ = F₁ ≫ b₁ :=
    l₁.comm_shift i₂ hF₁ m₁ (by simp; omega) (by simp; omega)
  have c₃ : F₂ ≫ b₂ = a • (a₂ ≫ F₃) := by
    rw [Nat.add_comm u.length 1] at hF₂ hF₃
    exact (hF₂.comp m₂).eq (ha ▸ (l₂.comp hF₃).smul a)
  have c₄ : F₃ ≫ b₃ = a₃ ≫ F₄ :=
    i₃.comm_shift m₃ l₃ hF₄ (by omega) (by omega)
  have c₅ : F₄ ≫ e₃ = f₃ ≫ f' :=
    hF₄.comm_shift k₃ h₃ hf' (by simp; omega) (by simp; omega)
  simp only [Category.assoc]
  rw [← reassoc_of% c₁, ← reassoc_of% c₂, reassoc_of% c₃]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [reassoc_of% c₄, c₅]

end Below

section Across

variable {n n₁ m m' e e' p q b : ℕ} {s s' : TowerStage} {d : ℤ}
  {L Bk X Y L' Bk' X' Y' : List TowerStage}
  {hs : towerAfter n [s] = n₁} {hs' : towerAfter n [s', straightStage d d] = n₁}
  {hL : towerAfter m (straightStage d d :: L) = e} {hBk : towerAfter m Bk = e}
  {hL' : towerAfter m' (straightStage d d :: L') = e'} {hBk' : towerAfter m' Bk' = e'}
  {σ : towerArrow k n [s] hs ⟶ towerArrow k n [s', straightStage d d] hs'}
  {ι : towerArrow k m (straightStage d d :: L) hL ⟶ towerArrow k m Bk hBk}
  {ι' : towerArrow k m' (straightStage d d :: L') hL' ⟶ towerArrow k m' Bk' hBk'}
  {hD : towerAfter p (X ++ (L ++ Y)) = q} {hE : towerAfter p (X ++ (Bk ++ Y)) = q}
  {hD' : towerAfter p (X' ++ (L' ++ Y')) = q} {hE' : towerAfter p (X' ++ (Bk' ++ Y')) = q}

/-- **The carry seen in a window**: the shift hops over `X` and is absorbed below `Y`. -/
def IsWindowCarry (hX : towerAfter p X = m)
    (ι : towerArrow k m (straightStage d d :: L) hL ⟶ towerArrow k m Bk hBk)
    (κ : towerArrow k p (straightStage d d :: (X ++ (L ++ Y))) (towerAfter_hop _ d d hD).1 ⟶
      towerArrow k p (X ++ (Bk ++ Y)) hE) : Prop :=
  ∃ (hM : towerAfter p (X ++ straightStage d d :: (L ++ Y)) = q)
    (a : towerArrow k p (straightStage d d :: (X ++ (L ++ Y))) (towerAfter_hop _ d d hD).1 ⟶
      towerArrow k p (X ++ straightStage d d :: (L ++ Y)) hM)
    (c : towerArrow k p (X ++ straightStage d d :: (L ++ Y)) hM ⟶
      towerArrow k p (X ++ (Bk ++ Y)) hE),
    IsLift 0 (hopIso p X hX d d).hom a ∧ IsLift X.length ι c ∧ κ = a ≫ c

/-- **Carries exist in windows.** -/
theorem exists_isWindowCarry [IsIso ι] (hX : towerAfter p X = m) (hY : towerAfter e Y = q) :
    ∃ κ : towerArrow k p (straightStage d d :: (X ++ (L ++ Y))) (towerAfter_hop _ d d hD).1 ≅
      towerArrow k p (X ++ (Bk ++ Y)) hE, IsWindowCarry (hD := hD) hX ι κ.hom := by
  have hL₀ : towerAfter m L = e := by rw [← hL, towerAfter_stage_cons m (straightStage d d)]; rfl
  have hM : towerAfter p (X ++ straightStage d d :: (L ++ Y)) = q :=
    towerAfter_window hX (towerAfter_window hL hY)
  obtain ⟨a, ha⟩ := exists_isLift (hopIso (k := k) p X hX d d).hom
    (S := straightStage d d :: (X ++ (L ++ Y))) (S' := X ++ straightStage d d :: (L ++ Y))
    (hS := (towerAfter_hop _ d d hD).1) (hS' := hM) (pre := []) (post := L ++ Y) (by simp)
    (by simp) rfl (towerAfter_window hL₀ hY)
  obtain ⟨c, hc⟩ := exists_isLift ι (S := X ++ straightStage d d :: (L ++ Y))
    (S' := X ++ (Bk ++ Y)) (hS := hM) (hS' := hE) (pre := X) (post := Y) (by simp) rfl hX hY
  have := ha.isIso
  have := hc.isIso
  exact ⟨asIso (a ≫ c), hM, a, c, ha, hc, rfl⟩

variable {S T S' T' u post : List TowerStage} {hS : towerAfter n S = b} {hT : towerAfter n T = b}
  {hS' : towerAfter n S' = b} {hT' : towerAfter n T' = b}

/-- **Maps across the block** are carried by the carries of their windows. -/
theorem IsCarryStep.comm_across {hpre : towerAfter n₁ (u ++ X) = m}
    {hpre' : towerAfter n₁ (u ++ X') = m'}
    {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
    (hθ : IsCarryStep σ ι (u ++ X) (Y ++ post) hpre θ)
    (hθ' : IsCarryStep σ ι' (u ++ X') (Y' ++ post) hpre' θ') (hu : towerAfter n₁ u = p)
    (hpost : towerAfter q post = b) {hX : towerAfter p X = m} {hX' : towerAfter p X' = m'}
    {κ : towerArrow k p (straightStage d d :: (X ++ (L ++ Y))) (towerAfter_hop _ d d hD).1 ⟶
      towerArrow k p (X ++ (Bk ++ Y)) hE}
    {κ' : towerArrow k p (straightStage d d :: (X' ++ (L' ++ Y'))) (towerAfter_hop _ d d hD').1 ⟶
      towerArrow k p (X' ++ (Bk' ++ Y')) hE'}
    (hκ : IsWindowCarry (hD := hD) hX ι κ) (hκ' : IsWindowCarry (hD := hD') hX' ι' κ')
    {g : towerArrow k p (X ++ (L ++ Y)) hD ⟶ towerArrow k p (X' ++ (L' ++ Y')) hD'}
    {g' : towerArrow k p (X ++ (Bk ++ Y)) hE ⟶ towerArrow k p (X' ++ (Bk' ++ Y')) hE'}
    (hg : κ ≫ g' = extendBelow [straightStage d d]
      (rfl : towerAfter p [straightStage d d] = p) hD hD' (towerAfter_hop _ d d hD).1
      (towerAfter_hop _ d d hD').1 g ≫ κ')
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'} (hf : IsLift (1 + u.length) g f)
    (hf' : IsLift (1 + u.length) g' f') : f ≫ θ' = θ ≫ f' := by
  obtain ⟨M, M', hM, hM', f₁, f₂, f₃, rfl, rfl, rfl, rfl, h₁, h₂, h₃, rfl⟩ := hθ
  obtain ⟨N, N', hN, hN', e₁, e₂, e₃, rfl, rfl, rfl, rfl, k₁, k₂, k₃, rfl⟩ := hθ'
  have hs₁ := towerAfter_split hs'
  set t := straightStage d d with ht
  let R := fun D : List TowerStage => s' :: (u ++ t :: (D ++ post))
  have hR : ∀ {D : List TowerStage}, towerAfter p D = q → towerAfter n (R D) = b := fun h =>
    towerAfter_window hs₁ (towerAfter_window hu
      (towerAfter_hop _ d d (towerAfter_window h hpost)).1)
  obtain ⟨a₁, l₁⟩ := exists_isLift (hopIso (k := k) n₁ u hu d d).hom
    (S := s' :: t :: (u ++ X ++ (L ++ (Y ++ post)))) (S' := R (X ++ (L ++ Y))) (hS := hM)
    (hS' := hR hD) (pre := [s']) (post := X ++ (L ++ (Y ++ post))) (by simp [t]) (by simp [R, t])
    hs₁ (by simpa using towerAfter_window hD hpost)
  obtain ⟨b₁, m₁⟩ := exists_isLift (hopIso (k := k) n₁ u hu d d).hom
    (S := s' :: t :: (u ++ X' ++ (L' ++ (Y' ++ post)))) (S' := R (X' ++ (L' ++ Y'))) (hS := hN)
    (hS' := hR hD') (pre := [s']) (post := X' ++ (L' ++ (Y' ++ post))) (by simp [t])
    (by simp [R, t]) hs₁ (by simpa using towerAfter_window hD' hpost)
  obtain ⟨hW, a, c, ha, hc, rfl⟩ := hκ
  obtain ⟨hW', a', c', ha', hc', rfl⟩ := hκ'
  obtain ⟨A, hA⟩ := exists_isLift a (S := R (X ++ (L ++ Y)))
    (S' := s' :: (u ++ X ++ t :: (L ++ (Y ++ post)))) (hS := hR hD) (hS' := hM') (pre := s' :: u)
    (post := post) (by simp [R, t]) (by simp [t]) (towerAfter_window hs₁ hu) hpost
  obtain ⟨C, hC⟩ := exists_isLift c (S := s' :: (u ++ X ++ t :: (L ++ (Y ++ post))))
    (S' := s' :: (u ++ X ++ (Bk ++ (Y ++ post)))) (hS := hM') (hS' := hT) (pre := s' :: u)
    (post := post) (by simp [t]) (by simp) (towerAfter_window hs₁ hu) hpost
  obtain ⟨A', hA'⟩ := exists_isLift a' (S := R (X' ++ (L' ++ Y')))
    (S' := s' :: (u ++ X' ++ t :: (L' ++ (Y' ++ post)))) (hS := hR hD') (hS' := hN')
    (pre := s' :: u) (post := post) (by simp [R, t]) (by simp [t]) (towerAfter_window hs₁ hu) hpost
  obtain ⟨C', hC'⟩ := exists_isLift c' (S := s' :: (u ++ X' ++ t :: (L' ++ (Y' ++ post))))
    (S' := s' :: (u ++ X' ++ (Bk' ++ (Y' ++ post)))) (hS := hN') (hS' := hT') (pre := s' :: u)
    (post := post) (by simp [t]) (by simp) (towerAfter_window hs₁ hu) hpost
  rw [List.length_cons, Nat.add_comm u.length 1] at hA hC hA' hC'
  have x : IsLift (1 + u.length) (hopIso p X hX d d).hom A := by simpa using hA.trans ha
  have y : IsLift (1 + u.length) (hopIso p X' hX' d d).hom A' := by simpa using hA'.trans ha'
  obtain rfl : f₂ = a₁ ≫ A := h₂.hop_append l₁ x
  obtain rfl : e₂ = b₁ ≫ A' := k₂.hop_append m₁ y
  obtain rfl : f₃ = C := h₃.eq (by simpa [Nat.add_assoc] using hC.trans hc)
  obtain rfl : e₃ = C' := k₃.eq (by simpa [Nat.add_assoc] using hC'.trans hc')
  obtain ⟨F₁, hF₁⟩ := exists_isLift g (S := s' :: t :: (u ++ X ++ (L ++ (Y ++ post))))
    (S' := s' :: t :: (u ++ X' ++ (L' ++ (Y' ++ post)))) (hS := hM) (hS' := hN)
    (pre := [s', t] ++ u) (post := post) (by simp) (by simp) (towerAfter_window hs' hu) hpost
  obtain ⟨F₂, hF₂⟩ := exists_isLift (extendBelow [t] (rfl : towerAfter p [t] = p) hD hD'
      (towerAfter_hop _ d d hD).1 (towerAfter_hop _ d d hD').1 g)
    (S := R (X ++ (L ++ Y))) (S' := R (X' ++ (L' ++ Y'))) (hS := hR hD) (hS' := hR hD')
    (pre := s' :: u) (post := post) (by simp [R, t]) (by simp [R, t]) (towerAfter_window hs₁ hu)
    hpost
  have i₂ := hF₂.of_extendBelow (g := g) (rfl : towerAfter p [t] = p) rfl rfl (by simp)
  simp only [List.length_cons, List.length_append, List.length_nil] at hF₁ hF₂ i₂
  rw [Nat.add_comm u.length 1] at hF₂
  have c₁ : f₁ ≫ F₁ = f ≫ e₁ := h₁.comm_shift hF₁ hf k₁ (by simp; omega) (by simp)
  have c₂ : a₁ ≫ F₂ = F₁ ≫ b₁ := l₁.comm_shift i₂ hF₁ m₁ (by simp; omega) (by simp; omega)
  have c₃ : (A ≫ f₃) ≫ f' = F₂ ≫ A' ≫ e₃ :=
    ((hA.comp hC).comp hf').eq (hg ▸ hF₂.comp (hA'.comp hC'))
  simp only [Category.assoc] at c₃ ⊢
  rw [← reassoc_of% c₁, ← reassoc_of% c₂, c₃]

end Across

end FoamCat

end
