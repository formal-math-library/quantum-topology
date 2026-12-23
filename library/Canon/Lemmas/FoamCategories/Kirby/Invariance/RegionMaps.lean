/-
The isomorphism of two towers around a region, for towers given as lists of stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.BlockSquares
import Canon.Lemmas.FoamCategories.Kirby.Invariance.PassWindows

/-!
# Region maps

Two lists of stages that are straight strands at the bottom, common stages, middle parts and common
stages above have one distinguished isomorphism, as soon as the middle parts on straight strands
are isomorphic.  It only depends on the lists and the lengths of the parts, and local moves below,
above and across the middle commute with it up to units, dots exactly.

## Main definitions

* `FoamCat.IsRegionMap`: the isomorphism.

## Main results

* `FoamCat.exists_isRegionMap`, `FoamCat.IsRegionMap.unique`: it exists and is one map.
* `FoamCat.IsRegionMap.eqUpToUnit_below`, `FoamCat.IsRegionMap.comm_above`,
  `FoamCat.IsRegionMap.eqUpToUnit_across`: the squares of moves.
* `FoamCat.IsRegionMap.comm_below_single`: a change of one stage passes exactly.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b lo d d' : ℕ}

/-- **The isomorphism of two towers around a region**: `lo` common stages above the straight
strands at the bottom, then middle parts of `d` and `d'` stages, with a chosen isomorphism. -/
def IsRegionMap (lo d d' : ℕ) {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} (E : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (h s h' s' : ℤ) (pre mid mid' post : List TowerStage) (m c : ℕ) (hpre : towerAfter n pre = m)
    (hmid : towerAfter m (straightStage h s :: mid) = c)
    (hmid' : towerAfter m (straightStage h' s' :: mid') = c)
    (hne : Nonempty (towerArrow k m (straightStage h s :: mid) hmid ≅
      towerArrow k m (straightStage h' s' :: mid') hmid'))
    (eS : S = straightStage h s :: (pre ++ (mid ++ post)))
    (eS' : S' = straightStage h' s' :: (pre ++ (mid' ++ post)))
    (E₀ : towerArrow k n _ (eS ▸ hS) ⟶ towerArrow k n _ (eS' ▸ hS')),
    pre.length = lo ∧ mid.length = d ∧ mid'.length = d' ∧ IsRegionConj hpre hne.some E₀ ∧
      E = eqToHom (towerArrow_congr eS hS _) ≫ E₀ ≫ eqToHom (towerArrow_congr eS'.symm _ hS')

/-- The isomorphism of a region is determined. -/
theorem IsRegionConj.unique {m c : ℕ} {pre mid mid' post : List TowerStage} {h s h' s' : ℤ}
    {hpre : towerAfter n pre = m} {hmid : towerAfter m (straightStage h s :: mid) = c}
    {hmid' : towerAfter m (straightStage h' s' :: mid') = c}
    {i : towerArrow k m (straightStage h s :: mid) hmid ≅
      towerArrow k m (straightStage h' s' :: mid') hmid'}
    {hS : towerAfter n (straightStage h s :: (pre ++ (mid ++ post))) = b}
    {hS' : towerAfter n (straightStage h' s' :: (pre ++ (mid' ++ post))) = b}
    {E E₁ : towerArrow k n _ hS ⟶ towerArrow k n _ hS'}
    (hE : IsRegionConj hpre i E) (hE₁ : IsRegionConj hpre i E₁) : E = E₁ := by
  obtain ⟨_, _, a, j, a', ha, hj, ha', e⟩ := hE
  obtain ⟨_, _, a₁, j₁, a₁', ha₁, hj₁, ha₁', e₁⟩ := hE₁
  rw [ha₁.eq ha, hj₁.eq hj, ha₁'.eq ha'] at e₁
  have := ha'.isIso
  exact (cancel_mono a').1 (e.trans e₁.symm)

/-- The parts of a list are found from their lengths. -/
theorem cut_parts {x x' : TowerStage} {pre pre₁ mid mid₁ post post₁ : List TowerStage}
    (e : x :: (pre ++ (mid ++ post)) = x' :: (pre₁ ++ (mid₁ ++ post₁)))
    (hp : pre.length = pre₁.length) (hm : mid.length = mid₁.length) :
    x = x' ∧ pre = pre₁ ∧ mid = mid₁ ∧ post = post₁ := by
  obtain ⟨e₁, e₂⟩ := List.cons.inj e
  obtain ⟨rfl, e₃⟩ := List.append_inj e₂ hp
  obtain ⟨rfl, rfl⟩ := List.append_inj e₃ hm
  exact ⟨e₁, rfl, rfl, rfl⟩

namespace IsRegionMap

variable {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {E : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- **A region map is determined** by the towers and the lengths. -/
theorem unique (hE : IsRegionMap lo d d' E) {E₁ : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hE₁ : IsRegionMap lo d d' E₁) : E = E₁ := by
  obtain ⟨h, s, h', s', pre, mid, mid', post, m, c, hpre, hmid, hmid', hne, rfl, rfl, E₀, rfl, rfl,
    rfl, hE, rfl⟩ := hE
  obtain ⟨g, t, g', t', pre₁, mid₁, mid₁', post₁, m₁, c₁, hpre₁, hmid₁, hmid₁', hne₁, eS, eS', E₂,
    h₁, h₂, h₃, hE₁, rfl⟩ := hE₁
  obtain ⟨e₁, rfl, rfl, rfl⟩ := cut_parts eS h₁.symm h₂.symm
  obtain ⟨e₂, -, rfl, -⟩ := cut_parts eS' rfl h₃.symm
  simp only [straightStage, Prod.mk.injEq] at e₁ e₂
  obtain ⟨rfl, rfl, -⟩ := e₁
  obtain ⟨rfl, rfl, -⟩ := e₂
  obtain rfl : m = m₁ := hpre.symm.trans hpre₁
  obtain rfl : c = c₁ := hmid.symm.trans hmid₁
  rw [IsRegionConj.unique hE hE₁]

end IsRegionMap

/-- **Region maps exist.** -/
theorem exists_isRegionMap {h s h' s' : ℤ} {pre mid mid' post : List TowerStage} {m c : ℕ}
    (hpre : towerAfter n pre = m) (hmid : towerAfter m (straightStage h s :: mid) = c)
    (hmid' : towerAfter m (straightStage h' s' :: mid') = c)
    (hne : Nonempty (towerArrow k m (straightStage h s :: mid) hmid ≅
      towerArrow k m (straightStage h' s' :: mid') hmid'))
    {S S' : List TowerStage} (eS : S = straightStage h s :: (pre ++ (mid ++ post)))
    (eS' : S' = straightStage h' s' :: (pre ++ (mid' ++ post)))
    (hS : towerAfter n S = b) (hS' : towerAfter n S' = b) :
    ∃ E : towerArrow k n S hS ≅ towerArrow k n S' hS',
      IsRegionMap pre.length mid.length mid'.length E.hom := by
  subst eS eS'
  obtain ⟨E, hiso, hE⟩ := exists_isRegionConj (k := k) (hpre := hpre) hne.some hS hS'
  exact ⟨asIso E, h, s, h', s', pre, mid, mid', post, m, c, hpre, hmid, hmid', hne, rfl, rfl, E,
    rfl, rfl, rfl, hE, by simp⟩

/-- Maps between windows on straight strands are multiples of one when those between the windows
are, and conversely. -/
theorem spanned_extendBelow {W W₂ : List TowerStage} {l e : ℕ} (h s : ℤ)
    (hl : towerAfter l [straightStage h s] = l) (hW : towerAfter l W = e)
    (hW₂ : towerAfter l W₂ = e) (hB : towerAfter l (straightStage h s :: W) = e)
    (hB₂ : towerAfter l (straightStage h s :: W₂) = e) :
    (∃ D : towerArrow k l _ hB ⟶ towerArrow k l _ hB₂, ∀ u, ∃ a : k, u = a • D) ↔
      ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ u, ∃ a : k, u = a • D := by
  have hbij := extendBelow_straight_bijective (k := k) h s hl hW hW₂ hB hB₂
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨D₀, rfl⟩ := hbij.2 D
    refine ⟨D₀, fun u => ?_⟩
    obtain ⟨a, ha⟩ := hD (extendBelow [straightStage h s] hl hW hW₂ hB hB₂ u)
    exact ⟨a, hbij.1 (by simpa [extendBelow_smul] using ha)⟩
  · rintro ⟨D, hD⟩
    refine ⟨extendBelow [straightStage h s] hl hW hW₂ hB hB₂ D, fun u => ?_⟩
    obtain ⟨u₀, rfl⟩ := hbij.2 u
    obtain ⟨a, rfl⟩ := hD u₀
    exact ⟨a, extendBelow_smul _ _ _ _ _ _ _ _⟩

/-- A change of one window only changes the list there. -/
theorem cut_below {x x₂ : TowerStage} {pre pre₂ rest rest₂ P W W₂ R : List TowerStage}
    (e : x :: (pre ++ rest) = P ++ (W ++ R)) (e₂ : x₂ :: (pre₂ ++ rest₂) = P ++ (W₂ ++ R))
    (hl : W.length = W₂.length) (hp : pre.length = pre₂.length) (h₁ : 1 ≤ P.length)
    (h₂ : P.length + W.length ≤ pre.length + 1) :
    ∃ A B, P = x :: A ∧ pre = A ++ W ++ B ∧ pre₂ = A ++ W₂ ++ B ∧ x₂ = x ∧ rest₂ = rest := by
  obtain ⟨y, A, rfl⟩ := List.exists_cons_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁)
  rw [List.cons_append, List.cons.injEq] at e e₂
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, e₂⟩ := e₂
  simp only [List.length_cons] at h₂
  rw [← List.append_assoc] at e e₂
  rcases List.append_eq_append_iff.1 e with ⟨B, hB, hrest⟩ | ⟨B, rfl, rfl⟩
  · have := congrArg List.length hB
    simp only [List.length_append] at this
    obtain rfl : B = [] := List.length_eq_zero_iff.1 (by omega)
    simp only [List.append_nil] at hB
    simp only [List.nil_append] at hrest
    obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (by rw [← hp, ← congrArg List.length hB]; simp [hl])
    exact ⟨A, [], rfl, by simp [hB], by simp, rfl, hrest.symm⟩
  · rw [← List.append_assoc] at e₂
    obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (by rw [← hp]; simp [hl])
    exact ⟨A, B, rfl, rfl, rfl, rfl, rfl⟩

namespace IsRegionMap

variable {S S' S₂ S₂' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {hS₂ : towerAfter n S₂ = b} {hS₂' : towerAfter n S₂' = b}
  {E : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {E₂ : towerArrow k n S₂ hS₂ ⟶ towerArrow k n S₂' hS₂'}
  {f : towerArrow k n S hS ⟶ towerArrow k n S₂ hS₂}
  {f' : towerArrow k n S' hS' ⟶ towerArrow k n S₂' hS₂'}
  {pos : ℕ} {e l : ℕ} {W W₂ : List TowerStage} {hW : towerAfter l W = e}
  {hW₂ : towerAfter l W₂ = e} {g : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂}

/-- **A change below the middle passes as its window passes straight strands.** -/
theorem smul_below (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂)
    (hf : IsLift pos g f) (hf' : IsLift pos g f') (h₁ : 1 ≤ pos) (h₂ : pos + W.length ≤ lo + 1)
    (hlen : W.length = W₂.length) (R : k → Prop)
    (hR : ∀ r r', R r → R r' → r' ≠ 0 → R (r / r'))
    (hsq : ∀ (h s : ℤ) (hl : towerAfter l [straightStage h s] = l)
      (he : towerAfter e [straightStage h s] = e), ∃ r : k, r ≠ 0 ∧ R r ∧
        extendBelow [straightStage h s] hl hW hW₂ (towerAfter_hop W h s hW).1
            (towerAfter_hop W₂ h s hW₂).1 g ≫ (hopIso l W₂ hW₂ h s).hom =
          r • ((hopIso l W hW h s).hom ≫ extendAbove [straightStage h s] hW hW₂ he
            (towerAfter_hop W h s hW).2 (towerAfter_hop W₂ h s hW₂).2 g)) :
    ∃ r : k, r ≠ 0 ∧ R r ∧ f ≫ E₂ = r • (E ≫ f') := by
  obtain ⟨h, s, h', s', pre, mid, mid', post, m, c, hpre, hmid, hmid', hne, rfl, rfl, E₀, hlo, hd,
    hd', hE, rfl⟩ := hE
  obtain ⟨g₂, t₂, g₂', t₂', pre₂, mid₂, mid₂', post₂, m₂, c₂, hpre₂, hmid₂, hmid₂', hne₂, rfl, rfl,
    E₁, hlo₂, hd₂, hd₂', hE₂, rfl⟩ := hE₂
  obtain ⟨P, Q, hP, hQ, eS, eS₂, hl, -⟩ := id hf
  obtain ⟨P', Q', hP', hQ', eS', eS₂', hl', -⟩ := id hf'
  obtain ⟨A, B, rfl, rfl, rfl, e₁, e₃⟩ := cut_below eS eS₂ hlen (hlo.trans hlo₂.symm)
    (by omega) (by omega)
  obtain ⟨A', B', rfl, -, -, e₂, e₄⟩ := cut_below eS' eS₂' hlen (hlo.trans hlo₂.symm)
    (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := List.append_inj e₃ (hd₂.trans hd.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₄ (hd₂'.trans hd'.symm)
  simp only [straightStage, Prod.mk.injEq] at e₁ e₂
  obtain ⟨rfl, rfl, -⟩ := e₁
  obtain ⟨rfl, rfl, -⟩ := e₂
  have hA : towerAfter n A = l := by
    rw [towerAfter_stage_cons] at hP
    exact hP
  have hB : towerAfter e B = m := by
    rw [towerAfter_append, towerAfter_window hA hW] at hpre
    exact hpre
  obtain rfl : m = m₂ := by
    rw [← hpre₂, towerAfter_append, towerAfter_window hA hW₂, hB]
  obtain rfl : c = c₂ := hmid.symm.trans hmid₂
  simp only [List.length_cons] at hl
  obtain ⟨r, hr₀, hRr, hr⟩ := hsq g₂ t₂ rfl rfl
  obtain ⟨r', hr₀', hRr', hr'⟩ := hsq g₂' t₂' rfl rfl
  refine ⟨r / r', div_ne_zero hr₀ hr₀', hR r r' hRr hRr' hr₀', ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact IsRegionConj.comm_lower hE hE₂ rfl rfl hA hB hlen hr₀' hr hr' (hl ▸ hf) (hl ▸ hf')

/-- **A nonzero map that spans those of its window passes below the middle up to a unit.** -/
theorem eqUpToUnit_below (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂)
    (hf : IsLift pos g f) (hf' : IsLift pos g f') (h₁ : 1 ≤ pos) (h₂ : pos + W.length ≤ lo + 1)
    (hlen : W.length = W₂.length) (hg : g ≠ 0)
    (hspan : ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ u, ∃ a : k, u = a • D) :
    EqUpToUnit k (f ≫ E₂) (E ≫ f') := by
  obtain ⟨r, hr, -, e⟩ := smul_below hE hE₂ hf hf' h₁ h₂ hlen (fun _ => True)
    (fun _ _ _ _ _ => trivial) fun h s hl he => by
      obtain ⟨u, hu⟩ := (hopIso_eqUpToUnit hW hW₂ h s hl he hspan hg).symm
      exact ⟨u, u.ne_zero, trivial, hu⟩
  exact ⟨Units.mk0 r hr, e⟩

/-- One stage on straight strands is passed by the swap. -/
theorem hopIso_single {X : TowerStage} {l e : ℕ} (hX : towerAfter l [X] = e) (h s : ℤ) :
    (hopIso (k := k) l [X] hX h s).hom = (straightSwapIso hX h s).hom := by
  have he : towerAfter e [] = e := rfl
  obtain ⟨f, f', hf, hf', e'⟩ := exists_hopIso_cons (k := k) X hX he hX h s hX
  refine e'.trans ?_
  rw [hf.eq (?_ : IsLift 0 (straightSwapIso hX h s).hom (straightSwapIso hX h s).hom),
    hf'.eq (?_ : IsLift 1 (hopIso e [] he h s).hom (𝟙 _))]
  · exact Category.comp_id _
  · have := IsLift.id_lift (k := k) (B := [straightStage h s])
      (hB := (towerAfter_hop [] h s he).1) (pre := [X]) (post := [])
      (S := [X, straightStage h s]) (hS := hX) rfl hX he
    simpa [hopIso] using this
  · refine ⟨[], [], rfl, rfl, by simp, by simp, rfl, ?_⟩
    simp only [windowMap]
    erw [extendBelow_nil, extendAbove_nil_right]
    simp

/-- **A change of one stage below the middle passes exactly.** -/
theorem comm_below_single (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂)
    {X X' : TowerStage} {hX : towerAfter l [X] = e} {hX' : towerAfter l [X'] = e}
    {g : towerArrow k l [X] hX ⟶ towerArrow k l [X'] hX'}
    (hf : IsLift pos g f) (hf' : IsLift pos g f') (h₁ : 1 ≤ pos) (h₂ : pos ≤ lo) :
    f ≫ E₂ = E ≫ f' := by
  obtain ⟨r, -, rfl, e⟩ := smul_below hE hE₂ hf hf' h₁ (by simpa using h₂) rfl (· = 1)
    (fun r r' hr hr' _ => by rw [hr, hr', div_one]) fun h s hl he =>
      ⟨1, one_ne_zero, rfl, by
        rw [one_smul, hopIso_single, hopIso_single]
        exact straightSwapIso_naturality hX hX' h s g⟩
  rw [e, one_smul]

/-- **A change at the bottom passes up to a unit**: the straight strands are below its window. -/
theorem eqUpToUnit_bottom (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂)
    {x x' x₂ x₂' : TowerStage} {U U₂ : List TowerStage} {hB : towerAfter n (x :: U) = e}
    {hB₂ : towerAfter n (x₂ :: U₂) = e} {hB' : towerAfter n (x' :: U) = e}
    {hB₂' : towerAfter n (x₂' :: U₂) = e} {g : towerArrow k n _ hB ⟶ towerArrow k n _ hB₂}
    {g' : towerArrow k n _ hB' ⟶ towerArrow k n _ hB₂'} (hx : x₂ = x) (hx' : x₂' = x')
    (hf : IsLift 0 g f) (hf' : IsLift 0 g' f') (h₂ : U.length ≤ lo)
    (hlen : U.length = U₂.length) (hg : g ≠ 0) (hg' : g' ≠ 0)
    (hspan : ∃ D : towerArrow k n (x :: U) hB ⟶ towerArrow k n (x₂ :: U₂) hB₂,
      ∀ u, ∃ a : k, u = a • D) :
    EqUpToUnit k (f ≫ E₂) (E ≫ f') := by
  subst hx hx'
  obtain ⟨h, s, hx, h', s', hx'⟩ : ∃ h s : ℤ, x₂ = straightStage h s ∧
      ∃ h' s' : ℤ, x₂' = straightStage h' s' := by
    obtain ⟨h, s, h', s', _, _, _, _, _, _, _, _, _, _, eS, eS', -⟩ := id hE
    obtain ⟨P, R, -, -, e₁, -, hl, -⟩ := id hf
    obtain ⟨P', R', -, -, e₂, -, hl', -⟩ := id hf'
    obtain rfl : P = [] := List.length_eq_zero_iff.1 hl
    obtain rfl : P' = [] := List.length_eq_zero_iff.1 hl'
    exact ⟨h, s, (List.cons.inj (e₁.symm.trans eS)).1, h', s',
      (List.cons.inj (e₂.symm.trans eS')).1⟩
  subst hx hx'
  have hU : towerAfter n U = e := by rw [← hB, towerAfter_stage_cons]; rfl
  have hU₂ : towerAfter n U₂ = e := by rw [← hB₂, towerAfter_stage_cons]; rfl
  have hl : towerAfter n [straightStage h s] = n := rfl
  have hl' : towerAfter n [straightStage h' s'] = n := rfl
  obtain ⟨u, rfl⟩ := (extendBelow_straight_bijective (k := k) h s hl hU hU₂ hB hB₂).2 g
  obtain ⟨u', rfl⟩ := (extendBelow_straight_bijective (k := k) h' s' hl' hU hU₂ hB' hB₂').2 g'
  have hspan' := (spanned_extendBelow h s hl hU hU₂ hB hB₂).1 hspan
  have hu : u ≠ 0 := fun h0 => hg (by simp [h0, extendBelow])
  have hu' : u' ≠ 0 := fun h0 => hg' (by simp [h0, extendBelow])
  have hF := hf.of_extendBelow (g := u) hl rfl rfl (by simp)
  have hF' := hf'.of_extendBelow (g := u') hl' rfl rfl (by simp)
  obtain ⟨D, hD⟩ := hspan'
  obtain ⟨a, ha⟩ := hD u
  obtain ⟨a', ha'⟩ := hD u'
  have ha0 : a' ≠ 0 := fun h0 => hu' (by rw [ha', h0, zero_smul])
  have hr : a / a' ≠ 0 := div_ne_zero (fun h0 => hu (by rw [ha, h0, zero_smul])) ha0
  have e₀ : u = (a / a') • u' := by rw [ha', smul_smul, div_mul_cancel₀ a ha0, ← ha]
  have hF₀ := hF'.smul (a / a')
  rw [← e₀] at hF₀
  have key := eqUpToUnit_below hE hE₂ hF hF₀ (by simp) (by simpa [Nat.add_comm] using h₂) hlen hu
    ⟨D, hD⟩
  refine key.trans ⟨Units.mk0 _ hr, ?_⟩
  rw [Units.val_mk0, Linear.comp_smul]

variable {pos' : ℕ}

/-- **A change above the middle passes exactly.** -/
theorem comm_above (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂)
    (hf : IsLift pos g f) (hf' : IsLift pos' g f') (hpos : lo + d + 1 ≤ pos)
    (hpos' : pos' + d = pos + d') : f ≫ E₂ = E ≫ f' := by
  obtain ⟨h, s, h', s', pre, mid, mid', post, m, c, hpre, hmid, hmid', hne, rfl, rfl, E₀, hlo, hd,
    hd', hE, rfl⟩ := hE
  obtain ⟨g₂, t₂, g₂', t₂', pre₂, mid₂, mid₂', post₂, m₂, c₂, hpre₂, hmid₂, hmid₂', hne₂, rfl, rfl,
    E₁, hlo₂, hd₂, hd₂', hE₂, rfl⟩ := hE₂
  obtain ⟨P, Q, -, -, eS, eS₂, hl, -⟩ := id hf
  obtain ⟨P', Q', -, -, eS', eS₂', hl', -⟩ := id hf'
  have key : ∀ {x y : TowerStage} {p q md md₂ po po₂ A B B₂ : List TowerStage},
      x :: (p ++ (md ++ po)) = A ++ B → y :: (q ++ (md₂ ++ po₂)) = A ++ B₂ →
      p.length = q.length → md.length = md₂.length → 1 + p.length + md.length ≤ A.length →
      x = y ∧ p = q ∧ md = md₂ := by
    intro x y p q md md₂ po po₂ A B B₂ h₁ h₂ hp hm hA
    have e₁ := congrArg (List.take (1 + p.length + md.length)) h₁
    have e₂ := congrArg (List.take (1 + p.length + md.length)) h₂
    rw [List.take_append_of_le_length (l₁ := A) hA, ← List.append_assoc, ← List.cons_append,
      List.take_left' (by simp; omega)] at e₁ e₂
    have := e₁.trans e₂.symm
    rw [List.cons.injEq] at this
    exact ⟨this.1, List.append_inj this.2 hp⟩
  obtain ⟨e₁, rfl, rfl⟩ := key eS eS₂ (hlo.trans hlo₂.symm) (hd.trans hd₂.symm) (by omega)
  obtain ⟨e₂, -, rfl⟩ := key eS' eS₂' rfl (hd'.trans hd₂'.symm) (by omega)
  simp only [straightStage, Prod.mk.injEq] at e₁ e₂
  obtain ⟨rfl, rfl, -⟩ := e₁
  obtain ⟨rfl, rfl, -⟩ := e₂
  obtain rfl : m = m₂ := hpre.symm.trans hpre₂
  obtain rfl : c = c₂ := hmid.symm.trans hmid₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact IsRegionConj.comm_upper hE hE₂ hf hf' (by omega) (by omega)

/-- **A change across the middle passes up to a unit**, if the maps between its primed windows
are multiples of one. -/
theorem eqUpToUnit_across (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂)
    {W' W₂' : List TowerStage} {hW' : towerAfter l W' = e} {hW₂' : towerAfter l W₂' = e}
    {g' : towerArrow k l W' hW' ⟶ towerArrow k l W₂' hW₂'}
    (hf : IsLift lo g f) (hf' : IsLift lo g' f') (hlen : W.length = d + 2)
    (hlen₂ : W₂.length = d + 2) (hlen' : W'.length = d' + 2) (hlen₂' : W₂'.length = d' + 2)
    (hg : g ≠ 0) (hg' : g' ≠ 0)
    (hspan : ∃ D : towerArrow k l W' hW' ⟶ towerArrow k l W₂' hW₂', ∀ u, ∃ a : k, u = a • D) :
    EqUpToUnit k (f ≫ E₂) (E ≫ f') := by
  obtain ⟨h, s, h', s', pre, mid, mid', post, m, c, hpre, hmid, hmid', hne, rfl, rfl, E₀, hlo, hd,
    hd', hE, rfl⟩ := hE
  obtain ⟨g₂, t₂, g₂', t₂', pre₂, mid₂, mid₂', post₂, m₂, c₂, hpre₂, hmid₂, hmid₂', hne₂, rfl, rfl,
    E₁, hlo₂, hd₂, hd₂', hE₂, rfl⟩ := hE₂
  obtain ⟨P, Q, hP, hQ, eS, eS₂, hl, -⟩ := id hf
  obtain ⟨P', Q', hP', hQ', eS', eS₂', hl', -⟩ := id hf'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  obtain rfl | ⟨A, J, rfl⟩ := List.eq_nil_or_concat' pre
  · -- nothing below the middle: the windows begin with the straight strands
    obtain rfl : lo = 0 := hlo.symm
    obtain rfl : P = [] := List.length_eq_zero_iff.1 hl
    obtain rfl : P' = [] := List.length_eq_zero_iff.1 hl'
    obtain rfl : pre₂ = [] := List.length_eq_zero_iff.1 hlo₂
    obtain rfl : n = l := hP
    obtain rfl : n = m := hpre
    obtain rfl : n = m₂ := hpre₂
    have key : ∀ {x : TowerStage} {md po U R : List TowerStage},
        x :: ([] ++ (md ++ po)) = [] ++ (U ++ R) → U.length = md.length + 2 →
        ∃ K, U = x :: (md ++ [K]) ∧ po = K :: R := by
      intro x md po U R e₀ hU
      rcases po with _ | ⟨K, po⟩
      · have := congrArg List.length e₀
        simp only [List.length_cons, List.length_append, List.length_nil] at this
        omega
      have : x :: (md ++ [K]) ++ po = U ++ R := by simpa using e₀
      obtain ⟨rfl, rfl⟩ := List.append_inj this (by simp [hU])
      exact ⟨K, rfl, rfl⟩
    obtain ⟨K, rfl, rfl⟩ := key eS (by omega)
    obtain ⟨K', rfl, e₅⟩ := key eS' (by omega)
    obtain ⟨rfl, rfl⟩ := List.cons.inj e₅
    obtain ⟨K₂, rfl, rfl⟩ := key eS₂ (by omega)
    obtain ⟨K₂', rfl, e₆⟩ := key eS₂' (by omega)
    obtain ⟨rfl, -⟩ := List.cons.inj e₆
    obtain ⟨θ, hθ⟩ := exists_isLift (k := k) hne.some.hom (hS := hW) (hS' := hW') (pre := [])
      (post := [K]) (by simp) (by simp) rfl
      (by rwa [← List.cons_append, towerAfter_append, hmid] at hW)
    obtain ⟨θ₂, hθ₂⟩ := exists_isLift (k := k) hne₂.some.hom (hS := hW₂) (hS' := hW₂') (pre := [])
      (post := [K₂]) (by simp) (by simp) rfl
      (by rwa [← List.cons_append, towerAfter_append, hmid₂] at hW₂)
    have := hθ.isIso
    have := hθ₂.isIso
    have hwin := eqUpToUnit_of_spanned (θ := θ) (θ₂ := θ₂) hspan hg hg'
    have hE' := hE.isLift_nil
    have hE₂' := hE₂.isLift_nil
    obtain ⟨Θ, hΘ⟩ := exists_isLift (k := k) θ (hS := hS) (hS' := hS') (pre := []) (post := Q)
      (by simp) (by simp) rfl hQ
    obtain ⟨Θ₂, hΘ₂⟩ := exists_isLift (k := k) θ₂ (hS := hS₂) (hS' := hS₂') (pre := []) (post := Q)
      (by simp) (by simp) rfl hQ
    rw [hE'.eq (hΘ.trans hθ), hE₂'.eq (hΘ₂.trans hθ₂)]
    exact IsLift.eqUpToUnit (hf.comp hΘ₂) (hΘ.comp hf') hwin
  · -- one stage below the middle is in the windows
    obtain rfl | ⟨A₂, J₂, rfl⟩ := List.eq_nil_or_concat' pre₂
    · simp at hlo hlo₂; omega
    simp only [List.length_append, List.length_singleton] at hlo hlo₂
    have key : ∀ {x J₀ : TowerStage} {A₀ md po P₀ U R : List TowerStage},
        x :: (A₀ ++ [J₀] ++ (md ++ po)) = P₀ ++ (U ++ R) → P₀.length = A₀.length + 1 →
        U.length = md.length + 2 →
        ∃ K, P₀ = x :: A₀ ∧ U = [J₀] ++ (md ++ [K]) ∧ po = [K] ++ R := by
      intro x J₀ A₀ md po P₀ U R e₀ hP₀ hU
      rcases po with _ | ⟨K, po⟩
      · have := congrArg List.length e₀
        simp only [List.length_cons, List.length_append, List.length_nil] at this
        omega
      have : x :: A₀ ++ ([J₀] ++ (md ++ [K]) ++ po) = P₀ ++ (U ++ R) := by simpa using e₀
      obtain ⟨e₁, this⟩ := List.append_inj this (by simpa using hP₀.symm)
      obtain ⟨e₂, e₃⟩ := List.append_inj this (by simp [hU])
      exact ⟨K, e₁.symm, e₂.symm, by rw [← e₃]; rfl⟩
    obtain ⟨K, rfl, rfl, rfl⟩ := key eS (by omega) (by omega)
    obtain ⟨K', rfl, rfl, e₅⟩ := key eS' (by omega) (by omega)
    simp only [List.singleton_append, List.cons.injEq] at e₅
    obtain ⟨rfl, rfl⟩ := e₅
    obtain ⟨K₂, e₇, rfl, rfl⟩ := key eS₂ (by omega) (by omega)
    obtain ⟨e₁, rfl⟩ := List.cons.inj e₇
    obtain ⟨K₂', e₈, rfl, e₆⟩ := key eS₂' (by omega) (by omega)
    simp only [List.singleton_append, List.cons.injEq] at e₆
    obtain ⟨rfl, -⟩ := e₆
    have e₂ := (List.cons.inj e₈).1
    simp only [straightStage, Prod.mk.injEq] at e₁ e₂
    obtain ⟨rfl, rfl, -⟩ := e₁
    obtain ⟨rfl, rfl, -⟩ := e₂
    have hA : towerAfter n A = l := by
      rw [towerAfter_stage_cons] at hP
      exact hP
    have hJ : towerAfter l [J] = m := by rwa [towerAfter_append, hA] at hpre
    have hJ₂ : towerAfter l [J₂] = m₂ := by rwa [towerAfter_append, hA] at hpre₂
    have hl₀ : towerAfter l [straightStage h s] = l := rfl
    have hl₀' : towerAfter l [straightStage h' s'] = l := rfl
    have up : ∀ {h₀ s₀ : ℤ} {X : List TowerStage}, towerAfter l X = e →
        towerAfter l (straightStage h₀ s₀ :: X) = e :=
      fun hX => by rw [towerAfter_stage_cons]; exact hX
    obtain ⟨θ, hiso, hθ⟩ := exists_isRegionConj (k := k) (hpre := hJ) hne.some (post := [K])
      (up hW) (up hW')
    obtain ⟨θ₂, hiso₂, hθ₂⟩ := exists_isRegionConj (k := k) (hpre := hJ₂) hne₂.some (post := [K₂])
      (up hW₂) (up hW₂')
    have hwin : EqUpToUnit k
        (extendBelow [straightStage h s] hl₀ hW hW₂ (up hW) (up hW₂) g ≫ θ₂)
        (θ ≫ extendBelow [straightStage h' s'] hl₀' hW' hW₂' (up hW') (up hW₂') g') := by
      refine eqUpToUnit_of_spanned
        ((spanned_extendBelow h' s' hl₀' hW' hW₂' (up hW') (up hW₂')).2 hspan)
        (fun h0 => hg ((extendBelow_straight_bijective (k := k) h s hl₀ hW hW₂ (up hW)
          (up hW₂)).1 ?_))
        (fun h0 => hg' ((extendBelow_straight_bijective (k := k) h' s' hl₀' hW' hW₂' (up hW')
          (up hW₂')).1 ?_))
      · simpa [extendBelow] using h0
      · simpa [extendBelow] using h0
    have epos : lo = A.length + 1 := hlo.symm
    subst epos
    exact IsRegionConj.eqUpToUnit_through hE hE₂ hA hJ hJ₂ rfl rfl hQ hθ hθ₂ hwin hf hf'

end IsRegionMap

end FoamCat

end
