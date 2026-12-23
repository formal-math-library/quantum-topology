/-
The foams from the empty web to a closed web, with vanishing parameter.
-/
import Canon.Lemmas.FoamCategories.Sl2.EndBottom
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.ParameterZero
import Canon.Lemmas.FoamCategories.Sl2.GradedCalculus
import Canon.Lemmas.FoamCategories.Sl2.Reorder

/-!
# State spaces of closed webs

A closed web whose colourings are those of `n` circles has dotted cups `q T` and dotted caps
`p T`, one for each set `T` of circles, of degrees `±(2 |T| - n)`, that are dual and resolve its
identity; the dot of the circle `i` sends `q T` to `q (insert i T)`, and to the parameter times
`q (T.erase i)` when `i` is in `T` already. So with vanishing parameter the foams from the empty
web are the free abelian group on the dotted cups, with the dots acting as the variables of the
circles with squares zero.

## Main definitions

* `FoamCat.Sl2.zeroIdeal`: the foams that vanish with the parameter.
* `FoamCat.Sl2.IsCircleVar`: the foams that act as the variable of a circle.
* `FoamCat.Sl2.IsDottedCups`: dual families of dotted cups and caps.

## Main results

* `FoamCat.Sl2.exists_dottedCups`: every closed web has such families.
* `FoamCat.Sl2.IsDottedCups.exists_coeff`, `FoamCat.Sl2.IsDottedCups.eq_zero_of_mem`: they give
  a basis of the foams from the empty web with vanishing parameter.
-/

noncomputable section

open PresentedBicategory Polynomial

namespace FoamCat.Sl2

variable {m n : ℕ} {ℓ : Labels m} {w : List (Rung m)}

/-- The combinations of foams that vanish with the parameter. -/
abbrev zeroIdeal (x : Option (Labels m)) (u v : List (Rung m)) : Submodule ℤ (Cell m) :=
  ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero x u v

/-- What vanishes as a foam vanishes with the parameter. -/
theorem foamIdeal_le_zeroIdeal {x : Option (Labels m)} {u v : List (Rung m)} :
    foamIdeal x u v ≤ zeroIdeal x u v :=
  Submodule.span_mono fun _ ⟨u', v', x', y', ρ, α, β, hρ, hρc, hα, hβ, e⟩ =>
    ⟨u', v', x', y', ρ, α, β, hρ.imp_left Or.inl, hρc, hα, hβ, e⟩

/-- The parameter vanishes with the parameter. -/
theorem param_mem_zeroIdeal {x : Option (Labels m)} :
    foamCell x [] .param [] ∈ zeroIdeal x [] [] :=
  mem_ideal_of_mem (Or.inr ⟨rfl, rfl, rfl⟩) (foamCell_mem_of_eq rfl rfl)

/-- Every circle is read off an upright labelled `1` of some region. -/
theorem IsCube.exists_coord {φ : LadderColourings ℓ w ≃ (Fin n → Bool)}
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hw : wordAct Rung.act w (some ℓ) = some ℓ)
    (hφ : IsCube ℓ w φ) (i : Fin n) :
    ∃ a q ν j e, w = a ++ q ∧ wordAct Rung.act q (some ℓ) = some ν ∧ ν j = 1 ∧
      ∀ s, regionAt a.length s true j = xor e (φ s i) := by
  by_contra hne
  push Not at hne
  set s := φ.symm fun _ => false with hs
  set t := φ.symm (Function.update (fun _ => false) i true) with ht
  suffices h : s.1 = t.1 by
    have := congrFun (φ.symm.injective (Subtype.ext h)) i
    simp at this
  have hlen : ∀ r : LadderColourings ℓ w, r.1.length = w.length + 1 := fun r => by
    simpa using r.2.1.length_eq
  refine List.ext_getElem (by rw [hlen, hlen]) fun k h₁ h₂ => ?_
  have hk : k ≤ w.length := by
    rw [hlen] at h₁
    omega
  obtain ⟨a, q, rfl, rfl⟩ : ∃ a q, w = a ++ q ∧ a.length = k :=
    ⟨w.take k, w.drop k, (List.take_append_drop k w).symm, List.length_take_of_le hk⟩
  obtain ⟨ν, hν⟩ : ∃ ν, wordAct Rung.act q (some ℓ) = some ν := by
    rcases h : wordAct Rung.act q (some ℓ) with _ | ν
    · rw [wordAct_append, h, wordAct_none] at hw
      simp at hw
    · exact ⟨ν, rfl⟩
  have hlab : ∀ r : LadderColourings ℓ (a ++ q), HasLabels (regionAt a.length r) ν := by
    intro r
    obtain ⟨⟨M, r₁, r₂⟩, hr⟩ := Between.append_surjective (u := a.map Rung.colour)
      (v := q.map Rung.colour) (step := Colouring.rungStep)
      ⟨r.1, by rw [← List.map_append]; exact r.2⟩
    have hM : regionAt a.length r = M := by
      have h := congrArg Subtype.val hr
      dsimp only at h
      rw [regionAt, ← h, show a.length = (a.map Rung.colour).length + 0 by simp,
        Between.getD_append_right, Between.getD_zero]
    rw [hM]
    exact hasLabels_of_between r₂ (hasLabels_baseColouring h02) hν
  have hget : ∀ r : LadderColourings ℓ (a ++ q), (hr : a.length < r.1.length) →
      r.1[a.length] = regionAt a.length r := fun r hr => (List.getD_eq_getElem _ _ hr).symm
  rw [hget s h₁, hget t h₂]
  funext p j
  have key : ν j = 1 → regionAt a.length s true j = regionAt a.length t true j := by
    intro hj
    obtain ⟨i', e, he⟩ := hφ a q rfl ν hν j hj
    have hi : i' ≠ i := by
      rintro rfl
      obtain ⟨r, hr⟩ := hne a q ν j e rfl hν hj
      exact hr (he r)
    simp only at he
    rw [he, he, hs, ht, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Function.update_of_ne hi.symm.symm]
  have hs' := congrArg Fin.val (congrFun (labels_eq_iff.2 (hlab s)) j)
  have ht' := congrArg Fin.val (congrFun (labels_eq_iff.2 (hlab t)) j)
  simp only [Colouring.labels_val, Colouring.number] at hs' ht'
  have hbits := eq_of_count _ _ _ _ (hs'.trans ht'.symm) fun h1 => key (Fin.ext (hs'.symm.trans h1))
  cases p
  · exact hbits.1
  · exact hbits.2
where
  /-- Two pigments with the same total agree if the second ones do where the total is `1`. -/
  eq_of_count : ∀ a b a' b' : Bool, a.toNat + b.toNat = a'.toNat + b'.toNat →
      (a.toNat + b.toNat = 1 → b = b') → a = a' ∧ b = b' := by
    decide

section Model

variable {K : Type*} [Field K] (x : Bool → K)

/-- The foam `d` acts on the colourings as the variable of the circle `i`. -/
def IsCircleVar (φ : LadderColourings ℓ w ≃ (Fin n → Bool)) (d : Cell m) (i : Fin n) : Prop :=
  d ∈ foamCells (some ℓ) w w ∧ ∀ s : LadderColourings ℓ w,
    pathOp ℤ (Colouring.genOp x) d (Finsupp.single s.1 1) =
      dotValue (x true) (φ s i) • Finsupp.single s.1 1

variable {x}

/-- A dot on an upright labelled `1` is, up to sign, the variable of its circle. -/
theorem isCircleVar_dot (hs' : x false + x true = 0) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    {φ : LadderColourings ℓ w ≃ (Fin n → Bool)} {a q : List (Rung m)} (haq : w = a ++ q)
    {ν : Labels m} (hν : wordAct Rung.act q (some ℓ) = some ν) {j : Fin m} (hj : ν j = 1)
    {i : Fin n} {e : Bool} (he : ∀ s, regionAt a.length s true j = xor e (φ s i)) :
    IsCircleVar x φ ((if e = true then (-1 : ℤ) else 1) • foamCell (some ℓ) a (.dot j) q) i := by
  subst haq
  refine ⟨Submodule.smul_mem _ _ (foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])),
    fun s => ?_⟩
  have hp : IsPath Colouring.fits Colouring.rungMove (some ℓ)
      (a ++ (Piece.dot j : Piece m _ _).dom ++ q) s.1 := by
    simpa [Piece.dom] using isPath_of_coloured (hasLabels_baseColouring h02) s
  obtain ⟨⟨M, r₁, r₂⟩, hr⟩ := Between.append_surjective (u := a.map Rung.colour)
    (v := q.map Rung.colour) (step := Colouring.rungStep)
    ⟨s.1, by rw [← List.map_append]; exact s.2⟩
  have h := congrArg Subtype.val hr
  dsimp only at h
  have hM : regionAt a.length s = M := by
    rw [regionAt, ← h, show a.length = (a.map Rung.colour).length + 0 by simp,
      Between.getD_append_right, Between.getD_zero]
  have hsplit : s.1 = r₁.1.dropLast ++ [M] ++ r₂.1.tail := by
    rw [← h, Between.append_val, List.append_assoc, List.singleton_append, r₂.cons_tail]
  have hnum : (ν j : ℕ) = 1 := by simp [hj]
  have hlab := hasLabels_of_between r₂ (hasLabels_baseColouring h02) hν j
  rw [hnum] at hlab
  simp only [Colouring.count, Colouring.occ] at hlab
  rw [map_zsmul, LinearMap.smul_apply, Colouring.pathOp_foamCell _ hp, hsplit,
    Colouring.labelOp_dot_piece j (by simp [List.length_dropLast, r₁.2.1.length_eq])
      (by simp [List.length_tail, r₂.2.1.length_eq]),
    ← Int.cast_smul_eq_zsmul K, smul_smul]
  have hb := he s
  rw [hM] at hb
  congr 1
  have hx : x false = -x true := eq_neg_of_add_eq_zero_left hs'
  unfold Colouring.dotValue dotValue Colouring.number
  cases e <;> cases hφi : φ s i <;> rw [hφi] at hb <;> cases h0 : M false j <;>
    cases h1 : M true j <;> simp_all

/-- Foams acting as the variables of all circles. -/
theorem IsCube.exists_circleVar (hs' : x false + x true = 0) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) {φ : LadderColourings ℓ w ≃ (Fin n → Bool)}
    (hφ : IsCube ℓ w φ) (i : Fin n) : ∃ d ∈ degreePart 2, IsCircleVar x φ d i := by
  obtain ⟨a, q, ν, j, e, haq, hν, hj, he⟩ := hφ.exists_coord h02 hw i
  exact ⟨_, Submodule.smul_mem _ _ dot_mem, isCircleVar_dot hs' h02 haq hν hj he⟩

/-- The product of the variables of the circles in a set. -/
theorem IsCube.exists_dots (hs' : x false + x true = 0) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) {φ : LadderColourings ℓ w ≃ (Fin n → Bool)}
    (hφ : IsCube ℓ w φ) (T : Finset (Fin n)) :
    ∃ D ∈ cellsDeg (some ℓ) w w (2 * T.card), ∀ s : LadderColourings ℓ w,
      pathOp ℤ (Colouring.genOp x) D (Finsupp.single s.1 1) =
        dotsValue (x true) T (φ s) • Finsupp.single s.1 1 := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, cellsDeg_of_eq (one_mem_cellsDeg _ _) (by simp), fun s => by
      simp [pathOp_one, dotsValue]⟩
  | insert i T hi ih =>
    obtain ⟨D, hD, hDop⟩ := ih
    obtain ⟨d, hd, hdc, hdop⟩ := hφ.exists_circleVar hs' h02 hw i
    refine ⟨d * D, cellsDeg_of_eq (mul_mem_cellsDeg ⟨hdc, hd⟩ hD) ?_, fun s => ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      push_cast
      ring
    · rw [pathOp_mul, LinearMap.comp_apply, hdop, map_smul, hDop, smul_smul, dotsValue, dotsValue,
        Finset.prod_insert hi]

/-- The colourings of a closed web are the paths of the model. -/
theorem exists_coloured_of_isPath (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) {s : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove (some ℓ) w s) :
    ∃ t : LadderColourings ℓ w, t.1 = s := by
  obtain ⟨hchain, R, hR, hok⟩ := hs
  obtain ⟨L, t, rfl⟩ := hchain.exists_cons
  obtain rfl : R = baseColouring ℓ :=
    eq_baseColouring h02 (labels_eq_iff.1 (Option.some.inj hok).symm)
  let r : ColouredPaths w L (baseColouring ℓ) :=
    ⟨L :: t, isChain_colour_iff.2 hchain, rfl, hR⟩
  obtain rfl : L = baseColouring ℓ :=
    eq_baseColouring h02 (hasLabels_of_between r (hasLabels_baseColouring h02) hw)
  exact ⟨r, rfl⟩

/-- A cube has a cup and a cap with the weights of its circles. -/
theorem IsCube.hasCupCap (hx : x false ≠ x true) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) {ψ : LadderColourings ℓ w ≃ (Fin n → Bool)}
    (hψ : IsCube ℓ w ψ) : HasCupCap x ℓ w ψ := by
  obtain ⟨n', φ, hφ, u, v, U, V, ε, hu, hud, hv, hvd, hU, hV⟩ := exists_cupCap hx h02 hw
  obtain rfl : n' = n := by
    have := Fintype.card_congr (φ.symm.trans ψ)
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at this
    exact Nat.pow_right_injective le_rfl this
  obtain ⟨η, hη⟩ := exists_cupWeight_eq_of_flips φ ψ (fun k => by
    obtain ⟨a, q, ν, j, e, haq, hν, hj, he⟩ := hψ.exists_coord h02 hw k
    obtain ⟨i, f, hf⟩ := hφ a q haq ν hν j hj
    refine ⟨i, xor e f, fun s => ?_⟩
    have h1 := he s
    simp only at hf
    rw [hf s] at h1
    cases e <;> cases f <;> cases hp : φ s i <;> simp_all) (circleWeight x)
  refine ⟨u, v, U, V, ε * η, hu, hud, hv, hvd, ?_, fun s => ⟨(hV s).1, ?_⟩⟩
  · rw [hU, ← Equiv.sum_comp (ψ.symm.trans φ)]
    simp
  · rw [(hV s).2, hη, Units.val_mul, Int.cast_mul]
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp

variable (x) in
/-- Dotted cups and caps of the closed web `w`, for the circles of `φ`: dual families that
resolve the identity, on which the variables of the circles act. -/
structure IsDottedCups (φ : LadderColourings ℓ w ≃ (Fin n → Bool))
    (q p : Finset (Fin n) → Cell m) : Prop where
  /-- The cups. -/
  cup_mem : ∀ T, q T ∈ cellsDeg (some ℓ) [] w (2 * T.card - n)
  /-- The caps. -/
  cap_mem : ∀ T, p T ∈ cellsDeg (some ℓ) w [] (n - 2 * T.card)
  /-- The cups and the caps are dual. -/
  dual : ∀ T S, q T * p S - (if T = S then 1 else 0) ∈ foamIdeal (some ℓ) [] []
  /-- They resolve the identity. -/
  resolve : ∑ T, p T * q T - 1 ∈ foamIdeal (some ℓ) w w
  /-- The variable of a circle adds a dot, or replaces two by the parameter. -/
  cup_mul : ∀ {d : Cell m} {i : Fin n}, IsCircleVar x φ d i → ∀ T,
    q T * d - (if i ∈ T then foamCell (some ℓ) [] .param [] * q (T.erase i)
      else q (insert i T)) ∈ foamIdeal (some ℓ) [] w

/-- **Dotted cups and caps of closed webs.** -/
theorem exists_dottedCups (hx : x false ≠ x true) (hs' : x false + x true = 0)
    (hval : ∀ f : ℤ[X], f.eval₂ (Int.castRingHom K) (x false ^ 2) = 0 → f = 0)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hw : wordAct Rung.act w (some ℓ) = some ℓ)
    {φ : LadderColourings ℓ w ≃ (Fin n → Bool)} (hφ : IsCube ℓ w φ) :
    ∃ q p, IsDottedCups x φ q p := by
  classical
  obtain ⟨cu, cv, U, V, ε, hcu, hcud, hcv, hcvd, hU, hV⟩ := hφ.hasCupCap hx h02 hw
  choose D hD hDop using hφ.exists_dots hs' h02 hw
  have hfalse : x false = -x true := eq_neg_of_add_eq_zero_left hs'
  have h0 : x true ≠ 0 := fun h => hx (by rw [hfalse, h, neg_zero])
  have hweight : circleWeight x * (2 * x true) = 1 := by
    have h2 : (2 : K) * x true ≠ 0 := by
      rw [two_mul]
      exact fun h => hx (by rw [hfalse]; linear_combination -h)
    rw [circleWeight, hfalse, sub_neg_eq_add, ← two_mul, inv_mul_cancel₀ h2]
  let u : (Fin n → Bool) → K := fun t => U (φ.symm t)
  let v : (Fin n → Bool) → K := fun t => V (φ.symm t)
  have huv : ∀ t, u t * v t =
      ((ε : ℤ) : K) * cupWeight (circleWeight x) (Equiv.refl (Fin n → Bool) t) := fun t => by
    simpa [u, v] using (hV (φ.symm t)).2
  have hεε : ((ε : ℤ) : K) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let q : Finset (Fin n) → Cell m := fun T => cu * D T
  let p : Finset (Fin n) → Cell m := fun T => (ε : ℤ) • (D Tᶜ * cv)
  have hq : ∀ T, q T ∈ cellsDeg (some ℓ) [] w (2 * T.card - n) := fun T =>
    cellsDeg_of_eq (mul_mem_cellsDeg ⟨hcu, hcud⟩ (hD T)) (by ring)
  have hp : ∀ T, p T ∈ cellsDeg (some ℓ) w [] (n - 2 * T.card) := fun T =>
    Submodule.smul_mem _ _ <| cellsDeg_of_eq (mul_mem_cellsDeg (hD Tᶜ) ⟨hcv, hcvd⟩) (by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using T.card_le_univ)]
      ring)
  have hqop : ∀ T, pathOp ℤ (Colouring.genOp x) (q T) (Finsupp.single [baseColouring ℓ] 1) =
      ∑ t, (u t * dotsValue (x true) T t) • Finsupp.single (φ.symm t).1 1 := fun T => by
    rw [pathOp_mul, LinearMap.comp_apply, hU, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, hDop, smul_smul, Equiv.apply_symm_apply]
  have hpop : ∀ T s, pathOp ℤ (Colouring.genOp x) (p T) (Finsupp.single s.1 1) =
      (((ε : ℤ) : K) * (v (φ s) * dotsValue (x true) Tᶜ (φ s))) •
        Finsupp.single [baseColouring ℓ] 1 := fun T s => by
    rw [map_zsmul, LinearMap.smul_apply, pathOp_mul, LinearMap.comp_apply, hDop, map_smul,
      (hV s).1, smul_smul, ← Int.cast_smul_eq_zsmul K, smul_smul]
    congr 1
    simp only [v, Equiv.symm_apply_apply]
    ring
  have hend : ∀ (b : Option (Labels m)), ∀ c ∈ foamCells b [] [], Bottom b c :=
    fun _ _ hc => bottom_of_mem_foamCells hc
  have hempty : ∀ s, IsPath Colouring.fits Colouring.rungMove (some ℓ) [] s →
      s = [baseColouring ℓ] := fun s hs => by
    obtain ⟨t, rfl⟩ := exists_coloured_of_isPath h02 (w := []) rfl hs
    exact congrArg Subtype.val ((nilCube ℓ).symm_apply_apply t).symm
  refine ⟨q, p, hq, hp, fun T S => ?_, ?_, fun {d i} hd T => ?_⟩
  · refine mem_foamIdeal_of_killed_closed hx hs' hval hend h02 rfl rfl
      (sub_mem (mul_mem_cells (hq T).1 (hp S).1) ?_) fun s hs => ?_
    · split_ifs
      · exact one_mem_cells _ _
      · exact zero_mem _
    rw [hempty s hs, map_sub, LinearMap.sub_apply, pathOp_mul, LinearMap.comp_apply, hqop,
      map_sum]
    simp only [map_smul, hpop, smul_smul, ← Finset.sum_smul, Equiv.apply_symm_apply]
    have hsum : ∑ t, u t * dotsValue (x true) T t *
        (((ε : ℤ) : K) * (v t * dotsValue (x true) Sᶜ t)) = if T = S then 1 else 0 := by
      calc _ = ((ε : ℤ) : K) * ∑ t, u t * dotsValue (x true) T t *
            (v t * dotsValue (x true) Sᶜ t) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ = _ := by
            rw [show (∑ t, u t * dotsValue (x true) T t * (v t * dotsValue (x true) Sᶜ t)) =
              if Sᶜ = Tᶜ then ((ε : ℤ) : K) else 0 from
              sum_cup_mul_cap (φ := Equiv.refl (Fin n → Bool)) hweight huv T Sᶜ]
            simp only [compl_inj_iff, eq_comm (a := S), mul_ite, mul_zero, hεε]
    rw [hsum]
    split_ifs <;> simp [pathOp_one]
  · refine mem_foamIdeal_of_killed_closed hx hs' hval hend h02 hw hw
      (sub_mem (Submodule.sum_mem _ fun T _ => mul_mem_cells (hp T).1 (hq T).1)
        (one_mem_cells _ _)) fun s hs => ?_
    obtain ⟨s, rfl⟩ := exists_coloured_of_isPath h02 hw hs
    rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, pathOp_one,
      LinearMap.id_apply]
    simp only [pathOp_mul, LinearMap.comp_apply, hpop, map_smul, hqop, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hsum : ∀ t, (∑ T, ((ε : ℤ) : K) * (v (φ s) * dotsValue (x true) Tᶜ (φ s)) *
        (u t * dotsValue (x true) T t)) = if t = φ s then 1 else 0 := fun t => by
      calc _ = ((ε : ℤ) : K) * ∑ T, u t * dotsValue (x true) T t *
            (v (φ s) * dotsValue (x true) Tᶜ (φ s)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun T _ => by ring
        _ = _ := by
            rw [show (∑ T, u t * dotsValue (x true) T t *
              (v (φ s) * dotsValue (x true) Tᶜ (φ s))) = if t = φ s then ((ε : ℤ) : K) else 0 from
              sum_cup_mul_cap_compl (φ := Equiv.refl (Fin n → Bool)) hweight huv t (φ s)]
            rw [mul_ite, mul_zero, hεε]
    simp only [hsum, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Equiv.symm_apply_apply, sub_self]
  · have hmem : (if i ∈ T then foamCell (some ℓ) [] .param [] * q (T.erase i)
        else q (insert i T)) ∈ foamCells (some ℓ) [] w := by
      split_ifs
      · exact mul_mem_cells (foamCell_mem_of_eq rfl rfl) (hq _).1
      · exact (hq _).1
    refine mem_foamIdeal_of_killed_closed hx hs' hval hend h02 rfl hw
      (sub_mem (mul_mem_cells (hq T).1 hd.1) hmem) fun s hs => ?_
    rw [hempty s hs, map_sub, LinearMap.sub_apply, pathOp_mul, LinearMap.comp_apply, hqop,
      map_sum]
    simp only [map_smul, hd.2, smul_smul, Equiv.apply_symm_apply]
    split_ifs with hi
    · rw [pathOp_mul, LinearMap.comp_apply,
        Colouring.pathOp_param (show Colouring.fits (some ℓ) (baseColouring ℓ) from
          congrArg some (labels_eq_iff.2 (hasLabels_baseColouring h02)).symm),
        map_smul, hqop, Finset.smul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul, hfalse]
      congr 1
      have h := dotValue_mul_dotsValue (x true) T t i
      rw [if_pos hi] at h
      linear_combination u t * h
    · rw [hqop, sub_eq_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      have h := dotValue_mul_dotsValue (x true) T t i
      rw [if_neg hi] at h
      linear_combination u t * h

variable {φ : LadderColourings ℓ w ≃ (Fin n → Bool)} {q p : Finset (Fin n) → Cell m}

/-- A polynomial in the parameter is its constant term when the parameter vanishes. -/
theorem aeval_param_sub_mem_zeroIdeal (f : ℤ[X]) :
    aeval (foamCell (some ℓ) [] .param []) f - f.coeff 0 • (1 : Cell m) ∈
      zeroIdeal (some ℓ) [] [] := by
  have hP : foamCell (some ℓ) [] .param [] ∈ foamCells (some ℓ) ([] : List (Rung m)) [] :=
    foamCell_mem_of_eq rfl rfl
  have hcells : ∀ g : ℤ[X],
      aeval (foamCell (some ℓ) [] .param []) g ∈ foamCells (some ℓ) [] [] := fun g => by
    induction g using Polynomial.induction_on' with
    | add g h hg hh =>
      rw [map_add]
      exact add_mem hg hh
    | monomial k r =>
      rw [aeval_monomial, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (pow_mem_cells hP k)
  obtain ⟨g, hg⟩ : ∃ g, f = Polynomial.X * g + C (f.coeff 0) :=
    ⟨f.divX, (Polynomial.X_mul_divX_add f).symm⟩
  generalize f.coeff 0 = r at hg ⊢
  subst hg
  rw [map_add, map_mul, aeval_X, aeval_C]
  have e : algebraMap ℤ (Cell m) r - r • (1 : Cell m) = 0 := by
    rw [sub_eq_zero, Algebra.algebraMap_eq_smul_one]
    exact (Int.cast_smul_eq_zsmul ℤ r _).symm.trans (by simp)
  rw [add_sub_assoc, e, add_zero]
  exact mul_mem_ideal_of_mem_cells param_mem_zeroIdeal (hcells g)

/-- An endomorphism of the empty web is a number when the parameter vanishes. -/
theorem exists_smul_one (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {c : Cell m}
    (hc : c ∈ foamCells (some ℓ) [] []) : ∃ k : ℤ, c - k • 1 ∈ zeroIdeal (some ℓ) [] [] := by
  obtain ⟨f, hf⟩ := (bottom_of_mem_foamCells hc).exists_polynomial
    fun j hj => by rcases h02 j with h | h <;> simp [h] at hj
  refine ⟨f.coeff 0, ?_⟩
  have h := add_mem (foamIdeal_le_zeroIdeal hf) (aeval_param_sub_mem_zeroIdeal (ℓ := ℓ) f)
  rwa [sub_add_sub_cancel] at h

/-- The foams from the empty web are combinations of the dotted cups. -/
theorem IsDottedCups.exists_coeff (h : IsDottedCups x φ q p) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    {c : Cell m} (hc : c ∈ foamCells (some ℓ) [] w) :
    ∃ k : Finset (Fin n) → ℤ, c - ∑ T, k T • q T ∈ zeroIdeal (some ℓ) [] w := by
  choose k hk using fun T => exists_smul_one h02 (mul_mem_cells hc (h.cap_mem T).1)
  refine ⟨k, ?_⟩
  have e : c - ∑ T, k T • q T =
      -(c * (∑ T, p T * q T - 1)) + ∑ T, (c * p T - k T • 1) * q T := by
    simp only [mul_sub, Finset.mul_sum, mul_one, sub_mul, smul_mul_assoc, one_mul,
      Finset.sum_sub_distrib, ← mul_assoc]
    abel
  rw [e]
  exact add_mem (neg_mem (mul_mem_ideal_of_mem_cells' hc (foamIdeal_le_zeroIdeal h.resolve)))
    (Submodule.sum_mem _ fun T _ => mul_mem_ideal_of_mem_cells (hk T) (h.cup_mem T).1)

/-- The coefficient of a dotted cup is read by the dual cap. -/
theorem IsDottedCups.coeff_mul_cap (h : IsDottedCups x φ q p) (k : Finset (Fin n) → ℤ)
    (S : Finset (Fin n)) :
    (∑ T, k T • q T) * p S - k S • 1 ∈ foamIdeal (some ℓ) [] [] := by
  have e : (∑ T, k T • q T) * p S - k S • 1 =
      ∑ T, k T • (q T * p S - if T = S then 1 else 0) := by
    simp only [Finset.sum_mul, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib, smul_ite,
      smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e]
  exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (h.dual T S)

/-- The dotted cups are independent with vanishing parameter. -/
theorem IsDottedCups.eq_zero_of_mem (h : IsDottedCups x φ q p) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    {k : Finset (Fin n) → ℤ} (hk : ∑ T, k T • q T ∈ zeroIdeal (some ℓ) [] w) : k = 0 := by
  funext S
  by_contra hne
  have h1 : ∀ j, ℓ j ≠ 1 := fun j hj => by rcases h02 j with e | e <;> simp [e] at hj
  refine Colouring.smul_one_notMem_relationsZero h1
    (fun c hc => bottom_of_mem_foamCells hc) hne ?_
  have hS := sub_mem (mul_mem_ideal_of_mem_cells hk (h.cap_mem S).1)
    (foamIdeal_le_zeroIdeal (h.coeff_mul_cap k S))
  rwa [sub_sub_cancel] at hS

/-- A foam of degree `d` involves only the dotted cups of degree `d`. -/
theorem IsDottedCups.coeff_eq_zero (h : IsDottedCups x φ q p) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    {c : Cell m} {d : ℤ} (hd : c ∈ degreePart d) {k : Finset (Fin n) → ℤ}
    (hk : c - ∑ T, k T • q T ∈ zeroIdeal (some ℓ) [] w) {S : Finset (Fin n)}
    (hS : 2 * (S.card : ℤ) - n ≠ d) : k S = 0 := by
  by_contra hne
  have h1 : ∀ j, ℓ j ≠ 1 := fun j hj => by rcases h02 j with e | e <;> simp [e] at hj
  refine Colouring.smul_one_notMem_relationsZero h1
    (fun c hc => bottom_of_mem_foamCells hc) hne ?_
  have h₁ : c * p S - k S • 1 ∈ zeroIdeal (some ℓ) [] [] := by
    have := add_mem (mul_mem_ideal_of_mem_cells hk (h.cap_mem S).1)
      (foamIdeal_le_zeroIdeal (h.coeff_mul_cap k S))
    rwa [sub_mul, sub_add_sub_cancel] at this
  have hdeg : c * p S ∈ degreePart (d + (n - 2 * (S.card : ℤ))) :=
    mul_mem_homogeneousPart hd (h.cap_mem S).2
  have h₂ := proj_mem_ideal Gen.degree
    (fun a u v ρ hρ _ => relationsZero_homogeneous a u v ρ hρ) h₁ (d + (n - 2 * (S.card : ℤ)))
  rw [map_sub, proj_of_mem hdeg, if_pos rfl, proj_of_mem (smul_one_mem (k S)), if_neg (by omega),
    sub_zero] at h₂
  have := sub_mem h₂ h₁
  rwa [sub_sub_cancel] at this

end Model

end FoamCat.Sl2
