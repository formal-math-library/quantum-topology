/-
The count of a code forced by β-circles that leave a planar complement.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.AlphaCount

/-!
# The count from the β-circles

Next to the β-circles run two circles along each, and one more stands for the extra point.  When
every function on the α-arcs which has no flux into these circles is the difference of a function
on the faces that vanishes at the base point, the faces and β-circles number at least as the
crossings and the circuits of the base point ask.

## Main definitions

* `FloerTheory.BorderedUniqueness.betaNodes`: the functions on the circles next to the β-circles.

## Main results

* `FloerTheory.BorderedUniqueness.add_card_le_faces_card_add`: the inequality.
-/

noncomputable section

open Finset Function Module BorderedFloer HeegaardFloer BorderedFloer.CodeGluing
  FloerAnalysis.CodeDarts

namespace FloerTheory.BorderedUniqueness

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- Going straight at the end of the arc of an end. -/
def straightTurn (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (x : Fin m × ZMod 4) :
    Fin m × ZMod 4 :=
  ((edge x).1, (edge x).2 + 2)

/-- The functions which are constant along the circles next to the β-circles and at the extra
point, read on all ends. -/
def betaNodes (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) :
    Submodule ℚ (Fin m × ZMod 4 → ℚ) where
  carrier := {w | (∀ x, ¬IsAlphaEnd p₀ x → w (straightTurn edge x) = w x) ∧
    (∀ j, w (p₀, j) = w (p₀, 0)) ∧
    ∀ d, d.1 ≠ p₀ → IsAlphaEnd p₀ d → w d = w (d.1, d.2 - 1)}
  add_mem' ha hb := ⟨fun x hx => by simp [ha.1 x hx, hb.1 x hx],
    fun j => by simp [ha.2.1 j, hb.2.1 j], fun d hp hd => by simp [ha.2.2 d hp hd, hb.2.2 d hp hd]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c _ ha := ⟨fun x hx => by simp [ha.1 x hx], fun j => by simp [ha.2.1 j],
    fun d hp hd => by simp [ha.2.2 d hp hd]⟩

variable (hee : ∀ d, edge (edge d) = d)
  (hA : ∀ d, IsAlphaEnd p₀ d → IsAlphaEnd p₀ (edge d))

include hee in
/-- Going straight is injective. -/
theorem straightTurn_injective : Injective (straightTurn edge) := fun x y h => by
  refine Involutive.injective hee ?_
  simp only [straightTurn, Prod.mk.injEq] at h
  exact Prod.ext h.1 (add_right_cancel h.2)

include hee hA in
/-- Going straight keeps the ends off the α-curves. -/
theorem isAlphaEnd_straightTurn {x : Fin m × ZMod 4} :
    IsAlphaEnd p₀ (straightTurn edge x) ↔ IsAlphaEnd p₀ x :=
  isAlphaEnd_add_two.trans ⟨fun h => hee x ▸ hA _ h, hA x⟩

include hee hA in
/-- The differences of a face function across the α-arcs are orthogonal to the functions on the
circles next to the β-circles. -/
theorem sum_arcDiff_mul_betaNodes {v w : Fin m × ZMod 4 → ℚ} (hv : v ∈ faceFunctions edge)
    (hw : w ∈ betaNodes p₀ edge) :
    ∑ d, arcDiff edge {d | IsAlphaEnd p₀ d} v d * w d = 0 := by
  classical
  let sh : Fin m × ZMod 4 ≃ Fin m × ZMod 4 :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  set f : Fin m × ZMod 4 → ℚ := fun x =>
    if ¬IsAlphaEnd p₀ x then (v (x.1, x.2 + 1) - v x) * w x else 0 with hf
  set g : Fin m × ZMod 4 → ℚ := fun d => if d.1 = p₀ then w (p₀, 0) * v d else 0 with hg
  set h : Fin m × ZMod 4 → ℚ := fun x => if ¬IsAlphaEnd p₀ x then w x * v x else 0 with hh
  have hkey : ∀ x, f (straightTurn edge x) = h x - h (straightTurn edge x) := by
    intro x
    by_cases hx : IsAlphaEnd p₀ x
    · have ht := (isAlphaEnd_straightTurn hee hA).2 hx
      simp only [hf, hh, hx, ht, not_true, if_false, sub_zero]
    · have ht := fun h => hx ((isAlphaEnd_straightTurn hee hA).1 h)
      simp only [hf, hh, if_pos hx, if_pos (show ¬IsAlphaEnd p₀ (straightTurn edge x) from ht)]
      rw [hw.1 x hx, ← hv x]
      simp only [straightTurn, faceNext]
      rw [show (edge x).2 + 2 + 1 = (edge x).2 - 1 from
        (show ∀ j : ZMod 4, j + 2 + 1 = j - 1 by decide) _]
      ring
  have hbij := Finite.injective_iff_bijective.1 (straightTurn_injective hee)
  have hshift : ∀ x, arcDiff edge {d | IsAlphaEnd p₀ d} v (sh x) * w (sh x) =
      f x + (g (sh x) - g x) := by
    intro x
    show arcDiff edge _ v (x.1, x.2 + 1) * w (x.1, x.2 + 1) =
      f x + (g (x.1, x.2 + 1) - g x)
    have e : faceNext edge (edge (x.1, x.2 + 1)) = x := by simp [faceNext, hee]
    by_cases hp : x.1 = p₀
    · rw [arcDiff_of_mem v (show (x.1, x.2 + 1) ∈ {d | IsAlphaEnd p₀ d} from Or.inl hp),
        ← hv (edge (x.1, x.2 + 1)), e]
      have hx : IsAlphaEnd p₀ x := Or.inl hp
      simp only [hf, hg, hx, hp, if_true, not_true, if_false, hw.2.1 (x.2 + 1), zero_add]
      ring
    by_cases hx : IsAlphaEnd p₀ x
    · rw [arcDiff_of_notMem v (show (x.1, x.2 + 1) ∉ {d | IsAlphaEnd p₀ d} from
        (not_isAlphaEnd_of_mem hp hx).2)]
      simp [hf, hg, hx, hp]
    · rw [arcDiff_of_mem v (show (x.1, x.2 + 1) ∈ {d | IsAlphaEnd p₀ d} from
          (isAlphaEnd_of_not hx).2),
        ← hv (edge (x.1, x.2 + 1)), e, hw.2.2 (x.1, x.2 + 1) hp (isAlphaEnd_of_not hx).2]
      simp [hf, hg, hx, hp]
  rw [← sh.sum_comp, Finset.sum_congr rfl fun x _ => hshift x, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sh.sum_comp g, sub_self, add_zero, ← hbij.sum_comp f,
    Finset.sum_congr rfl fun x _ => hkey x, Finset.sum_sub_distrib, hbij.sum_comp h, sub_self]

include hee hA in
open Classical in
/-- Two values for each β-circle and one for the extra point fix a function on the circles next to
the β-circles. -/
theorem finrank_betaNodes_le {ι : Type*} [DecidableEq ι] {up : Fin m → ι}
    (hcirc : ∀ d e, ¬IsAlphaEnd p₀ d → ¬IsAlphaEnd p₀ e → up e.1 = up d.1 →
      ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = e.1) :
    finrank ℚ (betaNodes p₀ edge) ≤ 2 * ((univ.filter (· ≠ p₀)).image up).card + 1 := by
  set U := (univ.filter (· ≠ p₀)).image up
  have hU : ∀ u : U, ∃ p, p ≠ p₀ ∧ up p = u := fun u => by
    obtain ⟨p, hp, h⟩ := mem_image.1 u.2
    exact ⟨p, (mem_filter.1 hp).2, h⟩
  choose r hr hru using hU
  let L : betaNodes p₀ edge →ₗ[ℚ] (Option (U × Bool) → ℚ) :=
    { toFun := fun w o =>
        match o with
        | none => w.1 (p₀, 0)
        | some (u, b) => w.1 (r u, bif b then 1 else 3)
      map_add' := fun a b => funext fun o => by rcases o with _ | ⟨u, c⟩ <;> rfl
      map_smul' := fun c a => funext fun o => by rcases o with _ | ⟨u, c⟩ <;> rfl }
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun ⟨w, hw⟩ h0 => by
    have hp0 : ∀ j, w (p₀, j) = 0 := fun j => (hw.2.1 j).trans (congrFun h0 none)
    -- the ends off the α-curves
    have hbeta : ∀ x, ¬IsAlphaEnd p₀ x → w x = 0 := by
      intro x hx
      have hxp : x.1 ≠ p₀ := fun e => hx (Or.inl e)
      set u : U := ⟨up x.1, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hxp⟩)⟩
      set d : Fin m × ZMod 4 := (r u, 1)
      have hd : ¬IsAlphaEnd p₀ d := by simp [d, IsAlphaEnd, hr u]; decide
      have hd1 : w d = 0 := congrFun h0 (some (u, true))
      have hd3 : w (d.1, d.2 + 2) = 0 := congrFun h0 (some (u, false))
      have horb : ∀ k, ¬IsAlphaEnd p₀ ((straightTurn edge)^[k] d) ∧
          w ((straightTurn edge)^[k] d) = 0 := by
        intro k
        induction k with
        | zero => exact ⟨hd, hd1⟩
        | succ k ih =>
          rw [iterate_succ_apply']
          exact ⟨fun h => ih.1 ((isAlphaEnd_straightTurn hee hA).1 h), (hw.1 _ ih.1).trans ih.2⟩
      have hback : ∀ k, w (edge ((straightTurn edge)^[k] d)) = 0 := by
        intro k
        have hne : ∀ {y}, ¬IsAlphaEnd p₀ y → ¬IsAlphaEnd p₀ (edge y) := fun {y} hy h =>
          hy (hee y ▸ hA _ h)
        induction k with
        | zero =>
          have e : straightTurn edge (edge d) = (d.1, d.2 + 2) := by simp [straightTurn, hee]
          rw [iterate_zero_apply, ← hw.1 _ (hne hd), e, hd3]
        | succ k ih =>
          rw [← hw.1 _ (hne (horb (k + 1)).1)]
          convert ih using 2
          rw [iterate_succ_apply']
          simp [straightTurn, hee, add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl]
      obtain ⟨k, hk⟩ := hcirc d x hd hx (hru u).symm
      change ((straightTurn edge)^[k] d).1 = x.1 at hk
      set y := (straightTurn edge)^[k] d with hy
      have hy' := (horb k).1
      by_cases hxy : y = x
      · exact hxy ▸ (horb k).2
      · have h2 : x.2 = y.2 + 2 := by
          have hne2 : x.2 ≠ y.2 := fun e => hxy (Prod.ext hk e.symm)
          simp only [IsAlphaEnd, not_or] at hy' hx
          revert hne2
          obtain ⟨-, a0, a2⟩ := hx
          obtain ⟨-, b0, b2⟩ := hy'
          revert a0 a2 b0 b2
          generalize x.2 = i
          generalize y.2 = j
          revert i j
          decide
        have hxe : x = (y.1, y.2 + 2) := Prod.ext hk.symm h2
        rcases k with _ | k
        · rw [hxe]
          exact hd3
        · rw [hxe, hy, iterate_succ_apply']
          simp only [straightTurn, add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl, add_zero]
          exact hback k
    refine Subtype.ext (funext fun d => ?_)
    show w d = 0
    by_cases hp : d.1 = p₀
    · rw [show d = (p₀, d.2) from Prod.ext hp rfl]
      exact hp0 _
    · by_cases hd : IsAlphaEnd p₀ d
      · rw [hw.2.2 d hp hd]
        exact hbeta _ (not_isAlphaEnd_of_mem hp hd).1
      · exact hbeta d hd
  refine (LinearMap.finrank_le_finrank_of_injective hL).trans (le_of_eq ?_)
  rw [finrank_pi, Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
  ring

include hee hA in
/-- A face function without differences across the α-arcs is one on the circles next to the
β-circles. -/
theorem faceFunctions_inf_ker_le :
    faceFunctions edge ⊓ LinearMap.ker (arcDiff edge {d | IsAlphaEnd p₀ d}) ≤
      betaNodes p₀ edge := by
  rintro v ⟨hv, hk⟩
  have hacross : ∀ d, IsAlphaEnd p₀ d → v d = v (d.1, d.2 - 1) := fun d hd => by
    have h := congrFun (LinearMap.mem_ker.1 hk) d
    rw [arcDiff_of_mem v (show d ∈ {d | IsAlphaEnd p₀ d} from hd), Pi.zero_apply,
      sub_eq_zero] at h
    rw [h, ← hv (edge d)]
    simp [faceNext, hee]
  refine ⟨fun x hx => ?_, fun j => ?_, fun d _ hd => hacross d hd⟩
  · have hy : IsAlphaEnd p₀ ((edge x).1, (edge x).2 - 1) :=
      (isAlphaEnd_of_not fun h => hx (hee x ▸ hA _ h)).1
    rw [← hv x, straightTurn]
    simp only [faceNext]
    rw [hacross _ hy, show (edge x).2 - 1 - 1 = (edge x).2 + 2 from
      (show ∀ j : ZMod 4, j - 1 - 1 = j + 2 by decide) _]
  · have h : ∀ i, v (p₀, i) = v (p₀, i - 1) := fun i => hacross (p₀, i) (Or.inl rfl)
    have h1 : v (p₀, 1) = v (p₀, 0) := by simpa using h 1
    have h2 : v (p₀, 2) = v (p₀, 1) := by simpa [show (2 : ZMod 4) - 1 = 1 from rfl] using h 2
    have h3 : v (p₀, 3) = v (p₀, 2) := by simpa [show (3 : ZMod 4) - 1 = 2 from rfl] using h 3
    rcases (show ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) j with
      rfl | rfl | rfl | rfl <;> simp [h1, h2, h3]

include hee hA in
/-- **A planar complement of the β-circles bounds the crossings.** -/
theorem add_card_le_faces_card_add (hne : ∀ d, edge d ≠ d) {ι : Type*} [DecidableEq ι]
    {up : Fin m → ι} {P : Finset (Fin m × ZMod 4)}
    (hcirc : ∀ d e, ¬IsAlphaEnd p₀ d → ¬IsAlphaEnd p₀ e → up e.1 = up d.1 →
      ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = e.1)
    (hexact : ∀ z ∈ arcFunctions edge {d | IsAlphaEnd p₀ d},
      (∀ w ∈ betaNodes p₀ edge, ∑ d, z d * w d = 0) →
        ∃ v ∈ faceFunctions edge, (∀ d ∈ P, v d = 0) ∧
          arcDiff edge {d | IsAlphaEnd p₀ d} v = z) :
    m + (P.image (faceOf edge)).card ≤
      (faces edge P).card + 2 * ((univ.filter (· ≠ p₀)).image up).card := by
  classical
  set Q : Set (Fin m × ZMod 4) := {d | IsAlphaEnd p₀ d}
  have hQ : ∀ d ∈ Q, edge d ∈ Q := hA
  set V := arcFunctions edge Q
  set W := (betaNodes p₀ edge).map (arcDiff edge Q)
  -- the functions on the faces that vanish at the base point
  let F₀ : Submodule ℚ (Fin m × ZMod 4 → ℚ) :=
    faceFunctions edge ⊓
      { carrier := {v | ∀ d ∈ P, v d = 0}
        add_mem' := fun ha hb d hd => by simp [ha d hd, hb d hd]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ ha d hd => by simp [ha d hd] }
  have hF₀ : finrank ℚ F₀ ≤ (faces edge P).card := by
    refine finrank_le_card_image hee inf_le_left fun v hv h0 => funext fun d => ?_
    by_cases hd : d ∈ P
    · exact hv.2 d hd
    · exact h0 d (mem_filter.2 ⟨mem_univ _, hd⟩)
  -- the functions without flux are the differences
  let Ψ : V →ₗ[ℚ] (W →ₗ[ℚ] ℚ) := LinearMap.mk₂ ℚ (fun z y => ∑ d, z.1 d * y.1 d)
    (fun a b y => by simp [add_mul, sum_add_distrib])
    (fun c a y => by simp [mul_sum, mul_assoc])
    (fun a y y' => by simp [mul_add, sum_add_distrib])
    (fun c a y => by simp [mul_sum, mul_left_comm])
  have hker : finrank ℚ (LinearMap.ker Ψ) ≤ (faces edge P).card := by
    refine (le_trans ?_ ((Submodule.finrank_map_le (arcDiff edge Q) F₀).trans hF₀))
    have hmem : ∀ z : LinearMap.ker Ψ, z.1.1 ∈ F₀.map (arcDiff edge Q) := fun z => by
      obtain ⟨v, hv, hv0, hvz⟩ := hexact z.1.1 z.1.2 fun w hw => by
        have h := LinearMap.congr_fun (LinearMap.mem_ker.1 z.2)
          ⟨_, Submodule.mem_map_of_mem hw⟩
        change ∑ d, z.1.1 d * arcDiff edge Q w d = 0 at h
        rw [sum_mul_arcDiff hee z.1.2] at h
        linarith
      exact ⟨v, ⟨hv, hv0⟩, hvz⟩
    let J : LinearMap.ker Ψ →ₗ[ℚ] F₀.map (arcDiff edge Q) :=
      { toFun := fun z => ⟨_, hmem z⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.finrank_le_finrank_of_injective
      (show Injective J from fun a b h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h'))
  have hrank : finrank ℚ (LinearMap.range Ψ) ≤ finrank ℚ W :=
    (Submodule.finrank_le _).trans (le_of_eq Subspace.dual_finrank_eq)
  have hsplit := LinearMap.finrank_range_add_finrank_ker Ψ
  -- a function for each circuit of the base point
  have hψ : ∀ F : P.image (faceOf edge), ∃ ψ ∈ betaNodes p₀ edge ⊓ LinearMap.ker (arcDiff edge Q),
      ∀ d ∈ P, ψ d = if faceOf edge d = F.1 then 1 else 0 := by
    intro F
    set u : Fin m × ZMod 4 → ℚ := fun d => if faceOf edge d = F.1 then 1 else 0
    have hu : u ∈ faceFunctions edge := fun d => by
      simp only [u, faceOf_eq_of_mem hee ((mem_faceOf_iff hee).2
        ⟨1, rfl⟩ : faceNext edge d ∈ faceOf edge d)]
    obtain ⟨v, hv, hv0, hvz⟩ := hexact _ (arcDiff_mem hee hQ u) fun w hw =>
      sum_arcDiff_mul_betaNodes hee hA hu hw
    have hk : u - v ∈ faceFunctions edge ⊓ LinearMap.ker (arcDiff edge Q) :=
      ⟨Submodule.sub_mem _ hu hv, LinearMap.mem_ker.2 (by rw [map_sub, hvz, sub_self])⟩
    exact ⟨u - v, ⟨faceFunctions_inf_ker_le hee hA hk, hk.2⟩, fun d hd => by simp [u, hv0 d hd]⟩
  choose ψ hψm hψv using hψ
  have hb : (P.image (faceOf edge)).card ≤
      finrank ℚ ↥(betaNodes p₀ edge ⊓ LinearMap.ker (arcDiff edge Q)) := by
    rw [← Fintype.card_coe]
    refine LinearIndependent.fintype_card_le_finrank (b := fun F => (⟨ψ F, hψm F⟩ :
      ↥(betaNodes p₀ edge ⊓ LinearMap.ker (arcDiff edge Q)))) ?_
    refine Fintype.linearIndependent_iff.2 fun c hc F => ?_
    obtain ⟨d, hd, hdF⟩ := mem_image.1 F.2
    have h := congrFun (congrArg Subtype.val hc) d
    simpa [Finset.sum_apply, hψv _ d hd, hdF, ← Subtype.ext_iff] using h
  have hnodes := finrank_betaNodes_le hee hA hcirc
  have hmap := finrank_map_arcDiff_add (edge := edge) (Q := Q) (betaNodes p₀ edge)
  have hall : (univ.filter (· ∈ Q)).card + (univ.filter (· ∈ {d | ¬IsAlphaEnd p₀ d})).card =
      4 * m := by
    rw [show univ.filter (· ∈ {d | ¬IsAlphaEnd p₀ d}) = univ.filter (fun d => ¬d ∈ Q) from rfl,
      card_filter_add_card_filter_not, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  have hcount := card_filter_not_isAlphaEnd p₀
  have hhalf := two_mul_finrank_arcFunctions hee hQ hne
  have hm : 0 < m := p₀.pos
  simp only [V, W] at hsplit hrank hker
  omega

end FloerTheory.BorderedUniqueness

end
