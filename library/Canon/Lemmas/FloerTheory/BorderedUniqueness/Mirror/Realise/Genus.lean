/-
The genus of the glued squares of a realisable code.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Curves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Faces
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Squares.Euler
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.EulerType

/-!
# The genus of the glued squares of a code

The points of corners of the glued squares are the crossings, the middles of the arcs, the middles
of the faces, the centres of the big squares and the middles of their sides.  With the equation of
a realisable code this makes the Euler characteristic that of genus `g + 1`.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.connectedSpace_codeSquares`: the surface is connected.
* `FloerTheory.BorderedUniqueness.Realise.genus_spec`: its genus is `g + 1`.
-/

noncomputable section

open Set Function Equiv Equiv.Perm BorderedFloer HeegaardFloer AlgebraicTopology

namespace FloerTheory.BorderedUniqueness.Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

variable {he : Involutive edge} {ρ : Perm (Fin m × ZMod 4)} {r : ℕ}

/-- **The glued squares of a realisable code are connected.** -/
theorem connectedSpace_codeSquares (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P r) :
    ConnectedSpace (codeSquares he (facePerm edge he * ρ)).Space := by
  set σ := facePerm edge he * ρ
  have hz : ∀ (d : Fin m × ZMod 4) (z : ℂ), z ∈ bigSquare →
      bigPt (facePerm edge he) σ d z ∈ bigPt (facePerm edge he) σ d '' bigSquare := fun d z hz =>
    mem_image_of_mem _ hz
  have hconv : IsPreconnected bigSquare := by
    have e : bigSquare = Complex.equivRealProdCLM.symm '' (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) := by
      ext z
      constructor
      · exact fun hz => ⟨(z.re, z.im), hz, Complex.ext (by simp) (by simp)⟩
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        exact ⟨⟨by simpa using hab.1.1, by simpa using hab.1.2⟩, by simpa using hab.2.1,
          by simpa using hab.2.2⟩
    exact e ▸ (isPreconnected_Icc.prod isPreconnected_Icc).image _
      Complex.equivRealProdCLM.symm.continuous.continuousOn
  have h0 : (0 : ℂ) ∈ bigSquare := by simp [bigSquare]
  have : Nonempty (codeSquares he σ).Space := ⟨bigPt _ _ (p₀, 0) 0⟩
  rw [connectedSpace_iff_clopen]
  refine ⟨inferInstance, fun U hU => ?_⟩
  -- a corner is in `U` when its big square is
  set R : Fin m × ZMod 4 → Prop := fun d => bigPt (facePerm edge he) σ d 0 ∈ U
  have hR : ∀ d, ∀ z ∈ bigSquare, (bigPt (facePerm edge he) σ d z ∈ U ↔ R d) := by
    intro d z hzm
    have hpre := hconv.image _ (continuous_bigPt (ν := facePerm edge he) (σ := σ) d).continuousOn
    constructor <;> intro hx
    · exact hpre.subset_isClopen hU ⟨_, hz d z hzm, hx⟩ (hz d 0 h0)
    · exact hpre.subset_isClopen hU ⟨_, hz d 0 h0, hx⟩ (hz d z hzm)
  have hsucc : ∀ d, R (d.1, d.2 + 1) ↔ R d := fun d => by
    rw [← hR d _ h0]
    have e := bigPt_axis (ν := facePerm edge he) (σ := σ) d (v := 0) (by norm_num)
    simp only [Complex.ofReal_zero, zero_mul] at e
    rw [e]
  have hface : ∀ d, R (faceNext edge d) ↔ R d := fun d => by
    have e := bigPt_near (ν := facePerm edge he) (σ := σ) d (v := 0) (by norm_num)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add] at e
    rw [← hR d 2 (by simp [bigSquare]), e, hR _ _ (by simp [bigSquare])]
    exact Iff.rfl
  have hedge : ∀ d, R (edge d) ↔ R d := fun d => by
    have e : ((faceNext edge d).1, (faceNext edge d).2 + 1) = edge d := by simp [faceNext]
    rw [← e, hsucc, hface]
  have hσ : ∀ d, R (σ d) ↔ R d := fun d => by
    have e := bigPt_far (ν := facePerm edge he) (σ := σ) d (v := 2) (by norm_num)
    rw [← hR d (2 + (2 : ℝ) * Complex.I) (by simp [bigSquare]), e,
      hR _ _ (by simp [bigSquare])]
  have hP : ∀ d ∈ P, (R d ↔ R (p₀, 0)) := fun d hd =>
    (sameCycle_congr (f := σ) (fun d => (R d : Prop)) (fun d => propext (hσ d))
      (hρ.sameCycle _ h.base_mem _ hd)).to_iff
  have hall : ∀ d, (R d ↔ R (p₀, 0)) :=
    h.face_induction (fun d => R d ↔ R (p₀, 0)) hP (fun d => by rw [hface]) fun d => by rw [hedge]
  by_cases hb : R (p₀, 0)
  · refine Or.inr (eq_univ_of_forall fun x => ?_)
    obtain ⟨d, z, hzm, rfl⟩ := exists_bigPt x
    exact (hR d z hzm).2 ((hall d).2 hb)
  · refine Or.inl (eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨d, z, hzm, rfl⟩ := exists_bigPt x
    exact hb ((hall d).1 ((hR d z hzm).1 hx))

/-- The kinds of points of corners. -/
abbrev VertexKind (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (he : Involutive edge)
    (ρ : Perm (Fin m × ZMod 4)) : Type :=
  Fin m ⊕ Quotient (SameCycle.setoid he.toPerm) ⊕
    Quotient (SameCycle.setoid (facePerm edge he * ρ)) ⊕ (Fin m × ZMod 4) ⊕ (Fin m × ZMod 4) ⊕
      Quotient (SameCycle.setoid ρ)

/-- The kind of the point of a corner. -/
def vertexKind (he : Involutive edge) (ρ : Perm (Fin m × ZMod 4)) (c : Sub m × ZMod 4) :
    VertexKind edge he ρ :=
  let d := c.1.1
  let d' : Fin m × ZMod 4 := (d.1, d.2 + 1)
  let k := c.1.2
  let E (e : Fin m × ZMod 4) : VertexKind edge he ρ := .inr (.inl (Quotient.mk _ e))
  let S (e : Fin m × ZMod 4) : VertexKind edge he ρ := .inr (.inr (.inr (.inr (.inl e))))
  let T (e : Fin m × ZMod 4) : VertexKind edge he ρ :=
    .inr (.inr (.inr (.inr (.inr (Quotient.mk _ e)))))
  if c.2 = 0 then
    if k = 0 then .inl d.1 else if k = 1 then E d else if k = 3 then E d'
    else .inr (.inr (.inl (Quotient.mk _ d)))
  else if c.2 = 2 then .inr (.inr (.inr (.inl d)))
  else if c.2 = 1 then
    if k = 0 then S d else if k = 3 then S d' else if k = 1 then T d
    else T ((facePerm edge he).symm d)
  else
    if k = 1 then S d else if k = 0 then S d' else if k = 2 then T d
    else T ((facePerm edge he).symm d)

theorem vertexKind_rot (c : Sub m × ZMod 4) :
    vertexKind he ρ ((codeSquares he (facePerm edge he * ρ)).rot c) = vertexKind he ρ c := by
  obtain ⟨⟨d, k⟩, i⟩ := c
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl
  · rw [rot_zero]
    rcases zmod_four_cases k with rfl | rfl | rfl | rfl
    · simp +decide [vertexKind, sideMap_symm_zero]
    · simp +decide [vertexKind, sideMap_symm_one]
    · simp +decide [vertexKind, sideMap_symm_two]
      exact Quotient.sound (sameCycle_apply_left.2 (.refl (facePerm edge he * ρ) d))
    · simp +decide [vertexKind, sideMap_symm_three, facePerm_symm_apply]
      exact Quotient.sound (sameCycle_apply_left.2 (.refl he.toPerm _))
  · rw [rot_one]
    rcases zmod_four_cases k with rfl | rfl | rfl | rfl
    · simp +decide [vertexKind, sideMap_zero]
    · simp +decide [vertexKind, sideMap_one]
    · simp +decide [vertexKind, sideMap_two]
      rw [show (facePerm edge he * ρ).symm d = ρ.symm ((facePerm edge he).symm d) from rfl]
      exact Quotient.sound (s := SameCycle.setoid ρ) ⟨1, by simp⟩
    · simp +decide [vertexKind, sideMap_three]
  · rw [rot_two]
    simp +decide [vertexKind]
  · rw [rot_three]
    rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
      simp +decide [vertexKind, show (-1 : ZMod 4) = 3 from rfl]

/-- The points of corners are those of the six kinds. -/
theorem card_vertices :
    Nat.card (Quotient (SameCycle.setoid (codeSquares he (facePerm edge he * ρ)).rot)) =
      Nat.card (VertexKind edge he ρ) := by
  set S := codeSquares he (facePerm edge he * ρ)
  have step : ∀ {a b}, S.rot a = b → S.rot.SameCycle a b := fun h => ⟨1, by simpa using h⟩
  have hcross : ∀ (p : Fin m) (j : ℕ),
      S.rot.SameCycle (((p, 0), 0), 0) (((p, (j : ZMod 4)), 0), 0) := by
    intro p j
    induction j with
    | zero => exact SameCycle.refl _ _
    | succ j ih => exact ih.trans (step (by simp [S, rot_zero, sideMap_symm_zero]))
  have hmid : ∀ d, S.rot.SameCycle ((d, 3), 0) (((edge (d.1, d.2 + 1)), 1), 0) := fun d =>
    step (by simp [S, rot_zero, sideMap_symm_three, facePerm_symm_apply])
  have hE : ∀ d : Fin m × ZMod 4, S.rot.SameCycle ((d, 1), 0) ((edge d, 1), 0) := fun d =>
    (step (b := (((d.1, d.2 - 1), 3), 0)) (by simp [S, rot_zero, sideMap_symm_one])).trans
      (by simpa using hmid (d.1, d.2 - 1))
  let f : VertexKind edge he ρ → Quotient (SameCycle.setoid S.rot) :=
    Sum.elim (fun p => Quotient.mk _ (((p, 0), 0), 0)) <|
    Sum.elim (Quotient.map (fun d => ((d, 1), 0)) fun x y h =>
      sameCycle_map (g := S.rot) _ hE h) <|
    Sum.elim (Quotient.map (fun d => ((d, 2), 0)) fun x y h => sameCycle_map (g := S.rot) _ (fun d =>
      step (a := ((d, 2), 0)) (by simp [S, rot_zero, sideMap_symm_two])) h) <|
    Sum.elim (fun d => Quotient.mk _ ((d, 0), 2)) <|
    Sum.elim (fun d => Quotient.mk _ ((d, 0), 1))
      (Quotient.map (fun d => ((d, 1), 1)) fun x y h => sameCycle_map (g := S.rot)
        (fun d : Fin m × ZMod 4 => (((d, 1), 1) : Sub m × ZMod 4)) (fun d => by
        refine SameCycle.symm ?_
        refine (step (a := ((ρ d, 1), 1)) (b := ((facePerm edge he (ρ d), 3), 3))
          (by simp [S, rot_one, sideMap_one])).trans ?_
        refine (step (b := ((facePerm edge he (ρ d), 2), 1))
          (by simp [S, rot_three]; rfl)).trans ?_
        refine (step (b := ((d, 2), 3)) (by
          simp only [S, rot_one, sideMap_two]
          rw [show (facePerm edge he * ρ).symm (facePerm edge he (ρ d)) = d from
            (facePerm edge he * ρ).symm_apply_apply d])).trans ?_
        exact step (by simp [S, rot_three]; rfl)) h)
  let k : Quotient (SameCycle.setoid S.rot) → VertexKind edge he ρ :=
    Quotient.lift (vertexKind he ρ) fun a b h => (sameCycle_congr _ vertexKind_rot h).symm
  refine (Nat.card_congr ⟨f, k, ?_, ?_⟩).symm
  · rintro (p | x | x | d | d | x)
    · simp [f, k, vertexKind]
    · induction x using Quotient.ind with
      | _ d => simp +decide [f, k, vertexKind]
    · induction x using Quotient.ind with
      | _ d => simp +decide [f, k, vertexKind]
    · simp +decide [f, k, vertexKind]
    · simp +decide [f, k, vertexKind]
    · induction x using Quotient.ind with
      | _ d => simp +decide [f, k, vertexKind]
  · intro q
    induction q using Quotient.ind with
    | _ c =>
      obtain ⟨⟨⟨p, j⟩, k'⟩, i⟩ := c
      rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases k' with rfl | rfl | rfl | rfl <;>
        simp +decide [f, k, vertexKind]
      all_goals apply Quotient.sound
      all_goals set d : Fin m × ZMod 4 := (p, j) with hd
      · show S.rot.SameCycle _ _
        simpa [hd] using hcross p j.val
      · exact (hE _).trans (hmid d).symm
      · exact (step (b := ((d, 3), 3)) (by simp [S, rot_one, sideMap_one])).trans
          (step (by simp [S, rot_three, show (3 : ZMod 4) - 1 = 2 from rfl]))
      · exact ((step (b := (((p, j + 1), 1), 3))
          (by simp [S, hd, rot_one, sideMap_three])).trans
          (step (by simp [S, rot_three]))).symm
      · exact step (by simp [S, rot_two])
      · exact (step (b := ((d, 1), 2)) (by simp [S, rot_two])).trans
          (step (by simp [S, rot_two]; rfl))
      · exact (step (a := ((d, 3), 2)) (by simp [S, rot_two]; rfl)).symm
      · exact step (by simp [S, hd, rot_one, sideMap_zero])
      · exact (step (a := ((d, 1), 3)) (by simp [S, rot_three])).symm
      · exact (step (a := ((d, 2), 3)) (by simp [S, rot_three]; rfl)).symm
      · exact step (by simp [S, rot_one, sideMap_one])

/-- An involution without fixed points has half as many cycles as points. -/
theorem card_cycles_involutive (hne : ∀ d, edge d ≠ d) :
    Nat.card (Quotient (SameCycle.setoid he.toPerm)) = 2 * m := by
  classical
  have : Fintype (Quotient (SameCycle.setoid he.toPerm)) := Fintype.ofFinite _
  have hfib : ∀ q, (Finset.univ.filter fun d : Fin m × ZMod 4 =>
      Quotient.mk (SameCycle.setoid he.toPerm) d = q).card = 2 := fun q => by
    induction q using Quotient.ind with
    | _ d =>
      rw [← Finset.card_pair (hne d).symm]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := (Quotient.exact hx).symm.exists_nat_pow_eq
        rw [Perm.coe_pow] at hi
        subst hi
        rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · left
          show (edge)^[j + j] d = d
          rw [← two_mul, iterate_mul, show edge^[2] = id from funext he, iterate_id, id]
        · right
          show (edge)^[2 * j + 1] d = edge d
          rw [iterate_succ_apply', iterate_mul, show edge^[2] = id from funext he, iterate_id, id]
      · rintro (rfl | rfl)
        · rfl
        · exact Quotient.sound (sameCycle_apply_left.2 (.refl he.toPerm d))
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m × ZMod 4)))
    (t := Finset.univ) (f := Quotient.mk (SameCycle.setoid he.toPerm)) (fun d _ => Finset.mem_univ _)
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, ZMod.card] at h
  rw [Nat.card_eq_fintype_card]
  omega

/-- The middles of the faces: one for each other face and one for all marked faces. -/
theorem card_faceMiddles (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P r) :
    Nat.card (Quotient (SameCycle.setoid (facePerm edge he * ρ))) = (faces edge P).card + 1 := by
  classical
  let K : Quotient (SameCycle.setoid (facePerm edge he * ρ)) →
      Option (Finset (Fin m × ZMod 4)) :=
    Quotient.lift (faceKey edge P) fun a b hab => (faceKey_eq_iff h hρ a b).2 hab
  have hK : Injective K := fun a b => by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact fun e => Quotient.sound ((faceKey_eq_iff h hρ _ _).1 e)
  have hrange : range K = ↑(insert none ((faces edge P).image some)) := by
    ext o
    simp only [mem_range, Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image,
      Finset.mem_coe, faces, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quotient.ind with
      | _ d =>
        by_cases hd : d ∈ P
        · simp [K, faceKey, hd]
        · exact Or.inr ⟨_, ⟨d, hd, rfl⟩, by simp [K, faceKey, hd]⟩
    · rintro (rfl | ⟨_, ⟨d, hd, rfl⟩, rfl⟩)
      · exact ⟨Quotient.mk _ (p₀, 0), by simp [K, faceKey, h.base_mem]⟩
      · exact ⟨Quotient.mk _ d, by simp [K, faceKey, hd]⟩
  have hcard := Nat.card_range_of_injective hK
  rw [hrange, Nat.card_coe_set_eq, ncard_coe_finset, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective _)] at hcard
  exact hcard.symm

/-- **The Euler characteristic is that of genus `g + 1`.** -/
theorem eulerCharacteristic_codeSquares (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P (P.image (faceOf edge)).card) :
    eulerCharacteristic (codeSquares he (facePerm edge he * ρ)).Space = -2 * (g : ℤ) := by
  have hne := h.edge_ne
  rw [SquareGluing.eulerCharacteristic_space, card_vertices]
  have h1 := card_cycles_involutive (he := he) hne
  have h2 := card_faceMiddles h hρ
  have h3 := hρ.card_cycles
  have h4 := h.genus_eq
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin m),
    Nat.card_eq_fintype_card (α := ZMod 4), Fintype.card_fin, ZMod.card] at h3 ⊢
  push_cast
  omega

/-- **The glued squares have genus `g + 1`.** -/
theorem genus_spec (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P (P.image (faceOf edge)).card) :
    Nonempty ((codeSquares he (facePerm edge he * ρ)).Space ≃ₜ
      frontier (Manifold3.handlebody (1 + g))) := by
  have := connectedSpace_codeSquares h hρ
  obtain ⟨k, hk⟩ := StableMappingClass.Moduli.exists_isOfType
    (codeSquares he (facePerm edge he * ρ)).Space
  have hχ := eulerCharacteristic_codeSquares h hρ
  rw [hk.eulerCharacteristic_eq_of_punctured] at hχ
  have hk' : k = 1 + g := by omega
  exact Surface.nonempty_homeomorph_of_isOfType (hk' ▸ hk)
    (Manifold3.isOfType_frontier_handlebody (1 + g))

end FloerTheory.BorderedUniqueness.Realise

end
