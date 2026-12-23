/-
The triple of a thin knot and a point of its axis is the triple of cords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisClosing
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Universal
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family

/-!
# The cords of a thin knot

The chords from a point of the axis to the strands at one slice, with those back to the point, are a
universal frame for the word along the knot, up to signs.  So the triple of the knot and the point
is the triple of cords.

## Main result

* `KnotContact.Thin.IsAxisTriple.exists_areIsomorphicFixingTorus`
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

open Cord

section Frames

variable {n : ℕ} {S H H' : Type} [Ring S] [AddCommGroup H] [Module S H] [AddCommGroup H']
  [Module Sᵐᵒᵖ H'] {μ : H →+ H' →+ S} {τ τ' : Multiplicative (ℤ × ℤ) →* S}
  {w : List (Fin (n - 1) × Bool)}

private theorem scaleFrame_eq_iff {c d : Fin n → ℤˣ × Multiplicative (ℤ × ℤ)}
    {F G : (Fin n → H) × (Fin n → H')} : scaleFrame (signed τ) c F = scaleFrame (signed τ) d G ↔
      F = scaleFrame (signed τ) (c⁻¹ * d) G := by
  have h1 (F : (Fin n → H) × (Fin n → H')) : scaleFrame (signed τ) 1 F = F := by
    simp [scaleFrame]
  have h2 (c d : Fin n → ℤˣ × Multiplicative (ℤ × ℤ)) (F : (Fin n → H) × (Fin n → H')) :
      scaleFrame (signed τ) c (scaleFrame (signed τ) d F) = scaleFrame (signed τ) (c * d) F :=
    scaleFrame_scaleFrame c d F
  constructor
  · intro h
    rw [← h2, ← h, h2, inv_mul_cancel, h1]
  · rintro rfl
    rw [h2, mul_inv_cancel_left]

private theorem scaleFrame_one (ε : Fin n → ℤˣ) (F : (Fin n → H) × (Fin n → H')) :
    scaleFrame (signed τ) (fun i => (ε i, 1)) F = (ε • F.1, ε • F.2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show (signed τ (ε i, 1) : S) • F.1 i = ε i • F.1 i
    rw [coe_signed, map_one, smul_assoc, one_smul, Units.smul_def]
  · show op (signed τ (ε i, 1)⁻¹ : S) • F.2 i = ε i • F.2 i
    rw [coe_signed, Prod.snd_inv, inv_one, map_one, op_smul, smul_assoc, op_one, one_smul,
      Prod.fst_inv, Int.units_inv_eq_self, Units.smul_def]

private theorem map_meridian {χ : Multiplicative (ℤ × ℤ) →* ℤˣ}
    (hτ : ∀ γ, τ' γ = signed τ (χ γ, γ)) (hχ : χ (ofAdd (0, 1)) = -1) :
    τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1)) := by
  rw [hτ, coe_signed, show (ofAdd (0, -1) : Multiplicative (ℤ × ℤ)) = (ofAdd (0, 1))⁻¹ from rfl,
    map_inv, hχ]
  simp

/-- Signs of the classes of the torus may be moved into the frame. -/
private theorem isClosedFrame_iff {χ : Multiplicative (ℤ × ℤ) →* ℤˣ}
    (hτ : ∀ γ, τ' γ = signed τ (χ γ, γ)) (hχ : χ (ofAdd (0, 1)) = -1)
    {c : Fin n → ℤˣ × Multiplicative (ℤ × ℤ)} {ε : Fin n → ℤˣ}
    (hε : ∀ i, ε (strandPerm w i) = (c i).1 * χ (c i).2 * ε i) (hμ : IsPairing μ)
    {F : (Fin n → H) × (Fin n → H')} :
    IsClosedFrame τ' μ w (fun i => (c i).2⁻¹) (ε • F.1, ε • F.2) ↔
      (∀ i, μ (F.1 i) (F.2 i) = 1 + τ (ofAdd (0, 1))) ∧
        F = scaleFrame (signed τ) c (moveWord τ' μ w F) := by
  have h2 : 1 - τ' (ofAdd (0, 1)) = 1 + τ (ofAdd (0, 1)) := by
    rw [hτ, coe_signed, hχ]
    simp
  have h3 (γ) : τ' γ⁻¹ = (signed τ (χ γ, γ)⁻¹ : Sˣ) := by
    rw [hτ, map_inv χ]
    rfl
  set e : Fin n → ℤˣ × Multiplicative (ℤ × ℤ) := fun i => (ε i, 1)
  have h4 : ((fun i => (χ (c i).2⁻¹, (c i).2⁻¹)) * e)⁻¹ * (e ∘ strandPerm w) = c := by
    refine funext fun i => Prod.ext ?_ (by simp [e])
    show (χ (c i).2⁻¹ * ε i)⁻¹ * ε (strandPerm w i) = (c i).1
    rw [hε, map_inv]
    generalize χ (c i).2 = a, ε i = b, (c i).1 = d
    decide +revert
  have h5 : moveWord τ' μ w (ε • F.1, ε • F.2) =
      scaleFrame (signed τ) (fun i => (χ (c i).2⁻¹, (c i).2⁻¹)) (ε • F.1, ε • F.2) ↔
        F = scaleFrame (signed τ) c (moveWord τ' μ w F) := by
    rw [← scaleFrame_one (τ := τ), hμ.moveWord_scaleFrame (commute_signed (map_meridian hτ hχ)),
      scaleFrame_scaleFrame, eq_comm]
    exact scaleFrame_eq_iff.trans
      (iff_of_eq (congrArg (fun d => F = scaleFrame (signed τ) d (moveWord τ' μ w F)) h4))
  have h6 (i) : μ ((ε • F.1) i) ((ε • F.2) i) = μ (F.1 i) (F.2 i) := by
    show μ ((ε i : ℤ) • F.1 i) ((ε i : ℤ) • F.2 i) = _
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, zsmul_zsmul_self]
  rw [← h5]
  constructor
  · intro h
    exact ⟨fun i => by rw [← h6, ← h2, ← h.self], Prod.ext
      (funext fun i => (h.left i).trans (congrArg (· • _) (hτ _)))
      (funext fun i => (h.right i).trans (congrArg (op · • _) (h3 _)))⟩
  · rintro ⟨h8, h7⟩
    exact { hμ with
      self := fun i => by rw [h6, h8, h2]
      left := fun i => (congrFun (congrArg Prod.fst h7) i).trans (congrArg (· • _) (hτ _).symm)
      right := fun i =>
        (congrFun (congrArg Prod.snd h7) i).trans (congrArg (op · • _) (h3 _).symm) }

end Frames

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {X : ZMod (2 * m) → Fin n → ℤˣ} {Y : ZMod (2 * m) → OffDiag (Fin n) → ℤˣ}

/-- The chord from the point to the strand `i` at the slice `s` in the left module. -/
private def leftVector (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂) (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂)
    (s : ZMod (2 * m)) (i : Fin n) :
    (B₀ →₀ CokernelRing T.pure) ⧸ leftRelations T.pure T.toKnot :=
  leftClass T.pure T.toKnot (Finsupp.single (N.toNarrow (s, i)) 1)

/-- The chord to the point from the strand `i` at the slice `s` in the right module. -/
private def rightVector (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂) (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂)
    (s : ZMod (2 * m)) (i : Fin n) :
    (C₁ →₀ CokernelRing T.pure) ⧸ rightRelations T.pure T.fromKnot :=
  rightClass T.pure T.fromKnot (Finsupp.single (N.fromNarrow (s, i)) 1)

private theorem isLeftStep_leftVector (s : ZMod (2 * m)) : T.IsLeftStep N (toCokernelRing T.pure) s
    (leftVector T N s) (leftVector T N (s + 1)) :=
  ⟨⟨⟨leftClass T.pure T.toKnot, leftClass_add⟩, leftClass_smul⟩, fun _ => ⟨rfl, rfl,
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, rfl⟩)⟩⟩

private theorem isRightStep_rightVector (s : ZMod (2 * m)) :
    T.IsRightStep N (toCokernelRing T.pure) s (rightVector T N s) (rightVector T N (s + 1)) :=
  ⟨⟨⟨rightClass T.pure T.fromKnot, rightClass_add⟩, fun r => rightClass_smul r.unop⟩, fun _ =>
    ⟨rfl, rfl, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, rfl⟩)⟩⟩

private theorem map_pure_toCokernelRing (a : A₁) : toCokernelRing T.pure (T.pure a) = 0 :=
  (RingQuot.mkRingHom_rel ⟨_, rfl, rfl⟩).trans (map_zero _)

private theorem IsAxisTriple.span_leftVector (h : IsAxisTriple N C β q T) (s : ZMod (2 * m)) :
    Submodule.span (CokernelRing T.pure) (range (leftVector T N s)) = ⊤ := by
  set P := Submodule.span (CokernelRing T.pure) (range (leftVector T N s))
  rw [← top_le_iff, ← span_leftClass_single, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  obtain ⟨⟨t, i⟩, rfl⟩ := N.toNarrow.surjective b
  exact (Submodule.Quotient.mk_eq_zero P).1 (congrFun (congrFun (eq_of_steps
    (fun _ => h.exists_leftEquiv (_ ⧸ P) fun _ => map_pure_toCokernelRing _) (s := s)
    (fun t => (isLeftStep_leftVector t).map P.mkQ) (W := 0)
    (fun t => ⟨0, fun i => ⟨rfl, rfl, rfl⟩⟩)
    (funext fun i => (Submodule.Quotient.mk_eq_zero P).2 (Submodule.subset_span ⟨i, rfl⟩))) t) i)

private theorem IsAxisTriple.span_rightVector (h : IsAxisTriple N C β q T) (s : ZMod (2 * m)) :
    Submodule.span (CokernelRing T.pure)ᵐᵒᵖ (range (rightVector T N s)) = ⊤ := by
  set P := Submodule.span (CokernelRing T.pure)ᵐᵒᵖ (range (rightVector T N s))
  rw [← top_le_iff, ← span_rightClass_single, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  obtain ⟨⟨t, i⟩, rfl⟩ := N.fromNarrow.surjective b
  exact (Submodule.Quotient.mk_eq_zero P).1 (congrFun (congrFun (eq_of_steps
    (fun _ => h.exists_rightEquiv (_ ⧸ P) fun _ => map_pure_toCokernelRing _) (s := s)
    (fun t => (isRightStep_rightVector t).map P.mkQ) (W := 0)
    (fun t => ⟨0, fun i => ⟨rfl, rfl, rfl⟩⟩)
    (funext fun i => (Submodule.Quotient.mk_eq_zero P).2 (Submodule.subset_span ⟨i, rfl⟩))) t) i)

/-- The classes of the torus and the short chords at one slice generate the ring. -/
private theorem IsAxisTriple.closure_eq_top (h : IsAxisTriple N C β q T) [NeZero (2 * m)]
    {K : Subring (CokernelRing T.pure)} (hK : ∀ γ, toCokernelRing T.pure (classElement γ) ∈ K)
    (h0 : ∀ p, toCokernelRing T.pure (wordElement (chordLetter (N.short (0, p)))) ∈ K) : K = ⊤ := by
  have h1 (l : ℕ) (p) : toCokernelRing T.pure (wordElement (chordLetter (N.short (l, p)))) ∈ K := by
    induction l generalizing p with
    | zero => simpa using h0 p
    | succ l ih =>
      rw [Nat.cast_succ]
      exact h.map_letter_mem hK (fun p => map_pure_toCokernelRing (T := T) _ ▸ zero_mem K) ih p
  rw [← top_le_iff, ← closure_torusClass_union_letters, Subring.closure_le]
  rintro _ (⟨γ, rfl⟩ | ⟨a, rfl⟩)
  · exact hK γ
  · obtain ⟨⟨s, p⟩, rfl⟩ := N.short.surjective a
    simpa using h1 s.val p

/-- Values along the line that come back after one round do so everywhere. -/
private theorem periodic_of_steps {P : Type} {R : ZMod (2 * m) → P → P → Prop}
    (hR : ∀ s, ∃ f : P ≃ P, ∀ x y, R s x y ↔ f x = y) {v : ℕ → P}
    (hv : ∀ l : ℕ, R l (v l) (v (l + 1))) (h0 : v (2 * m) = v 0) : Function.Periodic v (2 * m) :=
  fun l => by
    induction l with
    | zero => rwa [zero_add]
    | succ l ih =>
      obtain ⟨f, hf⟩ := hR l
      have h1 := hv (l + 2 * m)
      rw [Nat.cast_add, ZMod.natCast_self, add_zero] at h1
      rw [add_right_comm, ← (hf _ _).1 h1, ih, (hf _ _).1 (hv l)]

private theorem step_val [NeZero (2 * m)] {P : Type} {R : ZMod (2 * m) → P → P → Prop} {v : ℕ → P}
    (hv : ∀ l : ℕ, R l (v l) (v (l + 1))) (h : Function.Periodic v (2 * m)) (s : ZMod (2 * m)) :
    R s (v s.val) (v (s + 1).val) := by
  have h1 := hv s.val
  rwa [← h.map_mod_nat (s.val + 1), ← ZMod.val_natCast, Nat.cast_succ, ZMod.natCast_zmod_val] at h1

/-- Signs do not change the span. -/
private theorem span_smul_eq_top {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    (ε : Fin n → ℤˣ) {v : Fin n → P} (h : Submodule.span R (range v) = ⊤) :
    Submodule.span R (range (ε • v)) = ⊤ := by
  rw [← top_le_iff, ← h, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h1 : (ε • v) i ∈ Submodule.span R (range (ε • v)) := Submodule.subset_span ⟨i, rfl⟩
  rw [← zsmul_zsmul_self (ε i) (v i)]
  exact zsmul_mem h1 _

/-- **The frame of a thin knot** at one slice is universal. -/
private theorem IsAxisTriple.exists_isUniversalFrame (h : IsAxisTriple N C β q T)
    (hX : T.HasSigns N q X Y) (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {L : ℕ} (hL : L * q = 2 * m)
    (hβ : β.length ≤ L) (hc : ∀ i j, (strandPerm β.reduceOption).SameCycle i j) :
    ∃ (χ : Multiplicative (ℤ × ℤ) →* ℤˣ) (τ : Multiplicative (ℤ × ℤ) →* CokernelRing T.pure)
      (μ : ((B₀ →₀ CokernelRing T.pure) ⧸ leftRelations T.pure T.toKnot) →+
        ((C₁ →₀ CokernelRing T.pure) ⧸ rightRelations T.pure T.fromKnot) →+ CokernelRing T.pure)
      (γ : Fin n → Multiplicative (ℤ × ℤ)) (F : _ × _), (∀ c, τ c = χ c • torusClass T.pure c) ∧
      (∀ x y, μ (leftClass T.pure T.toKnot x) (rightClass T.pure T.fromKnot y) =
        toCokernelRing T.pure (extendProduct T.product x y)) ∧
      ∏ i, γ i = ofAdd (-1, -β.exponent) ∧ IsUniversalFrame τ μ β.reduceOption γ F := by
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨μ, hμ, hμ'⟩ := exists_isPairing_cokernel
    (fun b c => h.map_toKnot_product map_pure_toCokernelRing b (Finsupp.single c 1))
    fun b c => h.map_fromKnot_product map_pure_toCokernelRing (Finsupp.single b 1) c
  obtain ⟨x, hx⟩ : ∃ x, ∏ i, C.round β q L i = (x, ofAdd (1, β.exponent)) :=
    ⟨_, Prod.ext rfl (h.snd_prod_round hL)⟩
  set c := C.round β q L
  let χ : Multiplicative (ℤ × ℤ) →* ℤˣ := powers (x * (-1) ^ β.exponent) (-1)
  have hχ : χ (ofAdd (0, 1)) = -1 := by simp [χ, powers]
  obtain ⟨ε, hε⟩ := exists_apply_eq_mul hc (d := fun i => (c i).1 * χ (c i).2) (by
    rw [Finset.prod_mul_distrib, ← map_prod, ← Prod.fst_prod, ← Prod.snd_prod, hx]
    show x * ((x * (-1) ^ β.exponent) ^ (1 : ℤ) * (-1) ^ β.exponent) = 1
    rw [zpow_one, mul_assoc x, Int.units_mul_self, mul_one, Int.units_mul_self])
  let τ := classes (toCokernelRing T.pure)
  let τ' : Multiplicative (ℤ × ℤ) →* CokernelRing T.pure :=
    (Units.coeHom _).comp ((signed τ).comp (χ.prod (.id _)))
  let F : (Fin n → (B₀ →₀ CokernelRing T.pure) ⧸ leftRelations T.pure T.toKnot) ×
    (Fin n → (C₁ →₀ CokernelRing T.pure) ⧸ rightRelations T.pure T.fromKnot) :=
      (leftVector T N 0, X 0 • rightVector T N 0)
  have hw : T.IsWinding N (toCokernelRing T.pure) μ (fun l : ℕ => leftVector T N l)
      fun l : ℕ => rightVector T N l := { hμ with
    pure := fun _ => map_pure_toCokernelRing _
    left := fun l => by simpa using isLeftStep_leftVector (l : ZMod (2 * m))
    right := fun l => by simpa using isRightStep_rightVector (l : ZMod (2 * m))
    product := fun l i j => by
      rw [leftVector, rightVector, hμ', extendProduct_single] }
  have hd := ((hX.product_iff (s := 0) (by cases m <;> exact dvd_zero q) (eq_zero_of_mem_nearIdeal
    fun d _ p => map_pure_toCokernelRing _)).1 (by simpa using hw.product 0))
  have hF : IsClosedFrame τ' μ β.reduceOption (fun i => (c i).2⁻¹) (ε • F.1, ε • F.2) := by
    refine (isClosedFrame_iff (fun γ => rfl) hχ hε hμ).2 ⟨fun i => ?_, ?_⟩
    · show μ (leftVector T N 0 i) ((X 0 i : ℤ) • rightVector T N 0 i) = _
      rw [map_zsmul, hd.1, zsmul_zsmul_self]
      rfl
    · have h1 := h.eq_scaleFrame_round hX hq hm hL hβ (τ := τ) (τ' := τ') (fun _ => rfl)
        (map_meridian (fun _ => rfl) hχ) hw
      simp only [ZMod.natCast_self, Nat.cast_zero] at h1
      exact h1
  refine ⟨χ, τ', μ, fun i => (c i).2⁻¹, (ε • F.1, ε • F.2), fun γ => coe_signed τ (χ γ, γ), hμ', ?_,
    { hF with
      span_left := span_smul_eq_top ε (h.span_leftVector 0)
      span_right := span_smul_eq_top ε (span_smul_eq_top (X 0) (h.span_rightVector 0))
      closure_eq_top := by
        refine h.closure_eq_top (fun γ => ?_) fun p => ?_
        · rw [← zsmul_zsmul_self (χ γ) (toCokernelRing T.pure (classElement γ))]
          exact zsmul_mem (Subring.subset_closure (.inl ⟨γ, coe_signed τ (χ γ, γ)⟩)) _
        · have h1 (i j) : μ (leftVector T N 0 i) (rightVector T N 0 j) = (ε i : ℤ) • (X 0 j : ℤ) •
              (ε j : ℤ) • μ ((ε i : ℤ) • leftVector T N 0 i)
                ((ε j : ℤ) • (X 0 j : ℤ) • rightVector T N 0 j) := by
            simp only [map_zsmul, AddMonoidHom.smul_apply, zsmul_zsmul_self]
          rw [hd.2 p, h1]
          exact zsmul_mem (zsmul_mem (zsmul_mem (zsmul_mem (Subring.subset_closure
            (.inr ⟨p.1, rfl⟩)) _) _) _) _
      exists_hom := fun {R' M' N'} _ _ _ _ _ {τ₁' μ₁ F₁'} hF' => by
        let τ₁ : Multiplicative (ℤ × ℤ) →* R' :=
          (Units.coeHom _).comp ((signed τ₁').comp (χ.prod (.id _)))
        have hτ₁ (γ) : τ₁ γ = (χ γ : ℤ) • τ₁' γ := coe_signed τ₁' (χ γ, γ)
        have hτ₁' (γ) : τ₁' γ = signed τ₁ (χ γ, γ) := by
          rw [coe_signed, hτ₁, zsmul_zsmul_self]
        obtain ⟨F₁, rfl⟩ : ∃ F₁ : (Fin n → M') × (Fin n → N'), F₁' = (ε • F₁.1, ε • F₁.2) :=
          ⟨(ε • F₁'.1, ε • F₁'.2), Prod.ext (funext fun i => (zsmul_zsmul_self (ε i) _).symm)
            (funext fun i => (zsmul_zsmul_self (ε i) _).symm)⟩
        obtain ⟨h1, h2⟩ := (isClosedFrame_iff hτ₁' hχ hε hF'.toIsPairing).1 hF'
        obtain ⟨φ, v, u, h3, h4, h5, h6⟩ := h.exists_isWinding hX hq hm hL hβ hF'.toIsPairing
          (map_meridian hτ₁' hχ) h2 h1 fun i j => rfl
        have hv := periodic_of_steps (R := T.IsLeftStep N φ)
          (fun s => h.exists_leftEquiv M' fun _ => h4.pure _) h4.left
          (congrArg Prod.fst (h6.trans h5.symm))
        have hu := periodic_of_steps (R := T.IsRightStep N φ)
          (fun s => h.exists_rightEquiv N' fun _ => h4.pure _) h4.right
          (funext fun i => smul_left_cancel (X 0 i)
            (congrFun (congrArg Prod.snd (h6.trans h5.symm)) i))
        obtain ⟨f, g, k, hg, hk, hμf, hf, hgv, hku⟩ := h.exists_tripleMap hμ' h4.toIsPairing
          (fun a => by
            obtain ⟨a | a, rfl⟩ := N.pure.surjective a
            · exact h4.pure a
            · exact h.map_long_eq_zero hX hq hm hL hβ hc h4 hv a)
          (step_val h4.left hv) (step_val h4.right hu)
          fun s i j => by simpa using h4.product s.val i j
        refine ⟨f, g, k, hg, hk, hμf, fun γ => ?_, fun i => ?_, fun i => ?_⟩
        · refine (congrArg f (coe_signed τ (χ γ, γ))).trans ((map_zsmul f _ _).trans ?_)
          refine (congrArg (_ • ·) ((hf _).trans (h3 γ))).trans ?_
          rw [hτ₁, zsmul_zsmul_self]
        · refine (map_zsmul g (ε i : ℤ) _).trans (congrArg (ε i • ·) ((hgv 0 i).trans ?_))
          rw [ZMod.val_zero]
          exact congrFun (congrArg Prod.fst h5) i
        · refine (map_zsmul k (ε i : ℤ) _).trans
            (congrArg (ε i • ·) ((map_zsmul k (X 0 i : ℤ) _).trans ?_))
          rw [← congrArg Prod.snd h5]
          exact congrArg (X 0 i • ·) ((hku 0 i).trans (by rw [ZMod.val_zero])) }⟩
  rw [Finset.prod_inv_distrib, ← Prod.snd_prod, hx]
  rfl

/-- **The triple of a thin knot and a point of its axis is the triple of cords.** -/
theorem IsAxisTriple.exists_areIsomorphicFixingTorus {M : ℕ}
    {N : AxisNames n (M * q) A₀ A₁ B₀ B₁ C₁ C₂} {C : AxisChoice n (M * q)}
    (h : IsAxisTriple N C β q T) (h' : T.HasShortProducts N q) (hq : 2 ≤ q) (hM : 2 ≤ M)
    (hβ : β.IsClosed M) {G : Type} [Group G] {t : Multiplicative (ℤ × ℤ) →* G} {k : Fin n}
    (E : PresentedGroup (Set.range (artinRelator β.reduceOption)) ≃* G)
    (hm : E (.of k) = t (ofAdd (0, 1)))
    (hl : E (.mk _ ((List.range n).map fun i =>
      strandConjugator β.reduceOption ((strandPerm β.reduceOption)^[i] k)).prod) =
        t (ofAdd (1, β.exponent))) :
    ∃ χ : Multiplicative (ℤ × ℤ) →* ℤˣ,
      AreIsomorphicFixingTorus (torusClass T.pure) (leftClass T.pure T.toKnot)
        (rightClass T.pure T.fromKnot)
        (fun x y => toCokernelRing T.pure (extendProduct T.product x y))
        (fun γ => χ γ • Cord.torus t γ) (id : Cord.ToKnot t → _) (id : Cord.FromKnot t → _)
        (Cord.product t) := by
  obtain ⟨X, Y, hX⟩ := h'.exists_hasSigns
  have hc : ∀ i j, (strandPerm β.reduceOption).SameCycle i j := by
    have h1 := hβ.sameCycle
    rwa [Blocks.slot, List.take_of_length_le hβ.length_eq.le] at h1
  obtain ⟨χ, τ, μ, γ, F, hτ, hμ, hγ, hF⟩ := h.exists_isUniversalFrame hX (by omega) (by nlinarith)
    (L := 2 * M) (mul_assoc 2 M q) (by rw [hβ.length_eq]; omega) hc
  obtain ⟨f, g, k, hg, hk, hf, hp⟩ := hF.areIsomorphic hc E hm hl hγ
  refine ⟨χ, f, g, k, hg, hk, fun γ => ?_, fun x y x' y' hx hy => ?_⟩
  · have h1 : torusClass T.pure γ = (χ γ : ℤ) * τ γ := by
      rw [hτ, Units.smul_def, ← zsmul_eq_mul, zsmul_zsmul_self]
    rw [h1, map_mul, map_intCast, hf]
    exact (zsmul_eq_mul (torus t γ) (χ γ)).symm
  · exact (congrArg f (hμ x y).symm).trans (hp _ _ _ _ hx hy)

end KnotContact.Thin

end
