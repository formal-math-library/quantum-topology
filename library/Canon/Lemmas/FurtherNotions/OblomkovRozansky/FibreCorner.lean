import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Contraction

/-!
# Contractions of the Knörrer reduction at one point of the fibre

The Knörrer reduction of a factorization consists of maps from the fibre.  A contraction of its
differential gives one of the differential of the factorization at the point of the fibre where
`Y₁ - Ad_g Y₂` vanishes above the diagonal.

## Main definitions

* `FurtherNotions.OblomkovRozansky.IsCornerContraction`: contractions on the image of an idempotent.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_contraction_slicePoint`: the contraction at this point.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

/-! ### Contractions of corners -/

section Ring

variable {R : Type*} [Ring R]

/-- The operator `h` contracts the differential `D` on the image of the idempotent `E`. -/
structure IsCornerContraction (D E h : R) : Prop where
  diff : E * D * E = E * D
  left : E * h = h
  right : h * E = h
  contraction : E * D * h + h * D = E

/-- If `y` commutes with the differential and `q` is a left inverse of it, then a contraction gives
one on the image of `1 - y q`. -/
theorem IsCornerContraction.step {D y q E h e : R} (hh : IsCornerContraction D E h)
    (he : y * q = 1 - e) (hq : q * y = 1) (hD : D * y = y * D) (hDD : D * D * q = q * (D * D))
    (hEy : Commute E y) (hEq : Commute E q) :
    IsCornerContraction D (e * E) (e * h * (1 + (h * (1 - e) - y * h * q) * D) * e) := by
  have hEe : E * e = e * E := by
    rw [← sub_sub_cancel 1 e, ← he]
    exact ((Commute.one_right E).sub_right (hEy.mul_right hEq)).eq
  have ey : e * y = 0 := by
    rw [← sub_sub_cancel 1 e, ← he, sub_mul, mul_assoc, hq, one_mul, mul_one, sub_self]
  have ee : e * e = e := by
    nth_rw 2 [← sub_sub_cancel 1 e]
    rw [← he, mul_sub, mul_one, ← mul_assoc, ey, zero_mul, sub_zero]
  have De : D * e = D - y * (D * q) := by
    rw [← sub_sub_cancel 1 e, ← he, mul_sub, mul_one, ← mul_assoc, hD, mul_assoc]
  have eDe : e * D * e = e * D := by
    rw [mul_assoc, De, mul_sub, ← mul_assoc, ey, zero_mul, sub_zero]
  obtain ⟨hE, hEh, hhE, hc⟩ := hh
  replace hc := eq_sub_of_add_eq hc
  set w := h * (1 - e) - y * h * q with hw
  have Ew : E * w = w := by
    rw [hw, mul_sub, ← mul_assoc, hEh, ← mul_assoc, ← mul_assoc, hEy.eq, mul_assoc y, hEh]
  have wE : w * E = w := by
    rw [hw, sub_mul, mul_assoc h, sub_mul, one_mul, ← hEe, mul_sub, hhE, ← mul_assoc, hhE,
      mul_assoc _ q, ← hEq.eq, mul_assoc y, ← mul_assoc h, hhE]
    noncomm_ring
  have ew : e * w = e * h - e * h * e := by
    rw [hw, mul_sub, ← mul_assoc e (y * h), ← mul_assoc e y, ey]
    noncomm_ring
  have hw' : w = (h * y - y * h) * q := by
    rw [hw, ← he]
    noncomm_ring
  have hDw : h * D * w = -(h * (h * y - y * h) * D * q) := by
    have h₁ : E * D * (h * y - y * h) = -((h * y - y * h) * D) := by
      rw [mul_sub, ← mul_assoc, hc, ← mul_assoc, mul_assoc E, hD, ← mul_assoc, hEy.eq,
        mul_assoc y E, mul_assoc y, hc, sub_mul, mul_sub, hEy.eq, mul_assoc h, hD]
      noncomm_ring
    rw [hw', show h * D = h * (E * D) by rw [← mul_assoc, hhE], mul_assoc, ← mul_assoc (E * D), h₁]
    noncomm_ring
  have last : D * q * (D * e) + q * (D * e) * D = 0 := by
    rw [De, show D * q * (D - y * (D * q)) + q * (D - y * (D * q)) * D =
      D * q * D - D * (q * y) * (D * q) + q * (D * D) - q * y * D * q * D by noncomm_ring, hq,
      ← hDD]
    noncomm_ring
  have hEe' : e * E * (e * h * (1 + w * D) * e) = e * h * (1 + w * D) * e := by
    rw [← hEe, show E * e * (e * h * (1 + w * D) * e) = E * (e * e) * h * (1 + w * D) * e by
      noncomm_ring, ee, hEe, mul_assoc e, hEh]
  refine ⟨?_, hEe', ?_, ?_⟩
  · rw [show e * E * D * (e * E) = e * E * D * e * E by noncomm_ring, ← hEe, mul_assoc E e D,
      mul_assoc E (e * D) e, eDe, ← mul_assoc, hEe, mul_assoc e E D, mul_assoc e, hE]
  · have wDE : w * (D * E) = w * D := by
      rw [← wE, mul_assoc w, ← mul_assoc E, hE, mul_assoc]
    rw [show e * h * (1 + w * D) * e * (e * E) = e * h * (1 + w * D) * (e * e * E) by noncomm_ring,
      ee, ← hEe, show e * h * (1 + w * D) * (E * e) = e * (h * E) * e + e * h * (w * (D * E)) * e by
        noncomm_ring, hhE, wDE]
    noncomm_ring
  · calc e * E * D * (e * h * (1 + w * D) * e) + e * h * (1 + w * D) * e * D
        = e * E * D * e * h * (1 + w * D) * e + e * h * (1 + w * D) * e * D := by noncomm_ring
      _ = E * (e * D * e) * h * (1 + w * D) * e + e * h * (1 + w * D) * e * D := by
          rw [← hEe]
          noncomm_ring
      _ = e * (E * D * h) * (1 + w * D) * e + e * h * (1 + w * D) * e * D := by
          rw [eDe, ← mul_assoc E e, hEe]
          noncomm_ring
      _ = e * E * e + e * (E * w) * (D * e) - e * h * (D * e) - e * (h * D * w) * (D * e) +
          e * h * e * D + e * h * w * (D * e) * D := by
          rw [hc]
          noncomm_ring
      _ = e * E * e + e * w * (D * e) - e * h * (D * e) + e * h * e * D +
          e * h * (h * y - y * h) * (D * q * (D * e) + q * (D * e) * D) := by
          rw [Ew, hDw]
          nth_rw 2 [hw']
          noncomm_ring
      _ = e * E * e - e * h * (e * D * e) + e * h * e * D := by
          rw [ew, last]
          noncomm_ring
      _ = e * E := by
          rw [eDe, ← hEe, mul_assoc E, ee]
          noncomm_ring

end Ring

/-! ### The operators on the fibre -/

variable {n : ℕ}

section Operators

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (a b : Root n 1) (r : ReducedPoint n)

/-- Multiplication of the maps from the fibre by an entry. -/
def fibreMul : Module.End ℂ (fibreMaps n W) where
  toFun u := ⟨fun A => fibreGap a r A • u.1 A,
    smul_mem_regularMaps (isTranslation_fibreGap a r).mem u.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => smul_comm _ _ _)

/-- The quotient by an entry, as an operator. -/
def fibreDiv : Module.End ℂ (fibreMaps n W) :=
  fibreQuotient a r

/-- The values at the projections to the zeros of an entry, as an operator. -/
def fibreRest : Module.End ℂ (fibreMaps n W) :=
  1 - fibreMul a r * fibreDiv a r

/-- The quotient by an entry, after the multiplication by it, is the identity. -/
theorem fibreDiv_mul_fibreMul : fibreDiv a r * fibreMul a r = (1 : Module.End ℂ (fibreMaps n W)) :=
  LinearMap.ext fun u => fibreQuotient_eq fun A => by
    show fibreGap a r A • u.1 A = fibreGap a r A • u.1 A -
      fibreGap a r (dropFibre a r A) • u.1 (dropFibre a r A)
    rw [fibreGap_dropFibre, if_pos rfl, zero_smul, sub_zero]

/-- The quotient by an entry, followed by the multiplication by it, is the identity minus the
operator of the values at the zeros of the entry. -/
theorem fibreMul_mul_fibreDiv :
    fibreMul a r * fibreDiv a r = (1 - fibreRest a r : Module.End ℂ (fibreMaps n W)) := by
  rw [fibreRest]
  abel

/-- The value of the operator `fibreRest` at a point is that of the map at its projection to the
zeros of the entry. -/
theorem fibreRest_apply (u : fibreMaps n W) (A : strictUpper n) :
    (fibreRest a r u).1 A = u.1 (dropFibre a r A) :=
  (congrArg (u.1 A - ·) (fibreGap_smul_fibreQuotient r u A)).trans (sub_sub_cancel _ _)

/-- The values at the points where given entries are put to zero. -/
theorem prod_fibreRest_apply (l : List (Root n 1)) (u : fibreMaps n W) {A B : strictUpper n}
    (h : ∀ b, fibreGap b r B = if b ∈ l then 0 else fibreGap b r A) :
    ((l.map fun a => fibreRest a r).prod u).1 A = u.1 B := by
  induction l generalizing A with
  | nil => exact congrArg u.1 (ext_fibreGap fun b => ((h b).trans (if_neg List.not_mem_nil)).symm)
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    refine (fibreRest_apply a r _ A).trans (ih fun b => ?_)
    rw [h, fibreGap_dropFibre]
    by_cases hb : b ∈ l
    · simp [hb]
    · by_cases hab : b = a <;> simp [hb, hab]

variable {a b}

/-- The projections to the zeros of two entries commute. -/
theorem dropFibre_comm (A : strictUpper n) :
    dropFibre a r (dropFibre b r A) = dropFibre b r (dropFibre a r A) :=
  ext_fibreGap (r := r) fun c => by
    simp only [fibreGap_dropFibre]
    split_ifs <;> rfl

/-- The operator of the values at the zeros of one entry commutes with the multiplication by another
entry. -/
theorem commute_fibreRest_fibreMul (h : a ≠ b) :
    Commute (fibreRest b r) (fibreMul a r : Module.End ℂ (fibreMaps n W)) :=
  LinearMap.ext fun u => Subtype.ext (funext fun (A : strictUpper n) => by
    refine (fibreRest_apply b r _ A).trans ?_
    show fibreGap a r (dropFibre b r A) • u.1 (dropFibre b r A) =
      fibreGap a r A • (fibreRest b r u).1 A
    rw [fibreGap_dropFibre, if_neg h, fibreRest_apply])

/-- The operator of the values at the zeros of one entry commutes with the quotient by another
entry. -/
theorem commute_fibreRest_fibreDiv (h : a ≠ b) :
    Commute (fibreRest b r) (fibreDiv a r : Module.End ℂ (fibreMaps n W)) :=
  LinearMap.ext fun u => (fibreQuotient_eq (u := fibreRest b r u) fun A => by
    have e := fibreGap_smul_fibreQuotient (a := a) r u (dropFibre b r A)
    rw [fibreGap_dropFibre, if_neg h, dropFibre_comm] at e
    show fibreGap a r A • (fibreRest b r (fibreQuotient a r u)).1 A = _
    rw [fibreRest_apply, fibreRest_apply, fibreRest_apply, e]).symm

/-- The product of a map from the fibre and an entry depends regularly on the point of the reduced
space. -/
theorem fibreMul_mem (u : fibreMaps n W) :
    (fun r => fibreMul a r u) ∈ regularMaps (reducedRing n) (fibreMaps n W) :=
  codRestrict_mem_regularMaps (f := fun r (A : strictUpper n) => fibreGap a r A • u.1 A)
    (curry_vec_mem_regularMaps (f := fun p : ReducedPoint n × strictUpper n =>
      fibreGap a p.1 p.2 • u.1 p.2) (smul_mem_regularMaps (fibreGap_mem a)
        (comp_mem_regularMaps Prod.snd (fun _ hb => snd_mem_prodRing hb) u.2))) _

/-- The multiplication by an entry commutes with the torus up to the weight of the entry. -/
theorem fibreMul_smul (ρ : Representation ℂ (EquivGroup Unit n 2) W) (s : StrongGroup Unit n 2)
    (u : fibreMaps n W) : fibreMul a (strongIncl Unit n 2 s • r)
        (regularMapsRep (sliceFibre n) ρ (strongIncl Unit n 2 s) u) =
      (gapWeight a s : ℂ) • regularMapsRep (sliceFibre n) ρ (strongIncl Unit n 2 s)
        (fibreMul a r u) :=
  Subtype.ext (funext fun (A : strictUpper n) => by
    obtain ⟨A, rfl⟩ := MulAction.surjective (strongIncl Unit n 2 s) A
    let h := strongIncl Unit n 2 s
    show fibreGap a (h • r) (h • A) • ρ h (u.1 (h⁻¹ • h • A)) = (gapWeight a s : ℂ) •
      ρ h (fibreGap a r (h⁻¹ • h • A) • u.1 (h⁻¹ • h • A))
    rw [inv_smul_smul, fibreGap_smul, map_smul, smul_smul])

end Operators

section Reduction

variable {P : MixedFactorization (configurationSpace n 2) (potential n)}

/-- An operator between the division by an entry and the multiplication with it. -/
theorem isPointwise_fibreMul_mul_fibreDiv (a : Root n 1) {p : ℤ}
    {K : (reducedSpace n).Point → Module.End ℂ (fibreMaps n P.carrier)}
    (hK : IsPointwise (knorrerReductionObj P) p K) :
    IsPointwise (knorrerReductionObj P) p fun r => fibreMul a r * K r * fibreDiv a r where
  regular u := apply_mem_regularMaps (S := reducedSpace n) (L := fun r => fibreMul a r)
    fibreMul_mem (apply_mem_regularMaps (S := reducedSpace n) hK.regular (fibreQuotient_mem u))
  parity r u := by
    have h := hK.parity r (fibreDiv a r u)
    have e₁ : ∀ v : fibreMaps n P.carrier, fibreMap (twistedSign P) (fibreMul a r v) =
        fibreMul a r (fibreMap (twistedSign P) v) := fun v =>
      Subtype.ext (funext fun A => map_smul (twistedSign P) _ _)
    refine (e₁ _).trans ((congrArg (fibreMul a r) h).trans ((map_smul _ _ _).trans ?_))
    exact congrArg (fun v => (-1 : ℂ) ^ p • fibreMul a r (K r v))
      (fibreQuotient_fibreMap (twistedSign P) r u).symm
  equivariant s r u := by
    let k := strongIncl Unit n 2 s
    let ρ := regularMapsRep (sliceFibre n) (twistedRep P) k
    let m : Module.End ℂ (fibreMaps n P.carrier) := fibreMul a (k • r : (reducedSpace n).Point)
    have h₁ : fibreDiv a (k • r : (reducedSpace n).Point) (ρ u) =
        (((gapWeight a s)⁻¹ : ℂˣ) : ℂ) • ρ (fibreDiv a r u) := fibreQuotient_smul _ s r u
    have h₂ : K (k • r) (ρ (fibreDiv a r u)) = (s.2.2.2 : ℂ) ^ p • ρ (K r (fibreDiv a r u)) :=
      hK.equivariant s r (fibreDiv a r u)
    have h₃ : m (ρ (K r (fibreDiv a r u))) =
        (gapWeight a s : ℂ) • ρ (fibreMul a r (K r (fibreDiv a r u))) := fibreMul_smul r _ s _
    show m (K (k • r) (fibreDiv a (k • r : (reducedSpace n).Point) (ρ u))) =
      (s.2.2.2 : ℂ) ^ p • ρ (fibreMul a r (K r (fibreDiv a r u)))
    rw [h₁, map_smul, map_smul, h₂, map_smul, h₃, smul_smul, smul_smul, mul_right_comm,
      Units.inv_mul, one_mul]

/-- A contraction of the Knörrer reduction gives one on the values at the points of the fibre where
given entries vanish. -/
theorem exists_isCornerContraction
    {h : (reducedSpace n).Point → Module.End ℂ (fibreMaps n P.carrier)}
    (hh : IsPointwise (knorrerReductionObj P) (-1) h)
    (h0 : ∀ r, contracted (knorrerReductionObj P) h r = 0) {l : List (Root n 1)} (hl : l.Nodup) :
    ∃ h', IsPointwise (knorrerReductionObj P) (-1) h' ∧ ∀ r : ReducedPoint n,
      IsCornerContraction (reductionDiff P r) (l.map fun a => fibreRest a r).prod (h' r) := by
  induction l with
  | nil =>
    refine ⟨h, hh, fun r => ⟨by simp, by simp, by simp, ?_⟩⟩
    have e := sub_eq_zero.1 (h0 r)
    rw [List.map_nil, List.prod_nil, one_mul]
    exact e.symm
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨h, hh, hc⟩ := ih hl
    have he : IsPointwise (knorrerReductionObj P) 0 fun r =>
        (fibreRest a r : Module.End ℂ (fibreMaps n P.carrier)) := by
      have e : (fun r : (reducedSpace n).Point => (1 : Module.End ℂ (fibreMaps n P.carrier)) -
          fibreMul a r * 1 * fibreDiv a r) = fun r => fibreRest a r :=
        funext fun r => congrArg (fun m => 1 - m * fibreDiv a r) (mul_one _)
      exact e ▸ (IsPointwise.one (Y := knorrerReductionObj P)).sub
        (isPointwise_fibreMul_mul_fibreDiv a IsPointwise.one)
    have hK := ((he.mul hh).mul (IsPointwise.one.add (((hh.mul (IsPointwise.one.sub he)).sub
      (isPointwise_fibreMul_mul_fibreDiv a hh)).mul IsPointwise.diff))).mul he
    refine ⟨_, hK, fun r => ?_⟩
    have hb : ∀ b ∈ l, a ≠ b := fun b hb e => ha (e ▸ hb)
    exact (hc r).step (y := fibreMul a r) (q := fibreDiv a r) (e := fibreRest a r)
      (fibreMul_mul_fibreDiv a r) (fibreDiv_mul_fibreMul a r)
      (LinearMap.ext fun u => Subtype.ext (funext fun A =>
        map_smul (P.diff ∅ (slicePoint r A)) _ _))
      (by
        have e : (reductionDiff P r * reductionDiff P r : Module.End ℂ (fibreMaps n P.carrier)) =
            -reducedPotential n r • 1 := LinearMap.ext fun u =>
          diff_diff_empty (knorrerReductionObj P) (const_mem_regularMaps u) r
        rw [e]
        exact (smul_mul_assoc _ _ _).trans ((congrArg _ ((one_mul _).trans (mul_one _).symm)).trans
          (mul_smul_comm _ _ _).symm))
      (Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hx
        exact commute_fibreRest_fibreMul r (hb b hb'))
      (Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hx
        exact commute_fibreRest_fibreDiv r (hb b hb'))

/-- A contraction of the Knörrer reduction gives one of the differential at the points of the slice
where `Y₁ - Ad_g Y₂` vanishes above the diagonal. -/
theorem exists_contraction_slicePoint
    {h : (reducedSpace n).Point → Module.End ℂ (fibreMaps n P.carrier)}
    (hh : IsPointwise (knorrerReductionObj P) (-1) h)
    (h0 : ∀ r, contracted (knorrerReductionObj P) h r = 0) :
    ∃ K : ReducedPoint n → Module.End ℂ P.carrier,
      (∀ v, (fun r => K r v) ∈ regularMaps (reducedRing n) P.carrier) ∧
      (∀ r v, P.sign (K r v) = -K r (P.sign v)) ∧
      (∀ s (r : (reducedSpace n).Point) v, K (strongIncl Unit n 2 s • r)
        (P.rep (sliceHom n (strongIncl Unit n 2 s)) v) =
          (s.2.2.2 : ℂ)⁻¹ • P.rep (sliceHom n (strongIncl Unit n 2 s)) (K r v)) ∧
      ∀ r A, (∀ a, fibreGap a r A = 0) → ∀ v, P.diff ∅ (slicePoint r A) (K r v) +
        K r (P.diff ∅ (slicePoint r A) v) = v := by
  obtain ⟨h, hh, hc⟩ := exists_isCornerContraction hh h0 (Finset.nodup_toList Finset.univ)
  let K : ReducedPoint n → Module.End ℂ P.carrier := fun r =>
    LinearMap.proj (0 : strictUpper n) ∘ₗ (fibreMaps n P.carrier).subtype ∘ₗ h r ∘ₗ constFibre _
  have hE : ∀ r A, (∀ a, fibreGap a r A = 0) → ∀ (u : fibreMaps n P.carrier) (B : strictUpper n),
      (((Finset.univ : Finset (Root n 1)).toList.map fun a => fibreRest a r).prod u).1 B = u.1 A :=
    fun r A hA u B => prod_fibreRest_apply r _ u fun b => by simp [hA]
  refine ⟨K, fun v => ?_, fun r v => ?_, fun s r v => ?_, fun r A hA v => ?_⟩
  · exact linearMap_comp_mem_regularMaps (LinearMap.proj (0 : strictUpper n) ∘ₗ
      (fibreMaps n P.carrier).subtype) (hh.regular (constFibre _ v))
  · have e := congrFun (congrArg Subtype.val (hh.parity r (constFibre _ v))) (0 : strictUpper n)
    rw [zpow_neg_one, inv_neg_one] at e
    have e' : (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • P.sign (K r v) =
        (-1 : ℂ) • K r ((-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • P.sign v) := e
    rw [map_smul, smul_comm] at e'
    exact (smul_right_injective _ (pow_ne_zero _ (by norm_num)) e').trans (neg_one_smul ℂ _)
  · let k := strongIncl Unit n 2 s
    have e := congrFun (congrArg Subtype.val (hh.equivariant s r (constFibre _ v)))
      (0 : strictUpper n)
    have hk : k⁻¹ • (0 : strictUpper n) = 0 := Subtype.ext (by simp [coe_smul_strictUpper])
    have e' : K (k • r) (topCharacter n k • P.rep (sliceHom n k) v) = (s.2.2.2 : ℂ) ^ (-1 : ℤ) •
        topCharacter n k • P.rep (sliceHom n k) (K r v) :=
      e.trans (congrArg (fun A => (s.2.2.2 : ℂ) ^ (-1 : ℤ) • twistedRep P k
        ((h r (constFibre _ v)).1 A)) hk)
    rw [map_smul, smul_comm, zpow_neg_one] at e'
    exact smul_right_injective _ ((Group.isUnit k).map (topCharacter n)).ne_zero e'
  · have e := congrFun (congrArg Subtype.val (LinearMap.congr_fun (hc r).contraction
      (constFibre _ v))) (0 : strictUpper n)
    have e₁ := congrFun (congrArg Subtype.val (LinearMap.congr_fun (hc r).left (constFibre _ v)))
      (0 : strictUpper n)
    have e₂ : (h r (constFibre _ v)).1 A = K r v := (hE r A hA _ (0 : strictUpper n)).symm.trans e₁
    have e₃ : (h r (reductionDiff P r (constFibre _ v))).1 (0 : strictUpper n) =
        K r (P.diff ∅ (slicePoint r A) v) :=
      congrFun (congrArg Subtype.val ((LinearMap.congr_fun (hc r).right _).symm.trans
        (congrArg (h r) (Subtype.ext (funext fun B => hE r A hA _ B))))) (0 : strictUpper n)
    exact (congrArg₂ (· + ·) ((congrArg (P.diff ∅ (slicePoint r A)) e₂.symm).trans
      (hE r A hA (reductionDiff P r (h r (constFibre _ v))) (0 : strictUpper n)).symm)
        e₃.symm).trans (e.trans (hE r A hA (constFibre _ v) (0 : strictUpper n)))

end Reduction

end FurtherNotions.OblomkovRozansky

end
