/-
The symmetrically coloured HOMFLY-PT invariants of the mirror image of a link.
-/
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.Homfly.ColumnColoured.Mirrored
import Canon.Lemmas.Homfly.SymmetricColoured.Transpose
import Canon.Lemmas.QuiverSeries.Bridge.Unique

/-!
# Symmetric colours and mirror images

The mirror image of a link has the invariants of the link at `a⁻¹`, `q⁻¹`, for every symmetric
power on all components.  So the two conventions in use for the handedness differ by the
automorphism `a ↦ a⁻¹`, `q ↦ q⁻¹` of `ℚ(a, q)`.

The symmetriser of the inverse crossings at `q⁻¹` is that of the crossings at `q`, so the value of
the symmetrised cable of the mirrored word is that of the word at the inverted parameters.

## Main definitions and results

* `Homfly.SymColour.invVars`: the automorphism `a ↦ a⁻¹`, `q ↦ q⁻¹`.
* `QuiverSeries.SkeinModel.rowCableTrace_map_not`: the cable of the mirrored word.
* `Homfly.IsSymmetricColouredHomfly.mirror`,
  `Homfly.IsReducedSymmetricColouredHomfly.mirror`: the invariants of the mirror image.
-/

noncomputable section

open Braid MvPolynomial
open Homfly.SymColour (Specialises powHom)
open scoped Manifold

namespace QuiverSeries.RibbonSkein

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {T : ℕ → Aˣ} {q : K}

/-- **The symmetriser of the inverse generators** at `q⁻¹` is that of the generators at `q`. -/
theorem sym_inv (hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1) (hq : q ≠ 0) {N : ℕ} (hT : IsBraidSeq T N)
    (hz : ∀ i, i + 1 < N → (T i : A) - ((T i)⁻¹ : Aˣ) = (q - q⁻¹) • (1 : A)) {s n : ℕ}
    (hN : s + n ≤ N) : sym (fun i => (T i)⁻¹) q⁻¹ s n = sym T q s n := by
  have hp' : ∀ n, 0 < n → (q⁻¹ ^ 2) ^ n ≠ 1 := fun n hn h => hp n hn (by
    rwa [inv_pow, inv_pow, inv_eq_one] at h)
  have hT' : IsBraidSeq (fun i => (T i)⁻¹) N :=
    ⟨fun i j hij hj => by
      simp only [← mul_inv_rev]
      exact congrArg _ (hT.comm i j hij hj).symm,
    fun i hi => by
      simp only [← mul_inv_rev]
      exact congrArg _ (by simpa only [mul_assoc] using hT.braid i hi)⟩
  have hz' : ∀ i, i + 1 < N → (((T i)⁻¹ : Aˣ) : A) - (((T i)⁻¹)⁻¹ : Aˣ) =
      (q⁻¹ - q⁻¹⁻¹) • (1 : A) := fun i hi => by
    rw [inv_inv, inv_inv, ← neg_sub, hz i hi, ← neg_smul, neg_sub]
  have hL : AbsorbsLeft T q (sym (fun i => (T i)⁻¹) q⁻¹ s n) s (s + n) := by
    simpa using (absorbsLeft_sym (inv_ne_zero hq) hT' hz' hN).inv (inv_ne_zero hq)
  exact (hL.sym_mul hp hq hT hz le_rfl le_rfl hN).symm.trans
    (((absorbsRight_sym hp hq hT hz hN).inv hq).mul_sym hp' le_rfl le_rfl)

end QuiverSeries.RibbonSkein

namespace QuiverSeries.SkeinModel

open Homfly RibbonSkein

variable {K : Type*} [Field K] (q : Kˣ)

/-- The mirror images of braids, as a map of skein algebras. -/
def mirrorAlg (n : ℕ) : skeinAlg q⁻¹ n →ₐ[K] skeinAlg q n :=
  SkeinAlgebra.lift _ _ ((SkeinAlgebra.ofBraid _ _).comp (BraidGroup.mirror n)) fun i => by
    have h := SkeinAlgebra.ofBraid_skein ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) i
    simp only [Units.val_one, inv_one, one_smul, MonoidHom.comp_apply, map_inv,
      BraidGroup.mirror_σ, inv_inv, Units.val_inv_eq_inv_val] at h ⊢
    rw [← neg_sub, h, ← neg_smul, neg_sub]

/-- The image of the class of a braid. -/
theorem mirrorAlg_ofBraid (n : ℕ) (β : BraidGroup n) :
    mirrorAlg q n (SkeinAlgebra.ofBraid _ _ β) =
      SkeinAlgebra.ofBraid _ _ (BraidGroup.mirror n β) :=
  SkeinAlgebra.lift_ofBraid _ _ _ _ β

/-- The symmetriser is its own mirror image. -/
theorem mirrorAlg_rowSym (hp : ∀ n, 0 < n → ((q : K) ^ 2) ^ n ≠ 1) (r : ℕ) :
    mirrorAlg q r (rowSym q⁻¹ r) = rowSym q r := by
  have h := RibbonSkein.map_sym (q := ((q⁻¹ : Kˣ) : K)) (mirrorAlg q r) (T := skeinUnit q⁻¹ r)
    (U := fun i => (skeinUnit q r i)⁻¹) (s := 0) (s' := 0) (n := r) fun i hi => by
      rw [val_skeinUnit, mirrorAlg_ofBraid, Nat.zero_add,
        BraidGroup.σNat_of_lt (show i < r - 1 by omega), BraidGroup.mirror_σ, skeinUnit, ← map_inv,
        BraidGroup.σNat_of_lt (show i < r - 1 by omega)]
      rfl
  rw [rowSym, h, Units.val_inv_eq_inv_val,
    sym_inv hp q.ne_zero (isBraidSeq_skeinUnit q r) (skeinUnit_sub q r) (by omega)]
  rfl

/-- The mirror image of an element moved to the right. -/
theorem mirrorAlg_shiftAlg {o k N : ℕ} (h : o + k ≤ N) (u : skeinAlg q⁻¹ k) :
    mirrorAlg q N (SkeinAlgebra.shiftAlg _ _ o h u) =
      SkeinAlgebra.shiftAlg _ _ o h (mirrorAlg q k u) := by
  have e : (mirrorAlg q N).toLinearMap.comp (SkeinAlgebra.shiftAlg _ _ o h).toLinearMap =
      (SkeinAlgebra.shiftAlg _ _ o h).toLinearMap.comp (mirrorAlg q k).toLinearMap :=
    QuantumInvariant.skein_linearMap_ext fun β => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, SkeinAlgebra.shiftAlg_ofBraid,
        mirrorAlg_ofBraid, ColumnColoured.mirror_shiftHom]
  exact LinearMap.congr_fun e u

/-- The trace of a mirror image is the trace at the inverted parameters. -/
theorem skeinTrace_mirrorAlg (v : Kˣ) (hv : (v : K) ^ 2 ≠ 1) (n : ℕ) (u : skeinAlg q⁻¹ n) :
    skeinTrace 1 v q n (mirrorAlg q n u) = skeinTrace 1 v⁻¹ q⁻¹ n u := by
  have e : (skeinTrace 1 v q n).comp (mirrorAlg q n).toLinearMap = skeinTrace 1 v⁻¹ q⁻¹ n :=
    QuantumInvariant.skein_linearMap_ext fun β => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, mirrorAlg_ofBraid]
      exact ColumnColoured.skeinTrace_mirror (sub_ne_zero.2 hv.symm) (Units.val_inv_eq_inv_val v)
        (by rw [Units.val_inv_eq_inv_val, inv_inv, neg_sub]) n β
  exact LinearMap.congr_fun e u

/-- **The symmetrised cable of the mirrored word** has the value of that of the word at the
inverted parameters. -/
theorem rowCableTrace_map_not (v : Kˣ) (hv : (v : K) ^ 2 ≠ 1)
    (hp : ∀ n, 0 < n → ((q : K) ^ 2) ^ n ≠ 1) (m : ℕ) {k p : ℕ} (w : List (Fin (k - 1) × Bool))
    (f : Fin p → Fin k) :
    rowCableTrace v q m (w.map fun x => (x.1, !x.2)) f = rowCableTrace v⁻¹ q⁻¹ m w f := by
  rw [rowCableTrace, rowCableTrace, ← skeinTrace_mirrorAlg q v hv, map_mul (mirrorAlg q _),
    map_list_prod (mirrorAlg q _), List.map_ofFn, mirrorAlg_ofBraid,
    ColumnColoured.cableBraid_map_not]
  congr 3
  refine congrArg List.ofFn (funext fun c => ?_)
  rw [Function.comp_apply, mirrorAlg_shiftAlg, mirrorAlg_rowSym q hp]

end QuiverSeries.SkeinModel

namespace Homfly

namespace SymColour

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- The map `a ↦ a⁻¹`, `q ↦ q⁻¹` on polynomials. -/
def invPoly : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AQField :=
  aeval ![((AQField.a⁻¹ : AQFieldˣ) : AQField), ((AQField.q⁻¹ : AQFieldˣ) : AQField)]

/-- The specialisation of the inverted variables. -/
theorem specialises_invPoly_X (u : Lˣ) (g : ℤ) (i : Fin 2) :
    Specialises (powHom u g) (invPoly (X i)) (powHom u⁻¹ g (X i)) := by
  rw [invPoly, aeval_X, show powHom u⁻¹ g (X i) =
    ![((u⁻¹ ^ g : Lˣ) : L), ((u⁻¹ : Lˣ) : L)] i from aeval_X _ _]
  fin_cases i
  · simpa using (specialises_a u g).inv (Units.ne_zero _)
  · simpa using (specialises_q u g).inv u.ne_zero

/-- The specialisation of a polynomial in the inverted variables. -/
theorem specialises_invPoly (u : Lˣ) (g : ℤ) (p : MvPolynomial (Fin 2) ℚ) :
    Specialises (powHom u g) (invPoly p) (powHom u⁻¹ g p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) AQField,
      ← (powHom u g).commutes]
    exact Specialises.algebraMap _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul] using hp.mul (specialises_invPoly_X u g i)

/-- The polynomials in the inverted variables are nonzero. -/
theorem invPoly_injective : Function.Injective invPoly := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  obtain ⟨B, hB⟩ := exists_bound_powHom_ne_zero (L := RatFunc ℚ) hne
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have h := specialises_invPoly t ((B + 1 : ℕ) : ℤ) p
  rw [hp] at h
  exact hB _ _ (fun h' => transcendental_t.2 (by simpa [t] using h'.inv))
    (by rw [Int.natAbs_natCast]; exact B.lt_succ_self) (h.unique Specialises.zero)

/-- The automorphism `a ↦ a⁻¹`, `q ↦ q⁻¹` of `ℚ(a, q)`. -/
def invVars : AQField →+* AQField :=
  IsFractionRing.lift (A := MvPolynomial (Fin 2) ℚ) (g := invPoly.toRingHom) invPoly_injective

/-- Its values on polynomials. -/
theorem invVars_algebraMap (p : MvPolynomial (Fin 2) ℚ) :
    invVars (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p) = invPoly p :=
  IsFractionRing.lift_algebraMap _ p

/-- The image of `a`. -/
theorem invVars_a : invVars (AQField.a : AQField) = ((AQField.a⁻¹ : AQFieldˣ) : AQField) := by
  show invVars (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0)) = _
  rw [invVars_algebraMap, invPoly, aeval_X]
  rfl

/-- The image of `q`. -/
theorem invVars_q : invVars (AQField.q : AQField) = ((AQField.q⁻¹ : AQFieldˣ) : AQField) := by
  show invVars (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1)) = _
  rw [invVars_algebraMap, invPoly, aeval_X]
  rfl

/-- A value of `x` at `a = u ^ (-g)`, `q = u⁻¹` is one of its image at `a = u ^ g`, `q = u`. -/
theorem specialises_invVars {u : Lˣ} {g : ℤ} {x : AQField} {y : L}
    (h : Specialises (powHom u⁻¹ g) x y) : Specialises (powHom u g) (invVars x) y :=
  Specialises.of_map invVars (fun i => by
    rw [invVars_algebraMap]
    exact specialises_invPoly_X u g i) h

/-- The image of a unit of the form `a ^ i q ^ j`. -/
theorem invVars_monomial (i j : ℕ) :
    invVars ((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) =
      (((AQField.a ^ i * AQField.q ^ j)⁻¹ : AQFieldˣ) : AQField) := by
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, invVars_a, invVars_q,
    Units.val_inv_eq_inv_val, mul_inv, inv_pow]

/-- The values of the unknot do not change. -/
theorem invVars_symmetricUnknotValue (r : ℕ) :
    invVars (symmetricUnknotValue r) = symmetricUnknotValue r := by
  have h : ∀ i j : ℕ, invVars (((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) -
        (((AQField.a ^ i * AQField.q ^ j)⁻¹ : AQFieldˣ) : AQField)) =
      -(((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField) -
        (((AQField.a ^ i * AQField.q ^ j)⁻¹ : AQFieldˣ) : AQField)) := fun i j => by
    rw [map_sub, map_units_inv invVars, invVars_monomial, neg_sub, Units.val_inv_eq_inv_val,
      inv_inv]
  rw [symmetricUnknotValue, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := h 1 i
  have h2 := h 0 (i + 1)
  rw [pow_one] at h1
  rw [pow_zero, one_mul] at h2
  rw [map_div₀, h1, h2, neg_div_neg_eq]

end SymColour

open QuiverSeries QuiverSeries.SkeinModel SymColour CategoryTheory

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory Idempotents.Karoubi.linear

/-- The mirror image of a link with framing zero is the closure of the mirrored word. -/
theorem exists_isFramedClosure_mirror {p k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {w : List (Fin (k - 1) × Bool)} {e : Fin p → ReshetikhinTuraev.Component w}
    (h : IsFramedClosure w ⟨L.toSphere, fun _ => 0⟩ e) :
    ∃ e', IsFramedClosure (w.map fun x => (x.1, !x.2)) ⟨L.mirror.toSphere, fun _ => 0⟩ e' := by
  obtain ⟨f, L₀, hcb, hiso, he, hfr⟩ := h
  refine ⟨fun c => ReshetikhinTuraev.Component.mk _ (f c), f, L₀.mirror, hcb.mirror, ?_,
    fun _ => rfl, fun c => ?_⟩
  · show L.mirror.toSphere.IsotopicB _
    rw [Braid.mirror_toSphere_eq_mapDiffeo, Braid.mirror_toSphere_eq_mapDiffeo]
    exact hiso.mapDiffeo _
  · show (0 : ℤ) = _
    rw [ReshetikhinTuraev.linkingMatrix_map_not, ← he c, ← hfr c]
    rfl

/-- **The mirror image of a link** has the invariants of the link at `a⁻¹`, `q⁻¹`. -/
theorem IsSymmetricColouredHomfly.mirror {p : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p} {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly L P) :
    IsSymmetricColouredHomfly L.mirror fun r => invVars (P r) := by
  obtain ⟨P', hP'⟩ := exists_isSymmetricColouredHomfly L.mirror
  suffices h : P' = fun r => invVars (P r) from h ▸ hP'
  obtain ⟨k, w, e, hfc⟩ :=
    (⟨L.toSphere, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p).exists_isFramedClosure
  obtain ⟨e', hfc'⟩ := exists_isFramedClosure_mirror hfc
  funext r
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  set n := 2 * B + 1 with hn
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  set u := SLnSkein.qParam n t with hu
  have hn2 : 0 < 2 * n := by omega
  have huQ : Transcendental ℚ (u : RatFunc ℚ) := by
    simpa [hu, SLnSkein.qParam, t] using SymColour.transcendental_t.2.pow hn2
  have huZ : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (u : RatFunc ℚ) :=
    (transcendental_int_unit_pow (u := t) SymColour.transcendental_t.1).1 _ hn2
  have huZ' : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _)
      ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    let _ : Algebra ℤ (RatFunc ℚ) := Ring.toIntAlgebra _
    exact fun h => huZ (by simpa using IsAlgebraic.inv h)
  have hq : ∀ m, 0 < m → (u : RatFunc ℚ) ^ m ≠ 1 :=
    fun m hm => (transcendental_int_unit_pow huZ).2 m hm.ne'
  have hu' : SLnSkein.qParam n t⁻¹ = u⁻¹ := inv_pow t (2 * n)
  obtain ⟨f, hf, hPf⟩ := specialises_rowCableTrace hP' hfc' r huZ (show 0 < n by omega)
  obtain ⟨g, hg, hPg⟩ := specialises_rowCableTrace hP hfc r huZ' (show 0 < n by omega)
  refine ⟨u, n, _, huQ, by simp; omega, hPf, ?_⟩
  rw [ClosedBraid.strandPerm_map_not] at hf
  rw [rowCableTrace_map_not u _ ?_ ?_, ← inv_pow]
  · have : MonoidalLinear (RatFunc ℚ)
        (Idempotents.Karoubi (SLnSkein.HeckeCat (RatFunc ℚ) n t⁻¹)) :=
      Idempotents.Karoubi.monoidalLinear _
    have hX := SLnSkein.HeckeCat.isHeckeObject_envelopeStrand t⁻¹ ⟨B, hn⟩ (by
      rw [hu']
      exact fun m hm => (transcendental_int_unit_pow huZ').2 m hm.ne')
    rw [hu'] at hX
    rw [rowCableTrace_congr hX ?_ (SLnSkein.HeckeCat.unitEntry n t⁻¹)
      (SLnSkein.HeckeCat.unitEntry_id t⁻¹) w hf hg r]
    · exact specialises_invVars hPg
    · rw [inv_pow, Units.val_inv_eq_inv_val, inv_pow, ne_eq, inv_eq_one, Units.val_pow_eq_pow_val,
        ← pow_mul]
      exact hq _ (by omega)
  · rw [Units.val_inv_eq_inv_val, inv_pow, ne_eq, inv_eq_one, Units.val_pow_eq_pow_val, ← pow_mul]
    exact hq _ (by omega)
  · exact fun m hm => by rw [← pow_mul]; exact hq _ (by omega)

/-- **The mirror image of a link** has the reduced invariants of the link at `a⁻¹`, `q⁻¹`. -/
theorem IsReducedSymmetricColouredHomfly.mirror {p : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p} {P : ℕ → AQField}
    (hP : IsReducedSymmetricColouredHomfly L P) :
    IsReducedSymmetricColouredHomfly L.mirror fun r => invVars (P r) := by
  have h := IsSymmetricColouredHomfly.mirror hP
  simp only [map_mul, invVars_symmetricUnknotValue] at h
  exact h

end Homfly
