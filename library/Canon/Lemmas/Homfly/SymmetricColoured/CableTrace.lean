/-
The value of the satellite of a knot of framing zero as the trace of a cabled word.
-/
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.PlaneValue.Equiv
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Satellite.Assembly
import Canon.Lemmas.Homfly.SymmetricColoured.Interpolation

/-!
# Satellite values of knots as cable traces

The skein of space is spanned by the empty link, so the linear form of a satellite value is the
value in the plane.  For a knot of framing zero presented by a word the satellite value is then
the trace of a combination of braids in one cable times the cabled word.  This trace commutes
with maps of the parameters and with specialisation of `a` and `q`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.exists_eq_cableTrace`: the satellite value;
* `Homfly.SymColour.map_cableTrace`: field homomorphisms;
* `Homfly.SymColour.specialises_cableTrace`: specialisation.
-/

noncomputable section

open Set MvPolynomial Braid
open HeckeAlgebraB.ContentRep (Admissible UAdm)
open scoped Manifold

namespace Homfly.SymColour

/-- A linear form on the skein of space with the value `1` on the empty link is the value in the
plane. -/
theorem apply_mk_eq_planeInvariant {R : Type*} [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z)
    (X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R)
    (hX : X (ClosedSkein.mk x v z (ClosedLink.empty univ)) = 1) (L : ClosedLink univ) :
    X (ClosedSkein.mk x v z L) = planeInvariant x v hz L := by
  obtain ⟨H, hH, -⟩ := exists_planeEquiv_of_linearMap x v hz hz.val_inv_mul (planeValue x v hz)
    (planeValue_mk x v hz)
  have he : H.symm 1 = ClosedSkein.mk x v z (ClosedLink.empty univ) := by
    rw [LinearEquiv.symm_apply_eq, hH, planeInvariant_empty]
  calc X (ClosedSkein.mk x v z L) = X (H.symm (H (ClosedSkein.mk x v z L) • (1 : R))) := by
        rw [smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    _ = planeInvariant x v hz L := by
        rw [map_smul, map_smul, he, hX, smul_eq_mul, mul_one, hH]

section Trace

variable {F : Type*} [Field F] (x v s : Fˣ) {k : ℕ}

/-- The combination `a` in the cable at the slot `j` times the cabled word. -/
def cableElt {R : Type*} [CommRing R] {n : ℕ} (u : List (Fin (k - 1) × Bool)) (j : Fin k)
    (a : MonoidAlgebra R (BraidGroup n)) : MonoidAlgebra R (BraidGroup (∑ _i : Fin k, n)) :=
  MonoidAlgebra.mapDomainAlgHom R R
      (BraidGroup.shiftHom (cableOffset (fun _ => n) (Equiv.refl _) j)
        (cableOffset_add_le rfl _ _)) a *
    MonoidAlgebra.single (cableBraid (fun _ => n) rfl u (Equiv.refl _)) 1

/-- The trace of a combination of braids in one cable times the cabled word. -/
def cableTrace {n : ℕ} (u : List (Fin (k - 1) × Bool)) (j : Fin k)
    (a : MonoidAlgebra F (BraidGroup n)) : F :=
  skeinTrace x v s _ (braidSkeinClass (x : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (cableElt u j a))

/-- The trace in terms of the skein algebras. -/
theorem cableTrace_eq {n : ℕ} (u : List (Fin (k - 1) × Bool)) (j : Fin k)
    (a : MonoidAlgebra F (BraidGroup n)) :
    cableTrace x v s u j a = skeinTrace x v s _
      (SkeinAlgebra.shiftAlg _ _ (cableOffset (fun _ => n) (Equiv.refl _) j)
          (cableOffset_add_le rfl _ _) (braidSkeinClass _ _ n a) *
        SkeinAlgebra.ofBraid _ _ (cableBraid (fun _ => n) rfl u (Equiv.refl _))) := by
  have h := braidSkeinClass_cableProd (x : F)⁻¹ ((s : F) - (s : F)⁻¹) (p := 1) (m := fun _ => n)
    (M := ∑ _i : Fin k, n) (fun _ => cableOffset (fun _ => n) (Equiv.refl _) j)
    (fun _ => cableOffset_add_le rfl _ _) (fun _ => a)
    (cableBraid (fun _ => n) rfl u (Equiv.refl _))
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h
  rw [cableTrace, cableElt, h]

/-- The trace is linear. -/
theorem cableTrace_smul {n : ℕ} (u : List (Fin (k - 1) × Bool)) (j : Fin k) (c : F)
    (a : MonoidAlgebra F (BraidGroup n)) :
    cableTrace x v s u j (c • a) = c * cableTrace x v s u j a := by
  simp only [cableTrace, cableElt, map_smul, smul_mul_assoc, smul_eq_mul]

/-- A homomorphism of the coefficients on the element of the cable. -/
theorem mapRingHom_cableElt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (u : List (Fin (k - 1) × Bool)) (j : Fin k) (a : MonoidAlgebra R (BraidGroup n)) :
    MonoidAlgebra.mapRingHom _ f (cableElt u j a) =
      cableElt u j (MonoidAlgebra.mapRingHom _ f a) := by
  simp only [cableElt, map_mul, MonoidAlgebra.mapRingHom_single, map_one]
  congr 1
  exact RingHom.congr_fun (MonoidAlgebra.mapRingHom_comp_mapDomainRingHom f _) a

/-- **The satellite value of a knot of framing zero.** -/
theorem exists_eq_cableTrace (hv : (v : F) ^ 2 ≠ 1) (hz : IsUnit ((s : F) - ((s⁻¹ : Fˣ) : F)))
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {u : List (Fin (k - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component u}
    (hfc : IsFramedClosure u ⟨K.toSphere, fun _ => 0⟩ e)
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : L'.toLink = K)
    (hsl : L'.IsSelfLinkingNumber 0) {μ : YoungDiagram} {y : F}
    (hy : IsSatelliteValue x v s L' μ y) :
    ∃ (j : Fin k) (α : F), α ≠ 0 ∧
      braidSkeinClass (x : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum x s μ) *
          braidSkeinClass (x : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum x s μ) =
        α • braidSkeinClass (x : F)⁻¹ ((s : F) - (s : F)⁻¹) _ (aistonMortonSum x s μ) ∧
      y = α⁻¹ * cableTrace x v s u j (aistonMortonSum x s μ) := by
  obtain ⟨E, hE, Q, X, ⟨α, hα, hQ⟩, hX, rfl⟩ := hy
  obtain ⟨f, L₀, h₀, -, hΓ⟩ := hfc.exists_isotopicB_upright (K := L') (by rw [hL]) fun c => by
    rwa [show L'.component c = L' from Knot.FramedLink.ext'
      (fun i t => by rw [Subsingleton.elim i 0, Subsingleton.elim c 0]; rfl)
      fun i t => by rw [Subsingleton.elim i 0, Subsingleton.elim c 0]; rfl]
  refine ⟨f 0, α, α.ne_zero, ?_, ?_⟩
  · rw [aistonMortonElement_eq_skeinClass] at hα
    exact braidSkeinClass_mul_self_of_eq _ (Units.val_inv_eq_inv_val _).symm
      (by rw [Units.val_inv_eq_inv_val]) hα
  have hQ' : Q = Annulus.closureLin x v _ μ.cells.card ((α : F)⁻¹ • aistonMortonSum x s μ) := by
    rw [map_smul, ← inv_smul_smul₀ α.ne_zero Q, hQ, aistonMortonElement, Annulus.closure_mk]
  rw [hQ', ← cableTrace_smul, cableTrace_eq]
  refine (apply_satellite_eq_skeinTrace x v s hz (by rw [Units.val_inv_eq_inv_val]) hv X
    (apply_mk_eq_planeInvariant x v hz X hX) hE h₀ hΓ (fun _ => μ.cells.card) (fun _ => rfl) rfl
    (fun _ => μ.cells.card) (fun _ => rfl) (fun _ => (α : F)⁻¹ • aistonMortonSum x s μ)
    fun _ => cableOffset_add_le rfl _ _).trans ?_
  simp

/-- One element of a ring of coefficients gives the trace of an element of Aiston and Morton
in a cable in two fields. -/
theorem exists_map_eq_cableTrace {Λ G : Type*} [CommRing Λ] [Field G] (f : Λ →+* F) (g : Λ →+* G)
    {xΛ vΛ sΛ : Λˣ} (hz : IsUnit ((sΛ : Λ) - ↑sΛ⁻¹)) (hv : IsUnit (1 - (vΛ : Λ) ^ 2))
    {y u' r : Gˣ} (hx' : Units.map (f : Λ →* F) xΛ = x) (hv' : Units.map (f : Λ →* F) vΛ = v)
    (hs' : Units.map (f : Λ →* F) sΛ = s) (hy : Units.map (g : Λ →* G) xΛ = y)
    (hu : Units.map (g : Λ →* G) vΛ = u') (hr : Units.map (g : Λ →* G) sΛ = r) (μ : YoungDiagram)
    (u : List (Fin (k - 1) × Bool)) (j : Fin k) :
    ∃ c : Λ, f c = cableTrace x v s u j (aistonMortonSum x s μ) ∧
      g c = cableTrace y u' r u j (aistonMortonSum y r μ) := by
  obtain ⟨c, hc, hc'⟩ := exists_map_eq_skeinTrace f g xΛ vΛ sΛ hz hv _
    (cableElt u j (aistonMortonSum xΛ sΛ μ))
  subst hx' hv' hs' hy hu hr
  rw [mapRingHom_cableElt, mapRingHom_aistonMortonSum] at hc hc'
  exact ⟨c, hc, hc'⟩

/-- **Cable traces commute with homomorphisms of fields.** -/
theorem map_cableTrace {G : Type*} [Field G] (f : F →+* G) (hz : (s : F) - ((s⁻¹ : Fˣ) : F) ≠ 0)
    (hv : (v : F) ^ 2 ≠ 1) {n : ℕ} (u : List (Fin (k - 1) × Bool)) (j : Fin k)
    (a : MonoidAlgebra F (BraidGroup n)) :
    f (cableTrace x v s u j a) =
      cableTrace (Units.map (f : F →* G) x) (Units.map (f : F →* G) v)
        (Units.map (f : F →* G) s) u j (MonoidAlgebra.mapRingHom _ f a) := by
  obtain ⟨c, hc, hc'⟩ := exists_map_eq_skeinTrace (RingHom.id F) f x v s (isUnit_iff_ne_zero.2 hz)
    (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm hv))) _ (cableElt u j a)
  have hid : ∀ w : Fˣ, Units.map ((RingHom.id F : F →+* F) : F →* F) w = w := fun w =>
    Units.ext rfl
  have hida : MonoidAlgebra.mapRingHom _ (RingHom.id F) (cableElt u j a) = cableElt u j a := by
    induction cableElt u j a using MonoidAlgebra.induction_linear <;> simp_all
  rw [hid, hid, hid, hida, RingHom.id_apply] at hc
  show f (skeinTrace x v s _ _) = skeinTrace _ _ _ _ _
  rw [← mapRingHom_cableElt, ← hc', hc]

end Trace

section Specialisation

variable {L : Type*} [Field L] [Algebra ℚ L] (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L)

/-- The elements of `ℚ(a, q)` that have a value. -/
def specRing : Subring AQField where
  carrier := {x | ∃ y, Specialises φ x y}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  one_mem' := ⟨_, .one⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  zero_mem' := ⟨_, .zero⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩

/-- The value of an element that has one. -/
def specValue : specRing φ →+* L where
  toFun x := x.2.choose
  map_one' := (specRing φ).one_mem.choose_spec.unique .one
  map_mul' x y := (x * y).2.choose_spec.unique (x.2.choose_spec.mul y.2.choose_spec)
  map_zero' := (specRing φ).zero_mem.choose_spec.unique .zero
  map_add' x y := (x + y).2.choose_spec.unique (x.2.choose_spec.add y.2.choose_spec)

/-- The value specialises the element. -/
theorem specialises_specValue (x : specRing φ) : Specialises φ (x : AQField) (specValue φ x) :=
  x.2.choose_spec

/-- An element with a nonzero value is a unit of the ring. -/
theorem isUnit_of_specValue_ne_zero {x : specRing φ} (hx : specValue φ x ≠ 0) : IsUnit x :=
  isUnit_iff_exists_inv.2 ⟨⟨(x : AQField)⁻¹, _, (specialises_specValue φ x).inv hx⟩,
    Subtype.ext (mul_inv_cancel₀ ((specialises_specValue φ x).ne_zero hx))⟩

variable {φ} {x v s : AQFieldˣ} {x' v' s' : Lˣ}

/-- A unit with a nonzero value lifts to the ring. -/
theorem exists_specUnit (h : Specialises φ (x : AQField) (x' : L)) :
    ∃ w : (specRing φ)ˣ, Units.map ((specRing φ).subtype : specRing φ →* AQField) w = x ∧
      Units.map (specValue φ : specRing φ →* L) w = x' := by
  have e : specValue φ ⟨x, _, h⟩ = x' := (specialises_specValue φ _).unique h
  exact ⟨(isUnit_of_specValue_ne_zero φ (by rw [e]; exact x'.ne_zero)).unit, Units.ext rfl,
    Units.ext e⟩

/-- The scalar of the quasi-idempotent specialises to the scalar. -/
theorem specialises_scalar (hs : Specialises φ (s : AQField) (s' : L))
    (hsF : @Transcendental ℤ AQField _ _ (Ring.toIntAlgebra _) (s : AQField))
    (hsK : @Transcendental ℤ L _ _ (Ring.toIntAlgebra _) (s' : L))
    (μ : YoungDiagram) {α : AQField}
    (hα : braidSkeinClass (x : AQField)⁻¹ ((s : AQField) - (s : AQField)⁻¹) _
          (aistonMortonSum x s μ) *
        braidSkeinClass (x : AQField)⁻¹ ((s : AQField) - (s : AQField)⁻¹) _
          (aistonMortonSum x s μ) =
      α • braidSkeinClass (x : AQField)⁻¹ ((s : AQField) - (s : AQField)⁻¹) _
          (aistonMortonSum x s μ)) :
    ∃ β : L, β ≠ 0 ∧ Specialises φ α β ∧
      braidSkeinClass (x' : L)⁻¹ ((s' : L) - (s' : L)⁻¹) _ (aistonMortonSum x' s' μ) *
          braidSkeinClass (x' : L)⁻¹ ((s' : L) - (s' : L)⁻¹) _ (aistonMortonSum x' s' μ) =
        β • braidSkeinClass (x' : L)⁻¹ ((s' : L) - (s' : L)⁻¹) _ (aistonMortonSum x' s' μ) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  obtain ⟨sΛ, hsF', hsK'⟩ := exists_specUnit hs
  obtain ⟨hadF, -⟩ := admissible_and_injective_eval₂ hsF
  obtain ⟨hadK, -⟩ := admissible_and_injective_eval₂ hsK
  have htΛ : Admissible (sΛ * sΛ) := fun i => isUnit_of_specValue_ne_zero φ (by
    rw [HeckeAlgebraB.ContentRep.map_qnum, map_mul, hsK']
    exact (hadK i).ne_zero)
  obtain ⟨a, -, hK, eF, eK⟩ := exists_mul_self_eq_lift x s x' s'
    (z := (s : AQField) - ((s⁻¹ : AQFieldˣ) : AQField)) (w := (s' : L) - ((s'⁻¹ : Lˣ) : L))
    rfl rfl hsF hsK hadF hadK μ (rfl : μ.cells.card = μ.cells.card)
  rw [aistonMortonAt_self] at eF eK
  have ea : (UAdm.lift htΛ a : AQField) = UAdm.lift hadF a :=
    UAdm.map_lift (specRing φ).subtype htΛ hadF (by rw [← hsF', ← map_mul]; rfl) a
  have eb : specValue φ (UAdm.lift htΛ a) = UAdm.lift hadK a :=
    UAdm.map_lift (specValue φ) htΛ hadK (by rw [← hsK', ← map_mul]; rfl) a
  have hne := (exists_smul_mul_self x s (z := (s : AQField) - ((s⁻¹ : AQFieldˣ) : AQField)) rfl
    hsF μ).1
  have hαa : α = UAdm.lift hadF a := smul_left_injective AQField hne
    ((braidSkeinClass_mul_self_of_eq _ (Units.val_inv_eq_inv_val _)
      (by rw [Units.val_inv_eq_inv_val]) hα).symm.trans eF)
  refine ⟨UAdm.lift hadK a, hK, ?_, braidSkeinClass_mul_self_of_eq _
    (Units.val_inv_eq_inv_val _).symm (by rw [Units.val_inv_eq_inv_val]) eK⟩
  rw [hαa, ← ea, ← eb]
  exact specialises_specValue φ _

/-- **Specialisation of the trace of an element of Aiston and Morton in a cable.** -/
theorem specialises_cableTrace (hx : Specialises φ (x : AQField) (x' : L))
    (hv : Specialises φ (v : AQField) (v' : L)) (hs : Specialises φ (s : AQField) (s' : L))
    (hz' : (s' : L) - ((s'⁻¹ : Lˣ) : L) ≠ 0) (hv' : (v' : L) ^ 2 ≠ 1) (μ : YoungDiagram) {k : ℕ}
    (u : List (Fin (k - 1) × Bool)) (j : Fin k) :
    Specialises φ (cableTrace x v s u j (aistonMortonSum x s μ))
      (cableTrace x' v' s' u j (aistonMortonSum x' s' μ)) := by
  obtain ⟨xΛ, hxF, hxK⟩ := exists_specUnit hx
  obtain ⟨vΛ, hvF, hvK⟩ := exists_specUnit hv
  obtain ⟨sΛ, hsF', hsK'⟩ := exists_specUnit hs
  have hzΛ : IsUnit ((sΛ : specRing φ) - ↑sΛ⁻¹) := isUnit_of_specValue_ne_zero φ (by
    rw [map_sub, map_units_inv (specValue φ) sΛ,
      show specValue φ (sΛ : specRing φ) = s' from congrArg Units.val hsK',
      ← Units.val_inv_eq_inv_val]
    exact hz')
  have hvΛ : IsUnit (1 - (vΛ : specRing φ) ^ 2) := isUnit_of_specValue_ne_zero φ (by
    rw [map_sub, map_one, map_pow,
      show specValue φ (vΛ : specRing φ) = v' from congrArg Units.val hvK, sub_ne_zero]
    exact Ne.symm hv')
  obtain ⟨c, hc, hc'⟩ := exists_map_eq_cableTrace x v s (specRing φ).subtype (specValue φ)
    hzΛ hvΛ hxF hvF hsF' hxK hvK hsK' μ u j
  rw [← hc, ← hc']
  exact specialises_specValue φ c

end Specialisation

end Homfly.SymColour
