/-
The enhanced knot contact homology of an unknot.
-/
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.APolynomial.PeripheralLift
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SphereInvariant
import Canon.Lemmas.FurtherNotions.KnotContact.UnknotCords
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Isomorphic
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.UnknotRing
import Canon.Lemmas.FurtherProofs.KnotContact.Point.CordData

/-!
# The enhanced knot contact homology of an unknot

For all generic data on an unknot the ring is `ℤ[l^±1, m^±1]` modulo `(1 + l) (1 + m)`, each of the
two modules has one generator with annihilator `1 + l`, and the product of the generators is
`1 + m`.

## Main results

* `KnotContact.LinkChoices.exists_ringEquiv_unknot`: the ring.
* `KnotContact.LinkChoices.exists_generators_unknot`: the modules and the product.
-/

open Multiplicative
open scoped Manifold

noncomputable section

attribute [local instance 0] TopCat.of.chartedSpace

namespace KnotContact.LinkChoices

open Cord

/-- A homomorphism from an infinite cyclic group onto such a group is injective. -/
private theorem injective_of_apply_eq {G : Type} [Group G] (e : G ≃* Multiplicative ℤ)
    (φ : G →* Multiplicative ℤ) {g : G} (hg : φ g = ofAdd 1) : Function.Injective φ := by
  have h (k : ℤ) : φ (e.symm (ofAdd k)) = φ (e.symm (ofAdd 1)) ^ k := by
    rw [← map_zpow, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine (injective_iff_map_eq_one φ).2 fun a ha => ?_
  obtain ⟨b, rfl⟩ := e.symm.surjective a
  have h1 := h (toAdd b)
  have h2 := h (toAdd (e g))
  rw [ofAdd_toAdd, e.symm_apply_apply, hg] at h2
  rw [ofAdd_toAdd, ha] at h1
  have h3 : toAdd b * toAdd (φ (e.symm (ofAdd 1))) = 0 := by
    rw [← smul_eq_mul, ← toAdd_zpow, ← h1, toAdd_one]
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [show b = 1 from h4, map_one]
  · have h5 : toAdd (ofAdd (1 : ℤ)) = _ := congrArg toAdd h2
    rw [toAdd_zpow, h4, smul_zero] at h5
    exact absurd h5 one_ne_zero

variable {K : SpaceKnot} (hK : K.IsotopicB Knot.unknot)

include hK

/-- The triple of an unknot is the triple of cords of an infinite cyclic group that the meridian
generates. -/
theorem exists_isCordTriple_unknot (D : LinkChoices K) :
    ∃ (G : Type) (_ : Group G) (t : Multiplicative (ℤ × ℤ) →* G) (φ : G →* Multiplicative ℤ),
      Function.Injective φ ∧ (∀ i j : ℤ, φ (t (ofAdd (i, j))) = ofAdd (-j)) ∧
        IsCordTriple D t := by
  have hu := Thin.isClosure_unknotWord (n := 4) (by norm_num)
  obtain ⟨K₁, hK₁, D₁, x, t, ht, hF₁, χ, h₁⟩ := Thin.exists_hasCordTriple (n := 4) (by norm_num)
    (w := Thin.unknotWord 4) ⟨by norm_num, fun i j => by
      rw [← Equiv.Perm.sameCycle_inv, ← Braid.strandPerm_eq_toPerm_inv]
      exact Thin.sameCycle_unknotWord 4 i j⟩
  have h : K₁.IsotopicB Knot.unknot := Knot.Link.equivalent_iff_isotopic.1 (hK₁.equivalent hu)
  obtain ⟨hF, hF', h₂⟩ := IsomorphicFixingTorus.of_isotopicB (hK.trans h.symm) D D₁
  obtain ⟨φ, hφ, hφ'⟩ := ht.exists_hom_int
  refine ⟨_, inferInstance, t, φ, ?_, fun i j => ?_, hF, χ,
    h₂.trans h₁ (leftClass_surjective _ _) (rightClass_surjective _ _)⟩
  · obtain ⟨y, μ, ℓ, hy⟩ := Knot.exists_basePoint_isPeripheralPair Knot.unknot.toSphere
    have h₃ : K₁.associatedSphereLink.IsotopicB Knot.unknot.toSphere := by
      rw [Lasagna.associatedSphereLink_eq]
      exact Knot.Link.isotopic_toSphere_iff.2 h
    obtain ⟨e, -, -⟩ := h₃.exists_mulEquiv_of_isPeripheralPair ht hy
    exact injective_of_apply_eq (e.trans (Knot.unknotGroupEquiv y)) φ hφ
  · have h₃ : (ofAdd (i, j) : Multiplicative (ℤ × ℤ)) =
        ofAdd (-1, 0) ^ (-i) * ofAdd (0, -1) ^ (-j) := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      simp
    rw [h₃, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, hφ, hφ', one_zpow, one_mul,
      ← ofAdd_zsmul, smul_eq_mul, mul_one]

omit hK

variable {D : LinkChoices K} (hD : D.HasFiniteCounts)

/-- The map of `ℤ[l^±1, m^±1]` to the ring `R_KK`. -/
def torusRingHom : TorusRing →+* RingKK hD :=
  (toCokernelRing (dA hD)).comp (MonoidAlgebra.mapDomainRingHom ℤ Monoid.Coprod.inl)

/-- The value at a class of the torus. -/
theorem torusRingHom_of (γ : Multiplicative (ℤ × ℤ)) :
    torusRingHom hD (MonoidAlgebra.of ℤ _ γ) = torusClass (dA hD) γ :=
  congrArg (toCokernelRing (dA hD)) (MonoidAlgebra.mapDomain_single ..)

/-- The map that multiplies each class by its sign. -/
private def twist (χ : Multiplicative (ℤ × ℤ) →* ℤˣ) : TorusRing →ₐ[ℤ] TorusRing :=
  MonoidAlgebra.lift ℤ TorusRing (Multiplicative (ℤ × ℤ))
    { toFun γ := χ γ • MonoidAlgebra.of ℤ _ γ
      map_one' := by rw [map_one, map_one, one_smul]
      map_mul' γ δ := by rw [map_mul, map_mul, smul_mul_smul_comm] }

private theorem twist_of (χ : Multiplicative (ℤ × ℤ) →* ℤˣ) (γ : Multiplicative (ℤ × ℤ)) :
    twist χ (MonoidAlgebra.of ℤ _ γ) = χ γ • MonoidAlgebra.of ℤ _ γ :=
  MonoidAlgebra.lift_of _ _

private theorem twist_twist (χ : Multiplicative (ℤ × ℤ) →* ℤˣ) (x : TorusRing) :
    twist χ (twist χ x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of γ => rw [twist_of, Units.smul_def, map_zsmul, twist_of, ← Units.smul_def, smul_smul,
      Int.units_mul_self, one_smul]
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | smul r y hy => rw [map_zsmul, map_zsmul, hy]

/-- Maps of the ring of an unknot to a commutative ring. -/
private theorem exists_ringHom {S : Type} [CommRing S] {u v : Sˣ}
    (huv : (1 + u : S) * (1 + v) = 0) (hK : K.IsotopicB Knot.unknot) :
    ∃ ψ : RingKK hD →+* S, ψ (torusClass (dA hD) (ofAdd (1, 0))) = u ∧
      ψ (torusClass (dA hD) (ofAdd (0, 1))) = v := by
  obtain ⟨g, h1, h2⟩ := exists_ringHom_unknot huv hK hD
  refine ⟨RingQuot.lift ⟨g, ?_⟩, ?_, ?_⟩
  · rintro _ _ ⟨c, rfl, rfl⟩
    rw [h1, map_zero]
  · refine (RingQuot.lift_mkRingHom_apply _ _ _).trans ((h2 _).trans ?_)
    simp
  · refine (RingQuot.lift_mkRingHom_apply _ _ _).trans ((h2 _).trans ?_)
    simp

/-- The triple of an unknot and the triple of cords, with the signs of the classes of the torus. -/
private theorem exists_cords (hK : K.IsotopicB Knot.unknot) :
    ∃ (G : Type) (_ : Group G) (t : Multiplicative (ℤ × ℤ) →* G) (φ : G →* Multiplicative ℤ)
      (χ : Multiplicative (ℤ × ℤ) →* ℤˣ) (f : RingKK hD ≃+* CordRing t)
      (g : ModKp hD ≃+ ToKnot t) (h : ModPK hD ≃+ FromKnot t),
      (Function.Injective φ ∧ ∀ i j : ℤ, φ (t (ofAdd (i, j))) = ofAdd (-j)) ∧
      (χ (ofAdd (1, 0)) = -1 ∧ χ (ofAdd (0, 1)) = -1) ∧
      (∀ r x, g (r • x) = f r • g x) ∧
      (∀ r y, h (MulOpposite.op r • y) = MulOpposite.op (f r) • h y) ∧
      (∀ x, f (torusRingHom hD x) = torusHom t (twist χ x)) ∧
      ∀ x y, f (lowestProduct hD x y) =
        Cord.product t (g (leftClass _ _ x)) (h (rightClass _ _ y)) := by
  obtain ⟨G, _, t, φ, hφ, ht, hF, χ, f, g, h, hg, hh, hf, hp⟩ := exists_isCordTriple_unknot hK D
  obtain rfl : hD = hF := rfl
  replace hf (γ) : f (torusClass (dA hD) γ) = χ γ • torus t γ := hf γ
  have key (x) : f (torusRingHom hD x) = torusHom t (twist χ x) := by
    induction x using MonoidAlgebra.induction_on with
    | of γ =>
      rw [torusRingHom_of, hf, twist_of, Units.smul_def, Units.smul_def, map_zsmul, torusHom_of]
      exact map_zsmul (PairRing.relations t).ringCon.mk' _ _
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    | smul r y hy => rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, hy]
  -- the relation is a multiple of `(1 + l) (1 + m)`, which other units kill
  have h2 {u v : ℚˣ} (huv : (1 + u : ℚ) * (1 + v) = 0) :
      (1 - χ (ofAdd (1, 0)) • (u : ℚ)) * (1 - χ (ofAdd (0, 1)) • (v : ℚ)) = 0 := by
    obtain ⟨ψ, hu, hv⟩ := exists_ringHom hD huv hK
    have h3 : torusRingHom hD (twist χ ((1 - MonoidAlgebra.of ℤ _ (ofAdd (1, 0))) *
        (1 - MonoidAlgebra.of ℤ _ (ofAdd (0, 1))))) = 0 := by
      rw [← map_eq_zero_iff f f.injective, key, twist_twist]
      exact (torusHom_eq_zero_iff hφ ht).2 dvd_rfl
    replace h3 := congrArg ψ h3
    rw [map_mul, map_sub, map_sub, map_one, twist_of, twist_of, map_mul, map_mul, map_zero,
      map_sub, map_sub, map_sub, map_sub, map_one, map_one, Units.smul_def, Units.smul_def,
      map_zsmul, map_zsmul, map_zsmul, map_zsmul, torusRingHom_of, torusRingHom_of, hu, hv] at h3
    exact h3
  let w : ℚˣ := Units.mk0 2 two_ne_zero
  have h3 : χ (ofAdd (1, 0)) = -1 := by
    have h4 := h2 (u := -1) (v := w) (by simp)
    rcases Int.units_eq_one_or (χ (ofAdd (1, 0))) with h5 | h5
    · rcases Int.units_eq_one_or (χ (ofAdd (0, 1))) with h6 | h6 <;>
        norm_num [h5, h6, w, Units.smul_def] at h4
    · exact h5
  have h4 : χ (ofAdd (0, 1)) = -1 := by
    have h4 := h2 (u := w) (v := -1) (by simp)
    rcases Int.units_eq_one_or (χ (ofAdd (0, 1))) with h5 | h5
    · norm_num [h3, h5, w, Units.smul_def] at h4
    · exact h5
  exact ⟨G, _, t, φ, χ, f, g, h, ⟨hφ, ht⟩, ⟨h3, h4⟩, hg, hh, key, fun x y => hp x y _ _ rfl rfl⟩

/-- The classes of the torus span the ring of an unknot. -/
theorem torusRingHom_surjective (hK : K.IsotopicB Knot.unknot) :
    Function.Surjective (torusRingHom hD) := fun r => by
  obtain ⟨G, _, t, φ, χ, f, -, -, ⟨hφ, ht⟩, -, -, -, hf, -⟩ := exists_cords hD hK
  obtain ⟨z, hz⟩ := torusHom_surjective hφ ht (f r)
  exact ⟨twist χ z, f.injective (by rw [hf, twist_twist, hz])⟩

/-- The relations between the classes of the torus in the ring of an unknot. -/
theorem torusRingHom_eq_zero_iff (hK : K.IsotopicB Knot.unknot) {x : TorusRing} :
    torusRingHom hD x = 0 ↔ (1 + MonoidAlgebra.of ℤ _ (ofAdd (1, 0)) : TorusRing) *
      (1 + MonoidAlgebra.of ℤ _ (ofAdd (0, 1))) ∣ x := by
  obtain ⟨G, _, t, φ, χ, f, -, -, ⟨hφ, ht⟩, ⟨h1, h2⟩, -, -, hf, -⟩ := exists_cords hD hK
  have h3 : twist χ ((1 - MonoidAlgebra.of ℤ _ (ofAdd (1, 0))) * gap) =
      (1 + MonoidAlgebra.of ℤ _ (ofAdd (1, 0))) * (1 + MonoidAlgebra.of ℤ _ (ofAdd (0, 1))) := by
    rw [gap, map_mul, map_sub, map_sub, map_one, twist_of, twist_of, h1, h2]
    simp
  rw [← map_eq_zero_iff f f.injective, hf, torusHom_eq_zero_iff hφ ht, ← h3]
  constructor <;> intro h <;> have h4 := map_dvd (twist χ) h <;> rw [twist_twist] at h4 <;>
    exact h4

/-- **The ring of an unknot** is `ℤ[l^±1, m^±1]` modulo `(1 + l) (1 + m)`. -/
theorem exists_ringEquiv_unknot (hK : K.IsotopicB Knot.unknot) :
    ∃ f : TorusRing ⧸ Ideal.span {(1 + MonoidAlgebra.of ℤ _ (ofAdd (1, 0)) : TorusRing) *
        (1 + MonoidAlgebra.of ℤ _ (ofAdd (0, 1)))} ≃+* RingKK hD,
      ∀ γ, f (Ideal.Quotient.mk _ (MonoidAlgebra.of ℤ _ γ)) = torusClass (dA hD) γ :=
  ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => by
      rw [Ideal.mem_span_singleton, RingHom.mem_ker, torusRingHom_eq_zero_iff hD hK])).trans
    (RingHom.quotientKerEquivOfSurjective (torusRingHom_surjective hD hK)), torusRingHom_of hD⟩

/-- **The modules and the product of an unknot.**  Each of the two modules has one generator, which
the multiples of `1 + l` kill, and the product of the two generators is `1 + m`. -/
theorem exists_generators_unknot (hK : K.IsotopicB Knot.unknot) :
    ∃ x y, (∀ v : ModKp hD, ∃ r : RingKK hD, v = r • leftClass _ _ x) ∧
      (∀ v : ModPK hD, ∃ r : RingKK hD, v = MulOpposite.op r • rightClass _ _ y) ∧
      (∀ r : RingKK hD, (r • (leftClass _ _ x : ModKp hD) = 0 ↔
        ∃ s, r = s * (1 + torusClass _ (ofAdd (1, 0))))) ∧
      (∀ r : RingKK hD, (MulOpposite.op r • (rightClass _ _ y : ModPK hD) = 0 ↔
        ∃ s, r = s * (1 + torusClass _ (ofAdd (1, 0))))) ∧
      lowestProduct hD x y = 1 + torusClass _ (ofAdd (0, 1)) := by
  obtain ⟨G, _, t, φ, χ, f, g, h, ⟨hφ, ht⟩, ⟨h1, h2⟩, hg, hh, hf, hp⟩ := exists_cords hD hK
  obtain ⟨x, hx⟩ := leftClass_surjective (dA hD) (dB hD) (g.symm ((ToKnot.equiv t).symm 1))
  obtain ⟨y, hy⟩ := rightClass_surjective (dA hD) (dC hD) (h.symm ((FromKnot.equiv t).symm 1))
  have hx' : g (leftClass _ _ x) = (ToKnot.equiv t).symm 1 := by rw [hx, g.apply_symm_apply]
  have hy' : h (rightClass _ _ y) = (FromKnot.equiv t).symm 1 := by rw [hy, h.apply_symm_apply]
  have hclass {γ} (hγ : χ γ = -1) :
      f (1 + torusClass _ γ) = torusHom t (1 - MonoidAlgebra.of ℤ _ γ) := by
    rw [← torusRingHom_of, ← map_one (torusRingHom hD), ← map_add, hf, map_add, map_one, twist_of,
      hγ, Units.neg_smul, one_smul, ← sub_eq_add_neg]
  have hzero {r : RingKK hD} {z : TorusRing} (hz : torusHom t z = f r) :
      torusMap t z = 0 ↔ ∃ s, r = s * (1 + torusClass _ (ofAdd (1, 0))) := by
    constructor
    · intro h0
      obtain ⟨w, rfl⟩ := (torusMap_eq_zero_iff hφ ht).1 h0
      refine ⟨f.symm (torusHom t w), f.injective ?_⟩
      rw [← hz, map_mul f, f.apply_symm_apply, hclass h1, ← map_mul, mul_comm]
    · rintro ⟨s, rfl⟩
      obtain ⟨w, hw⟩ := torusHom_surjective hφ ht (f s)
      rw [← leftMap_torusHom, hz, map_mul, hclass h1, ← hw, ← map_mul, leftMap_torusHom]
      exact (torusMap_eq_zero_iff hφ ht).2 (Dvd.intro_left _ rfl)
  refine ⟨x, y, fun v => ?_, fun v => ?_, fun r => ?_, fun r => ?_, f.injective ?_⟩
  · obtain ⟨z, hz⟩ := torusMap_surjective hφ ht (ToKnot.equiv t (g v))
    refine ⟨f.symm (torusHom t z), g.injective ?_⟩
    rw [hg, hx', f.apply_symm_apply]
    refine (ToKnot.equiv t).injective (hz.symm.trans ?_)
    exact ((mul_one _).trans (leftMap_torusHom z)).symm
  · obtain ⟨z, hz⟩ := torusMap_surjective hφ ht (FromKnot.equiv t (h v))
    refine ⟨f.symm (torusHom t z), h.injective ?_⟩
    rw [hh, hy', f.apply_symm_apply]
    refine (FromKnot.equiv t).injective (hz.symm.trans ?_)
    exact ((one_mul _).trans (rightMap_torusHom z)).symm
  · obtain ⟨z, hz⟩ := torusHom_surjective hφ ht (f r)
    have h3 : ToKnot.equiv t (torusHom t z • (ToKnot.equiv t).symm 1) = torusMap t z :=
      (mul_one _).trans (leftMap_torusHom z)
    rw [← hzero hz, ← map_eq_zero_iff g g.injective, hg, hx', ← hz, ← h3,
      map_eq_zero_iff _ (ToKnot.equiv t).injective]
  · obtain ⟨z, hz⟩ := torusHom_surjective hφ ht (f r)
    have h3 : FromKnot.equiv t (MulOpposite.op (torusHom t z) • (FromKnot.equiv t).symm 1) =
        torusMap t z := (one_mul _).trans (rightMap_torusHom z)
    rw [← hzero hz, ← map_eq_zero_iff h h.injective, hh, hy', ← hz, ← h3,
      map_eq_zero_iff _ (FromKnot.equiv t).injective]
  · rw [hp, hx', hy', hclass h2]
    have h3 := torusHom_gap_mul (t := t) 1
    rw [mul_one, map_one] at h3
    refine Eq.trans ?_ h3.symm
    rw [Cord.product, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, mul_one]

end KnotContact.LinkChoices

end
