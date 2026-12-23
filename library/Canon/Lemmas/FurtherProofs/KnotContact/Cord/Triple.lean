/-
The triple of cords of a peripheral pair, and the group that it determines.
-/
import Canon.Lemmas.FurtherNotions.KnotContact.LinkChoices
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Ring
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Units
import Mathlib.RingTheory.Congruence.Hom

/-!
# The triple of cords determines the group

The cords of a knot form the ring `CordRing t`, with a left and a right module, the cords between
the knot and a point off it, and the product of two such cords that meet at the point.  When the
group ring has no zero divisors and no units but the trivial ones, an isomorphism of two triples
with their products that fixes the classes of the torus comes from an isomorphism of the groups
that fixes them.

## Main results

* `KnotContact.Cord.exists_ringEquiv_of_areIsomorphic`: an isomorphism of the group rings.
* `KnotContact.Cord.exists_mulEquiv_of_ringEquiv`: an isomorphism of the groups.
* `KnotContact.Cord.exists_mulEquiv_of_areIsomorphic`: both together.
-/

noncomputable section

namespace KnotContact.Cord

variable {G G' : Type} [Group G] [Group G'] (t : Multiplicative (ℤ × ℤ) →* G)
  (t' : Multiplicative (ℤ × ℤ) →* G')

/-- The cords to the knot from a point off it. -/
def ToKnot (_ : Multiplicative (ℤ × ℤ) →* G) : Type := MonoidAlgebra ℤ G

/-- The cords to a point off the knot from the knot. -/
def FromKnot (_ : Multiplicative (ℤ × ℤ) →* G) : Type := MonoidAlgebra ℤ G

instance : AddCommGroup (ToKnot t) := inferInstanceAs (AddCommGroup (MonoidAlgebra ℤ G))

instance : AddCommGroup (FromKnot t) := inferInstanceAs (AddCommGroup (MonoidAlgebra ℤ G))

/-- A combination of cords to the knot as an element of the group ring. -/
def ToKnot.equiv : ToKnot t ≃+ MonoidAlgebra ℤ G := AddEquiv.refl _

/-- A combination of cords from the knot as an element of the group ring. -/
def FromKnot.equiv : FromKnot t ≃+ MonoidAlgebra ℤ G := AddEquiv.refl _

/-- The map by which the cord ring acts on the cords to the knot. -/
def leftMap : CordRing t →+* MonoidAlgebra ℤ G :=
  RingCon.lift _ (PairRing.leftHom t) fun {a b} h => (RingCon.ker_apply _).2 <| sub_eq_zero.1 <| by
    rw [← map_sub]
    exact PairRing.leftHom_eq_zero t ((TwoSidedIdeal.rel_iff _ a b).1 h)

/-- The map by which the cord ring acts on the cords from the knot. -/
def rightMap : CordRing t →+* MonoidAlgebra ℤ G :=
  RingCon.lift _ (PairRing.rightHom t) fun {a b} h => (RingCon.ker_apply _).2 <| sub_eq_zero.1 <| by
    rw [← map_sub]
    exact PairRing.rightHom_eq_zero t ((TwoSidedIdeal.rel_iff _ a b).1 h)

instance : Module (CordRing t) (ToKnot t) :=
  Module.compHom (MonoidAlgebra ℤ G) (leftMap t)

instance : Module (CordRing t)ᵐᵒᵖ (FromKnot t) :=
  Module.compHom (MonoidAlgebra ℤ G) (rightMap t).op

/-- The class of a cord from the knot to itself. -/
def cord (y : MonoidAlgebra ℤ G) : CordRing t :=
  (PairRing.relations t).ringCon.mk' ((0, y) : PairRing t)

/-- The class of a curve on the torus. -/
def torus (γ : Multiplicative (ℤ × ℤ)) : CordRing t :=
  (PairRing.relations t).ringCon.mk' ((MonoidAlgebra.of ℤ _ γ, 0) : PairRing t)

/-- The product of two cords that meet at the point. -/
def product (a : ToKnot t) (b : FromKnot t) : CordRing t :=
  cord t (ToKnot.equiv t a * FromKnot.equiv t b)

theorem gap_ne_zero : gap ≠ 0 := fun h =>
  absurd (MonoidAlgebra.of_injective (sub_eq_zero.1 h)) (by decide)

theorem cord_injective : Function.Injective (cord t) := fun y y' h => by
  obtain ⟨x, hx, hx'⟩ := (PairRing.mem_relations t).1
    ((TwoSidedIdeal.rel_iff _ _ _).1 ((PairRing.relations t).ringCon.eq.1 h))
  have hx0 : x = 0 := by
    have h0 : gap * x = 0 := hx.symm.trans (sub_self (0 : TorusRing))
    exact (mul_eq_zero.1 h0).resolve_left gap_ne_zero
  rw [hx0, map_zero, neg_zero] at hx'
  exact sub_eq_zero.1 hx'

theorem leftMap_torus (γ : Multiplicative (ℤ × ℤ)) :
    leftMap t (torus t γ) = MonoidAlgebra.of ℤ G (t γ) := by
  show torusMap t (MonoidAlgebra.of ℤ _ γ) + 0 * torusMap t gap = _
  rw [zero_mul, add_zero]
  exact MonoidAlgebra.mapDomain_single ..

theorem torus_smul (γ : Multiplicative (ℤ × ℤ)) (a : ToKnot t) :
    ToKnot.equiv t (torus t γ • a) = MonoidAlgebra.of ℤ G (t γ) * ToKnot.equiv t a :=
  congrArg (· * ToKnot.equiv t a) (leftMap_torus t γ)

/-- An isomorphism of the triples of cords of two peripheral pairs that preserves the product and
fixes the classes of the torus up to signs comes from an isomorphism of the group rings that does
so. -/
theorem exists_ringEquiv_of_areIsomorphic [IsDomain (MonoidAlgebra ℤ G')]
    {s : Multiplicative (ℤ × ℤ) → ℤˣ}
    (h : AreIsomorphicFixingTorus (torus t) (id : ToKnot t → _) (id : FromKnot t → _) (product t)
      (fun γ => s γ • torus t' γ) (id : ToKnot t' → _) (id : FromKnot t' → _) (product t')) :
    ∃ ψ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G',
      ∀ γ, ψ (MonoidAlgebra.of ℤ G (t γ)) = s γ • MonoidAlgebra.of ℤ G' (t' γ) := by
  obtain ⟨f, g₀, h₀, hg, -, hf, hprod⟩ := h
  let g : MonoidAlgebra ℤ G ≃+ MonoidAlgebra ℤ G' := g₀
  let h : MonoidAlgebra ℤ G ≃+ MonoidAlgebra ℤ G' := h₀
  have hfp : ∀ x y, f (cord t (x * y)) = cord t' (g x * h y) := fun x y => hprod x y _ _ rfl rfl
  have hmul : ∀ x y, g (x * y) * h 1 = g x * h y := fun x y =>
    cord_injective t' ((hfp (x * y) 1).symm.trans (by rw [mul_one, hfp]))
  -- the images of `1` are units
  obtain ⟨z, hz⟩ : ∃ z, g z * h 1 = 1 := by
    refine ⟨g.symm 1 * h.symm 1, ?_⟩
    rw [hmul, g.apply_symm_apply, h.apply_symm_apply, one_mul]
  have hv : g 1 * h z = 1 := by rw [← hmul, one_mul, hz]
  have hv' : h z * g 1 = 1 := by
    have h1 : g 1 * (h z * g 1 - 1) = 0 := by rw [mul_sub, ← mul_assoc, hv]; simp
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left fun h0 => by simp [h0] at hv)
  have hu : h 1 * g z = 1 := by
    have h1 : (h 1 * g z - 1) * h 1 = 0 := by rw [sub_mul, mul_assoc, hz]; simp
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right fun h0 => by simp [h0] at hz)
  -- the isomorphism is `x ↦ g x * (g 1)⁻¹`
  have hψ : ∀ x y, g (x * y) = g x * h z * g y := fun x y => by
    have h1 : h y = h z * g y * h 1 := by
      have h2 := hmul 1 y
      rw [one_mul] at h2
      rw [mul_assoc, h2, ← mul_assoc, hv', one_mul]
    have h2 := hmul x y
    rw [h1] at h2
    calc g (x * y) = g (x * y) * h 1 * g z := by rw [mul_assoc, hu, mul_one]
      _ = g x * h z * g y * (h 1 * g z) := by rw [h2]; noncomm_ring
      _ = g x * h z * g y := by rw [hu, mul_one]
  refine ⟨RingEquiv.ofBijective
    ({ toFun := fun x => g x * h z
       map_one' := hv
       map_mul' := fun x y => by rw [hψ]; noncomm_ring
       map_zero' := by simp
       map_add' := fun x y => by rw [map_add, add_mul] } : MonoidAlgebra ℤ G →+* _)
    ⟨fun x y hxy => ?_, fun y => ⟨g.symm (y * g 1), ?_⟩⟩, fun γ => ?_⟩
  · have h1 : g x * h z * g 1 = g y * h z * g 1 := congrArg (· * g 1) hxy
    rw [mul_assoc, mul_assoc, hv', mul_one, mul_one] at h1
    exact g.injective h1
  · show g (g.symm (y * g 1)) * h z = y
    rw [g.apply_symm_apply, mul_assoc, hv, mul_one]
  · have h0 (a : ToKnot t') : ToKnot.equiv t' ((s γ • torus t' γ) • a) =
        (s γ • MonoidAlgebra.of ℤ G' (t' γ)) * ToKnot.equiv t' a := by
      rw [Units.smul_def, smul_assoc, map_zsmul, torus_smul, ← smul_mul_assoc, ← Units.smul_def]
    have h1 : g (MonoidAlgebra.of ℤ G (t γ) * 1) =
        (s γ • MonoidAlgebra.of ℤ G' (t' γ)) * g 1 :=
      (congrArg g (torus_smul t γ ((ToKnot.equiv t).symm 1)).symm).trans
        (((hg _ _).trans (congrArg (· • _) (hf γ))).trans (h0 _))
    show g (MonoidAlgebra.of ℤ G (t γ)) * h z = _
    rw [← mul_one (MonoidAlgebra.of ℤ G (t γ)), h1, mul_assoc, hv, mul_one]

/-- Signed elements of a group are different in the group ring, if the elements are. -/
private theorem eq_of_smul_of_eq {a b : G} {s s' : ℤˣ}
    (h : s • MonoidAlgebra.of ℤ G a = s' • MonoidAlgebra.of ℤ G b) : a = b := by
  by_contra hab
  have h1 := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff h) a
  simp [Units.smul_def, MonoidAlgebra.of, Finsupp.single_eq_of_ne hab] at h1

/-- **An isomorphism of integral group rings** comes from an isomorphism of the groups, up to signs,
when the second group has unique products. -/
theorem exists_mulEquiv_of_ringEquiv (hG' : UniqueProds G')
    (ψ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G') :
    ∃ φ : G ≃* G', ∀ g, ∃ s : ℤˣ,
      ψ (MonoidAlgebra.of ℤ G g) = s • MonoidAlgebra.of ℤ G' (φ g) := by
  have h1 (g : G) : ∃ (g' : G') (s : ℤˣ),
      ψ (MonoidAlgebra.of ℤ G g) = s • MonoidAlgebra.of ℤ G' g' := by
    obtain ⟨g', h | h⟩ := exists_eq_of_mul_eq_one hG' (a := ψ (MonoidAlgebra.of ℤ G g))
      (b := ψ (MonoidAlgebra.of ℤ G g⁻¹)) (by
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one])
    · exact ⟨g', 1, by rw [h, one_smul]⟩
    · exact ⟨g', -1, by rw [h, Units.neg_smul, one_smul]⟩
  choose φ s hφ using h1
  let Φ : G →* G' := .mk' φ fun a b => eq_of_smul_of_eq (s := s (a * b)) (s' := s a * s b) (by
    rw [← hφ, map_mul, map_mul, hφ, hφ, map_mul, smul_mul_smul_comm])
  refine ⟨.ofBijective Φ ⟨fun a b hab => ?_, fun g' => ?_⟩, fun g => ⟨s g, hφ g⟩⟩
  · refine eq_of_smul_of_eq (s := s b) (s' := s a) (ψ.injective ?_)
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, hφ, hφ, ← Units.smul_def,
      ← Units.smul_def, smul_smul, smul_smul, mul_comm, show φ a = φ b from hab]
  · by_contra hne
    have h2 (x : MonoidAlgebra ℤ G) : (ψ x).coeff g' = 0 := by
      induction x using MonoidAlgebra.induction_on with
      | of g =>
        rw [hφ]
        simp [Units.smul_def, MonoidAlgebra.of,
          Finsupp.single_eq_of_ne fun h : g' = φ g => hne ⟨g, h.symm⟩]
      | add x y hx hy => simp [hx, hy]
      | smul r x hx =>
        rw [map_zsmul]
        exact (congrArg (r • ·) hx).trans (smul_zero r)
    have h3 := h2 (ψ.symm (MonoidAlgebra.of ℤ G' g'))
    simp [MonoidAlgebra.of] at h3

/-- An isomorphism of the triples of cords of two peripheral pairs that preserves the product and
fixes the classes of the torus up to signs comes from an isomorphism of the groups that fixes them,
when the second group has unique products. -/
theorem exists_mulEquiv_of_areIsomorphic (hG' : UniqueProds G') {s : Multiplicative (ℤ × ℤ) → ℤˣ}
    (h : AreIsomorphicFixingTorus (torus t) (id : ToKnot t → _) (id : FromKnot t → _) (product t)
      (fun γ => s γ • torus t' γ) (id : ToKnot t' → _) (id : FromKnot t' → _) (product t')) :
    ∃ φ : G ≃* G', ∀ γ, φ (t γ) = t' γ := by
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_of_areIsomorphic t t' h
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_ringEquiv hG' ψ
  refine ⟨φ, fun γ => ?_⟩
  obtain ⟨s', hs'⟩ := hφ (t γ)
  exact eq_of_smul_of_eq (hs'.symm.trans (hψ γ))

end KnotContact.Cord

end
