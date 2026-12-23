/-
The enhanced knot contact homology of a trefoil.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration
import Canon.Lemmas.Knot.SummandGroup
import Canon.Lemmas.FurtherNotions.KnotContact.UnknotTriple

/-!
# The enhanced knot contact homology of a trefoil

The ring `R_KK` of a trefoil is not commutative.  The ring of an unknot is, so their triples are not
isomorphic.

## Main results

* `KnotContact.LinkChoices.exists_mul_ne_mul_leftTrefoil`
* `KnotContact.LinkChoices.not_isomorphicFixingTorus_leftTrefoil_unknot`
-/

open Multiplicative

noncomputable section

namespace KnotContact

/-- The ring of cords of a group that is not commutative is not commutative. -/
theorem Cord.exists_mul_ne_mul {G : Type} [Group G] {t : Multiplicative (ℤ × ℤ) →* G}
    (ht : t (ofAdd (0, 1)) ≠ 1) {g h : G} (hgh : g * h ≠ h * g) :
    ∃ r s : CordRing t, r * s ≠ s * r := by
  classical
  have key (a b : G) : cord t (MonoidAlgebra.of ℤ G a) * cord t (MonoidAlgebra.of ℤ G b) =
      cord t (MonoidAlgebra.of ℤ G (a * b) -
        MonoidAlgebra.of ℤ G (a * t (ofAdd (0, 1)) * b)) := by
    have h1 : torusMap t gap = 1 - MonoidAlgebra.of ℤ G (t (ofAdd (0, 1))) := by
      rw [gap, map_sub, map_one]
      exact congrArg (1 - ·) (MonoidAlgebra.mapDomain_single ..)
    refine congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext (mul_zero _) ?_)
    show torusMap t 0 * _ + _ * torusMap t 0 + _ * torusMap t gap * _ = _
    rw [map_zero, zero_mul, mul_zero, add_zero, zero_add, h1, mul_sub, sub_mul, mul_one, ← map_mul,
      ← map_mul, ← map_mul]
  refine ⟨cord t (MonoidAlgebra.of ℤ G g), cord t (MonoidAlgebra.of ℤ G h), fun hrs => ?_⟩
  rw [key, key] at hrs
  have h1 := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff (cord_injective t hrs)) (g * h)
  have h2 : g * t (ofAdd (0, 1)) * h ≠ g * h := by simpa using ht
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
    Finsupp.sub_apply, Finsupp.single_apply, if_pos, if_neg h2, if_neg hgh.symm] at h1
  split_ifs at h1 <;> omega

/-- The group of a left trefoil is not commutative. -/
private theorem exists_mul_ne_mul_group {K : SpaceKnot} (hK : K.IsotopicB Knot.leftTrefoil)
    (x : K.associatedSphereLink.complement) :
    ∃ g h : FundamentalGroup K.associatedSphereLink.complement x, g * h ≠ h * g := by
  have h1 : K.associatedSphereLink.carrier = Knot.stereoInv '' Set.range (K 0) := by
    rw [Lasagna.associatedSphereLink_eq, Knot.Link.carrier_toSphere]
    exact congrArg _ (iSup_unique _)
  have h2 : K.carrier = Set.range (K 0) := iSup_unique _
  have h3 := K.isPathConnected_carrier_compl
  rw [h2] at h3
  obtain ⟨-, h4⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_compl_stereoInv
    ((K.periodic 0).compact_of_continuous Real.two_pi_pos.ne' (K.contMDiff 0).continuous) h3
  revert x
  show ∀ x : ↥(K.associatedSphereLink.carrier)ᶜ,
    ∃ g h : FundamentalGroup ↥(K.associatedSphereLink.carrier)ᶜ x, g * h ≠ h * g
  rw [h1]
  intro x
  by_contra! hc
  obtain ⟨y, p, q, hpq⟩ := Knot.exists_mul_ne_mul_fundamentalGroup_compl_range_leftTrefoil
  refine hpq (hK.symm.mul_comm_fundamentalGroup_compl_range (fun z a b => ?_) y p q)
  obtain ⟨e⟩ := h4 z x
  exact e.symm.injective (by rw [map_mul, map_mul, hc])

namespace LinkChoices

variable {K K' : SpaceKnot} {D : LinkChoices K} {D' : LinkChoices K'}

/-- **The ring of a left trefoil is not commutative.** -/
theorem exists_mul_ne_mul_leftTrefoil (hD : D.HasFiniteCounts) (hK : K.IsotopicB Knot.leftTrefoil) :
    ∃ r s : RingKK hD, r * s ≠ s * r := by
  have hβ := Braid.ClosedBraid.isClosure_leftTrefoil
  have hw : Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, false), (0, false), (0, false)]) =
      (Braid.BraidGroup.σ 0)⁻¹ ^ 3 := by
    rw [← Braid.BraidGroup.mk_of, ← map_inv, ← map_pow]
    rfl
  rw [← hw] at hβ
  obtain ⟨K₁, hK₁, D₁, x, t, ht, hF₁, χ, h₁⟩ := Thin.exists_hasCordTriple le_rfl
    ⟨by norm_num, hβ.sameCycle_toPerm⟩
  have h : K₁.IsotopicB Knot.leftTrefoil := Knot.Link.equivalent_iff_isotopic.1 (hK₁.equivalent hβ)
  obtain ⟨hF, hF', h₂⟩ := IsomorphicFixingTorus.of_isotopicB (hK.trans h.symm) D D₁
  obtain ⟨f, -⟩ := h₂.trans h₁ (leftClass_surjective _ _) (rightClass_surjective _ _)
  obtain ⟨a, b, hab⟩ := exists_mul_ne_mul_group h x
  have h2 : t (ofAdd (0, 1)) ≠ 1 := fun h2 => by
    obtain ⟨φ, hφ, -⟩ := ht.exists_hom_int
    rw [show (ofAdd (0, -1) : Multiplicative (ℤ × ℤ)) = (ofAdd (0, 1))⁻¹ from rfl, map_inv, h2,
      inv_one, map_one] at hφ
    exact absurd hφ (by decide)
  obtain ⟨r, s, hrs⟩ := Cord.exists_mul_ne_mul h2 hab
  exact ⟨f.symm r, f.symm s, fun h3 => hrs (f.symm.injective (by rw [map_mul, map_mul, h3]))⟩

/-- **The triples of a trefoil and an unknot are not isomorphic.** -/
theorem not_isomorphicFixingTorus_leftTrefoil_unknot (hK : K.IsotopicB Knot.leftTrefoil)
    (hK' : K'.IsotopicB Knot.unknot) : ¬ D.IsomorphicFixingTorus D' := by
  rintro ⟨hD, hD', f, -⟩
  obtain ⟨r, s, hrs⟩ := exists_mul_ne_mul_leftTrefoil hD hK
  obtain ⟨x, hx⟩ := torusRingHom_surjective hD' hK' (f r)
  obtain ⟨y, hy⟩ := torusRingHom_surjective hD' hK' (f s)
  exact hrs (f.injective (by rw [map_mul, map_mul, ← hx, ← hy, ← map_mul, mul_comm, map_mul]))

end LinkChoices

end KnotContact

end
