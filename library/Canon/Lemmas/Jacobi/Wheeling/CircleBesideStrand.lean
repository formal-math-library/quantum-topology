import Canon.Lemmas.Jacobi.CompletedSymmetrization

/-!
# The symmetrization map onto a circle beside a strand

Let `x` be a free colour with link relations and let the only other site be a component of the
skeleton, a strand or a circle. The symmetrization map that places the legs of the colour `x` on a
circle is then a bijection: this is the isomorphism of Bar-Natan, Le and Thurston between the
diagrams of the colour `x` beside a strand and the diagrams on a circle beside a strand, which
reads the Kontsevich integral of a bead on a wire as a series with free legs at the bead.

The proof is that of the case of several colours. The link relators at the strand vanish, for by
the Kirchhoff law they are minus the link relators at `x`, which vanish by definition; so the left
inverse of the symmetrization map onto a strand at `x` descends to the diagrams with a circle
there.

## Main results

* `Jacobi.TangleSpace.linkRelator_eq_zero`: a link relator at a colour with link relations
  vanishes, whatever the leg.
* `Jacobi.TangleSpace.linkRelator_other_eq_zero`: with two sites, the link relators at the other
  one vanish too.
* `Jacobi.symmetrizationAt_bijective_beside`: the symmetrization map onto a circle beside a
  component of the skeleton is bijective.
* `Jacobi.mem_degreePart_of_symmetrizationAt_mem_beside`: it reflects the degree.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- The link relator of any leg at a colour with link relations vanishes. -/
theorem linkRelator_eq_zero {s : S} (hs : κ s = SiteKind.circledAsterisk) (D : TangleDiagram S)
    (ℓ : D.L) : linkRelator (k := k) κ s D ℓ = 0 := by
  obtain ⟨D', ℓ', hℓ', h⟩ := exists_linkRelator_eq (k := k) κ s D ℓ
  rw [← h, linkRelator]
  exact of_link D' hs hℓ'

/-- When `s` carries link relations and `z` is the only other site, the link relators at `z`
vanish: by the Kirchhoff law they are minus those at `s`. -/
theorem linkRelator_other_eq_zero [Invertible (2 : k)] {s z : S}
    (hs : κ s = SiteKind.circledAsterisk) (hzs : z ≠ s) (honly : ∀ t, t ≠ s → t = z)
    (D : TangleDiagram S) (ℓ : D.L) : linkRelator (k := k) κ z D ℓ = 0 := by
  classical
  have h0 := sum_fuse_eq_zero (k := k) (κ := κ) D ℓ Set.univ (fun _ _ _ _ => Set.mem_univ _)
  have h1 : linkRelator (k := k) κ s D ℓ + linkRelator κ z D ℓ = 0 := by
    unfold linkRelator
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h0
    obtain ⟨t, ht⟩ := D.legs_cover v.1
    rw [if_pos (Set.mem_univ _)]
    by_cases hts : t = s
    · subst hts
      rw [if_pos ht, if_neg (fun h => D.legs_disjoint z t hzs h ht), add_zero]
    · obtain rfl := honly t hts
      rw [if_pos ht, if_neg (fun h => D.legs_disjoint t s hts ht h), zero_add]
  rwa [linkRelator_eq_zero hs, zero_add] at h1

section beside

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {s z : S}
  {κ κ' : S → SiteKind}

/-- The hypotheses on the sites: `s` is a colour with link relations in `κ` and a circle in `κ'`,
and the only other site `z` is the same component of the skeleton in both. -/
structure IsCircleBeside (s z : S) (κ κ' : S → SiteKind) : Prop where
  colour : κ s = SiteKind.circledAsterisk
  circle : κ' s = SiteKind.circle
  component : κ z = SiteKind.interval ∨ κ z = SiteKind.circle
  only : ∀ t, t ≠ s → t = z
  same : ∀ t, t ≠ s → κ' t = κ t

omit [DecidableEq S] in
theorem IsCircleBeside.ne (h : IsCircleBeside s z κ κ') : z ≠ s := by
  intro e
  have h1 := h.component
  rw [e, h.colour] at h1
  rcases h1 with h1 | h1 <;> cases h1

theorem IsCircleBeside.ne_circledAsterisk (h : IsCircleBeside s z κ κ') (t : S) :
    Function.update κ s SiteKind.interval t ≠ SiteKind.circledAsterisk := by
  by_cases ht : t = s
  · subst ht
    rw [Function.update_self]
    exact fun e => by cases e
  · rw [Function.update_of_ne ht, h.only t ht]
    rcases h.component with e | e <;> rw [e] <;> exact fun e => by cases e

theorem IsCircleBeside.linked (h : IsCircleBeside s z κ κ') (t : S) :
    κ t = Function.update κ s SiteKind.asterisk t ∨
      (Function.update κ s SiteKind.asterisk t = SiteKind.asterisk ∧
        κ t = SiteKind.circledAsterisk) := by
  by_cases ht : t = s
  · subst ht
    exact Or.inr ⟨Function.update_self _ _ _, h.colour⟩
  · exact Or.inl (Function.update_of_ne ht _ _).symm

/-- The left inverse of the symmetrization map onto a strand at `s`, followed by the map that
imposes the link relations at `s`. -/
def IsCircleBeside.unstrand (h : IsCircleBeside s z κ κ') :
    TangleSpace k (Function.update κ s SiteKind.interval) →ₗ[k] TangleSpace k κ :=
  (toLinked (k := k) (Function.update κ s SiteKind.asterisk) κ h.linked).comp
    (pbwLift k s (Function.update κ s SiteKind.asterisk) (Function.update κ s SiteKind.interval)
      (Function.update_self _ _ _) (Function.update_self _ _ _)
      (fun t ht => by rw [Function.update_of_ne ht, Function.update_of_ne ht])
      h.ne_circledAsterisk)

theorem IsCircleBeside.unstrand_orderingSum (h : IsCircleBeside s z κ κ') (D : TangleDiagram S) :
    h.unstrand (k := k)
      (orderingSum (Function.update κ s SiteKind.interval) s
        (fun n => ((n.factorial : k))⁻¹) D) = of k κ D := by
  have hκ : ∀ t, t ≠ s → Function.update κ s SiteKind.interval t
      = Function.update κ s SiteKind.asterisk t := fun t ht => by
    rw [Function.update_of_ne ht, Function.update_of_ne ht]
  have h1 := pbwLift_symmetrizationAt_of (k := k) (s := s)
    (κ := Function.update κ s SiteKind.asterisk) (κ' := Function.update κ s SiteKind.interval)
    (Function.update_self _ _ _) (Function.update_self _ _ _) hκ h.ne_circledAsterisk D
  have h2 : symmetrizationAt k s (Function.update κ s SiteKind.asterisk)
      (Function.update κ s SiteKind.interval)
      (Or.inl ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩) hκ (of k _ D) =
        orderingSum (Function.update κ s SiteKind.interval) s
          (fun n => ((n.factorial : k))⁻¹) D :=
    lift_of _ _ _ _ _ _ D
  rw [h2] at h1
  rw [IsCircleBeside.unstrand, LinearMap.comp_apply, h1, toLinked_of]

/-- The kernel of `unstrand` contains the link relators at the other site. -/
theorem IsCircleBeside.linkRelator_mem_ker (h : IsCircleBeside s z κ κ') (D : TangleDiagram S)
    (t : S) (ℓ : D.L) (hts : t ≠ s) :
    linkRelator (k := k) (Function.update κ s SiteKind.interval) t D ℓ
      ∈ LinearMap.ker (h.unstrand (k := k)) := by
  refine linkRelator_mem_of_orderingSum_mem' (Or.inl (Function.update_self _ _ _)) _
    (fun n => ((n.factorial : k))⁻¹)
    (fun n => inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) ?_ D hts ℓ
  intro D t ℓ hts hℓ
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  have hq : ℓ ∉ D.legs s := fun hs => D.legs_disjoint t s hts hℓ hs
  have key : ∑ v : {v : D.L // v ≠ ℓ}, (if v.1 ∈ D.legs t then
      orderingSum (Function.update κ s SiteKind.interval) s (fun n => ((n.factorial : k))⁻¹)
        (D.fuse v.1 ℓ v.2) else 0) = ((D.numLegs s).factorial : k)⁻¹ •
          ((D.legs s).permutations.map fun l => linkRelator (k := k)
            (Function.update κ s SiteKind.interval) t (D.setLegs s l) ℓ).sum := by
    have h1 : ∀ v : {v : D.L // v ≠ ℓ}, (if v.1 ∈ D.legs t then
        orderingSum (Function.update κ s SiteKind.interval) s (fun n => ((n.factorial : k))⁻¹)
          (D.fuse v.1 ℓ v.2) else 0) = ((D.numLegs s).factorial : k)⁻¹ •
            ((D.legs s).permutations.map fun l => if v.1 ∈ D.legs t then
              of k (Function.update κ s SiteKind.interval) ((D.setLegs s l).fuse v.1 ℓ v.2)
                else 0).sum := by
      intro v
      split_ifs
      · exact orderingSum_fuse _ D v.1 ℓ v.2 hq
      · rw [List.sum_map_zero, smul_zero]
    rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.smul_sum, finset_sum_list_sum]
    congr 2
    exact List.map_congr_left fun l _ =>
      (linkRelator_setLegs (Function.update κ s SiteKind.interval) D hts l ℓ).symm
  obtain rfl := h.only t hts
  rw [LinearMap.mem_ker, ← key, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
    (linkRelator_other_eq_zero (k := k) h.colour h.ne h.only D ℓ)
  split_ifs
  · exact h.unstrand_orderingSum (D.fuse v.1 ℓ v.2)
  · exact map_zero _

theorem IsCircleBeside.unstrand_of_iso (h : IsCircleBeside s z κ κ') {D E : TangleDiagram S}
    (hDE : Iso κ' D E) :
    h.unstrand (k := k) (of k (Function.update κ s SiteKind.interval) E)
      = h.unstrand (of k (Function.update κ s SiteKind.interval) D) := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  obtain ⟨f, g, hgraph, hlegs⟩ := hDE
  have hrot : (E.legs s).IsRotated ((D.legs s).map g) := by
    have := hlegs s
    rw [h.circle] at this
    exact this
  obtain ⟨n, hn⟩ := hrot
  have hL : ((D.legs s).map g).Perm (E.legs s) := hn ▸ List.rotate_perm _ _
  have hiso : Iso (Function.update κ s SiteKind.interval) D
      (E.setLegs s ((D.legs s).map g)) := by
    refine ⟨f, g, hgraph, fun t => ?_⟩
    by_cases ht : t = s
    · subst ht
      rw [Function.update_self, setLegs_legs_self E hL]
      rfl
    · rw [Function.update_of_ne ht, setLegs_legs_of_ne E _ ht, ← h.same t ht]
      exact hlegs t
  have h1 := of_setLegs_rotate_sub_mem (k := k) (Or.inl (Function.update_self _ _ _))
    (LinearMap.ker (h.unstrand (k := k)))
    (fun D t ℓ hts => h.linkRelator_mem_ker D t ℓ hts) E (List.Perm.refl _) n
  rw [setLegs_self, hn, LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
  rw [h1, of_iso hiso]

/-- The left inverse of the symmetrization map onto the circle at `s` beside a component. -/
def IsCircleBeside.circleLift (h : IsCircleBeside s z κ κ') :
    TangleSpace k κ' →ₗ[k] TangleSpace k κ :=
  lift (fun D => h.unstrand (k := k) (of k (Function.update κ s SiteKind.interval) D))
    (fun _ _ hDE => h.unstrand_of_iso hDE)
    (fun D v i j hij => by
      rw [of_swapSlots D v hij, map_neg])
    (fun D v w hD hvw => by
      rw [of_ihx D hD hvw, map_add])
    (fun D t l₁ l₂ p q hpq ht hl => by
      have ht' : Function.update κ s SiteKind.interval t = SiteKind.interval ∨
          Function.update κ s SiteKind.interval t = SiteKind.circle := by
        by_cases hts : t = s
        · subst hts
          exact Or.inl (Function.update_self _ _ _)
        · rw [Function.update_of_ne hts, ← h.same t hts]
          exact ht
      rw [of_stu D hpq ht' hl, map_sub])
    (fun D t ℓ ht _ => by
      exfalso
      by_cases hts : t = s
      · subst hts
        rw [h.circle] at ht
        cases ht
      · rw [h.same t hts, h.only t hts] at ht
        rcases h.component with e | e <;> rw [e] at ht <;> cases ht)

theorem IsCircleBeside.circleLift_symmetrizationAt_of (h : IsCircleBeside s z κ κ')
    (D : TangleDiagram S) :
    h.circleLift (k := k)
      (symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr h.colour, h.circle⟩) h.same (of k κ D))
        = of k κ D := by
  have h1 : symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr h.colour, h.circle⟩) h.same (of k κ D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum :=
    lift_of _ _ _ _ _ _ D
  rw [h1, map_smul, map_list_sum, List.map_map, ← h.unstrand_orderingSum D]
  unfold orderingSum
  rw [map_smul, map_list_sum, List.map_map]
  congr 2
  exact List.map_congr_left fun l _ => lift_of _ _ _ _ _ _ _

end beside

end TangleSpace

open TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {s z : S}
  {κ κ' : S → SiteKind}

/-- The symmetrization map that places the legs of a colour with link relations on a circle is a
bijection when the only other site is a component of the skeleton. -/
theorem symmetrizationAt_bijective_beside (h : IsCircleBeside s z κ κ') :
    Function.Bijective
      (symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr h.colour, h.circle⟩) h.same) := by
  refine ⟨Function.LeftInverse.injective (g := h.circleLift (k := k)) fun x => ?_,
    symmetrizationAt_surjective (Or.inr ⟨Or.inr h.colour, h.circle⟩) h.same⟩
  exact LinearMap.congr_fun (hom_ext (f := (h.circleLift (k := k)).comp
    (symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr h.colour, h.circle⟩) h.same)) (g := LinearMap.id)
    fun D => h.circleLift_symmetrizationAt_of D) x

/-- The symmetrization map onto a circle beside a component reflects the degree. -/
theorem mem_degreePart_of_symmetrizationAt_mem_beside (h : IsCircleBeside s z κ κ') {d : ℕ}
    {x : TangleSpace k κ}
    (hx : symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr h.colour, h.circle⟩) h.same x
      ∈ degreePart k κ' d) : x ∈ degreePart k κ d :=
  mem_degreePart_of_map_mem _ (fun n y hy => symmetrizationAt_mem_degreePart_of_mem
    (Or.inr ⟨Or.inr h.colour, h.circle⟩) h.same n y hy)
    (symmetrizationAt_bijective_beside h).1 hx

end Jacobi

end
