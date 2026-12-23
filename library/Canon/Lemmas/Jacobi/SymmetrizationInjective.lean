import Canon.Lemmas.Jacobi.PBW.Section
import Canon.Lemmas.Jacobi.SymmetrizationAll

/-!
# The symmetrization map is injective

The Poincaré–Birkhoff–Witt theorem for Jacobi diagrams: the symmetrization map, which places
the free legs of one colour on a strand in all possible orders and averages, is injective. The
left inverse is the linear map given on diagrams by `Jacobi.TangleSpace.pbwSection`: it is well
defined because that function respects the relations of the space of diagrams with a strand at
the site, and it undoes the symmetrization map because the normalised potentials add up to zero
over the orderings of the legs.

## Main results

* `Jacobi.TangleSpace.pbwLift`: the left inverse of the symmetrization map at a site.
* `Jacobi.TangleSpace.pbwLift_comp_symmetrizationAt`: it is a left inverse.
* `Jacobi.symmetrizationAt_injective`: the symmetrization map at a site, onto a strand, is
  injective.
* `Jacobi.symmetrizationOver_injective`: so is the composite of the symmetrization maps at the
  colours of a list.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (s : S)
  (κ κ' : S → SiteKind)

/-- The left inverse of the symmetrization map at the site `s`, from the space of diagrams with
a strand at `s` to the space of diagrams with free legs at `s`; the other sites keep their
kinds, and no colour of the target carries link relations. -/
def pbwLift (hs : κ s = SiteKind.asterisk) (hs' : κ' s = SiteKind.interval)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (hno : ∀ t, κ' t ≠ SiteKind.circledAsterisk) :
    TangleSpace k κ' →ₗ[k] TangleSpace k κ :=
  lift (pbwSection k κ s)
    (fun D E h =>
      (respectsBelow_pbwSection hs hs' hκ (D.numLegs s + 1)).iso D E (Nat.lt_succ_self _) h)
    (fun D v i j hij =>
      (respectsBelow_pbwSection hs hs' hκ (D.numLegs s + 1)).swapSlots D v i j
        (Nat.lt_succ_self _) hij)
    (fun D v w hD hvw =>
      (respectsBelow_pbwSection hs hs' hκ (D.numLegs s + 1)).ihx D v w hD
        (Nat.lt_succ_self _) hvw)
    (fun D t l₁ l₂ p q hpq ht hl =>
      (respectsBelow_pbwSection hs hs' hκ (D.numLegs s + 1)).stu D t l₁ l₂ p q hpq
        (Nat.lt_succ_self _) ht hl)
    (fun _ t _ ht _ => absurd ht (hno t))

variable {k s κ κ'}

/-- The left inverse on a diagram. -/
theorem pbwLift_of (hs : κ s = SiteKind.asterisk) (hs' : κ' s = SiteKind.interval)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (hno : ∀ t, κ' t ≠ SiteKind.circledAsterisk)
    (D : TangleDiagram S) :
    pbwLift k s κ κ' hs hs' hκ hno (of k κ' D) = pbwSection k κ s D :=
  lift_of _ _ _ _ _ _ D

/-- The left inverse undoes the symmetrization map on every diagram: the values of the left
inverse on the orderings of the legs differ from the diagram with free legs by the values of a
normalised potential, which add up to zero. -/
theorem pbwLift_symmetrizationAt_of (hs : κ s = SiteKind.asterisk)
    (hs' : κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (hno : ∀ t, κ' t ≠ SiteKind.circledAsterisk) (D : TangleDiagram S) :
    pbwLift k s κ κ' hs hs' hκ hno
      (symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ (of k κ D)) = of k κ D := by
  have h1 : symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ (of k κ D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum :=
    lift_of _ _ _ _ _ _ D
  have h2 : ∀ l ∈ (D.legs s).permutations,
      pbwLift k s κ κ' hs hs' hκ hno (of k κ' (D.setLegs s l)) =
        potentialValue k (fuseTerm (pbwSection k κ s) s D) l + of k κ D := fun l hl => by
    rw [pbwLift_of, pbwSection_setLegs hs D (List.mem_permutations.mp hl), add_comm]
  rw [h1, map_smul, map_list_sum, List.map_map]
  have h3 : (D.legs s).permutations.map
      (⇑(pbwLift k s κ κ' hs hs' hκ hno) ∘ fun l => of k κ' (D.setLegs s l)) =
        (D.legs s).permutations.map
          fun l => potentialValue k (fuseTerm (pbwSection k κ s) s D) l + of k κ D :=
    List.map_congr_left h2
  rw [h3, sum_map_add_const, sum_potentialValue, zero_add, List.length_permutations]
  exact factorial_inv_smul_nsmul _ _

/-- The left inverse composed with the symmetrization map is the identity. -/
theorem pbwLift_comp_symmetrizationAt (hs : κ s = SiteKind.asterisk)
    (hs' : κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (hno : ∀ t, κ' t ≠ SiteKind.circledAsterisk) :
    (pbwLift k s κ κ' hs hs' hκ hno).comp
      (symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ) = LinearMap.id :=
  hom_ext fun D => pbwLift_symmetrizationAt_of hs hs' hκ hno D

omit [DecidableEq S] in
/-- The identification of the spaces of diagrams for equal kinds is injective. -/
theorem castKinds_injective (k : Type*) [CommRing k] {κ κ' : S → SiteKind} (h : κ = κ') :
    Function.Injective (castKinds k h) := by
  subst h
  exact Function.injective_id

end TangleSpace

open TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S]

/-- The symmetrization map at a site `s`, from free legs of one colour to legs on a strand, is
injective when no colour of the target carries link relations. This is the
Poincaré–Birkhoff–Witt theorem for diagrams. -/
theorem symmetrizationAt_injective {s : S} {κ κ' : S → SiteKind}
    (hs : κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (hno : ∀ t, κ' t ≠ SiteKind.circledAsterisk) :
    Function.Injective (symmetrizationAt k s κ κ' (Or.inl hs) hκ) :=
  Function.LeftInverse.injective (g := pbwLift k s κ κ' hs.1 hs.2 hκ hno) fun x =>
    LinearMap.congr_fun (pbwLift_comp_symmetrizationAt hs.1 hs.2 hκ hno) x

/-- The kinds of the sites after the sites of a list have become strands contain no colour with
link relations when the kinds before contain none. -/
theorem strandKinds_ne_circledAsterisk {κ : S → SiteKind}
    (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) (l : List S) (t : S) :
    strandKinds κ l t ≠ SiteKind.circledAsterisk := by
  by_cases h : t ∈ l
  · rw [strandKinds_of_mem κ h]
    exact fun e => by cases e
  · rw [strandKinds_of_notMem κ h]
    exact hno t

/-- The composite of the symmetrization maps at the colours of a list is injective when no
colour carries link relations. -/
theorem symmetrizationOver_injective (κ : S → SiteKind)
    (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    ∀ (l : List S) (h : ∀ s ∈ l, κ s = SiteKind.asterisk) (hl : l.Nodup),
      Function.Injective (symmetrizationOver k κ l h hl)
  | [], _, _ => Function.injective_id
  | s :: l, h, hl => by
    unfold symmetrizationOver
    rw [LinearMap.coe_comp]
    exact Function.Injective.comp
      (symmetrizationAt_injective
        ⟨(strandKinds_of_notMem κ (List.nodup_cons.mp hl).1).trans (h s List.mem_cons_self),
          Function.update_self _ _ _⟩
        (fun _ ht => Function.update_of_ne ht _ _)
        (strandKinds_ne_circledAsterisk hno (s :: l)))
      (symmetrizationOver_injective κ hno l (fun t ht => h t (List.mem_cons_of_mem _ ht))
        (List.nodup_cons.mp hl).2)

end Jacobi
