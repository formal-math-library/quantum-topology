import Canon.Jacobi.Symmetrization
import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.SymmetrizationInjective
import Canon.Lemmas.Jacobi.Wheeling.Bijective
import Canon.Lemmas.Jacobi.Forest.Components
import Canon.Lemmas.Jacobi.Forest.StarDefs

/-!
# The Poincaré–Birkhoff–Witt isomorphism for diagrams and the merging of legs

The symmetrization map along a list `l` of free colours is a linear isomorphism from the space of
diagrams with free legs of these colours onto the space of diagrams with a strand for each of
them, as long as no colour carries link relations. Its inverse sends a diagram `D` on the strands
to the same diagram with free legs plus a correction, and the correction is a combination of
diagrams obtained from `D` by merging, at least once, two legs that lie at one site of `l`. Hence
the inverse respects every span of diagrams given by a property that is stable under such
mergings: having a cycle, for instance.

## Main definitions

* `Jacobi.TangleSpace.fusionSpan k κ l P`: the span of the classes of the diagrams obtained from
  a diagram with the property `P` by merging two legs at one site of `l`.
* `Jacobi.TangleSpace.pbwLiftOver`: the composite of the left inverses of the symmetrization
  maps at the colours of a list.
* `Jacobi.symmetrizationEquiv`: the symmetrization map along a list as a linear isomorphism.

## Main results

* `Jacobi.potentialValue_mem`: the normalised potential of exchange costs that lie in a
  submodule takes its values there.
* `Jacobi.TangleSpace.pbwSection_sub_of_mem_fusionSpan`: the filtration statement at one site.
* `Jacobi.symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan`: the filtration statement for the
  inverse of the symmetrization map along a list.
* `Jacobi.symmetrizationEquiv_symm_mem_span`: the inverse respects the span of the diagrams with
  a property that is stable under the merging of two legs at one site of the list.
* `Jacobi.symmetrizationEquiv_symm_mem_cyclePart`, `Jacobi.symmetrization_mem_cyclePart`: the
  isomorphism and its inverse respect the span of the diagrams with a cycle.
* `Jacobi.symmetrizationEquiv_symm_mem_starPart`: the inverse of the isomorphism along colours
  other than an extra strand respects the span of the diagrams with a cycle or with a component
  that has two legs on the extra strand.
-/

noncomputable section

namespace Jacobi

/-! ### Potentials with exchange costs in a submodule -/

section potential

variable {α M : Type*} [AddCommGroup M]

/-- The values of a potential at two orderings differ by an element of every subgroup that
contains the exchange costs. -/
theorem IsPotential.sub_mem {τ : List α → α → α → List α → M} {a : List α} {Φ : List α → M}
    (hΦ : IsPotential τ a Φ) (W : AddSubgroup M)
    (hτ : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v ∈ W) {b : List α}
    (hb : b.Perm a) : Φ b - Φ a ∈ W := by
  have key : ∀ l l' : List α, l.Perm l' → ∀ u : List α, (u ++ l).Perm a →
      Φ (u ++ l) - Φ (u ++ l') ∈ W := by
    intro l l' h
    induction h with
    | nil =>
      intro u _
      rw [sub_self]
      exact W.zero_mem
    | cons x _ ih =>
      intro u hu
      have := ih (u ++ [x]) (by simpa using hu)
      simpa using this
    | swap x y l =>
      intro u hu
      rw [← hΦ u y x l hu]
      exact hτ u y x l hu
    | trans h₁ _ ih₁ ih₂ =>
      intro u hu
      have h1 := ih₁ u hu
      have h2 := ih₂ u ((h₁.symm.append_left u).trans hu)
      have h3 := W.add_mem h1 h2
      rwa [sub_add_sub_cancel] at h3
  simpa using key b a hb [] (by simpa using hb)

variable {k : Type*} [Field k] [CharZero k] [Module k M]

/-- The normalised potential of exchange costs that lie in a submodule takes its value in that
submodule. -/
theorem potentialValue_mem {τ : List α → α → α → List α → M} {a : List α} (W : Submodule k M)
    (hτ : ∀ u x y v, (u ++ x :: y :: v).Perm a → τ u x y v ∈ W) :
    potentialValue k τ a ∈ W := by
  by_cases h : ∃ Φ, IsPotential τ a Φ
  · obtain ⟨Φ, hΦ⟩ := h
    have h1 : ∀ b ∈ a.permutations, Φ b = (Φ b - Φ a) + Φ a := fun b _ => by abel
    have h2 : (a.permutations.map fun b => Φ b - Φ a).sum ∈ W := by
      refine W.list_sum_mem fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact hΦ.sub_mem W.toAddSubgroup hτ (List.mem_permutations.mp hb)
    rw [potentialValue_eq hΦ, List.map_congr_left h1, sum_map_add_const,
      List.length_permutations, smul_add, factorial_inv_smul_nsmul, sub_add_cancel_right]
    exact W.neg_mem (W.smul_mem _ h2)
  · rw [potentialValue, dif_neg h]
    exact W.zero_mem

end potential

namespace TangleSpace

open TangleDiagram

variable {S : Type}

/-- The span of the classes of the diagrams obtained from a diagram with the property `P` by
merging two legs that lie at one site of the list `l`. -/
def fusionSpan (k : Type*) [CommRing k] (κ : S → SiteKind) (l : List S)
    (P : TangleDiagram S → Prop) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ (D : TangleDiagram S) (s : S) (p q : D.L) (hpq : p ≠ q),
    P D ∧ s ∈ l ∧ p ∈ D.legs s ∧ q ∈ D.legs s ∧ x = of k κ (D.fuse p q hpq)}

section fusionSpan

variable {k : Type*} [CommRing k] {κ : S → SiteKind} {l l' : List S}
  {P P' : TangleDiagram S → Prop}

/-- The class of a diagram with the property `P` in which two legs at one site of the list are
merged lies in the span. -/
theorem of_fuse_mem_fusionSpan {D : TangleDiagram S} (hD : P D) {s : S} (hs : s ∈ l)
    {p q : D.L} (hpq : p ≠ q) (hp : p ∈ D.legs s) (hq : q ∈ D.legs s) :
    of k κ (D.fuse p q hpq) ∈ fusionSpan k κ l P :=
  Submodule.subset_span ⟨D, s, p, q, hpq, hD, hs, hp, hq, rfl⟩

/-- The span grows with the list of sites and with the property. -/
theorem fusionSpan_mono (hl : ∀ s ∈ l, s ∈ l') (hP : ∀ D, P D → P' D) :
    fusionSpan k κ l P ≤ fusionSpan k κ l' P' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨D, s, p, q, hpq, hD, hs, hp, hq, rfl⟩
  exact ⟨D, s, p, q, hpq, hP D hD, hl s hs, hp, hq, rfl⟩

/-- For a property that is stable under the merging of two legs at one site of the list, the
span lies in the span of the classes of the diagrams with the property. -/
theorem fusionSpan_le_span
    (hP : ∀ (D : TangleDiagram S) (s : S) (p q : D.L) (hpq : p ≠ q), P D → s ∈ l →
      p ∈ D.legs s → q ∈ D.legs s → P (D.fuse p q hpq)) :
    fusionSpan k κ l P ≤ Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k κ D} := by
  refine Submodule.span_mono ?_
  rintro _ ⟨D, s, p, q, hpq, hD, hs, hp, hq, rfl⟩
  exact ⟨_, hP D s p q hpq hD hs hp hq, rfl⟩

end fusionSpan

variable [DecidableEq S] {k : Type*} [Field k] [CharZero k] {κ κ' : S → SiteKind} {s : S}

/-- The filtration statement at one site, for a property that is stable under the reorderings
of the legs at the site and under the merging of two of them. -/
theorem pbwSection_sub_of_mem_fusionSpan_of_setLegs {P : TangleDiagram S → Prop}
    (hset : ∀ (D : TangleDiagram S) (m : List D.L), P D → m.Perm (D.legs s) →
      P (D.setLegs s m))
    (hfuse : ∀ (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q), P D → p ∈ D.legs s →
      q ∈ D.legs s → P (D.fuse p q hpq)) :
    ∀ (n : ℕ) (D : TangleDiagram S), D.numLegs s ≤ n → P D →
      pbwSection k κ s D - of k κ D ∈ fusionSpan k κ [s] P := by
  intro n
  induction n with
  | zero =>
    intro D hn _
    rw [pbwSection_eq D, add_sub_cancel_left]
    refine potentialValue_mem _ fun u x y v huv => ?_
    exact absurd (numLegs_setLegs_fuse_lt D huv (ne_of_perm_legs D huv) hn) (Nat.not_lt_zero _)
  | succ n ih =>
    intro D hn hD
    rw [pbwSection_eq D, add_sub_cancel_left]
    refine potentialValue_mem _ fun u x y v huv => ?_
    have hxy := ne_of_perm_legs D huv
    rw [fuseTerm_of_ne _ _ _ _ _ hxy]
    have hP' : P (D.setLegs s (u ++ x :: y :: v)) := hset D _ hD huv
    have hx : x ∈ (D.setLegs s (u ++ x :: y :: v)).legs s := mem_legs_setLegs D huv (by simp)
    have hy : y ∈ (D.setLegs s (u ++ x :: y :: v)).legs s := mem_legs_setLegs D huv (by simp)
    have h1 : of k κ ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy) ∈ fusionSpan k κ [s] P :=
      of_fuse_mem_fusionSpan hP' (List.mem_singleton_self s) hxy hx hy
    have h2 := ih _ (Nat.lt_succ_iff.mp (numLegs_setLegs_fuse_lt D huv hxy hn))
      (hfuse (D.setLegs s (u ++ x :: y :: v)) x y hxy hP' hx hy)
    have h3 := Submodule.add_mem _ h2 h1
    rwa [sub_add_cancel] at h3

omit [CharZero k] in
/-- At a site whose legs are unordered, merging two legs after a reordering of the legs at the
site gives the class of the diagram in which the two legs are merged. -/
theorem of_setLegs_fuse (hs : κ s = SiteKind.asterisk) (D : TangleDiagram S) {m : List D.L}
    (hm : m.Perm (D.legs s)) {p q : D.L} (hpq : p ≠ q) :
    of k κ ((D.setLegs s m).fuse p q hpq) = of k κ (D.fuse p q hpq) := by
  rw [setLegs_fuse_eq D hm hpq rfl]
  exact of_iso (iso_setLegs_of_asterisk (D.fuse p q hpq) hs (hm.filterMap _))

/-- The filtration statement at one site for the left inverse on diagrams: the value on a
diagram with a property `P` that is stable under the merging of two legs at the site differs
from the diagram with free legs by a combination of diagrams obtained from diagrams with the
property by merging two legs at the site. -/
theorem pbwSection_sub_of_mem_fusionSpan (hs : κ s = SiteKind.asterisk)
    {P : TangleDiagram S → Prop}
    (hfuse : ∀ (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q), P D → p ∈ D.legs s →
      q ∈ D.legs s → P (D.fuse p q hpq))
    {D : TangleDiagram S} (hD : P D) :
    pbwSection k κ s D - of k κ D ∈ fusionSpan k κ [s] P := by
  set P' : TangleDiagram S → Prop := fun E =>
    ∃ (D₀ : TangleDiagram S) (m : List D₀.L), P D₀ ∧ m.Perm (D₀.legs s) ∧ E = D₀.setLegs s m
    with hP'
  have hset' : ∀ (E : TangleDiagram S) (m : List E.L), P' E → m.Perm (E.legs s) →
      P' (E.setLegs s m) := by
    rintro _ m' ⟨D₀, m, h0, hm, rfl⟩ hm'
    have hm'' : List.Perm (α := D₀.L) m' (D₀.legs s) := by
      rw [setLegs_legs_self D₀ hm] at hm'
      exact hm'.trans hm
    exact ⟨D₀, m', h0, hm'', setLegs_setLegs D₀ hm hm''⟩
  have hfuse' : ∀ (E : TangleDiagram S) (p q : E.L) (hpq : p ≠ q), P' E → p ∈ E.legs s →
      q ∈ E.legs s → P' (E.fuse p q hpq) := by
    rintro _ p q hpq ⟨D₀, m, h0, hm, rfl⟩ hp hq
    rw [setLegs_legs_self D₀ hm] at hp hq
    exact ⟨D₀.fuse p q hpq, m.filterMap (D₀.keepLeg q),
      hfuse D₀ p q hpq h0 (hm.mem_iff.mp hp) (hm.mem_iff.mp hq), hm.filterMap _,
      setLegs_fuse_eq D₀ hm hpq rfl⟩
  have h1 := pbwSection_sub_of_mem_fusionSpan_of_setLegs (k := k) (κ := κ) hset' hfuse'
    (D.numLegs s) D le_rfl ⟨D, D.legs s, hD, List.Perm.refl _, (setLegs_self D s).symm⟩
  refine (Submodule.span_le.mpr ?_ : fusionSpan k κ [s] P' ≤ fusionSpan k κ [s] P) h1
  rintro _ ⟨_, t, p, q, hpq, ⟨D₀, m, h0, hm, rfl⟩, ht, hp, hq, rfl⟩
  obtain rfl := List.mem_singleton.mp ht
  rw [setLegs_legs_self D₀ hm] at hp hq
  have hp' : p ∈ D₀.legs t := hm.mem_iff.mp hp
  have hq' : q ∈ D₀.legs t := hm.mem_iff.mp hq
  have h2 : of k κ ((D₀.setLegs t m).fuse p q hpq) ∈ fusionSpan k κ [t] P := by
    rw [of_setLegs_fuse hs D₀ hm hpq]
    exact of_fuse_mem_fusionSpan h0 (List.mem_singleton_self t) hpq hp' hq'
  exact h2

/-! ### Several sites -/

variable (k)

/-- The composite of the left inverses of the symmetrization maps at the colours of a list: the
strands of the list become free colours again, the first site of the list first. -/
def pbwLiftOver (κ : S → SiteKind) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    (l : List S) → (∀ s ∈ l, κ s = SiteKind.asterisk) → l.Nodup →
      (TangleSpace k (strandKinds κ l) →ₗ[k] TangleSpace k κ)
  | [], _, _ => LinearMap.id
  | s :: l, h, hl =>
    (pbwLiftOver κ hno l (fun t ht => h t (List.mem_cons_of_mem _ ht))
        (List.nodup_cons.mp hl).2).comp
      (pbwLift k s (strandKinds κ l) (strandKinds κ (s :: l))
        ((strandKinds_of_notMem κ (List.nodup_cons.mp hl).1).trans (h s List.mem_cons_self))
        (Function.update_self _ _ _) (fun _ ht => Function.update_of_ne ht _ _)
        (strandKinds_ne_circledAsterisk hno (s :: l)))

variable {k}

/-- The composite of the left inverses undoes the composite of the symmetrization maps. -/
theorem pbwLiftOver_comp_symmetrizationOver (κ : S → SiteKind)
    (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    ∀ (l : List S) (h : ∀ s ∈ l, κ s = SiteKind.asterisk) (hl : l.Nodup),
      (pbwLiftOver k κ hno l h hl).comp (symmetrizationOver k κ l h hl) = LinearMap.id
  | [], _, _ => rfl
  | s :: l, h, hl => by
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun (pbwLift_comp_symmetrizationAt (k := k)
      ((strandKinds_of_notMem κ (List.nodup_cons.mp hl).1).trans (h s List.mem_cons_self))
      (Function.update_self _ _ _ : strandKinds κ (s :: l) s = SiteKind.interval)
      (fun _ ht => Function.update_of_ne ht _ _)
      (strandKinds_ne_circledAsterisk hno (s :: l)))
      (symmetrizationOver k κ l (fun t ht => h t (List.mem_cons_of_mem _ ht))
        (List.nodup_cons.mp hl).2 x)
    have h2 := LinearMap.congr_fun (pbwLiftOver_comp_symmetrizationOver κ hno l
      (fun t ht => h t (List.mem_cons_of_mem _ ht)) (List.nodup_cons.mp hl).2) x
    exact (congrArg (pbwLiftOver k κ hno l (fun t ht => h t (List.mem_cons_of_mem _ ht))
      (List.nodup_cons.mp hl).2) h1).trans h2

/-- The composite of the symmetrization maps at the colours of a list is surjective. -/
private theorem symmetrizationOver_surjective (κ : S → SiteKind) :
    ∀ (l : List S) (h : ∀ s ∈ l, κ s = SiteKind.asterisk) (hl : l.Nodup),
      Function.Surjective (symmetrizationOver k κ l h hl)
  | [], _, _ => Function.surjective_id
  | _ :: l, h, hl => by
    unfold symmetrizationOver
    rw [LinearMap.coe_comp]
    exact Function.Surjective.comp (symmetrizationAt_surjective _ _)
      (symmetrizationOver_surjective κ l (fun t ht => h t (List.mem_cons_of_mem _ ht))
        (List.nodup_cons.mp hl).2)

/-- The filtration statement for the composite of the left inverses: a diagram on the strands
with a property `P` that is stable under the merging of two legs at one site of the list goes
to the same diagram with free legs, up to a combination of diagrams obtained from diagrams with
the property by merging two legs at one site of the list. -/
theorem pbwLiftOver_of_sub_of_mem_fusionSpan (κ : S → SiteKind)
    (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) {P : TangleDiagram S → Prop} :
    ∀ (l : List S) (h : ∀ s ∈ l, κ s = SiteKind.asterisk) (hl : l.Nodup),
      (∀ (D : TangleDiagram S) (s : S) (p q : D.L) (hpq : p ≠ q), P D → s ∈ l →
        p ∈ D.legs s → q ∈ D.legs s → P (D.fuse p q hpq)) →
      ∀ D : TangleDiagram S, P D →
        pbwLiftOver k κ hno l h hl (of k (strandKinds κ l) D) - of k κ D ∈ fusionSpan k κ l P
  | [], _, _ => fun _ D _ => by
    change of k κ D - of k κ D ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _
  | s :: l, h, hl => fun hP D hD => by
    have hs : strandKinds κ l s = SiteKind.asterisk :=
      (strandKinds_of_notMem κ (List.nodup_cons.mp hl).1).trans (h s List.mem_cons_self)
    have hP' : ∀ (D : TangleDiagram S) (t : S) (p q : D.L) (hpq : p ≠ q), P D → t ∈ l →
        p ∈ D.legs t → q ∈ D.legs t → P (D.fuse p q hpq) :=
      fun D t p q hpq hD ht => hP D t p q hpq hD (List.mem_cons_of_mem _ ht)
    have ih := pbwLiftOver_of_sub_of_mem_fusionSpan κ hno (P := P) l
      (fun t ht => h t (List.mem_cons_of_mem _ ht)) (List.nodup_cons.mp hl).2 hP'
    set L := pbwLiftOver k κ hno l (fun t ht => h t (List.mem_cons_of_mem _ ht))
      (List.nodup_cons.mp hl).2 with hL
    have hle : fusionSpan k κ l P ≤ fusionSpan k κ (s :: l) P :=
      fusionSpan_mono (fun t ht => List.mem_cons_of_mem _ ht) fun _ h => h
    have h1 : pbwSection k (strandKinds κ l) s D - of k (strandKinds κ l) D ∈
        fusionSpan k (strandKinds κ l) [s] P :=
      pbwSection_sub_of_mem_fusionSpan hs
        (fun D p q hpq hD => hP D s p q hpq hD List.mem_cons_self) hD
    have h2 : ∀ w ∈ fusionSpan k (strandKinds κ l) [s] P, L w ∈ fusionSpan k κ (s :: l) P := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun r a _ ha => ?_) hw
      · rintro _ ⟨E, t, p, q, hpq, hE, ht, hp, hq, rfl⟩
        obtain rfl := List.mem_singleton.mp ht
        have h3 := hle (ih (E.fuse p q hpq) (hP E t p q hpq hE List.mem_cons_self hp hq))
        have h4 : of k κ (E.fuse p q hpq) ∈ fusionSpan k κ (t :: l) P :=
          of_fuse_mem_fusionSpan hE List.mem_cons_self hpq hp hq
        have h5 := Submodule.add_mem _ h3 h4
        rwa [sub_add_cancel] at h5
      · rw [map_zero]
        exact Submodule.zero_mem _
      · rw [map_add]
        exact Submodule.add_mem _ ha hb
      · rw [map_smul]
        exact Submodule.smul_mem _ _ ha
    have h6 : pbwLiftOver k κ hno (s :: l) h hl (of k (strandKinds κ (s :: l)) D) =
        L (pbwSection k (strandKinds κ l) s D) :=
      congrArg L (pbwLift_of _ _ _ _ D)
    have h7 := Submodule.add_mem _ (h2 _ h1) (hle (ih D hD))
    rw [map_sub, sub_add_sub_cancel] at h7
    rw [h6]
    exact h7

end TangleSpace

open TangleSpace TangleDiagram

variable {S : Type} [DecidableEq S] {k : Type*} [Field k] [CharZero k] {l : List S}
  {κ κ' : S → SiteKind}

omit [DecidableEq S] in
/-- The normalisation of the symmetrization map times the number of reorderings is `1`. -/
theorem reorderingScalar_inv_factorial (l : List S) (D : TangleDiagram S) :
    reorderingScalar l (fun n => (n.factorial : k)⁻¹) D = 1 := by
  unfold reorderingScalar
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_mul_mul_comm, ih,
      mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The symmetrization map along a list of colours is the composite of the symmetrization maps
at the colours of the list. -/
theorem symmetrization_eq_symmetrizationAlong (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) :
    symmetrization k l κ κ' hl h hκ = symmetrizationAlong k l κ κ' hl h hκ := by
  refine hom_ext fun D => ?_
  have h1 : symmetrization k l κ κ' hl h hκ (of k κ D) =
      reorderingSum κ' l (fun n => (n.factorial : k)⁻¹) D := lift_of _ _ _ _ _ _ D
  rw [h1, reorderingSum_eq hl h hκ, reorderingScalar_inv_factorial, one_smul]

/-- The inverse of the symmetrization map along a list of colours: the strands of the list
become free colours again. -/
def symmetrizationInv (k : Type*) [Field k] [CharZero k] (l : List S) (κ κ' : S → SiteKind)
    (hl : l.Nodup) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    TangleSpace k κ' →ₗ[k] TangleSpace k κ :=
  (pbwLiftOver k κ hno l (fun s hs => (h s hs).1) hl).comp
    (castKinds k (strandKinds_eq h hκ).symm)

omit [DecidableEq S] in
/-- The identifications of the spaces of diagrams for equal kinds undo each other. -/
theorem castKinds_symm_castKinds (k : Type*) [CommRing k] {κ κ' : S → SiteKind} (h : κ = κ')
    (x : TangleSpace k κ) : castKinds k h.symm (castKinds k h x) = x := by
  subst h
  rfl

/-- The inverse undoes the symmetrization map along a list of colours. -/
theorem symmetrizationInv_comp_symmetrization (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    (symmetrizationInv k l κ κ' hl h hκ hno).comp (symmetrization k l κ κ' hl h hκ) =
      LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [symmetrization_eq_symmetrizationAlong]
  unfold symmetrizationInv symmetrizationAlong
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    castKinds_symm_castKinds]
  exact LinearMap.congr_fun (pbwLiftOver_comp_symmetrizationOver κ hno l _ hl) x

/-- The symmetrization map along a list of colours is surjective. -/
private theorem symmetrization_surjective (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) :
    Function.Surjective (symmetrization k l κ κ' hl h hκ) := by
  rw [symmetrization_eq_symmetrizationAlong]
  exact (castKinds_surjective k _).comp (symmetrizationOver_surjective κ l _ hl)

/-- The symmetrization map along a list of colours undoes its inverse. -/
theorem symmetrization_comp_symmetrizationInv (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    (symmetrization k l κ κ' hl h hκ).comp (symmetrizationInv k l κ κ' hl h hκ hno) =
      LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := symmetrization_surjective hl h hκ y
  have h1 := LinearMap.congr_fun (symmetrizationInv_comp_symmetrization hl h hκ hno) x
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
  rw [LinearMap.comp_apply, h1, LinearMap.id_apply]

/-- The Poincaré–Birkhoff–Witt isomorphism for diagrams: the symmetrization map along a list
of colours, as a linear isomorphism from the space of diagrams with free legs of these colours
onto the space of diagrams with a strand for each of them, when no colour carries link
relations. -/
def symmetrizationEquiv (k : Type*) [Field k] [CharZero k] (l : List S) (κ κ' : S → SiteKind)
    (hl : l.Nodup) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    TangleSpace k κ ≃ₗ[k] TangleSpace k κ' :=
  LinearEquiv.ofLinearMap (symmetrization k l κ κ' hl h hκ)
    (symmetrizationInv k l κ κ' hl h hκ hno)
    (symmetrization_comp_symmetrizationInv hl h hκ hno)
    (symmetrizationInv_comp_symmetrization hl h hκ hno)

section equiv

variable (hl : l.Nodup) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk)

/-- An element that the symmetrization map carries to `y` is the image of `y` under the
inverse isomorphism. -/
theorem symmetrizationEquiv_symm_apply_eq {x : TangleSpace k κ} {y : TangleSpace k κ'}
    (hx : symmetrization k l κ κ' hl h hκ x = y) :
    (symmetrizationEquiv k l κ κ' hl h hκ hno).symm y = x :=
  (LinearEquiv.symm_apply_eq _).mpr hx.symm

/-- **The Poincaré–Birkhoff–Witt isomorphism with its filtration.** The inverse of the
symmetrization map along the list `l` sends a diagram `D` on the strands with a property `P`
that is stable under the merging of two legs at one site of `l` to the same diagram with free
legs, up to a combination of diagrams obtained from diagrams with the property by merging two
legs at one site of `l`. -/
theorem symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan {P : TangleDiagram S → Prop}
    (hP : ∀ (D : TangleDiagram S) (s : S) (p q : D.L) (hpq : p ≠ q), P D → s ∈ l →
      p ∈ D.legs s → q ∈ D.legs s → P (D.fuse p q hpq))
    {D : TangleDiagram S} (hD : P D) :
    (symmetrizationEquiv k l κ κ' hl h hκ hno).symm (of k κ' D) - of k κ D ∈
      fusionSpan k κ l P := by
  have h1 : (symmetrizationEquiv k l κ κ' hl h hκ hno).symm (of k κ' D) =
      pbwLiftOver k κ hno l (fun s hs => (h s hs).1) hl (of k (strandKinds κ l) D) := by
    change symmetrizationInv k l κ κ' hl h hκ hno (of k κ' D) = _
    unfold symmetrizationInv
    rw [LinearMap.comp_apply, castKinds_of]
  rw [h1]
  exact pbwLiftOver_of_sub_of_mem_fusionSpan κ hno l _ hl hP D hD

/-- The inverse of the symmetrization map along the list `l` respects the span of the classes
of the diagrams with a property `P` that is stable under the merging of two legs at one site
of `l`: a combination of such diagrams on the strands goes to a combination of such diagrams
with free legs. -/
theorem symmetrizationEquiv_symm_mem_span {P : TangleDiagram S → Prop}
    (hP : ∀ (D : TangleDiagram S) (s : S) (p q : D.L) (hpq : p ≠ q), P D → s ∈ l →
      p ∈ D.legs s → q ∈ D.legs s → P (D.fuse p q hpq))
    {y : TangleSpace k κ'}
    (hy : y ∈ Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k κ' D}) :
    (symmetrizationEquiv k l κ κ' hl h hκ hno).symm y ∈
      Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k κ D} := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun r a _ ha => ?_) hy
  · rintro _ ⟨D, hD, rfl⟩
    have h1 := fusionSpan_le_span hP
      (symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan (k := k) hl h hκ hno hP hD)
    have h2 : of k κ D ∈ Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k κ D} :=
      Submodule.subset_span ⟨D, hD, rfl⟩
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at h3
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha hb
  · rw [map_smul]
    exact Submodule.smul_mem _ _ ha

/-- The symmetrization map along the list `l` respects the span of the classes of the diagrams
with a property `P` that is stable under the reorderings of the legs at the sites of `l`. -/
theorem symmetrization_mem_span {P : TangleDiagram S → Prop}
    (hP : ∀ (D : TangleDiagram S) (s : S) (m : List D.L), P D → s ∈ l → P (D.setLegs s m))
    {x : TangleSpace k κ}
    (hx : x ∈ Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k κ D}) :
    symmetrization k l κ κ' hl h hκ x ∈
      Submodule.span k {x | ∃ D : TangleDiagram S, P D ∧ x = of k κ' D} := by
  have key : ∀ (l' : List S), (∀ s ∈ l', s ∈ l) → ∀ D : TangleDiagram S, P D →
      ∀ E ∈ D.reorderings l', P E := by
    intro l'
    induction l' with
    | nil =>
      intro _ D hD E hE
      rw [reorderings_nil, List.mem_singleton] at hE
      exact hE ▸ hD
    | cons s l' ih =>
      intro hl' D hD E hE
      rw [reorderings_cons, List.mem_flatMap] at hE
      obtain ⟨F, hF, hE⟩ := hE
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hE
      exact hP F s m (ih (fun t ht => hl' t (List.mem_cons_of_mem _ ht)) D hD F hF)
        (hl' s List.mem_cons_self)
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun r a _ ha => ?_) hx
  · rintro _ ⟨D, hD, rfl⟩
    have h1 : symmetrization k l κ κ' hl h hκ (of k κ D) =
        (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
          ((D.reorderings l).map (of k κ')).sum := lift_of _ _ _ _ _ _ D
    rw [h1]
    refine Submodule.smul_mem _ _ (list_sum_mem fun y hy => ?_)
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hy
    exact Submodule.subset_span ⟨E, key l (fun _ hs => hs) D hD E hE, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha hb
  · rw [map_smul]
    exact Submodule.smul_mem _ _ ha

end equiv

/-! ### Diagrams with a cycle -/

section corollaries

variable (hl : l.Nodup) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk)

include hno

/-- The inverse of the symmetrization map along a list of colours carries the combinations of
diagrams with a cycle on the strands to combinations of diagrams with a cycle and free legs. -/
theorem symmetrizationEquiv_symm_mem_cyclePart {y : TangleSpace k κ'}
    (hy : y ∈ cyclePart k κ') :
    (symmetrizationEquiv k l κ κ' hl h hκ hno).symm y ∈ cyclePart k κ :=
  symmetrizationEquiv_symm_mem_span hl h hκ hno
    (fun D _ _ _ hpq hD _ _ _ => D.hasCycle_fuse hpq hD) hy

omit hno in
/-- The symmetrization map along a list of colours carries the combinations of diagrams with a
cycle to combinations of diagrams with a cycle. -/
theorem symmetrization_mem_cyclePart {x : TangleSpace k κ} (hx : x ∈ cyclePart k κ) :
    symmetrization k l κ κ' hl h hκ x ∈ cyclePart k κ' :=
  symmetrization_mem_span hl h hκ (P := fun D => D.graph.HasCycle) (fun _ _ _ hD _ => hD) hx

/-- An element of the space of diagrams with free legs is a combination of diagrams with a
cycle exactly when its symmetrization is one. -/
theorem symmetrization_mem_cyclePart_iff {x : TangleSpace k κ} :
    symmetrization k l κ κ' hl h hκ x ∈ cyclePart k κ' ↔ x ∈ cyclePart k κ := by
  refine ⟨fun hx => ?_, symmetrization_mem_cyclePart hl h hκ⟩
  have h1 := symmetrizationEquiv_symm_mem_cyclePart hl h hκ hno hx
  rwa [symmetrizationEquiv_symm_apply_eq hl h hκ hno rfl] at h1

end corollaries

/-! ### Diagrams with an extra strand -/

/-- Two legs on the extra strand that lie in one component still do so after a leg at another
site is merged into some leg. -/
theorem TangleDiagram.HasDoubleStar.fuse {S : Type} {D : TangleDiagram (S ⊕ Unit)}
    (hD : D.HasDoubleStar) {p q : D.L} (hpq : p ≠ q) (hq : q ∉ D.legs (Sum.inr ())) :
    (D.fuse p q hpq).HasDoubleStar := by
  obtain ⟨a, b, hab, ha, hb, hlink⟩ := hD
  have haq : a ≠ q := fun e => hq (e ▸ ha)
  have hbq : b ≠ q := fun e => hq (e ▸ hb)
  refine ⟨⟨a, haq⟩, ⟨b, hbq⟩, fun e => hab (congrArg Subtype.val e),
    List.mem_filterMap.mpr ⟨a, ha, dif_pos haq⟩, List.mem_filterMap.mpr ⟨b, hb, dif_pos hbq⟩, ?_⟩
  have h1 := D.linked_fuse hpq hlink
  rwa [D.fuseVertex_inr_of_ne haq, D.fuseVertex_inr_of_ne hbq] at h1

section star

variable {S : Type} [DecidableEq S] {k : Type*} [Field k] [CharZero k] {l : List (S ⊕ Unit)}
  {κ κ' : S ⊕ Unit → SiteKind} (hl : l.Nodup)
  (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk)
  (hstar : Sum.inr () ∉ l)

include hstar

/-- The inverse of the symmetrization map along a list of colours other than the extra strand
respects the span of the diagrams that have a cycle or a component with two legs on the extra
strand. -/
theorem symmetrizationEquiv_symm_mem_starPart {y : TangleSpace k κ'}
    (hy : y ∈ Forest.starPart k κ') :
    (symmetrizationEquiv k l κ κ' hl h hκ hno).symm y ∈ Forest.starPart k κ :=
  symmetrizationEquiv_symm_mem_span hl h hκ hno
    (fun D s _ _ hpq hD hs _ hq => hD.imp (D.hasCycle_fuse hpq) fun hD =>
      hD.fuse hpq fun hqt =>
        D.legs_disjoint s (Sum.inr ()) (fun e : s = Sum.inr () => hstar (e ▸ hs)) hq hqt) hy

end star

end Jacobi

end
