import Canon.Lemmas.Jacobi.Wheeling.Recolour
import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra
import Canon.Lemmas.Jacobi.Wheeling.Strut
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.DiffOpLink
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Doubling a free colour of Jacobi diagrams

For two plain free colours `x` and `y`, the *doubling* map sends a Jacobi diagram to the sum of
the diagrams in which some of its legs of colour `x` have been given the colour `y`, over all
choices of these legs: it is the substitution `x ↦ x + y` for diagrams. It is an endomorphism of
the stacking algebra which keeps the degree.

## Main definitions

* `Jacobi.TangleSpace.recolourSum κ x y D`: the sum over the sets of legs of `D` at `x`.
* `Jacobi.TangleSpace.doubling κ x y hx hy`: the doubling map of the space of diagrams.
* `Jacobi.TangleSpace.doublingAlgHom κ x y hx hy`: the same map as a homomorphism of the stacking
  algebra.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S]

/-- The sum, over all sets `T` of legs of the diagram `D` at the site `x`, of the classes of the
diagrams in which the legs of `T` have been moved to the site `y`. -/
def recolourSum (κ : S → SiteKind) (x y : S) (D : TangleDiagram S) : TangleSpace k κ :=
  ∑ T ∈ (D.legs x).toFinset.powerset, of k κ (D.recolour x y T)

variable {κ : S → SiteKind} {x y : S}

/-- The sum over the sets of legs at `x` takes the same value on identified diagrams, when `x`
and `y` are free colours. -/
theorem recolourSum_iso (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    (hy : κ y = SiteKind.asterisk ∨ κ y = SiteKind.circledAsterisk) {D E : TangleDiagram S}
    (h : Iso κ D E) : recolourSum (k := k) κ x y E = recolourSum κ x y D := by
  obtain ⟨g, hperm, hT⟩ := h.exists_recolour hx hy
  have e : (E.legs x).toFinset = (D.legs x).toFinset.map g.toEmbedding := by
    ext a
    rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_map]
    simp
  symm
  refine Finset.sum_equiv (Equiv.finsetCongr g) (fun T => ?_) (fun T _ => (of_iso (hT T)).symm)
  rw [Finset.mem_powerset, Finset.mem_powerset, e, Equiv.finsetCongr_apply,
    Finset.map_subset_map]

/-- AS for the sum over the sets of legs at `x`. -/
theorem recolourSum_swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    recolourSum (k := k) κ x y (D.swapSlots v i j) = - recolourSum κ x y D := by
  unfold recolourSum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun T _ => of_swapSlots (D.recolour x y T) v hij

/-- IHX for the sum over the sets of legs at `x`. -/
theorem recolourSum_ihx (D : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    recolourSum (k := k) κ x y D = recolourSum κ x y (D.ihxSwap v w 1 hD (by decide))
      + recolourSum κ x y (D.ihxSwap v w 2 hD (by decide)) :=
  (Finset.sum_congr rfl fun T _ => of_ihx (D.recolour x y T) hD hvw).trans
    Finset.sum_add_distrib

/-- The sum over the sets of legs at `x` of a diagram in which a leg `q` that does not lie at
`x` has been merged into another leg: the sets are those of the original diagram. -/
theorem recolourSum_fuse (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q) (hq : q ∉ D.legs x) :
    recolourSum (k := k) κ x y (D.fuse p q hpq)
      = ∑ T ∈ (D.legs x).toFinset.powerset, of k κ ((D.recolour x y T).fuse p q hpq) := by
  have hmem : ∀ a : {l : D.L // l ≠ q},
      a ∈ (List.toFinset ((D.fuse p q hpq).legs x) : Finset {l : D.L // l ≠ q}) ↔
        a.1 ∈ (D.legs x).toFinset := by
    intro a
    exact List.mem_toFinset.trans ((mem_fuse_legs D hpq x a).trans List.mem_toFinset.symm)
  change ∑ T ∈ (Finset.powerset (List.toFinset ((D.fuse p q hpq).legs x)) :
    Finset (Finset {l : D.L // l ≠ q})), of k κ ((D.fuse p q hpq).recolour x y T) = _
  refine Finset.sum_nbij' (fun T => T.map (Function.Embedding.subtype _))
    (fun T => T.subtype _) (fun T hT => ?_) (fun T hT => ?_) (fun T _ => ?_) (fun T hT => ?_)
    (fun T _ => congrArg (of k κ) (recolour_fuse D x y p q hpq T))
  · rw [Finset.mem_powerset] at hT ⊢
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact (hmem b).mp (hT hb)
  · rw [Finset.mem_powerset] at hT ⊢
    intro a ha
    exact (hmem a).mpr (hT (Finset.mem_subtype.mp ha))
  · ext a
    rw [Finset.mem_subtype, Finset.mem_map]
    constructor
    · rintro ⟨b, hb, hba⟩
      exact (Subtype.ext hba) ▸ hb
    · exact fun ha => ⟨a, ha, rfl⟩
  · rw [Finset.mem_powerset] at hT
    refine Finset.subtype_map_of_mem fun a ha => ?_
    rintro rfl
    exact hq (List.mem_toFinset.mp (hT ha))

/-- The sum over the sets of legs at `x` of a diagram whose legs have been renamed: the sets are
those of the original diagram. -/
theorem recolourSum_permLegs (D : TangleDiagram S) (σ : Equiv.Perm D.L) :
    recolourSum (k := k) κ x y (D.permLegs σ)
      = ∑ T ∈ (D.legs x).toFinset.powerset, of k κ ((D.recolour x y T).permLegs σ) := by
  have e : (List.toFinset ((D.legs x).map σ) : Finset D.L)
      = (D.legs x).toFinset.map σ.toEmbedding := by
    ext a
    rw [List.mem_toFinset, Finset.mem_map]
    simp
  change ∑ T ∈ (Finset.powerset (List.toFinset ((D.legs x).map σ)) : Finset (Finset D.L)),
    of k κ ((D.permLegs σ).recolour x y T) = _
  symm
  refine Finset.sum_equiv (Equiv.finsetCongr σ) (fun T => ?_)
    (fun T _ => congrArg (of k κ) (recolour_permLegs D x y T σ).symm)
  rw [Finset.mem_powerset, Finset.mem_powerset, e]
  exact Finset.map_subset_map.symm

/-- STU for the sum over the sets of legs at the colour `x`, for two legs on a component of the
skeleton. -/
theorem recolourSum_stu (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    (hy : κ y = SiteKind.asterisk ∨ κ y = SiteKind.circledAsterisk) (D : TangleDiagram S) {s : S}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    recolourSum (k := k) κ x y (D.fuse p q hpq)
      = recolourSum κ x y D - recolourSum κ x y (D.permLegs (Equiv.swap p q)) := by
  have hsx : s ≠ x := by
    rintro rfl
    rcases hs with hs | hs <;> rcases hx with hx | hx <;> rw [hs] at hx <;> cases hx
  have hsy : s ≠ y := by
    rintro rfl
    rcases hs with hs | hs <;> rcases hy with hy | hy <;> rw [hs] at hy <;> cases hy
  have hq : q ∉ D.legs x := fun h => D.legs_disjoint s x hsx (by rw [hl]; simp) h
  rw [recolourSum_fuse D p q hpq hq, recolourSum_permLegs, recolourSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact of_stu (D.recolour x y T) hpq hs ((D.recolourLegs_of_ne T hsx hsy).trans hl)

/-- The link relations at a third colour for the sum over the sets of legs at the colour `x`. -/
theorem recolourSum_link (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (D : TangleDiagram S) {s : S} {ℓ : D.L} (hs : κ s = SiteKind.circledAsterisk)
    (hℓ : ℓ ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then recolourSum (k := k) κ x y (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  have hsx : s ≠ x := by
    rintro rfl
    rw [hs] at hx
    cases hx
  have hsy : s ≠ y := by
    rintro rfl
    rw [hs] at hy
    cases hy
  have hq : ℓ ∉ D.legs x := fun h => D.legs_disjoint s x hsx hℓ h
  have hlegs : ∀ T, (D.recolour x y T).legs s = D.legs s := fun T =>
    D.recolourLegs_of_ne T hsx hsy
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then recolourSum (k := k) κ x y (D.fuse v.1 ℓ v.2) else 0)
        = ∑ T ∈ (D.legs x).toFinset.powerset,
            if v.1 ∈ D.legs s then of k κ ((D.recolour x y T).fuse v.1 ℓ v.2) else 0 := by
    intro v
    by_cases hv : v.1 ∈ D.legs s
    · rw [if_pos hv, recolourSum_fuse D v.1 ℓ v.2 hq]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [if_pos hv]
    · rw [if_neg hv]
      refine (Finset.sum_eq_zero fun T _ => ?_).symm
      rw [if_neg hv]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => ?_
  have h2 := of_link (k := k) (κ := κ) (D.recolour x y T) hs ((hlegs T).symm ▸ hℓ)
  rw [hlegs T] at h2
  exact h2

variable (κ x y)

/-- The doubling of the plain free colour `x` into the plain free colours `x` and `y`: the
class of a diagram goes to the sum of the classes of the diagrams in which a set of its legs of
colour `x` has been given the colour `y`, over all sets of legs of colour `x`. It is the
substitution `x ↦ x + y` for diagrams. -/
def doubling (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (recolourSum κ x y)
    (fun _ _ h => recolourSum_iso (Or.inl hx) (Or.inl hy) h)
    (fun D v _ _ hij => recolourSum_swapSlots D v hij)
    (fun D _ _ hD hvw => recolourSum_ihx D hD hvw)
    (fun D _ _ _ _ _ hpq hs hl => recolourSum_stu (Or.inl hx) (Or.inl hy) D hpq hs hl)
    (fun D _ _ hs hℓ => recolourSum_link hx hy D hs hℓ)

/-- The doubling of the class of a diagram is the sum over the sets of its legs at `x`. -/
theorem doubling_of (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (D : TangleDiagram S) :
    doubling (k := k) κ x y hx hy (of k κ D)
      = ∑ T ∈ (D.legs x).toFinset.powerset, of k κ (D.recolour x y T) :=
  lift_of _ _ _ _ _ _ D

/-- The doubling of the class of a diagram without legs at `x` is that class. -/
theorem doubling_of_of_legs_eq_nil (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    {D : TangleDiagram S} (h : D.legs x = []) :
    doubling (k := k) κ x y hx hy (of k κ D) = of k κ D := by
  rw [doubling_of, h, List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton,
    recolour_empty]

/-- The doubling of the class of a diagram with one leg at `x` is the sum of that class and of
the class of the diagram in which the leg has been moved to `y`. -/
theorem doubling_of_of_legs_eq_singleton (hx : κ x = SiteKind.asterisk)
    (hy : κ y = SiteKind.asterisk) {D : TangleDiagram S} {ℓ : D.L} (h : D.legs x = [ℓ]) :
    doubling (k := k) κ x y hx hy (of k κ D) = of k κ D + of k κ (D.recolour x y {ℓ}) := by
  have e : (D.legs x).toFinset.powerset = {∅, {ℓ}} := by
    rw [h]
    ext T
    rw [Finset.mem_powerset, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.subset_singleton_iff]
    simp
  rw [doubling_of, e, Finset.sum_pair (Finset.singleton_ne_empty ℓ).symm, recolour_empty]

/-- The doubling map keeps the degree. -/
theorem doubling_mem_degreePart (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    {n : ℕ} {a : TangleSpace k κ} (ha : a ∈ degreePart k κ n) :
    doubling κ x y hx hy a ∈ degreePart k κ n := by
  have key : degreePart k κ n ≤ (degreePart k κ n).comap (doubling κ x y hx hy) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    change doubling κ x y hx hy (of k κ D) ∈ degreePart k κ n
    rw [doubling_of]
    exact Submodule.sum_mem _ fun T _ => Submodule.subset_span ⟨D.recolour x y T, hD, rfl⟩
  exact key ha

/-- The legs of one strut at its second site. -/
theorem _root_.Jacobi.TangleDiagram.struts_one_legs_right {x z : S} (hzx : z ≠ x) :
    ((struts z x hzx 1).legs x : List (Fin 1 ⊕ Fin 1)) = [Sum.inr 0] :=
  struts_legs_right z x hzx 1

omit [DecidableEq S] in
/-- At the first site, from which its only leg is moved, no leg is left. -/
theorem _root_.Jacobi.movedLegs_singleton_of_left {α : Type*} [DecidableEq α] {b c : Prop}
    [Decidable b] [Decidable c] (hb : b) (hc : ¬ c) (a : α) (m : List α) :
    movedLegs b c {a} [a] m = [] := by
  unfold movedLegs
  simp [hb, hc]

omit [DecidableEq S] in
/-- At the second site, if it had no legs, the moved leg is the only leg. -/
theorem _root_.Jacobi.movedLegs_singleton_of_right {α : Type*} [DecidableEq α] {b c : Prop}
    [Decidable b] [Decidable c] (hc : c) (a : α) :
    movedLegs b c {a} [] [a] = [a] := by
  unfold movedLegs
  simp [hc]

/-- Moving the end at `x` of a strut from `z` to `x` to the colour `y` gives the strut from `z`
to `y`. -/
theorem _root_.Jacobi.TangleDiagram.iso_struts_recolour (κ : S → SiteKind) {x y z : S}
    (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) :
    Iso κ (struts z y hzy 1)
      ((struts z x hzx 1).recolour x y ({Sum.inr 0} : Finset (Fin 1 ⊕ Fin 1))) := by
  refine Iso.of_sameLegs rfl (fun u => SiteKind.SameLegs.of_eq _ ?_) ..
  change movedLegs (u = x) (u = y) ({Sum.inr 0} : Finset (Fin 1 ⊕ Fin 1))
    ((struts z x hzx 1).legs u : List (Fin 1 ⊕ Fin 1))
    ((struts z x hzx 1).legs x : List (Fin 1 ⊕ Fin 1))
      = ((struts z y hzy 1).legs u : List (Fin 1 ⊕ Fin 1))
  have hx1 : ((struts z x hzx 1).legs x : List (Fin 1 ⊕ Fin 1)) = [Sum.inr 0] :=
    struts_one_legs_right hzx
  by_cases hux : u = x
  · subst hux
    have h2 : ((struts z y hzy 1).legs u : List (Fin 1 ⊕ Fin 1)) = [] :=
      struts_legs_of_ne z y hzy 1 (Ne.symm hzx) hxy
    exact (congrArg₂ (movedLegs (u = u) (u = y) ({Sum.inr 0} : Finset (Fin 1 ⊕ Fin 1))) hx1
      hx1).trans ((movedLegs_singleton_of_left rfl hxy _ _).trans h2.symm)
  · by_cases huy : u = y
    · subst huy
      have h1 : ((struts z x hzx 1).legs u : List (Fin 1 ⊕ Fin 1)) = [] :=
        struts_legs_of_ne z x hzx 1 (Ne.symm hzy) hux
      have h2 : ((struts z u hzy 1).legs u : List (Fin 1 ⊕ Fin 1)) = [Sum.inr 0] :=
        struts_one_legs_right hzy
      exact (congrArg₂ (movedLegs (u = x) (u = u) ({Sum.inr 0} : Finset (Fin 1 ⊕ Fin 1))) h1
        hx1).trans ((movedLegs_singleton_of_right rfl _).trans h2.symm)
    · refine (movedLegs_of_not _ _ hux huy _ _ _).trans ?_
      by_cases huz : u = z
      · subst huz
        exact (struts_legs_left u x hzx 1).trans (struts_legs_left u y hzy 1).symm
      · exact (struts_legs_of_ne z x hzx 1 huz hux).trans
          (struts_legs_of_ne z y hzy 1 huz huy).symm

/-- The doubling of the strut from a site `z` to the colour `x` is the sum of the struts from
`z` to `x` and from `z` to `y`. -/
theorem doubling_of_struts (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    {z : S} (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) :
    doubling (k := k) κ x y hx hy (of k κ (struts z x hzx 1))
      = of k κ (struts z x hzx 1) + of k κ (struts z y hzy 1) := by
  rw [doubling_of_of_legs_eq_singleton κ x y hx hy (struts_one_legs_right hzx)]
  exact congrArg _ (of_iso (iso_struts_recolour κ hzx hzy hxy))

section algebra

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The doubling of the product of the classes of two diagrams is the product of their
doublings. -/
theorem doubling_of_mul_of (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (D E : TangleDiagram S) :
    doubling (k := k) κ x y hx hy (of k κ D * of k κ E)
      = doubling κ x y hx hy (of k κ D) * doubling κ x y hx hy (of k κ E) := by
  rw [of_mul_of, doubling_of, doubling_of, doubling_of, Finset.sum_mul_sum,
    ← Finset.sum_product']
  change ∑ T ∈ (Finset.powerset (List.toFinset ((D.legs x).map Sum.inl ++
    (E.legs x).map Sum.inr)) : Finset (Finset (D.L ⊕ E.L))),
      of k κ ((D.stack E).recolour x y T) = _
  refine Finset.sum_equiv Finset.sumEquiv.toEquiv (fun T => ?_) (fun T _ => ?_)
  · change _ ↔ (T.toLeft, T.toRight) ∈ _
    simp only [Finset.mem_powerset, Finset.mem_product, Finset.subset_iff, List.mem_toFinset,
      List.mem_append, List.mem_map, Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · intro h
      exact ⟨fun a ha => by simpa using h ha, fun b hb => by simpa using h hb⟩
    · rintro ⟨h1, h2⟩ (a | b) ha
      · exact Or.inl ⟨a, h1 ha, rfl⟩
      · exact Or.inr ⟨b, h2 ha, rfl⟩
  · change _ = of k κ (D.recolour x y T.toLeft) * of k κ (E.recolour x y T.toRight)
    rw [of_mul_of, ← of_iso (iso_recolour_stack D E x y (Or.inl hy) T.toLeft T.toRight),
      Finset.toLeft_disjSum_toRight]

/-- The doubling map is multiplicative for the stacking product. -/
theorem doubling_mul (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (a b : TangleSpace k κ) :
    doubling κ x y hx hy (a * b) = doubling κ x y hx hy a * doubling κ x y hx hy b := by
  induction a using induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction b using induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E => exact doubling_of_mul_of κ x y hx hy D E
    | hadd b c hb hc => rw [mul_add, map_add, hb, hc, map_add, mul_add]
    | hsmul r b hb => rw [mul_smul_comm, map_smul, hb, map_smul, mul_smul_comm]
  | hadd a c ha hc => rw [add_mul, map_add, ha, hc, map_add, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]

/-- The doubling map fixes the unit of the stacking algebra. -/
theorem doubling_one (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk) :
    doubling (k := k) κ x y hx hy 1 = 1 := by
  rw [stack_one_def]
  exact doubling_of_of_legs_eq_nil κ x y hx hy rfl

/-- The doubling of the plain free colour `x` into `x` and `y`, as a homomorphism of the
stacking algebra of diagrams on strands and plain colours. -/
def doublingAlgHom (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk) :
    TangleSpace k κ →ₐ[k] TangleSpace k κ :=
  AlgHom.ofLinearMap (doubling κ x y hx hy) (doubling_one κ x y hx hy)
    (doubling_mul κ x y hx hy)

/-- The homomorphism of algebras is the doubling map. -/
theorem doublingAlgHom_apply (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (a : TangleSpace k κ) : doublingAlgHom κ x y hx hy a = doubling κ x y hx hy a :=
  rfl

end algebra

end TangleSpace

end Jacobi

end
