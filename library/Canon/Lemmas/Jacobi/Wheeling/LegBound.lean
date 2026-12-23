import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.Jacobi.Wheeling.Adjunction
import Canon.Lemmas.Jacobi.Wheeling.DoublingDiffOp
import Canon.Lemmas.Jacobi.Wheeling.LegSpan
import Canon.Lemmas.Jacobi.Wheeling.ModuleAssembly
import Canon.Lemmas.Jacobi.Wheeling.RecolourAll
import Canon.Lemmas.Jacobi.Wheeling.WheelsLinear

/-!
# The wheeling map of a product has at least as many legs as factors

Bar-Natan, Le and Thurston, Lemma 5.3: the wheeling map `∂_Ω`, applied to the disjoint union of
`m` combinations of open diagrams with at least one leg, is a combination of diagrams with at
least `m` legs. The proof is theirs. With two colours `x` and `y`, Taylor's formula writes
`∂_c f` as the part without legs at `y` of `∂_c` at `y` applied to the doubling `f(x + y)`. The
doubling is multiplicative, and the doubling of a factor `b(x)` is `b(y)` plus terms with a leg
at `x`. A factor `b(y)` has all its legs glued to `c`, and by the adjunction between the
disjoint union and the operators such a term is a term of `∂_{∂_b c}`, which vanishes when the
operators of the non-empty diagrams kill `c`: this is the pseudo-linearity of `log Ω` for the
terms `c` of the wheels element. So every factor keeps a leg at `x`.

## Main statements

* `Jacobi.TangleSpace.diffOp_colourHom_list_prod_mem_legSpan`: the bound with two colours, for
  an element `c` killed by the operators of the non-empty open diagrams.
* `Jacobi.diffOp_list_prod_mem_legSpan`: the same in the algebra of open diagrams.
* `Jacobi.diffOp_component_wheelsElement_eq_zero`: the operator of a combination of open
  diagrams with at least one leg kills every term of the wheels element.
* `Jacobi.wheelingMap_prod_mem_legSpan`: the bound for the wheeling map.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- Moving all the legs of an open diagram placed at the colour `x` to another colour `y` gives
the open diagram placed at `y`. -/
theorem iso_unionAt_empty_recolour_univ (κ : S → SiteKind) {x y : S} (hxy : x ≠ y)
    (C : TangleDiagram Unit) :
    Iso κ (unionAt y C (empty S)) ((unionAt x C (empty S)).recolour x y Finset.univ) := by
  refine Iso.of_sameLegs rfl (fun u => SiteKind.SameLegs.of_eq _ ?_) ..
  refine (recolourLegs_univ (unionAt x C (empty S)) x y u).trans ?_
  change ((if u = x then [] else
      (if u = x then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ Empty) else []) ++
        ([] : List Empty).map (Sum.inr : Empty → C.L ⊕ Empty)) ++
      if u = y then (if x = x then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ Empty) else []) ++
        ([] : List Empty).map (Sum.inr : Empty → C.L ⊕ Empty) else [] : List (C.L ⊕ Empty))
    = (if u = y then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ Empty) else []) ++
        ([] : List Empty).map (Sum.inr : Empty → C.L ⊕ Empty)
  by_cases h1 : u = x
  · subst h1
    simp [hxy]
  · by_cases h2 : u = y
    · subst h2
      simp [h1]
    · simp [h1, h2]

/-- All the legs of an open diagram placed at the colour `x` lie at `x`. -/
theorem mem_unionAt_empty_legs (x : S) (C : TangleDiagram Unit)
    (l : (unionAt x C (empty S)).L) : l ∈ (unionAt x C (empty S)).legs x := by
  rcases l with l | l
  · exact (inl_mem_unionAt_legs x C (empty S) l x).mpr rfl
  · exact l.elim

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {x y : S} (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

/-- The doubling of an open diagram with a leg, placed at the colour `x`: besides the diagram
placed at the new colour `y`, every term keeps a leg at `x`. -/
theorem doubling_colourHom_of_sub_mem_legSpan (hxy : x ≠ y) (C : TangleDiagram Unit) :
    doubling κ x y hx hy (colourHom k κ x hx (of k _ C)) - colourHom k κ y hy (of k _ C)
      ∈ legSpan κ (fun n => 1 ≤ n x) := by
  rw [colourHom_apply, colourHom_apply, stack_one_def, union_of_of, union_of_of, doubling_of]
  have huniv : (Finset.univ : Finset (unionAt x C (empty S)).L)
      ∈ ((unionAt x C (empty S)).legs x).toFinset.powerset :=
    Finset.mem_powerset.mpr fun l _ => List.mem_toFinset.mpr (mem_unionAt_empty_legs x C l)
  rw [← Finset.add_sum_erase _ _ huniv, ← of_iso (iso_unionAt_empty_recolour_univ κ hxy C),
    add_sub_cancel_left]
  refine Submodule.sum_mem _ fun T hT => of_mem_legSpan _ ?_
  obtain ⟨l, hl⟩ : ∃ l, l ∉ T := by
    by_contra h
    exact (Finset.mem_erase.mp hT).1
      (Finset.eq_univ_of_forall fun l => by_contra fun hl => h ⟨l, hl⟩)
  have hmem : l ∈ ((unionAt x C (empty S)).recolour x y T).legs x :=
    (mem_recolourLegs _ x y T x l).mpr
      (Or.inl ⟨mem_unionAt_empty_legs x C l, fun h => hl h.2⟩)
  exact List.length_pos_of_mem hmem

/-- The doubling of an element of the algebra of open diagrams placed at the colour `x`:
besides the element placed at the new colour `y`, every term keeps a leg at `x`. -/
theorem doubling_colourHom_sub_mem_legSpan (hxy : x ≠ y) (f : OpenSpace k) :
    doubling κ x y hx hy (colourHom k κ x hx f) - colourHom k κ y hy f
      ∈ legSpan κ (fun n => 1 ≤ n x) := by
  induction f using induction_on with
  | h0 =>
    rw [map_zero, map_zero, map_zero, sub_zero]
    exact Submodule.zero_mem _
  | hof C => exact doubling_colourHom_of_sub_mem_legSpan κ hx hy hxy C
  | hadd a b ha hb =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | hsmul r a ha =>
    rw [map_smul, map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ r ha

section eat

variable {c : OpenSpace k}
  (hc : ∀ C : TangleDiagram Unit, Nonempty C.L → diffOp k () (Or.inl rfl) (of k _ C) c = 0)

include hc

/-- If the operators of the non-empty open diagrams kill `c`, so do the operators of their
combinations. -/
theorem diffOp_eq_zero_of_mem_legSpan {f : OpenSpace k}
    (hf : f ∈ legSpan (fun _ : Unit => SiteKind.asterisk) (fun n => 1 ≤ n ())) :
    diffOp k () (Or.inl rfl) f c = 0 := by
  refine (Submodule.mem_bot k).mp (map_mem_of_mem_legSpan
    ((diffOp k () (Or.inl rfl)).flip c) ⊥ (fun D hD => ?_) hf)
  rw [Submodule.mem_bot, LinearMap.flip_apply]
  have : Nonempty D.L := by
    obtain ⟨l, -⟩ := List.exists_mem_of_length_pos (l := D.legs ()) hD
    exact ⟨l⟩
  exact hc D this

/-- A factor placed at the colour `y`, all of whose legs are glued to `c`, contributes nothing:
if the operators of the non-empty open diagrams kill `c`, then no term of `∂_c` at `y` applied
to the product of a combination `f` of non-empty open diagrams placed at `y` with any element
`g` is free of legs at `y`. -/
theorem legFree_diffOp_colourHom_mul_eq_zero {f : OpenSpace k}
    (hf : f ∈ legSpan (fun _ : Unit => SiteKind.asterisk) (fun n => 1 ≤ n ()))
    (g : TangleSpace k κ) :
    legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) c (colourHom k κ y hy f * g)) = 0 := by
  rw [← union_eq_colourHom_mul, legFree_diffOp_union,
    diffOp_eq_zero_of_mem_legSpan hc hf, map_zero, LinearMap.zero_apply, map_zero]

/-- Only the terms of the doublings that keep a leg at `x` contribute: if the operators of the
non-empty open diagrams kill `c`, then in the part without legs at `y` of `∂_c` at `y` applied
to a product of doublings of combinations of non-empty open diagrams placed at `x`, each
doubling may be replaced by its terms with a leg at `x`. -/
theorem legFree_diffOp_mul_prod_doubling (fs : List (OpenSpace k))
    (hfs : ∀ f ∈ fs, f ∈ legSpan (fun _ : Unit => SiteKind.asterisk) (fun n => 1 ≤ n ()))
    (g : TangleSpace k κ) :
    legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) c
        (g * (fs.map fun f => doubling κ x y hx hy (colourHom k κ x hx f)).prod))
      = legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) c
        (g * (fs.map fun f =>
          doubling κ x y hx hy (colourHom k κ x hx f) - colourHom k κ y hy f).prod)) := by
  induction fs generalizing g with
  | nil => rfl
  | cons f fs ih =>
    have key : ∀ p : TangleSpace k κ,
        g * doubling κ x y hx hy (colourHom k κ x hx f) * p
          = colourHom k κ y hy f * (g * p)
            + g * (doubling κ x y hx hy (colourHom k κ x hx f) - colourHom k κ y hy f) * p := by
      intro p
      rw [← mul_assoc, mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κ hy f) g,
        ← add_mul, ← mul_add, add_sub_cancel]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc,
      ih (fun f' hf' => hfs f' (List.mem_cons_of_mem f hf')), key, map_add, map_add,
      legFree_diffOp_colourHom_mul_eq_zero κ hy hc (hfs f List.mem_cons_self), zero_add,
      ← mul_assoc]

end eat

omit [Invertible (2 : k)] [DecidableEq S] hκ in
/-- The projection onto the diagrams without legs at a free colour keeps the span of the
diagrams whose numbers of legs satisfy a condition. -/
theorem legFree_mem_legSpan {s : S}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) {P : (S → ℕ) → Prop}
    {f : TangleSpace k κ} (hf : f ∈ legSpan κ P) : legFree κ s hs f ∈ legSpan κ P := by
  refine map_mem_of_mem_legSpan (legFree κ s hs) (legSpan κ P) (fun D hD => ?_) hf
  rw [legFree_of]
  split_ifs
  · exact of_mem_legSpan D hD
  · exact Submodule.zero_mem _

omit [DecidableEq S] hκ in
/-- A diagrammatic differential operator at the free colour `s` keeps the numbers of legs at the
other sites: it maps the span for a condition `P` into the span for a condition `Q` that holds
for the numbers of legs so obtained. -/
theorem diffOp_mem_legSpan {s : S}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) {P Q : (S → ℕ) → Prop}
    (h : ∀ n m : S → ℕ, P n → (∀ t, t ≠ s → m t = n t) → Q m) (c : OpenSpace k)
    {f : TangleSpace k κ} (hf : f ∈ legSpan κ P) : diffOp k s hs c f ∈ legSpan κ Q := by
  induction c using induction_on with
  | h0 =>
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | hof C =>
    refine map_mem_of_mem_legSpan (diffOp k s hs (of k _ C)) (legSpan κ Q) (fun D hD => ?_) hf
    rw [diffOp_of_of]
    unfold TangleDiagram.diffOp
    refine Submodule.sum_mem _ fun φ _ => ?_
    split_ifs with hφ
    · exact of_mem_legSpan _ (h _ _ hD fun t ht =>
        numLegs_glueInto_of_ne C D φ (Ne.symm ht) hφ.1 hφ.2)
    · exact Submodule.zero_mem _
  | hadd a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  | hsmul r a ha =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r ha

/-- The number of legs of the product of the parts of the doublings that keep a leg at `x`. -/
theorem prod_doubling_colourHom_sub_mem_legSpan (hxy : x ≠ y) (fs : List (OpenSpace k)) :
    (fs.map fun f => doubling κ x y hx hy (colourHom k κ x hx f) - colourHom k κ y hy f).prod
      ∈ legSpan κ (fun n => fs.length ≤ n x) := by
  induction fs with
  | nil => exact one_mem_legSpan (Nat.le_refl 0)
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons]
    refine mul_mem_legSpan (doubling_colourHom_sub_mem_legSpan κ hx hy hxy f) ih fun m n hm hn => ?_
    rw [List.length_cons, Pi.add_apply]
    omega

/-- The doubling of a product of open diagrams placed at `x` is the product of the doublings. -/
theorem doubling_colourHom_list_prod (fs : List (OpenSpace k)) :
    doubling κ x y hx hy (colourHom k κ x hx fs.prod)
      = (fs.map fun f => doubling κ x y hx hy (colourHom k κ x hx f)).prod := by
  induction fs with
  | nil => rw [List.prod_nil, map_one, doubling_one, List.map_nil, List.prod_nil]
  | cons f fs ih => rw [List.prod_cons, map_mul, doubling_mul, ih, List.map_cons, List.prod_cons]

include hy in
/-- **The bound on the number of legs, with two colours.** If the operators of the non-empty
open diagrams kill `c`, then `∂_c` at the colour `x`, applied to the product of `n` combinations
of non-empty open diagrams placed at `x`, is a combination of diagrams with at least `n` legs
at `x`. -/
theorem diffOp_colourHom_list_prod_mem_legSpan (hxy : x ≠ y) {c : OpenSpace k}
    (hc : ∀ C : TangleDiagram Unit, Nonempty C.L → diffOp k () (Or.inl rfl) (of k _ C) c = 0)
    (fs : List (OpenSpace k))
    (hfs : ∀ f ∈ fs, f ∈ legSpan (fun _ : Unit => SiteKind.asterisk) (fun n => 1 ≤ n ())) :
    diffOp k x (Or.inl hx) c (colourHom k κ x hx fs.prod)
      ∈ legSpan κ (fun n => fs.length ≤ n x) := by
  have h1 := legFree_diffOp_doubling κ hx hy c (colourHom k κ x hx fs.prod)
  rw [legFree_colourHom κ y (Or.inl hy) hx (Ne.symm hxy)] at h1
  rw [← h1, doubling_colourHom_list_prod, ← one_mul (List.prod _),
    legFree_diffOp_mul_prod_doubling κ hx hy hc fs hfs 1, one_mul]
  refine legFree_mem_legSpan κ (Or.inl hy) (diffOp_mem_legSpan κ (Or.inl hy)
    (fun n m hn hm => ?_) c (prod_doubling_colourHom_sub_mem_legSpan κ hx hy hxy fs))
  rw [hm x hxy]
  exact hn

omit [Invertible (2 : k)] [DecidableEq S] hκ in
/-- The projection onto the diagrams with all their legs at the sites `e t` carries the span of
the diagrams whose numbers of legs satisfy `P` into the span for a condition `Q` that holds for
the numbers of legs at the sites `e t`. -/
theorem restrictSites_mem_legSpan {T : Type} {κT : T → SiteKind} {e : T → S}
    (he : Function.Injective e) (hκT : ∀ t, κ (e t) = κT t) {P : (S → ℕ) → Prop}
    {Q : (T → ℕ) → Prop} (h : ∀ n, P n → Q fun t => n (e t)) {f : TangleSpace k κ}
    (hf : f ∈ legSpan κ P) : restrictSites k κT κ he hκT f ∈ legSpan κT Q := by
  refine map_mem_of_mem_legSpan (restrictSites k κT κ he hκT) (legSpan κT Q) (fun D hD => ?_) hf
  rw [restrictSites_of]
  split_ifs with hD'
  · exact of_mem_legSpan (D.restrictSites he hD') (h _ hD)
  · exact Submodule.zero_mem _

end TangleSpace

open TangleSpace in
/-- **The bound on the number of legs** (Bar-Natan, Le and Thurston, Lemma 5.3, for one
operator). If the operators of the non-empty open diagrams kill the element `c` of the algebra
of open diagrams, then `∂_c`, applied to the product of `n` combinations of non-empty open
diagrams, is a combination of diagrams with at least `n` legs: in each factor a leg is not
glued to `c`. -/
theorem diffOp_list_prod_mem_legSpan {k : Type*} [Field k] [CharZero k] {c : OpenSpace k}
    (hc : ∀ C : TangleDiagram Unit, Nonempty C.L → diffOp k () (Or.inl rfl) (of k _ C) c = 0)
    (fs : List (OpenSpace k))
    (hfs : ∀ f ∈ fs, f ∈ legSpan (fun _ : Unit => SiteKind.asterisk) (fun n => 1 ≤ n ())) :
    diffOp k () (Or.inl rfl) c fs.prod
      ∈ legSpan (fun _ : Unit => SiteKind.asterisk) (fun n => fs.length ≤ n ()) := by
  have hκ : Fact (∀ s : Fin 2, (fun _ : Fin 2 => SiteKind.asterisk) s = SiteKind.interval ∨
      (fun _ : Fin 2 => SiteKind.asterisk) s = SiteKind.asterisk) := ⟨fun _ => Or.inr rfl⟩
  have h : Function.IsPartialInv (fun _ : Unit => (0 : Fin 2))
      (fun s => if s = 0 then some () else none) := fun t s => by
    change (if s = 0 then some () else none) = some t ↔ 0 = s
    by_cases hs : s = 0
    · rw [if_pos hs]
      exact ⟨fun _ => hs.symm, fun _ => rfl⟩
    · rw [if_neg hs]
      exact ⟨fun h' => absurd h' (Option.some_ne_none t).symm, fun h' => absurd h'.symm hs⟩
  have h2 := diffOp_colourHom_list_prod_mem_legSpan (fun _ : Fin 2 => SiteKind.asterisk)
    (x := 0) (y := 1) rfl rfl (by decide) hc fs hfs
  rw [colourHom_eq_embedSites (κ := fun _ : Fin 2 => SiteKind.asterisk) (0 : Fin 2) rfl h,
    ← embedSites_diffOp k _ (fun _ : Fin 2 => SiteKind.asterisk) h (fun _ => rfl) ()
      (Or.inl rfl) (Or.inl rfl)] at h2
  have h3 := restrictSites_mem_legSpan (fun _ : Fin 2 => SiteKind.asterisk)
    (κT := fun _ : Unit => SiteKind.asterisk) (e := fun _ : Unit => (0 : Fin 2)) h.injective
    (fun _ => rfl) (Q := fun n => fs.length ≤ n ()) (fun n hn => hn) h2
  rwa [restrictSites_embedSites] at h3

open TangleSpace GradedCompletion in
/-- **Pseudo-linearity of the logarithm of the wheels element**, for combinations: the operator
of a combination `c` of open diagrams with at least one leg kills every term of the wheels
element `Ω`. -/
theorem diffOp_component_wheelsElement_eq_zero (k : Type*) [Field k] [CharZero k]
    {c : OpenSpace k}
    (hc : c ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => 1 ≤ n ()) (d : ℕ) :
    diffOp k () (Or.inl rfl) c
      (component (degreePart k fun _ : Unit => SiteKind.asterisk) d (wheelsElement k)) = 0 :=
  diffOp_eq_zero_of_mem_legSpan
    (fun C _ => diffOp_of_component_wheelsElement_eq_zero k C d) hc

open TangleSpace GradedCompletion in
/-- **The bound on the number of legs** (Bar-Natan, Le and Thurston, Lemma 5.3). The wheeling
map `∂_Ω`, applied to the product of `m` combinations of open diagrams with at least one leg, is
a combination of diagrams with at least `m` legs. -/
theorem wheelingMap_prod_mem_legSpan (k : Type*) [Field k] [CharZero k]
    (l : List (OpenSpace k))
    (hl : ∀ b ∈ l, b ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => 1 ≤ n ()) :
    wheelingMap k () (Or.inl rfl) l.prod
      ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => l.length ≤ n () := by
  obtain ⟨N, hN⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) ()
    (l.prod : OpenSpace k)
  rw [wheelingMap_eq_diffOpUpTo k () (Or.inl rfl) hN, diffOpUpTo_apply, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun d _ => diffOp_list_prod_mem_legSpan
    (fun C _ => diffOp_of_component_wheelsElement_eq_zero k C d) l hl

end Jacobi
