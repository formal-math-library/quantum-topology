import Canon.Lemmas.Jacobi.Wheeling.Graft
import Canon.Lemmas.Jacobi.DiffOpLink

/-!
# Operators that keep the link relators of another colour

The link relators at a colour `y` are the sums, over the legs `v` of colour `y` of a diagram, of
the diagrams in which a chosen free leg is merged into `v`. Their span is kept by the operations
that do not touch the legs of colour `y`: the diagrammatic differential operators at another
colour `x`, the projection onto the diagrams without legs at another colour `x`, and the product
with a diagram without legs at `y`.

## Main statements

* `Jacobi.TangleSpace.diffOp_mem_linkRelators`: `∂_c` at `x` keeps the link relators at `y ≠ x`.
* `Jacobi.TangleSpace.legFree_mem_linkRelators`: the projection onto the diagrams without legs
  at `x` keeps the link relators at `y ≠ x`.
* `Jacobi.TangleSpace.linkRelator_mul_of`: a link relator at `y` times a diagram without legs at
  `y` is a link relator at `y`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S)
  (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- The operator `∂_C` at a colour `x`, applied to the terms of the link relator at another
colour `y` of a free leg `ℓ` of `D`, gives a combination of link relators at `y`: for every way
of gluing the legs of `C` to legs of colour `x` other than `ℓ`, the link relator at `y` of the
leg `ℓ` of the glued diagram. -/
theorem sum_diffOp_fuse_mem_linkRelators {x y : S} (hxy : x ≠ y) {t : S} {ℓ : D.L}
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs y then C.diffOp k κ x (D.fuse v.1 ℓ v.2) else 0)
        ∈ TangleSpace.linkRelators (k := k) κ y := by
  classical
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs y then C.diffOp k κ x (D.fuse v.1 ℓ v.2) else 0)
      = ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
        (if ∀ l, (φ l).1 ∈ D.legs x then
          (if v.1 ∈ D.legs y then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
        else 0) := by
    intro v
    by_cases hv : v.1 ∈ D.legs y
    · rw [if_pos hv, diffOp_fuse_eq]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [if_pos hv]
    · rw [if_neg hv]
      symm
      refine Finset.sum_eq_zero fun φ _ => ?_
      rw [if_neg hv, ite_self]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Submodule.sum_mem _ fun φ _ => ?_
  by_cases hL : ∀ l, (φ l).1 ∈ D.legs x
  · rw [Finset.sum_congr rfl fun v _ => if_pos hL,
      sum_of_glueInto_fuse C κ D ℓ φ (k := k) (fun v => v ∈ D.legs y)
        (fun v hv l e => D.legs_disjoint x y hxy (hL l) (e ▸ hv))]
    by_cases h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
    · rw [dif_pos h]
      have hℓ' : (⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ :
          (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).L)
          ∈ (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).legs t :=
        (mem_glueInto_legs _ h t _).mpr hℓ
      have e : (∑ w : {w : {x : C.L ⊕ D.L //
            matching (φ.trans (Function.Embedding.subtype _)) x = x} //
            w ≠ ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩},
          (if gluedLeg _ w.1 ∈ D.legs y then
            TangleSpace.of k κ ((C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
              w.1 ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ w.2)
          else 0))
          = TangleSpace.linkRelator κ y (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h)
            ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ :=
        Finset.sum_congr rfl fun w _ => if_congr (mem_glueInto_legs _ h y w.1).symm rfl rfl
      rw [e]
      exact Submodule.subset_span ⟨_, t, _, ht, hℓ', rfl⟩
    · rw [dif_neg h]
      exact Submodule.zero_mem _
  · rw [Finset.sum_congr rfl fun v _ => if_neg hL, Finset.sum_const_zero]
    exact Submodule.zero_mem _

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind) {x y : S}

/-- The diagrammatic differential operator `∂_c` at a free colour `x` keeps the span of the
link relators at another colour `y`. -/
theorem diffOp_mem_linkRelators [Invertible (2 : k)] (hxy : x ≠ y)
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk) (c : OpenSpace k)
    {R : TangleSpace k κ} (hR : R ∈ linkRelators κ y) :
    diffOp k x hx c R ∈ linkRelators (k := k) κ y := by
  have key : linkRelators (k := k) κ y ≤ (linkRelators κ y).comap (diffOp k x hx c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t, ℓ, ht, hℓ, rfl⟩
    change diffOp k x hx c (linkRelator κ y D ℓ) ∈ linkRelators κ y
    induction c using induction_on with
    | h0 =>
      rw [map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | hof C =>
      have e : diffOp k x hx (of k _ C) (linkRelator κ y D ℓ)
          = ∑ v : {v : D.L // v ≠ ℓ},
            (if v.1 ∈ D.legs y then C.diffOp k κ x (D.fuse v.1 ℓ v.2) else 0) := by
        unfold linkRelator
        rw [map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · exact diffOp_of_of k x hx C _
        · exact map_zero _
      rw [e]
      exact sum_diffOp_fuse_mem_linkRelators C D k κ hxy ht hℓ
    | hadd c c' hc hc' =>
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hc hc'
    | hsmul r c hc =>
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ r hc
  exact key hR

/-- The terms of the link relator of a leg `ℓ` all have the same number of legs at a colour
`x`. -/
theorem exists_numLegs_fuse_eq (D : TangleDiagram S) (ℓ : D.L) (x : S) :
    ∃ n : ℕ, ∀ v : {v : D.L // v ≠ ℓ}, (D.fuse v.1 ℓ v.2).numLegs x = n := by
  by_cases hℓx : ℓ ∈ D.legs x
  · exact ⟨D.numLegs x - 1, fun v => by
      have := numLegs_fuse_of_mem D v.2 hℓx
      omega⟩
  · exact ⟨D.numLegs x, fun v => numLegs_fuse_of_notMem D v.1 ℓ v.2 x hℓx⟩

/-- The projection onto the diagrams without legs at a free colour `x`, on a link relator whose
terms all have `n` legs at `x`: the relator itself if `n = 0`, and zero otherwise. -/
theorem legFree_linkRelator (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    (D : TangleDiagram S) (ℓ : D.L) {n : ℕ}
    (hn : ∀ v : {v : D.L // v ≠ ℓ}, (D.fuse v.1 ℓ v.2).numLegs x = n) :
    legFree κ x hx (linkRelator (k := k) κ y D ℓ)
      = if n = 0 then linkRelator κ y D ℓ else 0 := by
  unfold linkRelator
  rw [map_sum]
  split_ifs with h0
  · refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [legFree_of, if_pos ((hn v).trans h0)]
    · exact map_zero _
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs
    · rw [legFree_of, if_neg (fun h => h0 ((hn v).symm.trans h))]
    · exact map_zero _

/-- The span of the link relators at the colour `y` of the free legs `ℓ` of the diagrams that
have no legs other than `ℓ` at the colours of the set `T`: the terms of these relators have no
legs at the colours of `T`. -/
def linkRelatorsAvoiding (y : S) (T : Set S) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ (D : TangleDiagram S) (t : S) (ℓ : D.L),
    (κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) ∧ ℓ ∈ D.legs t ∧
      (∀ c ∈ T, ∀ l ∈ D.legs c, l = ℓ) ∧ x = linkRelator κ y D ℓ}

/-- The link relators of the diagrams without further legs at the colours of `T` are link
relators. -/
theorem linkRelatorsAvoiding_le (y : S) (T : Set S) :
    linkRelatorsAvoiding (k := k) κ y T ≤ linkRelators κ y :=
  Submodule.span_mono fun _ ⟨D, t, ℓ, ht, hℓ, _, hx⟩ => ⟨D, t, ℓ, ht, hℓ, hx⟩

/-- Every link relator avoids the empty set of colours. -/
theorem linkRelators_le_linkRelatorsAvoiding_empty (y : S) :
    linkRelators (k := k) κ y ≤ linkRelatorsAvoiding κ y ∅ :=
  Submodule.span_mono fun _ ⟨D, t, ℓ, ht, hℓ, hx⟩ =>
    ⟨D, t, ℓ, ht, hℓ, fun _ hc => absurd hc (Set.notMem_empty _), hx⟩

/-- The projection onto the diagrams without legs at a free colour `x` carries the link relators
at `y` that avoid the colours of `T` to link relators at `y` that avoid `x` and the colours of
`T`: a link relator goes to itself when its terms have no legs at `x`, and to zero otherwise. -/
theorem legFree_mem_linkRelatorsAvoiding
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk) {T : Set S}
    {R : TangleSpace k κ} (hR : R ∈ linkRelatorsAvoiding κ y T) :
    legFree κ x hx R ∈ linkRelatorsAvoiding (k := k) κ y (insert x T) := by
  have key : linkRelatorsAvoiding (k := k) κ y T
      ≤ (linkRelatorsAvoiding κ y (insert x T)).comap (legFree κ x hx) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t, ℓ, ht, hℓ, hT, rfl⟩
    change legFree κ x hx (linkRelator κ y D ℓ) ∈ linkRelatorsAvoiding κ y (insert x T)
    obtain ⟨n, hn⟩ := exists_numLegs_fuse_eq D ℓ x
    rw [legFree_linkRelator κ hx D ℓ hn]
    split_ifs with h0
    · by_cases hv : Nonempty {v : D.L // v ≠ ℓ}
      · obtain ⟨v⟩ := hv
        refine Submodule.subset_span ⟨D, t, ℓ, ht, hℓ, fun c hc l hl => ?_, rfl⟩
        rcases Set.mem_insert_iff.mp hc with rfl | hc
        · by_contra hne
          have hmem : (⟨l, hne⟩ : {l : D.L // l ≠ ℓ}) ∈ (D.fuse v.1 ℓ v.2).legs c :=
            (mem_fuse_legs D v.2 c _).mpr hl
          have h1 : (D.fuse v.1 ℓ v.2).legs c = [] :=
            List.length_eq_zero_iff.mp ((hn v).trans h0)
          rw [h1] at hmem
          exact absurd hmem List.not_mem_nil
        · exact hT c hc l hl
      · have e : linkRelator (k := k) κ y D ℓ = 0 := by
          unfold linkRelator
          exact Finset.sum_eq_zero fun v _ => absurd ⟨v⟩ hv
        rw [e]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  exact key hR

/-- The projection onto the diagrams without legs at a free colour `x` keeps the span of the
link relators at a colour `y`: the terms of a link relator at `y` all have the same number of
legs at `x`. -/
theorem legFree_mem_linkRelators
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    {R : TangleSpace k κ} (hR : R ∈ linkRelators κ y) :
    legFree κ x hx R ∈ linkRelators (k := k) κ y :=
  linkRelatorsAvoiding_le κ y _ (legFree_mem_linkRelatorsAvoiding κ hx
    (linkRelators_le_linkRelatorsAvoiding_empty κ y hR))

variable [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The link relator at `y` of a leg of a diagram `D`, times a diagram `U` without legs at `y`,
is the link relator at `y` of the same leg in the product of `D` and `U`. -/
theorem linkRelator_mul_of (D U : TangleDiagram S) (ℓ : D.L) (hU : U.legs y = []) :
    linkRelator (k := k) κ y D ℓ * of k κ U = linkRelator κ y (D.stack U) (Sum.inl ℓ) := by
  have hne : ∀ v : {v : D.L // v ≠ ℓ}, (Sum.inl v.1 : D.L ⊕ U.L) ≠ Sum.inl ℓ :=
    fun v h => v.2 (Sum.inl_injective h)
  unfold linkRelator
  rw [Finset.sum_mul]
  refine Fintype.sum_of_injective
    (fun v : {v : D.L // v ≠ ℓ} =>
      (⟨Sum.inl v.1, hne v⟩ : {v : D.L ⊕ U.L // v ≠ Sum.inl ℓ})) ?_ _ _ ?_ ?_
  · intro a b hab
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val hab))
  · rintro ⟨v | v, hv⟩ hnot
    · exact absurd ⟨⟨v, fun h => hv (congrArg Sum.inl h)⟩, rfl⟩ hnot
    · refine if_neg fun h => ?_
      have h' := (inr_mem_stack_legs D U y v).mp h
      rw [hU] at h'
      exact absurd h' List.not_mem_nil
  · intro v
    by_cases hv : v.1 ∈ D.legs y
    · refine Eq.trans ?_ (if_pos ((inl_mem_stack_legs D U y v.1).mpr hv)).symm
      rw [if_pos hv, of_mul_of]
      exact of_iso (k := k) (iso_stack_fuse_left D U v.2 (hne v))
    · refine Eq.trans ?_ (if_neg fun h => hv ((inl_mem_stack_legs D U y v.1).mp h)).symm
      rw [if_neg hv, zero_mul]

end TangleSpace

end Jacobi
