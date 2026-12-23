/-
The idempotent of a double strand projects onto the fourteen-dimensional module.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Subcategory
import Canon.Lemmas.FurtherNotions.G2Spider.DoubleStrand

/-!
# The projection onto the long fundamental module

The idempotent that stands for a double strand acts on the square of the seven-dimensional module
as a projection onto the fourteen-dimensional one.  It fixes the highest weight vector of the
latter, so it fixes the whole module; it takes the product of the highest and the lowest label into
the module, and this product generates the square.

* `FurtherNotions.G2Spider.single_mem_of_extreme`: the product of the extreme labels generates.
* `FurtherNotions.G2Spider.exists_double_summand`: the inclusion and the projection.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature
open FurtherTheory.G2Spider (idem idem_mem Inverses)

/-- The node that joins a label to the next. -/
abbrev node : Fin 6 → Fin 2 :=
  ![0, 1, 0, 0, 1, 0]

/-- The weight with which a lowering operator moves a label to the next. -/
abbrev lowerWeight : Fin 6 → B2.Mono :=
  ![1, 1, 1, ⟨1, 0, 1⟩, 1, 1]

/-- The weight with which a raising operator moves a label to the one before. -/
abbrev raiseWeight : Fin 6 → B2.Mono :=
  ![1, 1, ⟨1, 0, 1⟩, 1, 1, 1]

/-- A lowering operator on a product with the lowest label. -/
theorem act_lowering (i : Fin 6) : Gen.act (.lowering (node i)) [i.castSucc, 6] =
    [(lowerWeight i, [i.succ, 6])] := by
  revert i; decide

/-- A raising operator on a product moves the second label, up to products with the same second
label. -/
theorem act_raising (i : Label) (j : Fin 6) : ∃ l, (∀ r ∈ l, ∃ i', r.2 = [i', j.succ]) ∧
    Gen.act (.raising (node j)) [i, j.succ] = l ++ [(raiseWeight j, [i, j.castSucc])] := by
  refine ⟨(Gen.act (.raising (node j)) [i, j.succ]).dropLast, ?_⟩
  revert i j; decide

/-- `(q² + 1 + q⁻²) (q⁴ - 1 + q⁻⁴)` times the expansion of a double edge. -/
def expansionTerms : List (B2.Mono × List singleSignature.Layer) :=
  [(⟨1, 6, 0⟩, []), (⟨1, 4, 0⟩, []), (⟨-1, 0, 0⟩, []), (⟨1, -4, 0⟩, []), (⟨1, -6, 0⟩, []),
    (⟨-1, 6, 0⟩, rungLayers), (⟨-1, 4, 0⟩, rungLayers), (⟨1, 0, 0⟩, rungLayers),
    (⟨-1, -4, 0⟩, rungLayers), (⟨-1, -6, 0⟩, rungLayers),
    (⟨-1, 2, 0⟩, arcsLayers), (⟨-1, 0, 0⟩, arcsLayers), (⟨-1, -2, 0⟩, arcsLayers),
    (⟨-1, 4, 0⟩, verticesLayers), (⟨1, 0, 0⟩, verticesLayers), (⟨-1, -4, 0⟩, verticesLayers)]

/-- The terms on a product of two labels. -/
def expansionList (s : List Label) : List (B2.Mono × List Label) :=
  expansionTerms.flatMap fun c => (evalWith pieceList c.2 s).map fun r => (c.1 * r.1, r.2)

/-- The terms take the product of the highest and the lowest label into the module. -/
theorem expansionList_extreme : vanishes (expansionList [0, 6] ++ combine doubleList
    [(⟨-1, 2, 1⟩, 7), (⟨-1, 0, 1⟩, 7), (⟨-1, -2, 1⟩, 7), (⟨1, 3, 1⟩, 6),
      (⟨1, -3, 1⟩, 6)]) = true := by
  decide +kernel

/-- The terms multiply the highest weight vector by a scalar. -/
theorem expansionList_highest : vanishes (combine expansionList (doubleList 0) ++ combine doubleList
    [(⟨-1, 6, 2⟩, 0), (⟨-1, 4, 2⟩, 0), (⟨1, 0, 2⟩, 0), (⟨-1, -4, 2⟩, 0),
      (⟨-1, -6, 2⟩, 0)]) = true := by
  decide +kernel

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The expansion of a double edge written by monomials. -/
theorem doubleEdgeExpansion_eq {a b : K} (ha : a * (power q 4 - 1 + power q (-4)) = 1)
    (hb : b * (power q 2 + 1 + power q (-2)) = 1) : doubleEdgeExpansion a b =
      (a * b) • (expansionTerms.map fun c => B2.Mono.eval q c.1 • layerProd K c.2).sum := by
  have hp : ∀ n : ℤ, B2.Mono.eval q ⟨1, n, 0⟩ = power q n := fun n => by simp [B2.Mono.eval_mk]
  have hn : ∀ n : ℤ, B2.Mono.eval q ⟨-1, n, 0⟩ = -power q n := fun n => by simp [B2.Mono.eval_mk]
  have h2 := power_two_mul_neg_two q
  obtain ⟨h4, h6, -, -, -, -, h4', h6', -⟩ := power_eqs q
  have h0 : power q 0 = 1 := by simp [power]
  simp only [expansionTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hp, hn,
    doubleEdgeExpansion, h4, h6, h4', h6', h0] at ha hb ⊢
  rw [show layerProd K ([] : List singleSignature.Layer) = 1 from rfl]
  generalize power q 2 = x at *
  generalize power q (-2) = y at *
  match_scalars <;> grind

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- A space of combinations of states that is stable under the generators and contains the product
of the highest and the lowest label contains all products of two labels. -/
theorem single_mem_of_extreme (U : Submodule K (List Label →₀ K))
    (hU : ∀ g : Gen, ∀ w ∈ U, actOp q g w ∈ U) (h0 : Finsupp.single [0, 6] 1 ∈ U) (i j : Label) :
    Finsupp.single [i, j] 1 ∈ U := by
  have hscale : ∀ m : B2.Mono, m = 1 ∨ m = ⟨1, 0, 1⟩ → ∀ s : List Label,
      Finsupp.single s (B2.Mono.eval q m) ∈ U → Finsupp.single s 1 ∈ U := by
    intro m hm s hs
    have hne : B2.Mono.eval (K := K) q m ≠ 0 := by
      rcases hm with rfl | rfl
      · rw [B2.Mono.eval_one]
        exact one_ne_zero
      · simpa [B2.Mono.eval_mk] using qInt_two_ne_zero q
    simpa [hne] using U.smul_mem (B2.Mono.eval (K := K) q m)⁻¹ hs
  have hw : ∀ i, (lowerWeight i = 1 ∨ lowerWeight i = ⟨1, 0, 1⟩) ∧
      (raiseWeight i = 1 ∨ raiseWeight i = ⟨1, 0, 1⟩) := by decide
  have hlast : ∀ i : Label, Finsupp.single [i, 6] 1 ∈ U := fun i => by
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have h := hU (.lowering (node i)) _ ih
      rw [actOp_single, act_lowering, B2.Mono.vec_singleton] at h
      exact hscale _ (hw i).1 _ h
  revert i
  induction j using Fin.reverseInduction with
  | last => exact hlast
  | cast j ih =>
    intro i
    obtain ⟨l, hl, he⟩ := act_raising i j
    have h := hU (.raising (node j)) _ (ih i)
    have hmem : B2.Mono.vec q l ∈ U := by
      clear he
      induction l with
      | nil => simp
      | cons r l ihl =>
        obtain ⟨i', hi'⟩ := hl r List.mem_cons_self
        refine B2.Mono.vec_cons q r.1 r.2 l ▸ add_mem ?_
          (ihl fun r hr => hl r (List.mem_cons_of_mem _ hr))
        rw [hi']
        simpa using U.smul_mem (B2.Mono.eval (K := K) q r.1) (ih i')
    rw [actOp_single, he, B2.Mono.vec_append, U.add_mem_iff_right hmem, B2.Mono.vec_singleton] at h
    exact hscale _ (hw j).2 _ h

variable {q} {a b k : K}

/-- The idempotent on a product of two labels. -/
theorem stateOp_idem_single (h : Inverses q a b k) (s : List Label) :
    stateOp (model q).loc (idem a b k 0 0) (Finsupp.single s 1) =
      (k * (a * b)) • B2.Mono.vec q (expansionList s) := by
  rw [show idem a b k 0 0 = k • doubleEdgeExpansion a b by simp [idem],
    doubleEdgeExpansion_eq q h.left h.right, smul_smul, map_smul, LinearMap.smul_apply,
    stateOp_terms]
  rfl

/-- The idempotent on a combination of products of two labels. -/
theorem stateOp_idem (h : Inverses q a b k) (l : List (B2.Mono × List Label)) :
    stateOp (model q).loc (idem a b k 0 0) (B2.Mono.vec q l) =
      (k * (a * b)) • B2.Mono.vec q (combine expansionList l) := by
  induction l with
  | nil => simp [combine]
  | cons r l ih =>
    rw [vec_combine, List.map_cons, List.sum_cons, ← vec_combine, smul_add, ← ih,
      B2.Mono.vec_cons, map_add, ← Finsupp.smul_single_one, map_smul, stateOp_idem_single h,
      smul_comm]

/-- The idempotent fixes the highest weight vector of the module. -/
theorem stateOp_idem_highest (h : Inverses q a b k) :
    stateOp (model q).loc (idem a b k 0 0) (B2.Mono.vec q (doubleList 0)) =
      B2.Mono.vec q (doubleList 0) := by
  have hv := B2.Mono.vec_eq_zero q (qInt_two_ne_zero q) expansionList_highest
  have h2 : qInt q 2 ^ 2 = power q 2 + 2 + power q (-2) := by
    rw [qInt_two_eq, add_sq, show power q 2 = (q : K) ^ 2 by simp [power]]
    simp [power]
  have hp : ∀ n : ℤ, B2.Mono.eval q ⟨1, n, 2⟩ = power q n * qInt q 2 ^ 2 := fun n => by
    simp [B2.Mono.eval_mk]
  have hn : ∀ n : ℤ, B2.Mono.eval q ⟨-1, n, 2⟩ = -(power q n * qInt q 2 ^ 2) := fun n => by
    simp [B2.Mono.eval_mk]
  rw [B2.Mono.vec_append, vec_combine q doubleList] at hv
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hp, hn, h2] at hv
  rw [stateOp_idem h, eq_neg_of_add_eq_zero_left hv]
  have e := power_two_mul_neg_two q
  obtain ⟨h4, h6, -, -, -, -, h4', h6', -⟩ := power_eqs q
  have ha := h.left
  have hb := h.right
  have hk := h.norm
  have h0 : power q 0 = 1 := by simp [power]
  simp only [h4, h6, h4', h6', h0] at ha hb hk ⊢
  generalize power q 2 = x at *
  generalize power q (-2) = y at *
  match_scalars
  grind

/-- The fourteen-dimensional module is the direct summand of the idempotent. -/
theorem exists_double_summand (h : Inverses q a b k) :
    ∃ (ι : G2Fundamental.V₂ q ⟶ tensorWord (realization q).obj (strands 2))
      (π : tensorWord (realization q).obj (strands 2) ⟶ G2Fundamental.V₂ q),
      ι ≫ π = 𝟙 _ ∧ (realization q).Realizes (idem a b k 0 0) (π ≫ ι) := by
  obtain ⟨ι, hι⟩ := exists_doubleIncl q
  let c := (realization q).wordCoord (strands 2)
  have hc : Function.Injective c := (realization q).wordCoord_injective _
  obtain ⟨φ, hφ⟩ : ∃ φ : tensorWord (realization q).obj (strands 2) ⟶
      tensorWord (realization q).obj (strands 2),
      ∀ w, c (φ.1 w) = stateOp (model q).loc (idem a b k 0 0) (c w) :=
    StrandRealization.exists_realizes (R := realization q) (exists_realizes_piece q)
      (idem_mem a b k 0 0)
  have hvec : ∀ t, doubleCoord q (Pi.single t 1) = B2.Mono.vec q (doubleList t) := fun t =>
    (Fintype.linearCombination_apply_single ..).trans (one_smul _ _)
  have hfix : ι ≫ φ = ι := G2Fundamental.hom_ext q <| hc <| (hφ _).trans <| by
    have h0 := (hι (Pi.single 0 1 : Fin 14 → K)).trans (hvec 0)
    exact (congrArg _ h0).trans ((stateOp_idem_highest h).trans h0.symm)
  let U : Submodule K (List Label →₀ K) := ((LinearMap.range ι.1).comap φ.1).map c
  have hU : ∀ i j : Label, Finsupp.single [i, j] 1 ∈ U := by
    refine single_mem_of_extreme q U ?_ ?_
    · rintro g _ ⟨w, ⟨a, ha⟩, rfl⟩
      refine ⟨(tensorWord (realization q).obj (strands 2)).ρ (g.elt q) w,
        ⟨(G2Fundamental.V₂ q).ρ (g.elt q) a, ?_⟩, wordCoord_rho q _ g _ w⟩
      exact (LinearMap.congr_fun (ι.2 _) a).trans ((congrArg _ ha).trans
        (LinearMap.congr_fun (φ.2 _) w).symm)
    · obtain ⟨w, hw⟩ : Finsupp.single [0, 6] 1 ∈ LinearMap.range c :=
        (realization q).range_wordCoord (strands 2) ▸
          Finsupp.single_mem_supported K 1 ((mem_states_iff q).2 rfl)
      have hv := B2.Mono.vec_eq_zero q (qInt_two_ne_zero q) expansionList_extreme
      rw [B2.Mono.vec_append] at hv
      have hr : ∀ l, B2.Mono.vec q (combine doubleList l) ∈ LinearMap.range (doubleCoord q) := by
        intro l
        rw [vec_combine]
        refine list_sum_mem fun x hx => ?_
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
        exact Submodule.smul_mem _ _ ⟨_, hvec r.2⟩
      obtain ⟨x, hx⟩ : c (φ.1 w) ∈ LinearMap.range (doubleCoord q) := by
        rw [hφ, hw, stateOp_idem_single h, eq_neg_of_add_eq_zero_left hv]
        exact Submodule.smul_mem _ _ (neg_mem (hr _))
      exact ⟨w, ⟨x, hc ((hι x).trans hx)⟩, hw⟩
  have hrange : ∀ w, φ.1 w ∈ LinearMap.range ι.1 := fun w => by
    have hw : c w ∈ U := by
      refine (?_ : Finsupp.supported K K ((model q).states (strands 2)) ≤ U)
        ((realization q).wordCoord_mem _ w)
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 ((mem_states_iff q).1 hs)
      exact hU i j
    obtain ⟨w', hw', e⟩ := hw
    exact hc e ▸ hw'
  have hι' : Function.Injective ι.1 := fun a b hab => doubleCoord_injective q
    ((hι a).symm.trans ((congrArg c hab).trans (hι b)))
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective ι.1 (LinearMap.ker_eq_bot.2 hι')
  have hπ : ∀ w, ι.1 (p (φ.1 w)) = φ.1 w := fun w => by
    obtain ⟨a, ha⟩ := hrange w
    rw [← ha]
    exact congrArg ι.1 (LinearMap.congr_fun hp a)
  refine ⟨ι, ⟨p ∘ₗ φ.1, Hopf.FDRep.mem_intertwiners fun u => LinearMap.ext fun w => hι' ?_⟩,
    Hopf.FDRep.hom_ext (LinearMap.ext fun a => ?_), fun w => (congrArg c (hπ w)).trans (hφ w)⟩
  · refine (hπ _).trans ((LinearMap.congr_fun (φ.2 u) w).trans ?_)
    exact (congrArg _ (hπ w)).symm.trans (LinearMap.congr_fun (ι.2 u) _).symm
  · exact (congrArg p (DFunLike.congr_fun (congrArg Subtype.val hfix) a)).trans
      (LinearMap.congr_fun hp a)

end

end FurtherNotions.G2Spider
