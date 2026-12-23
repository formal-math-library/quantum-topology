/-
The weight and the holonomy under changes of configurations.
-/
import Canon.Lemmas.Jacobi.Strands.Holonomy
import Canon.Lemmas.Jacobi.Strands.Symmetry.SlopeMap

/-!
# Weights under changes of configurations

A change of the configurations of two diagrams on moving lines that keeps the order of the legs
multiplies the weight by a sign and acts on the parameter affinely.  So the iterated integrals of
the weights of two families correspond, and an algebra map that matches the classes carries one
holonomy to the other.

## Main results

* `Jacobi.Strands.indicator_weightDensity_map`
* `Jacobi.Strands.iterated_map`
* `Jacobi.Strands.map_holonomyTerm`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open SlopeSystem (Generic SlopeMap sign_mul_eq)

variable {t s n n' : ℕ} {p v : Feet n} {col : Fin s → Fin n} {root : Fin s}
  {D : Diagram (Fin t) (Fin s)} {p' v' : Feet n'} {col' : Fin s → Fin n'} {root' : Fin s}
  {D' : Diagram (Fin t) (Fin s)}

theorem prod_den_inv_pos {x : Coord t s} (hx : (system p v col root D).Regular x) :
    0 < ∏ h, ((system p v col root D).den h x)⁻¹ := by
  have hT := Invariance.isEdgeDirection_edgeTails D
  rw [prod_eq_prod_tails D.pair_pair hT fun h => ((system p v col root D).den h x)⁻¹]
  refine Finset.prod_pos fun h hh => ?_
  have e : (system p v col root D).den (D.pair h) x = (system p v col root D).den h x := by
    simp [system, tailOf_tail D hh]
  rw [e]
  exact mul_self_pos.2 (inv_ne_zero (hx h))

/-- The order of the legs on each line. -/
def Ordered (col : Fin s → Fin n) (root : Fin s) (x : Coord t s) : Prop :=
  ∀ l l', col l = col l' → l < l' → height root l x < height root l' x

theorem mem_admissibleSlopes_univ {u : Coord t s} :
    u ∈ admissibleSlopes p v col root D univ ↔ (system p v col root D).Generic u ∧
      Ordered col root ((system p v col root D).solve u) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, trivial, h.2⟩⟩

/-- The product of the signs of the vertical differences of the edges. -/
def denSignProduct (p v : Feet n) (col : Fin s → Fin n) (root : Fin s) (D : Diagram (Fin t) (Fin s))
    (x : Coord t s) : ℝ :=
  ∏ h ∈ D.edgeTails, Real.sign ((system p v col root D).den h x)

/-- The density of the slopes. -/
def tailSlopeProduct (D : Diagram (Fin t) (Fin s)) (u : Coord t s) : ℝ :=
  ∏ h ∈ D.edgeTails, hemisphereDensity (u h) (u (D.pair h))

/-- **The weight under a change of configurations.** -/
theorem indicator_weightDensity_map
    (M : SlopeMap (system p v col root D) (system p' v' col' root' D')) {κ : ℝ}
    (hden : ∀ x, (system p v col root D).Regular x →
      denSignProduct p' v' col' root' D' (M.map x) = κ * denSignProduct p v col root D x)
    (hρ : ∀ u, tailSlopeProduct D' (M.slopeMap u) = tailSlopeProduct D u)
    (hord : ∀ x, (system p v col root D).Regular x →
      (Ordered col' root' (M.map x) ↔ Ordered col root x)) (u : Coord t s) :
    (admissibleSlopes p' v' col' root' D' univ).indicator (weightDensity p' v' col' root' D')
        (M.slopeMap u) =
      Real.sign M.detMap * Real.sign M.detSlope * κ *
        (admissibleSlopes p v col root D univ).indicator (weightDensity p v col root D) u := by
  have hiff : M.slopeMap u ∈ admissibleSlopes p' v' col' root' D' univ ↔
      u ∈ admissibleSlopes p v col root D univ := by
    rw [mem_admissibleSlopes_univ, mem_admissibleSlopes_univ]
    constructor
    · rintro ⟨hg, ho⟩
      obtain ⟨hg', -⟩ := M.symm.generic hg
      simp only [SlopeMap.symm, LinearEquiv.symm_apply_apply] at hg'
      rw [M.solve_eq hg'] at ho
      exact ⟨hg', (hord _ hg'.2).1 ho⟩
    · rintro ⟨hg, ho⟩
      refine ⟨(M.generic hg).1, ?_⟩
      rw [M.solve_eq hg]
      exact (hord _ hg.2).2 ho
  by_cases hu : u ∈ admissibleSlopes p v col root D univ
  · obtain ⟨hg, -⟩ := mem_admissibleSlopes_univ.1 hu
    rw [indicator_of_mem hu, indicator_of_mem (hiff.2 hu), weightDensity, weightDensity,
      M.sign_det (fun _ => prod_den_inv_pos) (fun _ => prod_den_inv_pos) hg, M.solve_eq hg]
    have h1 := hden _ hg.2
    have h2 := hρ u
    simp only [denSignProduct, tailSlopeProduct] at h1 h2
    rw [h1, h2]
    ring
  · rw [indicator_of_notMem hu, indicator_of_notMem fun h => hu (hiff.1 h), mul_zero]

/-- **Iterated integrals of corresponding families.** -/
theorem iterated_map {ι ι' : Type*} {X : ι → Type*} {X' : ι' → Type*} [∀ i, MeasureSpace (X i)]
    [∀ i, MeasureSpace (X' i)] {g π : ∀ i, X i → ℝ} {g' π' : ∀ i, X' i → ℝ}
    (h : IsDensityFamily g π) (h' : IsDensityFamily g' π') (f : ι → ι')
    (e : ∀ i, X i ≃ᵐ X' (f i)) (he : ∀ i, MeasurePreserving (e i) volume volume) (c : ι → ℝ)
    (hg : ∀ i x, g' (f i) (e i x) = c i * g i x) {d c₀ : ℝ} (hd : 0 < d)
    (hπ : ∀ i x, g i x ≠ 0 → π' (f i) (e i x) = d * π i x + c₀) (L : List ι) (a b : ℝ) :
    iterated g' π' (L.map f) (d * a + c₀) (d * b + c₀) =
      (L.map c).prod * iterated g π L a b := by
  induction L generalizing a with
  | nil => simp [iterated]
  | cons i L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, iterated_cons_eq_indicator h',
      iterated_cons_eq_indicator h, ← (he i).integral_comp' _, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : g i x = 0
    · simp [Set.indicator_apply, hg, hx]
    · have hm : π' (f i) (e i x) ∈ Ioo (d * a + c₀) (d * b + c₀) ↔ π i x ∈ Ioo a b := by
        rw [hπ i x hx]
        simp only [mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
      dsimp only
      by_cases hI : π i x ∈ Ioo a b
      · rw [indicator_of_mem (show x ∈ {x | π i x ∈ Ioo a b} from hI),
          indicator_of_mem (show e i x ∈ {y | π' (f i) y ∈ Ioo _ _} from hm.2 hI), hg, hπ i x hx, ih]
        ring
      · rw [indicator_of_notMem (fun h => hI h : x ∉ {x | π i x ∈ Ioo a b}),
          indicator_of_notMem (fun h => hI (hm.1 h) : e i x ∉ {y | π' (f i) y ∈ Ioo _ _}), mul_zero]

/-- The volume as a change of variables along a change of configurations. -/
def slopeEquiv (M : SlopeMap (system p v col root D) (system p' v' col' root' D')) :
    Coord t s ≃ᵐ Coord t s :=
  M.slopeMap.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

/-- **An algebra map that matches the classes carries the holonomy to the holonomy.** -/
theorem map_holonomyTerm {q w : Feet n'} (f : Piece n' → Piece n) (hf : Function.Injective f)
    (hdeg : ∀ P, (f P).degree = P.degree) (c : Piece n' → ℝ)
    (φ : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₐ[ℝ]
      TangleSpace ℝ (fun _ : Fin n' => SiteKind.interval))
    (hrange : ∀ P, P ∉ range f → φ P.value = 0) (hval : ∀ P, φ (f P).value = c P • P.value)
    {a b a' b' : ℝ}
    (hit : ∀ L : List (Piece n'), (L.map c).prod *
        iterated (pieceDensity p v) (pieceParameter p v) (L.map f) a b =
      iterated (pieceDensity q w) (pieceParameter q w) L a' b') (d : ℕ) :
    φ (holonomyTerm p v d a b) = holonomyTerm q w d a' b' := by
  have hlist : ∀ L : List (Piece n'), φ ((L.map f).map Piece.value).prod =
      (L.map c).prod • (L.map Piece.value).prod := fun L => by
    induction L with
    | nil => simp
    | cons P L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, hval, smul_mul_smul_comm]
  have hsum : ∀ L : List (Piece n'), ((L.map f).map Piece.degree).sum =
      (L.map Piece.degree).sum := fun L => by
    rw [List.map_map]; congr 1; exact List.map_congr_left fun P _ => hdeg P
  rw [holonomyTerm, holonomyTerm, map_sum]
  simp only [map_smul]
  rw [← Finset.sum_subset (s₁ := (finite_pieceLists (n := n') d).toFinset.image (List.map f))]
  · rw [Finset.sum_image fun L _ L' _ h => List.map_injective_iff.2 hf h]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [hlist, smul_smul, mul_comm, hit]
  · intro L hL
    obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 hL
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hL' ⊢
    rw [hsum, hL']
  · intro L hL hnot
    have h : ∃ P ∈ L, P ∉ range f := by
      by_contra hall
      push Not at hall
      obtain ⟨L', rfl⟩ : L ∈ range (List.map f) := by rw [range_list_map]; exact hall
      refine hnot (Finset.mem_image.2 ⟨L', ?_, rfl⟩)
      rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hL ⊢
      rw [← hL, hsum]
    obtain ⟨P, hP, hPr⟩ := h
    rw [map_list_prod, List.map_map]
    exact smul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.2 ⟨P, hP, hrange P hPr⟩))

end Jacobi.Strands

end
