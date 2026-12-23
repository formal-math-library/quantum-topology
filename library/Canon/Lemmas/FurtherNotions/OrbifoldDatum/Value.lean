import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Exponents
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Systems

/-!
# The state of a system of colours

A system of colours has a state on each end of a decorated bordism.  The state sum of a bordism that
is the product of both its ends with an interval takes the one to the other.

## Main definitions

* `FurtherNotions.OrbifoldDatum.colourState`.

## Main results

* `FurtherNotions.OrbifoldDatum.stateSumMap_colourState`.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory

noncomputable section

universe u v₁ u₁

namespace FurtherNotions.OrbifoldDatum

open Diagonal

variable {k : Type u} [Field k]

section Ends

variable {K : StratifiedComplex (trivialRTLabel k) 0} {O : StratifiedComplex (trivialRTLabel k) 1}
  {f : ℕ → ℕ} {κ : ℤˣ} (hcone : ∀ v ∈ O.vertices, EquivalentRel (O.link v).faces
    (K.link (f v), f) (O.endCone v κ, (· + 1)))

include hcone

/-- A line leaves through the positive points of an outgoing end and enters through the positive
points of an incoming end. -/
theorem isHead_iff_of_end {a : ℕ} {l : LineMultimodule k} (ha : O.label {a} = some ⟨1, l⟩)
    {e : LineCell K} (he : f a ∈ e.cell) : GraphChoices.IsHead e (f a) ↔ O.orient {a} = κ := by
  obtain ⟨(Φ : (K.link (f a)).Iso (O.endCone a κ)), -⟩ := hcone a (mem_faces.2 (by rw [ha]; rfl))
  obtain ⟨b, hb⟩ : ∃ b, e.cell.erase (f a) = {b} :=
    card_eq_one.1 (by rw [card_erase_of_mem he, show e.cell.card = 2 from e.card_eq])
  have hins : e.cell = {f a, b} := by rw [← hb, insert_erase he]
  have hba : b ≠ f a := ne_of_mem_erase (hb ▸ mem_singleton_self b)
  have hbf : {b} ∈ (K.link (f a)).faces := mem_faces_link.2
    ⟨by simpa using hba.symm, singleton_nonempty b, hins ▸ e.mem_faces⟩
  have hl : (K.link (f a)).label {b} = some ⟨1, l⟩ := by
    rw [label_link_of_mem hbf, ← hins, ← label_eq_of_end hcone ha e he]
    exact e.label_eq
  obtain ⟨φ, hφ, -, -, ho⟩ := Φ.exists_point_map (x := ⟨1, l⟩) rfl
  have h0 : φ b = 0 := by
    by_contra hne
    have h := hφ b hl
    have hf : {φ b} ∈ (O.endCone a κ).faces := mem_faces.2 (by rw [h]; rfl)
    rw [label_endCone hf] at h
    have hc := O.card_le h
    rw [card_insert_of_notMem (mem_faces_endCone.1 hf).2.1,
      erase_eq_of_notMem (by simpa using Ne.symm hne), image_singleton, card_singleton] at hc
    simp at hc
  have h := ho b hl
  have h1 : (O.endCone a κ).orient {0} = κ * O.orient {a} := by
    simp [endCone, topOrient, ha, shuffleSign]
  rw [h0, h1, orient_link ⟨_, hl, rfl⟩, ← hins, shuffleSign_singleton_right,
    filter_singleton] at h
  have hle : (∀ w ∈ e.cell, w ≤ f a) ↔ b < f a := by
    rw [hins]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and]
    exact ⟨fun h => lt_of_le_of_ne h hba, le_of_lt⟩
  rw [GraphChoices.IsHead, and_iff_right he, hle]
  have hm : O.orient {a} = κ ↔ κ * O.orient {a} = 1 := by
    rw [mul_eq_one_iff_eq_inv', Int.units_inv_eq_self]
  rcases lt_or_gt_of_ne hba with hlt | hlt
  · rw [hm, h, if_neg hlt.not_gt, card_empty, pow_zero, mul_one, iff_true_left hlt]
  · rw [hm, h, if_pos hlt, card_singleton, pow_one, mul_neg_one, iff_false_left hlt.not_gt,
      ← ne_eq, Int.units_ne_iff_eq_neg, neg_eq_iff_eq_neg]

/-- The edges of an end are those of triangles at it. -/
theorem bijective_endFlag : Function.Bijective fun q : EndFlag K f O => q.1.1 := by
  refine ⟨fun ⟨⟨s, t⟩, h⟩ ⟨⟨s', t'⟩, h'⟩ hs => ?_, fun s => ?_⟩
  · obtain rfl : s = s' := hs
    obtain rfl := (existsUnique_surfaceCell_of_end hcone s).unique h h'
    rfl
  · obtain ⟨t, ht, -⟩ := existsUnique_surfaceCell_of_end hcone s
    exact ⟨⟨(s, t), ht⟩, rfl⟩

end Ends

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C] {n : ℕ}
  {S : Fin n → C} {ψ : Fin n → kˣ} {φ : kˣ}

variable (ψ φ) in
open Classical in
/-- The state with the colours `F` of edges in arcs and `G` of points, in coordinates. -/
def colourState {O : StratifiedComplex (trivialRTLabel k) 1} (F : SurfaceCell O → Fin n)
    (G : LineCell O → TriangleColour k S) (a : ObjectColouring O) : k :=
  (∏ᶠ t, flagCoord n (a.1 t) (F t)) * ∏ᶠ p : LineCell O,
    if O.orient p.cell = 1 then lineCoord ψ φ S (a.2 p) (G p) else lineVec ψ φ S (a.2 p) (G p)

section Contraction

variable {K : StratifiedComplex (trivialRTLabel k) 0} {M N : StratifiedComplex (trivialRTLabel k) 1}
  {fi fo : ℕ → ℕ} {c : GraphChoices K}

open Classical in
/-- Dual vectors at the places `Q` over the places `P` of an end cancel. -/
theorem sum_finprod_mul_eq {P Q : Type*} [Fintype P] {π : Q → P} (hπ : Function.Bijective π)
    {r : P → ℕ} (v : Q → ℕ → k) (w : P → ℕ → k) (p : Q → Prop)
    [DecidablePred p] (h : ∀ q, ∑ i : Fin (r (π q)), v q i * w (π q) i = if p q then 1 else 0) :
    ∑ x : ∀ p, Fin (r p), (∏ᶠ q, v q (x (π q))) * ∏ᶠ p, w p (x p) = if ∀ q, p q then 1 else 0 := by
  let e := Equiv.ofBijective π hπ
  have := Fintype.ofEquiv P e.symm
  have h1 (x : ∀ p, Fin (r p)) : ∏ q, v q (x (π q)) = ∏ p, v (e.symm p) (x p) :=
    Fintype.prod_equiv e _ _ fun q => by rw [e.symm_apply_apply]; rfl
  simp only [finprod_eq_prod_of_fintype, h1, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun p (i : Fin (r p)) => v (e.symm p) i * w p i,
    ← Fintype.prod_equiv e (fun q => if p q then 1 else 0) _ fun q => by
      rw [e.symm_apply_apply]; exact (h q).symm, prod_ite_zero, prod_const_one]
  by_cases hp : ∀ q, p q
  · rw [if_pos hp, if_pos fun q _ => hp q]
  · rw [if_neg hp, if_neg fun h => hp fun q => h q (mem_univ q)]

open Classical in
/-- The state of colours at the incoming end evaluates the colours of the triangles there. -/
theorem sum_flagVec_mul_eq (hq : Function.Bijective fun q : EndFlag K fi M => q.1.1)
    (hσ : ∀ s : SurfaceCell M, s.label.rank = (functionAlgebra k n).rank)
    [Fintype (SurfaceCell M)] (κ : SurfaceCell K → Fin n) (F' : SurfaceCell M → Fin n) :
    ∑ x : ∀ s : SurfaceCell M, Fin s.label.rank,
      (∏ᶠ q : EndFlag K fi M, flagVec n (x q.1.1) (κ q.1.2)) * ∏ᶠ s, flagCoord n (x s) (F' s) =
      if ∀ q : EndFlag K fi M, κ q.1.2 = F' q.1.1 then (1 : k) else 0 :=
  sum_finprod_mul_eq hq (fun q i => flagVec n i (κ q.1.2)) (fun s i => flagCoord n i (F' s)) _
    fun q => sum_flagVec_mul_flagCoord (hσ q.1.1) _ _

open Classical in
/-- The state of colours at the incoming end evaluates the colours of the edges of lines there. -/
theorem sum_edgeKernel_mul_eq (hq : Function.Bijective fun q : EndIncidence K fi M => q.1.1)
    (hl : ∀ p : LineCell M, p.label = sphericalLine S ψ φ)
    (hhead : ∀ q : EndIncidence K fi M,
      GraphChoices.IsHead q.1.2.1 q.1.2.2.1 ↔ M.orient q.1.1.cell = -1)
    [Fintype (LineCell M)] (ξ : LineCell K → TriangleColour k S)
    (G' : LineCell M → TriangleColour k S) :
    ∑ x : ∀ p : LineCell M, Fin p.label.rank,
      (∏ᶠ q : EndIncidence K fi M, edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (x q.1.1) (ξ q.1.2.1)) *
        (∏ᶠ p : LineCell M, if M.orient p.cell = 1 then lineCoord ψ φ S (x p) (G' p)
          else lineVec ψ φ S (x p) (G' p)) =
      if ∀ q : EndIncidence K fi M, ξ q.1.2.1 = G' q.1.1 then (1 : k) else 0 := by
  refine sum_finprod_mul_eq hq
    (fun q i => edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 i (ξ q.1.2.1))
    (fun p i => if M.orient p.cell = 1 then lineCoord ψ φ S i (G' p) else lineVec ψ φ S i (G' p)) _
    fun q => ?_
  rcases Int.units_eq_one_or (M.orient q.1.1.cell) with ho | ho
  · have h : ¬ GraphChoices.IsHead q.1.2.1 q.1.2.2.1 := fun h =>
      absurd (ho.symm.trans ((hhead q).1 h)) (by decide)
    simp only [edgeKernel, if_neg h, if_pos ho]
    exact sum_lineVec_mul_lineCoord S (hl q.1.1) _ _
  · have h : ¬ M.orient q.1.1.cell = 1 := fun h => absurd (ho.symm.trans h) (by decide)
    simp only [edgeKernel, if_pos ((hhead q).2 ho), if_neg h, mul_comm (lineCoord ψ φ S _ _)]
    exact (sum_lineVec_mul_lineCoord S (hl q.1.1) _ _).trans (if_congr eq_comm rfl rfl)

open Classical in
/-- The summand of colours `κ` and `ξ` in the state sum, on the state of colours `F'` and `G'`. -/
theorem sum_weights_eq (h : IsDiagonal S ψ φ K c M N fi fo) [IsEmpty (PointVertex K)]
    (hq : Function.Bijective fun q : EndFlag K fi M => q.1.1)
    (hσ : ∀ s : SurfaceCell M, s.label.rank = (functionAlgebra k n).rank)
    (hq' : Function.Bijective fun q : EndIncidence K fi M => q.1.1)
    (hhead : ∀ q : EndIncidence K fi M,
      GraphChoices.IsHead q.1.2.1 q.1.2.2.1 ↔ M.orient q.1.1.cell = -1)
    (V : PointVertex K → (Fin 4 → TriangleColour k S) → k)
    (E : ∀ z : PointVertex K, Fin 4 ≃ {e : LineCell K // z.1.1 ∈ e.cell})
    [inst : Fintype (ObjectColouring M)] (y : ObjectColouring N) (κ : SurfaceCell K → Fin n)
    (ξ : LineCell K → TriangleColour k S) (F' : SurfaceCell M → Fin n)
    (G' : LineCell M → TriangleColour k S) :
    ∑ x : ObjectColouring M, flagWeight h x y κ ξ *
        siteWeight (S := S) (ψ := ψ) (φ := φ) fi fo V E x y ξ * colourState ψ φ F' G' x =
      ((∏ᶠ t : SurfaceCell K, ((ψ (κ t) ^ c.triangleExponent M N fi fo t : kˣ) : k)) *
          (∏ᶠ q : InteriorPair K, if κ q.1.1 = κ q.1.2.1 then
            ((ψ (κ q.1.1) ^ (-simplexWeight M N fi fo q.1.2.2) : kˣ) : k) else 0) *
          (∏ᶠ e : LineCell K, if ∀ t, κ t.1 = sheetColour h e (ξ e) t then (1 : k) else 0) *
          ((∏ᶠ q : EndFlag K fi M, ((ψ (κ q.1.2) ^ (-1 : ℤ) : kˣ) : k)) * ∏ᶠ q : EndFlag K fo N,
            ((ψ (κ q.1.2) ^ (-1 : ℤ) : kˣ) : k) * flagCoord n (y.1 q.1.1) (κ q.1.2))) *
        ((∏ᶠ z : GraphChoices.LineVertex K M N fi fo,
            if ∀ e e' : LineCell K, z.1.1 ∈ e.cell → z.1.1 ∈ e'.cell → ξ e = ξ e' then (1 : k)
              else 0) * ∏ᶠ q : EndIncidence K fo N,
            edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (y.2 q.1.1) (ξ q.1.2.1)) *
        ((if ∀ q : EndFlag K fi M, κ q.1.2 = F' q.1.1 then 1 else 0) *
          if ∀ q : EndIncidence K fi M, ξ q.1.2.1 = G' q.1.1 then 1 else 0) := by
  have := Fintype.ofFinite (SurfaceCell M)
  have := Fintype.ofFinite (LineCell M)
  obtain rfl : instFintypeProd _ _ = inst := Subsingleton.elim _ _
  refine Eq.trans ?_ (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·)
    (sum_flagVec_mul_eq (k := k) hq hσ κ F') (sum_edgeKernel_mul_eq hq' h.label_in hhead ξ G')))
  have := Fintype.ofFinite (EndFlag K fi M)
  have := Fintype.ofFinite (EndIncidence K fi M)
  have := Fintype.ofFinite (EndFlag K fo N)
  have := Fintype.ofFinite (EndIncidence K fo N)
  rw [Fintype.sum_mul_sum, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x' _ => ?_
  simp only [flagWeight, siteWeight, colourState, finprod_of_isEmpty, mul_one,
    finprod_eq_prod_of_fintype, prod_mul_distrib]
  ring

/-- **The state sum evaluates a state of colours** if there is one way to continue them. -/
theorem finsum_stateSum_mul_colourState (h : IsDiagonal S ψ φ K c M N fi fo)
    [IsEmpty (PointVertex K)] (hreg : c.regionWeight M N fi fo = 1)
    (hσ : ∀ s : SurfaceCell M, s.label.rank = (functionAlgebra k n).rank)
    (hi : Function.Bijective fun q : EndFlag K fi M => q.1.1)
    (hi' : Function.Bijective fun q : EndIncidence K fi M => q.1.1)
    (hin : ∀ q : EndIncidence K fi M,
      GraphChoices.IsHead q.1.2.1 q.1.2.2.1 ↔ M.orient q.1.1.cell = -1)
    (ho : Function.Bijective fun q : EndFlag K fo N => q.1.1)
    (ho' : Function.Bijective fun q : EndIncidence K fo N => q.1.1)
    (hout : ∀ q : EndIncidence K fo N,
      GraphChoices.IsHead q.1.2.1 q.1.2.2.1 ↔ N.orient q.1.1.cell = 1)
    {κ : SurfaceCell K → Fin n} {ξ : LineCell K → TriangleColour k S}
    {F : SurfaceCell M → Fin n} {G : LineCell M → TriangleColour k S} {F' : SurfaceCell N → Fin n}
    {G' : LineCell N → TriangleColour k S}
    (hF : ∀ q : EndFlag K fi M, κ q.1.2 = F q.1.1)
    (hG : ∀ q : EndIncidence K fi M, ξ q.1.2.1 = G q.1.1)
    (hF' : ∀ q : EndFlag K fo N, κ q.1.2 = F' q.1.1)
    (hG' : ∀ q : EndIncidence K fo N, ξ q.1.2.1 = G' q.1.1)
    (hpair : ∀ q : InteriorPair K, κ q.1.1 = κ q.1.2.1)
    (hline : ∀ (z : GraphChoices.LineVertex K M N fi fo) (e e' : LineCell K), z.1.1 ∈ e.cell →
      z.1.1 ∈ e'.cell → ξ e = ξ e')
    (hsheet : ∀ e t, κ t.1 = sheetColour h e (ξ e) t)
    (hexp : (∏ᶠ t, ψ (κ t) ^ c.triangleExponent M N fi fo t) *
      (∏ᶠ q : InteriorPair K, ψ (κ q.1.1) ^ (-simplexWeight M N fi fo q.1.2.2)) *
      ((∏ᶠ q : EndFlag K fi M, ψ (κ q.1.2) ^ (-1 : ℤ)) *
        ∏ᶠ q : EndFlag K fo N, ψ (κ q.1.2) ^ (-1 : ℤ)) = 1)
    (huniq : ∀ (κ' : SurfaceCell K → Fin n) (ξ' : LineCell K → TriangleColour k S),
      (∀ q : InteriorPair K, κ' q.1.1 = κ' q.1.2.1) →
      (∀ (z : GraphChoices.LineVertex K M N fi fo) (e e' : LineCell K), z.1.1 ∈ e.cell →
        z.1.1 ∈ e'.cell → ξ' e = ξ' e') →
      (∀ q : EndFlag K fi M, κ' q.1.2 = F q.1.1) →
      (∀ q : EndIncidence K fi M, ξ' q.1.2.1 = G q.1.1) → κ' = κ ∧ ξ' = ξ)
    (y : ObjectColouring N) :
    ∑ᶠ x, c.stateSum fi fo x y * colourState ψ φ F G x = colourState ψ φ F' G' y := by
  classical
  have := Fintype.ofFinite (SurfaceCell K)
  have := Fintype.ofFinite (LineCell K)
  have := Fintype.ofFinite (ObjectColouring M)
  rw [finsum_eq_sum_of_fintype]
  have hsum x := stateSum_eq_sum_colours h x y (fun z => isEmptyElim z) (fun z => isEmptyElim z)
    fun x z => isEmptyElim z
  simp only [hsum, hreg, one_mul, sum_mul]
  rw [sum_comm, sum_congr rfl fun κ _ => sum_comm]
  simp only [sum_weights_eq h hi hσ hi' hin]
  have hite {ι : Type _} [Finite ι] {p : ι → Prop} {_ : DecidablePred p} {g : ι → k}
      (hne : ∏ᶠ i, (if p i then g i else 0) ≠ 0) (i : ι) : p i := by
    have := Fintype.ofFinite ι
    rw [finprod_eq_prod_of_fintype, prod_ne_zero_iff] at hne
    exact (ite_ne_right_iff.1 (hne i (mem_univ i))).1
  rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (κ, ξ)]
  swap
  · rintro ⟨κ', ξ'⟩ hne
    by_contra hk
    have hl := left_ne_zero_of_mul hk
    have hr := right_ne_zero_of_mul hk
    obtain ⟨rfl, rfl⟩ := huniq κ' ξ' (hite (right_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul hl)))))
      (hite (left_ne_zero_of_mul (right_ne_zero_of_mul hl)))
      (ite_ne_right_iff.1 (left_ne_zero_of_mul hr)).1
      (ite_ne_right_iff.1 (right_ne_zero_of_mul hr)).1
    exact hne rfl
  dsimp only
  have hlines (z : GraphChoices.LineVertex K M N fi fo) : (∀ e e' : LineCell K, z.1.1 ∈ e.cell →
      z.1.1 ∈ e'.cell → ξ e = ξ e') = True := eq_true (hline z)
  have hsheets (e : LineCell K) : (∀ t : {t : SurfaceCell K // e.cell ⊆ t.cell},
      κ t.1 = sheetColour h e (ξ e) t) = True := eq_true (hsheet e)
  have hpairs (q : InteriorPair K) : (κ q.1.1 = κ q.1.2.1) = True := eq_true (hpair q)
  have hflag : ∏ᶠ q : EndFlag K fo N, flagCoord (k := k) n (y.1 q.1.1) (κ q.1.2) =
      ∏ᶠ t, flagCoord n (y.1 t) (F' t) :=
    finprod_eq_of_bijective _ ho fun q => by rw [hF']
  have hkernel : ∏ᶠ q : EndIncidence K fo N, edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (y.2 q.1.1)
      (ξ q.1.2.1) = ∏ᶠ p : LineCell N, if N.orient p.cell = 1 then lineCoord ψ φ S (y.2 p) (G' p)
        else lineVec ψ φ S (y.2 p) (G' p) :=
    finprod_eq_of_bijective _ ho' fun q => by
      rw [hG', edgeKernel]
      exact if_congr (hout q) rfl rfl
  simp only [hlines, hsheets, hpairs, eq_true hF, eq_true hG, if_true, finprod_one, mul_one,
    one_mul]
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), hflag, hkernel]
  have := Fintype.ofFinite (InteriorPair K)
  have := Fintype.ofFinite (EndFlag K fi M)
  have := Fintype.ofFinite (EndFlag K fo N)
  have hexp := congrArg Units.val hexp
  simp only [finprod_eq_prod_of_fintype, Units.val_mul, Units.coe_prod, Units.val_one] at hexp ⊢
  refine Eq.trans ?_ (one_mul _)
  rw [← hexp, colourState]
  ring

end Contraction

variable {F : Finset ℕ → Fin n} {G : Finset ℕ → TriangleColour k S}
  {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
  (hσ : ∀ t : SurfaceCell W.complex, t.label = sphericalSurface ψ φ)
  (hl : ∀ e : LineCell W.complex, e.label = sphericalLine S ψ φ)
  {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}
  (D : Decoration W.complex W.inMap W.outMap μ ν) (hi : IsCollar W.complex M.complex W.inMap)
  (ho : IsCollar W.complex N.complex W.outMap)

include hW in
/-- The points of an end are the ends of edges of lines there. -/
theorem bijective_endIncidence {O : DefectObj (_root_.trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ}
    (hcone : ∀ v ∈ O.complex.vertices, EquivalentRel (O.complex.link v).faces
      (W.complex.link (f v), f) (O.complex.endCone v κ, (· + 1)))
    (hlab : ∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s)
    (hE : ∀ s ∈ O.complex.faces, s.image f ∈
      (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces) :
    Function.Bijective fun q : EndIncidence W.complex f O.complex => q.1.1 := by
  refine ⟨fun ⟨⟨p, e, v, he⟩, h⟩ ⟨⟨p', e', v', he'⟩, h'⟩ hp => ?_, fun p => ?_⟩
  · obtain rfl : p = p' := hp
    obtain rfl : v = v' := singleton_injective (h.symm.trans h')
    have hv : p.cell.image f = {v} := h
    obtain rfl := lineCell_eq_of_mem_end hW (l := p.label)
      (hv ▸ (hlab _ p.mem_faces).trans p.label_eq) (hv ▸ hE _ p.mem_faces) he he'
    rfl
  · obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by simpa using p.card_eq)
    obtain ⟨e, he⟩ := exists_lineCell_of_lineEnd hcone (ha ▸ p.label_eq)
    exact ⟨⟨(p, ⟨e, f a, he⟩), by rw [ha, image_singleton]⟩, rfl⟩

include hW hσ hl hi ho

/-- **The state sum of a product with an interval** takes the state of a system of colours on one
end to that on the other. -/
theorem stateSumMap_colourState [IsEmpty (PointVertex W.complex)]
    (hFG : IsSystem S ψ φ (TriangleColour.edge S) W.complex D.marking F G) :
    D.stateSumMap (colourState ψ φ (fun s => F (s.cell.image W.inMap))
      fun p => G (p.cell.image W.inMap)) = colourState ψ φ (fun s => F (s.cell.image W.outMap))
        fun p => G (p.cell.image W.outMap) := by
  have hlabel {O : DefectObj (_root_.trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ}
      (hcone : ∀ v ∈ O.complex.vertices, EquivalentRel (O.complex.link v).faces
        (W.complex.link (f v), f) (O.complex.endCone v κ, (· + 1))) (p : LineCell O.complex) :
      p.label = sphericalLine S ψ φ :=
    eq_of_heq (Sigma.ext_iff.1 (Option.some.inj
      (p.label_eq.symm.trans (line_label_of_end hl hcone p)))).2
  have h : IsDiagonal S ψ φ W.complex D.1 M.complex N.complex W.inMap W.outMap :=
    isDiagonal_of_hasFacets hW.hasFacets hW.label_in hW.label_out hW.injOn_in hW.injOn_out
      hW.disjoint_ends D.1 hσ hl (hlabel hW.cone_in) (hlabel hW.cone_out)
      (fun e v hv => D.turn_isSymmetry e v hv) (Prebordism.IsDecorated.isContractedOnce hW D.1)
  have hflag {O : DefectObj (_root_.trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ}
      (hcone : ∀ v ∈ O.complex.vertices, EquivalentRel (O.complex.link v).faces
        (W.complex.link (f v), f) (O.complex.endCone v κ, (· + 1)))
      (hlab : ∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s)
      (q : EndFlag W.complex f O.complex) : F q.1.2.cell = F (q.1.1.cell.image f) :=
    (hFG.surface q.2 ((hlab _ q.1.1.mem_faces).trans (surface_label_of_end hσ hcone q.1.1))
      (hσ q.1.2 ▸ q.1.2.label_eq)).symm
  have hpoint {O : DefectObj (_root_.trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ}
      (hcone : ∀ v ∈ O.complex.vertices, EquivalentRel (O.complex.link v).faces
        (W.complex.link (f v), f) (O.complex.endCone v κ, (· + 1)))
      (hlab : ∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s)
      (q : EndIncidence W.complex f O.complex) : G q.1.2.1.cell = G (q.1.1.cell.image f) ∧
        (GraphChoices.IsHead q.1.2.1 q.1.2.2.1 ↔ O.complex.orient q.1.1.cell = κ) := by
    obtain ⟨⟨p, e, v, he⟩, hv⟩ := q
    obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by simpa using p.card_eq)
    obtain rfl : f a = v := singleton_injective (by rw [← hv, ha, image_singleton])
    have hp := line_label_of_end hl hcone p
    refine ⟨(hFG.line (by rw [ha, image_singleton]; exact singleton_subset_iff.2 he)
      ((hlab _ p.mem_faces).trans hp) (hl e ▸ e.label_eq)).symm, ?_⟩
    rw [ha] at hp
    exact (isHead_iff_of_end hcone hp he).trans (by rw [ha])
  funext y
  refine finsum_stateSum_mul_colourState h
    (regionWeight_eq_one hi ho hW.injOn_in hW.injOn_out hW.disjoint_ends D.1)
    (fun s => rank_eq (ψ := ψ) (φ := φ) ?_) (bijective_endFlag hW.cone_in)
    (bijective_endIncidence hW hW.cone_in hW.label_in fun s hs => .inl ⟨s, hs, rfl⟩)
    (fun q => (hpoint hW.cone_in hW.label_in q).2) (bijective_endFlag hW.cone_out)
    (bijective_endIncidence hW hW.cone_out hW.label_out fun s hs => .inr ⟨s, hs, rfl⟩)
    (fun q => (hpoint hW.cone_out hW.label_out q).2)
    (κ := fun t => F t.cell) (ξ := fun e => G e.cell) (hflag hW.cone_in hW.label_in)
    (fun q => (hpoint hW.cone_in hW.label_in q).1) (hflag hW.cone_out hW.label_out)
    (fun q => (hpoint hW.cone_out hW.label_out q).1) (fun q => ?_) (fun z e e' he he' => ?_)
    (fun e t => ?_) (finprod_surfaceWeights_eq_one hW hi ho hσ hFG.surface ψ D.1 D.anchor_mem)
    (fun κ' ξ' h1 h2 h3 h4 => ⟨funext fun t => ?_, funext fun e => ?_⟩) y
  · exact eq_of_heq (Sigma.ext_iff.1 (Option.some.inj
      (s.label_eq.symm.trans (surface_label_of_end hσ hW.cone_in s)))).2
  · obtain ⟨hc, ht, ht', ⟨σ, hσ'⟩, -⟩ := q.2
    exact hFG.surface.eq_of_joined hW hσ (.single ⟨_, σ, empty_subset _, ht, ht', hc, hσ'⟩)
  · have hz : W.complex.label {z.1.1} = some ⟨1, sphericalLine S ψ φ⟩ := by
      rcases hW.hasFacets.frontier e.label_eq (singleton_subset_iff.2 he) z.2.1 with h | h
      · exact z.2.1.trans (congrArg some (hl e ▸ h))
      · exact absurd h (lt_irrefl _)
    exact (hFG.line (singleton_subset_iff.2 he) hz (hl e ▸ e.label_eq)).symm.trans
      (hFG.line (singleton_subset_iff.2 he') hz (hl e' ▸ e'.label_eq))
  · refine (hFG.apply_eq e t).trans (congrArg (TriangleColour.edge S _) (Fin.ext ?_))
    exact Nat.mod_eq_of_lt (((D.marking e).number t).2.trans_eq
      (congrArg LineMultimodule.size (hl e)))
  · refine surface_apply_eq hW hi hFG.surface (fun t t' ht => ?_) (fun s t ht => h3 ⟨(s, t), ht⟩)
      (hσ t)
    induction ht with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨f, σ, -, hb, hc, hf, hfσ⟩ := hbc
      refine ih.trans ?_
      rcases lt_trichotomy ((b.cell \ f).sum id) ((c.cell \ f).sum id) with h | h | h
      · exact h1 ⟨(b, c, f), hf, hb, hc, ⟨σ, hfσ⟩, h⟩
      · rw [SameStrata.cell_eq_of_sum_sdiff_eq hf hb hc h]
      · exact (h1 ⟨(c, b, f), hf, hc, hb, ⟨σ, hfσ⟩, h⟩).symm
  · refine line_apply_eq hW hi hFG.line (fun v hv hi ho => h2 ⟨(v, _), hv, hi, ho⟩)
      (fun p e hpe => ?_) (hl e)
    obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by simpa using p.card_eq)
    rw [ha, image_singleton, singleton_subset_iff] at hpe
    exact h4 ⟨(p, ⟨e, W.inMap a, hpe⟩), by rw [ha, image_singleton]⟩

end FurtherNotions.OrbifoldDatum
