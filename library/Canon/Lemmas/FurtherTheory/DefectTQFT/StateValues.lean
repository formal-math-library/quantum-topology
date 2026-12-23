import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumPoint
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.PointFaces
import Canon.Lemmas.FurtherTheory.DefectTQFT.LineVectors

/-!
# Values of states on the sphere around a point dual to a tetrahedron

## Main definitions

* `FurtherTheory.StateValues.stateValue`: the number that a state makes of functions at the arcs and
  of covectors and vectors at the points.

## Main results

* `FurtherTheory.StateValues.stateValue_eq`: the value is a sum over the colours of the faces.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum DefectTQFT Ribbonisation
open FurtherTheory.AssociatorBlocks FurtherTheory.PointWeights

universe u u₁ v₁

noncomputable section

namespace FurtherTheory.StateValues

variable {k : Type u} [Field k]

/-- A linear form in terms of coordinates. -/
theorem sum_surfaceCoord_mul (A : SurfaceAlgebra k) (f : Module.Dual k A.carrier) (x : A.carrier) :
    ∑ j : Fin A.rank, A.coord j x * f (A.vec j) = f x := by
  conv_rhs => rw [← A.sum_coord_smul_vec x, map_sum, Finset.sum_range]
  simp

/-- A linear form in terms of coordinates. -/
theorem sum_lineCoord_mul (T : LineMultimodule k) (f : Module.Dual k T.carrier) (x : T.carrier) :
    ∑ j : Fin T.rank, T.coord j x * f (T.vec j) = f x := by
  conv_rhs => rw [← DatumSphere.sum_coord_smul_vec T x, map_sum]
  simp

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C] {N : ℕ}
  {S : Fin N → C} {ψ : Fin N → kˣ} {φ : kˣ}

variable (S ψ φ) in
open Classical in
/-- The number that the coordinates `x` of a state on the sphere `K` make of functions at its arcs
and of vectors and covectors of the line label at its four points.  The vectors `v` and `v'` stand
at the two points where a line arrives and the covectors `w` and `w'` at the others, each pair in
the order of the vertices opposite to their faces, and `g i` at the arcs with the number `i`. -/
def stateValue {K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1} (μ : EndFraming K)
    (x : EndColouring K → k) (g : Fin 3 → Fin N → k) (v v' : TriangleColour k S → k)
    (w w' : Module.Dual k (TriangleColour k S → k)) : k :=
  ∑ᶠ a, x a * ∏ᶠ q : {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}},
    (if K.orient q.1.2.cell = 1 then
      ![w, w, w', w'] q.1.1 ((sphericalLine S ψ φ).vec (a.2 q.1.2))
    else (sphericalLine S ψ φ).coord (a.2 q.1.2) (![v, v, v', v'] q.1.1)) *
    ∏ᶠ t : {t : SurfaceCell K // q.1.2.cell ⊆ t.cell},
      ∑ i, g (Fin.ofNat 3 ((μ q.1.2).number t)) i * (functionAlgebra k N).vec (a.1 t.1) i

/-- The value of a state on a sphere with four points. -/
theorem stateValue_eq_of_equiv {K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}
    (P : Fin 4 ≃ LineCell K) (hP : ∀ i, (P i).cell = {oppositeFace i} ∧
      (P i).label = sphericalLine S ψ φ)
    (hK : ∀ t : SurfaceCell K, t.label = sphericalSurface ψ φ ∧ ∃! i, (P i).cell ⊆ t.cell)
    (μ : EndFraming K) {x : EndColouring K → k} {c : k} {W : (Fin 4 → TriangleColour k S) → k}
    {ν : ℕ → Fin 3} (hx : ∀ a, x a = c * ∑ s, W s *
      ∏ᶠ q : {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}},
        (if K.orient q.1.2.cell = 1 then
          (sphericalLine S ψ φ).coord (a.2 q.1.2) (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
        else ((sphericalLine S ψ φ).vec (a.2 q.1.2) : TriangleColour k S → k) (s q.1.1)) *
        ∏ᶠ t : {t : SurfaceCell K // q.1.2.cell ⊆ t.cell}, (functionAlgebra k N).coord (a.1 t.1)
          (Pi.single ((s q.1.1).edge S (ν ((μ q.1.2).number t))) 1 : Fin N → k))
    (g : Fin 3 → Fin N → k) (v v' : TriangleColour k S → k)
    (w w' : Module.Dual k (TriangleColour k S → k)) :
    stateValue S ψ φ μ x g v v' w w' = c * ∑ s, W s * ∏ i,
      (if K.orient (P i).cell = 1 then ![w, w, w', w'] i (Pi.single (s i) 1)
        else ![v, v, v', v'] i (s i)) * ∏ j, g j ((s i).edge S (ν j)) := by
  classical
  have := Fintype.ofFinite (LineCell K)
  have := Fintype.ofFinite (SurfaceCell K)
  have : Fintype {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}} :=
    Fintype.ofFinite _
  have (q : LineCell K) : Fintype {t : SurfaceCell K // q.cell ⊆ t.cell} := Fintype.ofFinite _
  let T := sphericalLine S ψ φ
  let A := functionAlgebra k N
  let G : Fin 4 ≃ {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}} :=
    { toFun := fun i => ⟨(i, P i), (hP i).1⟩
      invFun := fun q => q.1.1
      left_inv := fun i => rfl
      right_inv := fun ⟨⟨i, p⟩, hp⟩ =>
        Subtype.ext (Prod.ext rfl (LineCell.ext_cell ((hP i).1.trans hp.symm))) }
  let F : (Σ i, {t : SurfaceCell K // (P i).cell ⊆ t.cell}) ≃ SurfaceCell K :=
    Equiv.ofBijective (fun z => z.2.1)
      ⟨fun ⟨i, t, ht⟩ ⟨i', t', ht'⟩ h => by
        obtain rfl : t = t' := h
        obtain rfl := (hK t).2.unique ht ht'
        rfl, fun t => ⟨⟨(hK t).2.exists.choose, t, (hK t).2.exists.choose_spec⟩, rfl⟩⟩
  have keyL (H : Fin 4 → ℕ → k) : ∑ y : ∀ p : LineCell K, Fin p.label.rank, ∏ i, H i (y (P i)) =
      ∏ i, ∑ j : Fin T.rank, H i j := by
    have h1 (y : ∀ p : LineCell K, Fin p.label.rank) :
        ∏ i, H i (y (P i)) = ∏ p, H (P.symm p) (y p) := by
      rw [← P.prod_comp]
      simp
    have h2 (i : Fin 4) : ∑ j : Fin T.rank, H i j = ∑ j : Fin (P i).label.rank, H i j := by
      rw [(hP i).2]
    have h3 : ∏ i, ∑ j : Fin (P i).label.rank, H i j =
        ∏ p : LineCell K, ∑ j : Fin p.label.rank, H (P.symm p) j := by
      rw [← P.prod_comp]
      simp
    simp only [h1, h2, h3]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have keyS (H : ∀ i, {t : SurfaceCell K // (P i).cell ⊆ t.cell} → ℕ → k) :
      ∑ y : ∀ t : SurfaceCell K, Fin t.label.rank, ∏ i, ∏ t, H i t (y t.1) =
        ∏ i, ∏ t, ∑ j : Fin A.rank, H i t j := by
    have h1 (y : ∀ t : SurfaceCell K, Fin t.label.rank) : ∏ i, ∏ t, H i t (y t.1) =
        ∏ t, H (F.symm t).1 (F.symm t).2 (y t) := by
      rw [← F.prod_comp, Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun t _ =>
        (congrArg (fun z => H z.1 z.2 (y t.1)) (F.symm_apply_apply ⟨i, t⟩)).symm
    have h2 : ∏ i, ∏ t, ∑ j : Fin A.rank, H i t j =
        ∏ t : SurfaceCell K, ∑ j : Fin t.label.rank, H (F.symm t).1 (F.symm t).2 j := by
      rw [← F.prod_comp, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun t _ => ?_
      rw [F.symm_apply_apply]
      exact congrArg (fun σ : SurfaceLabel k => ∑ j : Fin σ.rank, H i t j) (hK t.1).1.symm
    simp only [h1, h2]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [stateValue, finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype, ← G.prod_comp, hx, Finset.sum_mul, mul_assoc,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [← Finset.mul_sum]
  refine congrArg _ ?_
  let HL (i : Fin 4) (n : ℕ) : k :=
    (if K.orient (P i).cell = 1 then T.coord n (Pi.single (s i) 1 : TriangleColour k S → k)
      else (T.vec n : TriangleColour k S → k) (s i)) *
    if K.orient (P i).cell = 1 then ![w, w, w', w'] i (T.vec n) else T.coord n (![v, v, v', v'] i)
  let HS (i : Fin 4) (t : {t : SurfaceCell K // (P i).cell ⊆ t.cell}) (n : ℕ) : k :=
    A.coord n (Pi.single ((s i).edge S (ν ((μ (P i)).number t))) 1 : Fin N → k) *
      ∑ c, g (Fin.ofNat 3 ((μ (P i)).number t)) c * (A.vec n : Fin N → k) c
  have h1 : ∀ i, ∑ j : Fin T.rank, HL i j = if K.orient (P i).cell = 1 then
      ![w, w, w', w'] i (Pi.single (s i) 1) else ![v, v, v', v'] i (s i) := fun i => by
    simp only [HL]
    split_ifs
    · exact sum_lineCoord_mul T (![w, w, w', w'] i) _
    · exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans
        (sum_lineCoord_mul T (LinearMap.proj (s i) : (TriangleColour k S → k) →ₗ[k] k) _)
  have h2 (i t) : ∑ j : Fin A.rank, HS i t j = g (Fin.ofNat 3 ((μ (P i)).number t))
      ((s i).edge S (ν ((μ (P i)).number t))) := by
    let f : (Fin N → k) →ₗ[k] k := ∑ c, g (Fin.ofNat 3 ((μ (P i)).number t)) c • LinearMap.proj c
    have hf (y : Fin N → k) : f y = ∑ c, g (Fin.ofNat 3 ((μ (P i)).number t)) c * y c := by
      simp [f]
    have h := sum_surfaceCoord_mul A f
      (Pi.single ((s i).edge S (ν ((μ (P i)).number t))) 1 : Fin N → k)
    refine (Finset.sum_congr rfl fun j _ => congrArg _ (hf _).symm).trans
      (h.trans ((hf _).trans ?_))
    simp [Pi.single_apply]
  have h3 (i : Fin 4) : ∏ t, ∑ j : Fin A.rank, HS i t j = ∏ j, g j ((s i).edge S (ν j)) := by
    simp only [h2]
    have hl : (P i).label.size = 3 := congrArg LineMultimodule.size (hP i).2
    refine ((((μ (P i)).number.trans (finCongr hl)).prod_comp
      fun j : Fin 3 => g j ((s i).edge S (ν j))).symm.trans ?_).symm
    refine Finset.prod_congr rfl fun t _ => ?_
    have ht : ((μ (P i)).number.trans (finCongr hl)) t = Fin.ofNat 3 ((μ (P i)).number t) :=
      Fin.ext (Nat.mod_eq_of_lt (((μ (P i)).number t).isLt.trans_eq hl)).symm
    change g _ ((s i).edge S (ν ((μ (P i)).number t))) = _
    rw [ht]
  refine (Finset.sum_congr rfl fun a _ => (?_ : _ = (∏ i, ∏ t, HS i t (a.1 t.1)) *
    ∏ i, HL i (a.2 (P i)))).trans ?_
  · simp only [HS, HL, Finset.prod_mul_distrib]
    exact (mul_mul_mul_comm _ _ _ _).trans (mul_comm _ _)
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, keyS, keyL, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [h1, h3, mul_comm]

open DatumSphere in
/-- Every arc of the sphere of the datum has the surface label and one point. -/
theorem surfaceCell_datumSphere (t : SurfaceCell (datumSphere S ψ φ)) :
    t.label = sphericalSurface ψ φ ∧ ∃! i : Fin 4, {oppositeFace i} ⊆ t.cell := by
  obtain ⟨f, hf, hft⟩ : ∃ f ∈ faces₃, f ∈ t.cell := by
    obtain ⟨cell, label, heq, hcard, rfl⟩ := SurfaceCell.exists_eq_mk t
    by_cases h : IsFaceChain cell
    swap
    · simp [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_neg h] at heq
    have key : ∀ u ∈ (Finset.range 15).powersetCard 2, IsFaceChain u →
        (∀ m ∈ u, 2 ≤ (faceVertices m).card) → ∃ f ∈ faces₃, f ∈ u := by
      unfold faces₃; decide +kernel
    refine key cell (Finset.mem_powersetCard.2 ⟨fun m hm => Finset.mem_range.2 (by
      have := h.2 m hm; omega), by omega⟩) h fun m hm => ?_
    refine le_trans ?_ (Finset.card_le_card
      ((h.2 _ (cell.min'_mem h.1)).2.2 m hm (cell.min'_le m hm)))
    have h0 : ∀ g < 15, 1 ≤ g → 1 ≤ (faceVertices g).card := by decide +kernel
    have := h0 _ (by have := h.2 _ (cell.min'_mem h.1); omega) (h.2 _ (cell.min'_mem h.1)).1
    simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos h, Option.some_inj] at heq
    split_ifs at heq with h1 h2
    · exact absurd (congrArg (fun z => (z.1 : Fin 4)) heq) (by simp)
    · omega
    · omega
  obtain ⟨hl, e, -, -, he, ht⟩ := surfaceCell_eq S ψ φ hf t hft
  obtain ⟨i, rfl⟩ := exists_oppositeFace f hf
  refine ⟨hl, i, Finset.singleton_subset_iff.2 hft, fun j hj => ?_⟩
  have hj' : oppositeFace j = oppositeFace i ∨ oppositeFace j = e := by
    simpa [ht] using Finset.singleton_subset_iff.1 hj
  refine oppositeFace_injective (hj'.resolve_right fun h => ?_)
  have h3 : ∀ j, (faceVertices (oppositeFace j)).card = 3 := by unfold oppositeFace; decide +kernel
  exact absurd (he.2.symm.trans (h ▸ h3 j)) (by decide)

/-- The orientations of the four points of the sphere. -/
theorem orient_oppositeFace (i : Fin 4) :
    (DatumSphere.datumSphere S ψ φ).orient {oppositeFace i} = if i = 0 ∨ i = 2 then 1 else -1 := by
  have h₃ : ∀ i, oppositeFace i ∈ DatumSphere.faces₃ := by
    unfold oppositeFace DatumSphere.faces₃; decide
  have key : ∀ i, DatumSphere.topValue {oppositeFace i} = if i = 0 ∨ i = 2 then 1 else -1 := by
    decide +kernel
  obtain ⟨p, hp⟩ := DatumSphere.exists_lineCell (S := S) (ψ := ψ) (φ := φ) (h₃ i)
  rw [← hp, DatumSphere.orient_datumSphere S ψ φ p.label_eq (by simpa using p.card_eq), hp, key]

variable (S ψ φ) in
/-- The sphere around a point of the datum. -/
abbrev signedSphere (ε : ℤˣ) : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1 :=
  (if ε = 1 then id else .reverse) (DatumSphere.datumSphere S ψ φ)

/-- The points and the arcs of the sphere around a point of the datum. -/
theorem exists_points (ε : ℤˣ) : ∃ P : Fin 4 ≃ LineCell (signedSphere S ψ φ ε),
    (∀ i, (P i).cell = {oppositeFace i} ∧ (P i).label = sphericalLine S ψ φ) ∧
    (∀ t : SurfaceCell (signedSphere S ψ φ ε), t.label = sphericalSurface ψ φ ∧
      ∃! i, (P i).cell ⊆ t.cell) ∧
    ∀ i, (signedSphere S ψ φ ε).orient (P i).cell = ε * if i = 0 ∨ i = 2 then 1 else -1 := by
  obtain ⟨P, hP⟩ := DualCells.exists_pointEquiv (DatumSphere.datumSphere S ψ φ) rfl
  have h (t : SurfaceCell (DatumSphere.datumSphere S ψ φ)) :
      t.label = sphericalSurface ψ φ ∧ ∃! i, (P i).cell ⊆ t.cell := by
    simpa only [hP] using surfaceCell_datumSphere t
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨P, hP, h, fun i => (congrArg (DatumSphere.datumSphere S ψ φ).orient (hP i).1).trans
      ((orient_oppositeFace i).trans (one_mul _).symm)⟩
  · refine ⟨P, hP, h, fun i => (if_pos ⟨_, (P i).label_eq, (P i).card_eq⟩).trans ?_⟩
    change -(DatumSphere.datumSphere S ψ φ).orient (P i).cell = _
    rw [(hP i).1, orient_oppositeFace, neg_one_mul]

/-- The value of a state is a sum over the colours of the faces. -/
theorem stateValue_eq {ε : ℤˣ} {K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}
    (hK : K = signedSphere S ψ φ ε) (μ : EndFraming K) {x : EndColouring K → k} {c : k}
    {W : (Fin 4 → TriangleColour k S) → k}
    {ν : ℕ → Fin 3} (hx : ∀ a, x a = c * ∑ s, W s *
      ∏ᶠ q : {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}},
        (if K.orient q.1.2.cell = 1 then
          (sphericalLine S ψ φ).coord (a.2 q.1.2) (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
        else ((sphericalLine S ψ φ).vec (a.2 q.1.2) : TriangleColour k S → k) (s q.1.1)) *
        ∏ᶠ t : {t : SurfaceCell K // q.1.2.cell ⊆ t.cell}, (functionAlgebra k N).coord (a.1 t.1)
          (Pi.single ((s q.1.1).edge S (ν ((μ q.1.2).number t))) 1 : Fin N → k))
    (g : Fin 3 → Fin N → k) (v v' : TriangleColour k S → k)
    (w w' : Module.Dual k (TriangleColour k S → k)) :
    stateValue S ψ φ μ x g v v' w w' = c * ∑ s, W s * ∏ i,
      (if (ε * if i = 0 ∨ i = 2 then 1 else -1) = 1 then ![w, w, w', w'] i (Pi.single (s i) 1)
        else ![v, v, v', v'] i (s i)) * ∏ j, g j ((s i).edge S (ν j)) := by
  subst hK
  obtain ⟨P, hP, hA, hO⟩ := exists_points (S := S) (ψ := ψ) (φ := φ) ε
  refine (stateValue_eq_of_equiv P hP hA μ hx g v v' w w').trans ?_
  simp only [hO]

/-- A sum over colours paired with basis vectors has one term. -/
theorem sum_mul_single (W : (Fin 4 → TriangleColour k S) → k) (s : Fin 4 → TriangleColour k S) :
    ∑ s', W s' * ((Pi.single (s' 0) 1 : TriangleColour k S → k) (s 0) *
      (Pi.single (s 1) 1 : TriangleColour k S → k) (s' 1) *
        ((Pi.single (s' 2) 1 : TriangleColour k S → k) (s 2) *
          (Pi.single (s 3) 1 : TriangleColour k S → k) (s' 3))) = W s := by
  classical
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    fin_cases i <;> simp_all [Pi.single_apply, eq_comm]
  · simp

/-- The value of a state on basis vectors. -/
theorem stateValue_single {K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}
    (hK : K = signedSphere S ψ φ 1) (μ : EndFraming K) {x : EndColouring K → k} {c : k}
    {W : (Fin 4 → TriangleColour k S) → k} {ν : ℕ → Fin 3}
    (hx : ∀ a, x a = c * ∑ s, W s *
      ∏ᶠ q : {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}},
        (if K.orient q.1.2.cell = 1 then
          (sphericalLine S ψ φ).coord (a.2 q.1.2) (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
        else ((sphericalLine S ψ φ).vec (a.2 q.1.2) : TriangleColour k S → k) (s q.1.1)) *
        ∏ᶠ t : {t : SurfaceCell K // q.1.2.cell ⊆ t.cell}, (functionAlgebra k N).coord (a.1 t.1)
          (Pi.single ((s q.1.1).edge S (ν ((μ q.1.2).number t))) 1 : Fin N → k))
    (g : Fin 3 → Fin N → k) (s : Fin 4 → TriangleColour k S) :
    stateValue S ψ φ μ x g (Pi.single (s 1) 1) (Pi.single (s 3) 1) (LinearMap.proj (s 0))
      (LinearMap.proj (s 2)) = c * (W s * ∏ i, ∏ j, g j ((s i).edge S (ν j))) := by
  refine (stateValue_eq hK μ hx g _ _ _ _).trans (congrArg _ (Eq.trans
    (Finset.sum_congr rfl fun s' _ => ?_)
    (sum_mul_single (fun s => W s * ∏ i, ∏ j, g j ((s i).edge S (ν j))) s)))
  rw [Finset.prod_mul_distrib, mul_assoc]
  refine congrArg _ ((mul_comm _ _).trans (congrArg _ ?_))
  rw [Fin.prod_univ_four, if_pos (by decide), if_neg (by decide), if_pos (by decide),
    if_neg (by decide), mul_assoc]
  rfl

section Apply

/-- The multiplication with a function of the three colours. -/
def colourMul (F : Fin N × Fin N × Fin N → k) :
    (TriangleColour k S → k) →ₗ[k] (TriangleColour k S → k) :=
  LinearMap.mulLeft k fun t => F t.1

theorem colourMul_single (F : Fin N × Fin N × Fin N → k) (t : TriangleColour k S) :
    colourMul F (Pi.single t 1) = F t.1 • (Pi.single t 1 : TriangleColour k S → k) := by
  classical
  funext t'
  by_cases h : t' = t
  · simp [colourMul, h]
  · simp [colourMul, h]

/-- The weights of the six edges of a tetrahedron, as functions of the colours of its faces. -/
def edgeWeights (ψ : Fin N → kˣ) : Fin 4 → Fin N × Fin N × Fin N → k :=
  ![fun p => ψ p.2.1 * ψ p.1, fun p => ψ p.2.1, 1, fun p => ψ p.2.1 * ψ p.1 * ψ p.2.2]

theorem coe_edgeWeights (s : Fin 4 → TriangleColour k S) : ∏ i, edgeWeights ψ i (s i).1 =
    (((∏ i, ψ ((s 3).edge S i)) * ψ ((s 0).edge S 0) * ψ ((s 0).edge S 2) * ψ ((s 1).edge S 0) :
      kˣ) : k) := by
  simp [edgeWeights, Fin.prod_univ_four, Fin.prod_univ_three, TriangleColour.edge]
  ring

variable [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C]

/-- With the unit object alone the value is the number that the covectors make of the vectors, times
the summand of the only colour. -/
theorem stateValue_eq_unit {ψ : Fin 1 → kˣ} {ε : ℤˣ}
    {K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}
    (hK : K = signedSphere (fun _ : Fin 1 => 𝟙_ C) ψ φ ε) (μ : EndFraming K)
    {x : EndColouring K → k} {c r : k} {W : (Fin 4 → TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k}
    {ν : ℕ → Fin 3} (hx : ∀ a, x a = c * ∑ s, W s *
      ∏ᶠ q : {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}},
        (if K.orient q.1.2.cell = 1 then (sphericalLine (fun _ : Fin 1 => 𝟙_ C) ψ φ).coord
            (a.2 q.1.2) (Pi.single (s q.1.1) 1 : (TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k)
        else ((sphericalLine (fun _ : Fin 1 => 𝟙_ C) ψ φ).vec (a.2 q.1.2) :
          (TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k) (s q.1.1)) *
        ∏ᶠ t : {t : SurfaceCell K // q.1.2.cell ⊆ t.cell}, (functionAlgebra k 1).coord (a.1 t.1)
          (Pi.single ((s q.1.1).edge _ (ν ((μ q.1.2).number t))) 1 : Fin 1 → k))
    (hW : ∀ s, W s = r) (v v' : (TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k)
    (w w' : Module.Dual k ((TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k)) :
    stateValue (fun _ : Fin 1 => 𝟙_ C) ψ φ μ x 1 v v' w w' = c * r * (w v * w' v') := by
  have := subsingleton_colour k C
  let t : TriangleColour k fun _ : Fin 1 => 𝟙_ C :=
    ⟨(0, 0, 0), ⟨0, Nat.one_pos.trans_eq (UnitModel.finrank_unitSpace k (C := C)).symm⟩⟩
  have : Unique (TriangleColour k fun _ : Fin 1 => 𝟙_ C) := uniqueOfSubsingleton t
  refine (stateValue_eq hK μ hx 1 v v' w w').trans ?_
  have hw (w : Module.Dual k ((TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k)) (v) (s s') :
      w (Pi.single s 1) * v s' = w v := by
    classical
    rw [Subsingleton.elim s default, Subsingleton.elim s' default, mul_comm, ← smul_eq_mul,
      ← map_smul]
    refine congrArg w (funext fun t' => ?_)
    rw [Subsingleton.elim t' default]
    simp
  rw [Fintype.sum_unique, hW, mul_assoc]
  refine congrArg _ (congrArg _ ?_)
  simp only [Fin.prod_univ_four, Pi.one_apply, Finset.prod_const_one, mul_one]
  rw [← hw w v default default, ← hw w' v' default default]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]
    simp
    ring
  · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide)]
    simp
    ring

theorem colourMul_homVec (F : Fin N × Fin N × Fin N → k) {a b c : Fin N} (u : S a ⊗ S c ⟶ S b) :
    colourMul F (homVec u) = F (a, b, c) • homVec (k := k) u :=
  mul_homVec F u

theorem mul_homVec_apply (F : Fin N × Fin N × Fin N → k) {a b c : Fin N} (u : S a ⊗ S c ⟶ S b)
    (t : TriangleColour k S) : F t.1 * homVec u t = F (a, b, c) * homVec (k := k) u t :=
  congrFun (mul_homVec F u) t

variable (F : Fin 4 → Fin N × Fin N × Fin N → k) (W : (Fin 4 → TriangleColour k S) → k)
  (w w' : Module.Dual k (TriangleColour k S → k)) {a b c a' b' c' : Fin N} (l : S a ⊗ S c ⟶ S b)
  (m : S a' ⊗ S c' ⟶ S b')

/-- Functions of the colours in a sum with covectors at the first and the third face. -/
theorem sum_mul_colourMul :
    ∑ s, W s * (∏ i, F i (s i).1) *
        (w (Pi.single (s 0) 1) * homVec l (s 1) * (w' (Pi.single (s 2) 1) * homVec m (s 3))) =
      F 1 (a, b, c) * F 3 (a', b', c') * ∑ s, W s *
        ((w ∘ₗ colourMul (F 0)) (Pi.single (s 0) 1) * homVec l (s 1) *
          ((w' ∘ₗ colourMul (F 2)) (Pi.single (s 2) 1) * homVec m (s 3))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [LinearMap.comp_apply, colourMul_single, map_smul, smul_eq_mul, Fin.prod_univ_four]
  linear_combination (W s * F 0 (s 0).1 * F 2 (s 2).1 * w (Pi.single (s 0) 1) *
    w' (Pi.single (s 2) 1)) * (F 3 (s 3).1 * homVec m (s 3) * mul_homVec_apply (F 1) l (s 1) +
      F 1 (a, b, c) * homVec l (s 1) * mul_homVec_apply (F 3) m (s 3))

/-- Functions of the colours in a sum with covectors at the second and the fourth face. -/
theorem sum_mul_colourMul' :
    ∑ s, W s * (∏ i, F i (s i).1) *
        (homVec l (s 0) * w (Pi.single (s 1) 1) * (homVec m (s 2) * w' (Pi.single (s 3) 1))) =
      F 0 (a, b, c) * F 2 (a', b', c') * ∑ s, W s *
        (homVec l (s 0) * (w ∘ₗ colourMul (F 1)) (Pi.single (s 1) 1) *
          (homVec m (s 2) * (w' ∘ₗ colourMul (F 3)) (Pi.single (s 3) 1))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [LinearMap.comp_apply, colourMul_single, map_smul, smul_eq_mul, Fin.prod_univ_four]
  linear_combination (W s * F 1 (s 1).1 * F 3 (s 3).1 * w (Pi.single (s 1) 1) *
    w' (Pi.single (s 3) 1)) * (F 2 (s 2).1 * homVec m (s 2) * mul_homVec_apply (F 0) l (s 0) +
      F 0 (a, b, c) * homVec l (s 0) * mul_homVec_apply (F 2) m (s 2))

end Apply

end FurtherTheory.StateValues
