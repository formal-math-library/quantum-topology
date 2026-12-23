/-
Exponents of glued systems with strands.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Gauge
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Pairs

/-!
# Weights of glued systems with strands

The weights `ψ` on the regions beside the lines of a glued face may act at the coupon on either side
of the face.  So in a glued system a unit slides to any edge with the same middle, and all
weightings give one map.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isGraphMap_strandData_of_legs`: weights on the lines of glued
  faces.
* `FurtherTheorems.GeneralisedOrbifolds.isGraphMap_strandData`: all weightings give one map.
-/

open Function CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open Relation (EqvGen)
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A unit on a region beside a line is a unit at the edge of the region. -/
theorem legTotal_single (j : Fin 4) (a : Fin 3) (q : ℤ) (x y : Fin 4) :
    legTotal (Pi.single j (Pi.single a q)) x y =
      if edgeStart j a = x ∧ edgeEnd j a = y then q else 0 := by
  rw [legTotal, Finset.sum_eq_single j, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The total of the exponents is additive. -/
theorem legTotal_add (n n' : Fin 4 → Fin 3 → ℤ) : legTotal (n + n') = legTotal n + legTotal n' := by
  funext x y
  simp only [legTotal, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [BraidedCategory C]
  [RigidCategory C] [MonoidalPreadditive C] {k : Type v} [Field k] [Linear k C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}

/-- The weights of a line with opposite exponents. -/
theorem strandWeight_neg_hom (X : D.CrossingObject) (x : Fin 3 → ℤ) :
    (strandWeight X (-x)).hom = (strandWeight X x).inv := by
  have h : strandWeight X (-x) = (strandWeight X x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← strandWeight_add, neg_add_cancel, strandWeight_zero])
  rw [h]
  rfl

variable [IsIdempotentComplete C] [IsAlgClosed k]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData D.CrossingObject}

omit [IsAlgClosed k] in
/-- The coloured system reads the exponents at increasing pairs only. -/
theorem strandData_congr {W : Type} [TopologicalSpace W] {B : Set W}
    {T : TetraSystem W B} (d : T.DualData D.CrossingObject) {w w' : Fin T.card → Fin 4 → Fin 4 → ℕ}
    (h : ∀ t i j, i < j → w t i j = w' t i j) : strandData d w = strandData d w' := by
  have (t : Fin T.card) : (strandData d w).coupon t = (strandData d w').coupon t :=
    strandPoint_congr _ _ fun i j hij => congrArg _ (h t i j hij)
  exact congrArg (DualData.mk _ (strandData d w).obj_mate) (funext this)

/-- **Weights on the lines of glued faces**, opposite at the two sides of a face, keep the map. -/
theorem isGraphMap_strandData_of_legs (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {w w' : Fin T.card → Fin 4 → Fin 4 → ℕ} (x : Fin T.card × Fin 4 → Fin 3 → ℤ)
    (hmate : ∀ a b, T.mate a = some b → x b = -x a) (hfree : ∀ a, T.mate a = none → x a = 0)
    (hw : ∀ t i j, i < j → (w' t i j : ℤ) = w t i j + legTotal (fun l => x (t, l)) i j)
    {n : ℤ} {m : Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')}
    (h : (strandData d w).IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n
      m) :
    (strandData d w').IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n m := by
  let y : Fin T.card × Fin 4 → Fin 3 → ℤ := fun a => if T.outgoing a then x a else -x a
  have hy (a b) (hab : T.mate a = some b) : y a = y b := by
    have ho := T.outgoing_mate hab
    have hx := hmate a b hab
    cases ha : T.outgoing a <;> cases hb : T.outgoing b <;> simp_all [y]
  let φ : ∀ a, (strandData d w).obj a ≅ (strandData d w).obj a := fun a =>
    strandWeight (d.obj a) (y a)
  refine isGraphMap_gauge (S := strandSurface D S) (S' := strandSurface D S') (V := V) (T := T)
    (d := strandData d w) (d' := strandData d w') hθ hr Z φ (fun a b hab => ?_) (fun a ha => ?_) rfl
    (fun t => congrArg Arrow.mk ?_) h
  · change Arrow.mk (strandWeight (d.obj a) (y a)).hom = Arrow.mk (strandWeight (d.obj b) (y b)).hom
    rw [hy a b hab, d.obj_mate a b hab]
  · change strandWeight (d.obj a) (y a) = _
    rw [show y a = 0 by simp [y, hfree a ha]]
    exact strandWeight_zero _
  · have hlow (i : Fin 2) : (strandWeight (d.obj (t, T.port t false i))
        (y (t, T.port t false i))).inv =
        (strandWeight (d.obj (t, T.port t false i)) (x (t, T.port t false i))).hom := by
      rw [← strandWeight_neg_hom]
      simp [y, T.outgoing_port]
    have htop (i : Fin 2) : y (t, T.port t true i) = x (t, T.port t true i) := by
      simp [y, T.outgoing_port]
    change _ = ((strandWeight (d.obj _) _).inv ⊗ₘ (strandWeight (d.obj _) _).inv) ≫
      (strandData d w).coupon t ≫
        ((strandWeight (d.obj _) _).hom ⊗ₘ (strandWeight (d.obj _) _).hom)
    rw [hlow, hlow, htop, htop]
    refine Eq.trans ?_ (strandLegs_strandPoint (d.coupon t) (T.positive t) (fun l => x (t, l))
      fun i j => w t i j).symm
    exact strandPoint_congr _ _ fun i j hij => hw t i j hij

/-- **Exponents slide across a glued face**: a unit at an edge of the face may be put on either
side. -/
theorem isGraphMap_strandData_slide (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) {P Q : Fin T.card × Fin 4}
    (hm : T.mate P = some Q) (a : Fin 3) {w w' : Fin T.card → Fin 4 → Fin 4 → ℕ}
    (hw : ∀ t i j, i < j →
      w' t i j + (if t = P.1 ∧ edgeStart P.2 a = i ∧ edgeEnd P.2 a = j then 1 else 0) =
        w t i j + if t = Q.1 ∧ edgeStart Q.2 a = i ∧ edgeEnd Q.2 a = j then 1 else 0)
    {n : ℤ} {m : Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')}
    (h : (strandData d w).IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n
      m) :
    (strandData d w').IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n m := by
  have hne : P ≠ Q := by
    rintro rfl
    have := T.outgoing_mate hm
    simp at this
  have hQ := T.mate_symm _ _ hm
  refine isGraphMap_strandData_of_legs hθ hr Z (fun R => (if R = P then Pi.single a (-1) else 0) +
    if R = Q then Pi.single a 1 else 0) (fun A B hAB => ?_) (fun A hA => ?_) (fun t i j hij => ?_) h
  · by_cases hP : A = P
    · subst hP
      obtain rfl : B = Q := Option.some_injective _ (hAB.symm.trans hm)
      simp [hne, hne.symm, ← Pi.single_neg]
    · by_cases hP' : A = Q
      · subst hP'
        obtain rfl : B = P := Option.some_injective _ (hAB.symm.trans hQ)
        simp [hne, hne.symm, ← Pi.single_neg]
      · have h1 : B ≠ P := by
          rintro rfl
          exact hP' (Option.some_injective _ ((T.mate_symm _ _ hAB).symm.trans hm))
        have h2 : B ≠ Q := by
          rintro rfl
          exact hP (Option.some_injective _ ((T.mate_symm _ _ hAB).symm.trans hQ))
        simp [hP, hP', h1, h2]
  · have h1 : A ≠ P := by
      rintro rfl
      simp [hm] at hA
    have h2 : A ≠ Q := by
      rintro rfl
      simp [hQ] at hA
    simp [h1, h2]
  · have legs (R : Fin T.card × Fin 4) (q : ℤ) :
        legTotal (fun l => if (t, l) = R then Pi.single a q else 0) i j =
          if t = R.1 ∧ edgeStart R.2 a = i ∧ edgeEnd R.2 a = j then q else 0 := by
      by_cases ht : t = R.1
      · have : (fun l => if (t, l) = R then Pi.single a q else 0) =
            (Pi.single R.2 (Pi.single a q) : Fin 4 → Fin 3 → ℤ) := by
          funext l
          simp [Pi.single_apply, Prod.ext_iff, ht]
        rw [this, legTotal_single]
        simp [ht]
      · have : (fun l => if (t, l) = R then Pi.single a q else 0) = (0 : Fin 4 → Fin 3 → ℤ) := by
          funext l
          simp [Prod.ext_iff, ht]
        rw [this]
        simp [ht, legTotal]
    have hsum := congrFun (congrFun (legTotal_add (fun l => if (t, l) = P then Pi.single a (-1)
      else 0) fun l => if (t, l) = Q then Pi.single a 1 else 0) i) j
    have := hw t i j hij
    refine Eq.trans ?_ (congrArg ((w t i j : ℤ) + ·) hsum).symm
    rw [Pi.add_apply, Pi.add_apply, legs, legs]
    split_ifs at this ⊢ <;> omega

/-- **Only the sums over the classes of edges matter** to the map of a glued system with strands. -/
theorem isGraphMap_strandData_of_centreShare_eq (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) (hT : T.IsGlued)
    {w w' : Fin T.card → Fin 4 → Fin 4 → ℕ} (hw : ∀ x, centreShare T w x = centreShare T w' x)
    {n : ℤ} {m : Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')}
    (h : (strandData d w).IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n
      m) :
    (strandData d w').IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n m := by
  classical
  let ι := CentreSlot T
  let mid : ι → Fin T.card × stdSimplex ℝ (Fin 4) := fun s => (s.1, edgeMiddle s.2.1.1 s.2.1.2)
  let centre : ι → V.carrier := fun s => T.edgeCentre s.1 s.2.1.1 s.2.1.2
  let num : (Fin T.card → Fin 4 → Fin 4 → ℕ) → ι → ℕ := fun u s => u s.1 s.2.1.1 s.2.1.2
  let P : (ι → ℕ) → Prop := fun U => (strandData d (slotExponents U)).IsGraphMap
    (S := strandSurface D S) (S' := strandSurface D S') Z.map n m
  have read (u) : strandData d (slotExponents (num u)) = strandData d u :=
    strandData_congr d fun t x y hxy => by simp [num, slotExponents, hxy]
  have sum : ∀ u x, centreShare T u x = ∑ s : ι, if centre s = x then num u s else 0 := by
    intro u x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [centreShareAt, ite_and]
    rw [← Finset.sum_filter, Finset.sum_subtype (p := fun c : Fin 4 × Fin 4 => c.1 < c.2)
      (Finset.univ.filter fun c : Fin 4 × Fin 4 => c.1 < c.2) (by simp)]
  suffices hmove : ∀ (U : ι → ℕ) (s s' : ι), centre s = centre s' →
      (P (U + Pi.single s 1) ↔ P (U + Pi.single s' 1)) by
    have hiff := iff_of_fibre_sum_eq centre P hmove (num w) (num w') fun x => by
      rw [← sum, ← sum, hw]
    have h' : P (num w') := hiff.1 (by show DualData.IsGraphMap _ _ n m; rwa [read])
    simp only [P] at h'
    rwa [read] at h'
  intro U s s' hss'
  let good : Fin T.card × stdSimplex ℝ (Fin 4) → Prop := fun y =>
    ∃ r : ι, mid r = y ∧ (P (U + Pi.single s 1) ↔ P (U + Pi.single r 1))
  have step : ∀ {y y'}, T.Glue y y' → good y → good y' := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ ⟨j, j', z₀, hm, hz, hz'⟩ ⟨⟨u, ⟨x, y⟩, hxy⟩, hr', hiff⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr'
    dsimp only at hz hz' hm
    obtain ⟨la, lb, hl, rfl, rfl, rfl⟩ := exists_edgeMiddle_of_face hxy hz
    obtain ⟨a, ha₁, ha₂⟩ : ∃ a : Fin 3, ![0, 0, 1] a = la ∧ ![2, 1, 2] a = lb := by
      clear * - hl
      revert hl la lb
      decide
    refine ⟨(t', ⟨(j'.succAbove la, j'.succAbove lb), Fin.strictMono_succAbove j' hl⟩),
      Prod.ext rfl ?_, hiff.trans ?_⟩
    · show edgeMiddle (j'.succAbove la) (j'.succAbove lb) = z'
      rw [hz', map_edgeMiddle]
    · have unit (R : Fin T.card × Fin 4) (t : Fin T.card) (i i' : Fin 4) (hi : i < i') :
          slotExponents (U + Pi.single (R.1, ⟨(R.2.succAbove la, R.2.succAbove lb),
            Fin.strictMono_succAbove R.2 hl⟩) 1) t i i' = slotExponents U t i i' +
              if t = R.1 ∧ edgeStart R.2 a = i ∧ edgeEnd R.2 a = i' then 1 else 0 := by
        simp [slotExponents, hi, Pi.single_apply, edgeStart, edgeEnd, ha₁, ha₂, Prod.ext_iff,
          eq_comm]
      constructor
      · refine isGraphMap_strandData_slide hθ hr Z hm a fun t₀ i i' hi => ?_
        have h1 := unit (u, j) t₀ i i' hi
        have h2 := unit (t', j') t₀ i i' hi
        dsimp only at h1 h2 ⊢
        omega
      · refine isGraphMap_strandData_slide hθ hr Z (T.mate_symm _ _ hm) a fun t₀ i i' hi => ?_
        have h1 := unit (u, j) t₀ i i' hi
        have h2 := unit (t', j') t₀ i i' hi
        dsimp only at h1 h2 ⊢
        omega
  have hgen : ∀ {y y'}, EqvGen T.Glue y y' → (good y ↔ good y') := by
    intro y y' hy
    induction hy with
    | rel y y' h => exact ⟨step h, step (T.glue_symm h)⟩
    | refl y => rfl
    | symm y y' _ ih => exact ih.symm
    | trans y y' y'' _ _ ih ih' => exact ih.trans ih'
  obtain ⟨r, hr, hiff⟩ := (hgen (hT (mid s) (mid s') hss')).1 ⟨s, rfl, Iff.rfl⟩
  obtain rfl : r = s' := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hr
    obtain ⟨e₁, e₂⟩ := edgeMiddle_injective r.2.2 s'.2.2 h₂
    exact Prod.ext h₁ (Subtype.ext (Prod.ext e₁ e₂))
  exact hiff

/-- **All weightings of a glued system with strands give one map.** -/
theorem isGraphMap_strandData (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) (hT : T.IsGlued)
    {w w' : Fin T.card → Fin 4 → Fin 4 → ℕ} (hw : IsCentreWeighting T w)
    (hw' : IsCentreWeighting T w') {n : ℤ}
    {m : Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')}
    (h : (strandData d w).IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n
      m) :
    (strandData d w').IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n m := by
  refine isGraphMap_strandData_of_centreShare_eq hθ hr Z hT (fun x => ?_) h
  by_cases hx : x ∈ T.edgeCentres
  · rw [hw x hx, hw' x hx]
  · classical
    have : ∀ u, centreShare T u x = 0 := fun u => Finset.sum_eq_zero fun t _ =>
      Finset.sum_eq_zero fun c _ => if_neg fun hc =>
        hx (T.mem_edgeCentres.2 ⟨t, c.1, c.2, hc.1, hc.2⟩)
    rw [this, this]

end FurtherTheorems.GeneralisedOrbifolds

end
