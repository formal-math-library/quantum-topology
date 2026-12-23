/-
Pushing foams over a half plane into the half space above it.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.UnionStack
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRename

/-!
# Foams over half planes

A foam into a web, stacked with a foam inside a half space, is sheared below the middle plane, in
the horizontal direction away from the other half.  A large shear carries every vertex below the
middle plane into the half space and keeps the foam a foam, with the class it had.  The same holds
for foams out of a web and shears above the middle plane.

* `FurtherProofs.SplitProduct.InHalf`: a foam lies over an open half plane bounded by `x = 0`.
* `FurtherProofs.SplitProduct.shearBelow`: the sheared stack.
* `FurtherProofs.SplitProduct.exists_inHalf_shearBelow`: a large shear confines it.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation

/-- The foam lies over the open half plane of the points `x` with `σ x > 0`. -/
def InHalf (σ : ℝ) {Γ Γ' : PlaneWeb} (F : FoamBetween Γ Γ') : Prop :=
  ∀ v ∈ points F.vertex, 0 < σ * v.1.1

/-- The horizontal shift at height `z` of a shear by `a` below the middle plane and by `b` above
it. -/
noncomputable def shearShift (a b z : ℝ) : ℝ :=
  a * max 0 (1 / 2 - z) + b * max 0 (z - 1 / 2)

/-- The shear of space along the first axis by `a` below the middle plane and `b` above it. -/
noncomputable def shear (a b : ℝ) (v : Space) : Space :=
  ((v.1.1 + shearShift a b v.2, v.1.2), v.2)

theorem shear_injective (a b : ℝ) : Function.Injective (shear a b) := fun v w h => by
  simp only [shear, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h3] at h1
  exact Prod.ext (Prod.ext (add_right_cancel h1) h2) h3

/-- The linear shear by `m`. -/
noncomputable def shearLinear (m : ℝ) : Space →ₗ[ℝ] Space :=
  LinearMap.id + ((LinearMap.toSpanSingleton ℝ Space ((m, 0), 0)).comp (LinearMap.snd ℝ _ ℝ))

/-- The shear of a half space, as an affine map of space. -/
noncomputable def shearHalf (a b : ℝ) (upper : Bool) : Space →ᵃ[ℝ] Space :=
  (shearLinear (cond upper b (-a))).toAffineMap +
    AffineMap.const ℝ Space ((cond upper (-b / 2) (a / 2), 0), 0)

theorem shearHalf_apply (a b : ℝ) (upper : Bool) (v : Space) :
    shearHalf a b upper v =
      ((v.1.1 + cond upper (b * (v.2 - 1 / 2)) (a * (1 / 2 - v.2)), v.1.2), v.2) := by
  cases upper <;> simp [shearHalf, shearLinear, Prod.ext_iff] <;> ring

theorem shearHalf_injective (a b : ℝ) (upper : Bool) :
    Function.Injective (shearHalf a b upper) := fun v w h => by
  simp only [shearHalf_apply, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h3] at h1
  exact Prod.ext (Prod.ext (add_right_cancel h1) h2) h3

/-- The height lies in the lower or in the upper half. -/
def InLevel (upper : Bool) (v : Space) : Prop :=
  cond upper (1 / 2 ≤ v.2) (v.2 ≤ 1 / 2)

theorem shear_eq_shearHalf (a b : ℝ) {upper : Bool} {v : Space} (h : InLevel upper v) :
    shear a b v = shearHalf a b upper v := by
  rw [shearHalf_apply]
  cases upper <;> simp only [InLevel, cond_false, cond_true] at h ⊢
  · rw [shear, shearShift, max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h), mul_zero,
      add_zero]
  · rw [shear, shearShift, max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h), mul_zero,
      zero_add]

theorem convex_inLevel (upper : Bool) : Convex ℝ {v | InLevel upper v} := by
  cases upper
  · exact convex_halfSpace_le (LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear _
  · exact convex_halfSpace_ge (LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear _

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

theorem exists_inLevel_stack (t : Fin (F.numTriangles + G.numTriangles)) :
    ∃ upper, ∀ k, InLevel upper (F.stackVertex G t k) := by
  induction t using Fin.addCases with
  | left t =>
    refine ⟨false, fun k => ?_⟩
    rw [F.stackVertex_castAdd G]
    have := (F.height_mem t k).2
    simp only [InLevel, cond_false, lowerHalf]
    linarith
  | right t =>
    refine ⟨true, fun k => ?_⟩
    rw [F.stackVertex_natAdd G]
    have := (G.height_mem t k).1
    simp only [InLevel, cond_true, upperHalf]
    linarith

theorem convexHull_shear {a b : ℝ} {upper : Bool} {S : Set Space}
    (h : ∀ v ∈ S, InLevel upper v) :
    convexHull ℝ (shear a b '' S) = shear a b '' convexHull ℝ S := by
  rw [Set.image_congr fun v hv => shear_eq_shearHalf a b (h v hv),
    Set.image_congr fun v hv => shear_eq_shearHalf a b
      (convexHull_min h (convex_inLevel upper) hv),
    AffineMap.image_convexHull]

theorem det3_shearLinear (m : ℝ) (u v w : Space) :
    det3 (shearLinear m u) (shearLinear m v) (shearLinear m w) = det3 u v w := by
  simp only [det3, shearLinear, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.snd_apply, LinearMap.toSpanSingleton_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
  ring

/-- The stack, sheared. -/
@[reducible]
noncomputable def shearStack (a b : ℝ) : DecoratedFoam Space :=
  (F.stack G).toDecoratedFoam.mapVertices (shear_injective a b)

theorem shearStack_isEmbedded (a b : ℝ) : (shearStack F G a b).toFoam.IsEmbedded id := by
  have hS := (F.stack G).embedded
  refine ⟨Function.injective_id.injOn, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩
  · obtain ⟨upper, hup⟩ := exists_inLevel_stack F G t
    have h := (hS.2.1 t).map' (shearHalf a b upper) (shearHalf_injective a b upper)
    convert h using 1
    funext k
    exact shear_eq_shearHalf a b (hup k)
  · obtain ⟨upper, hup⟩ := exists_inLevel_stack F G t
    obtain ⟨upper', hup'⟩ := exists_inLevel_stack F G t'
    simp only [Set.image_id]
    rw [show (id ∘ (shearStack F G a b).vertex t) = shear a b ∘ F.stackVertex G t from rfl,
      show (id ∘ (shearStack F G a b).vertex t') = shear a b ∘ F.stackVertex G t' from rfl,
      show Set.range ((shearStack F G a b).vertex t) = shear a b '' Set.range (F.stackVertex G t)
        from Set.range_comp (shear a b) (F.stackVertex G t),
      show Set.range ((shearStack F G a b).vertex t') = shear a b '' Set.range (F.stackVertex G t')
        from Set.range_comp (shear a b) (F.stackVertex G t'),
      Set.range_comp, Set.range_comp, convexHull_shear (Set.forall_mem_range.2 hup),
      convexHull_shear (Set.forall_mem_range.2 hup'), ← Set.image_inter (shear_injective a b),
      ← Set.image_inter (shear_injective a b),
      convexHull_shear fun v hv => Set.forall_mem_range.2 hup v hv.1]
    refine Set.image_mono ?_
    have h := hS.2.2.1 t t'
    simp only [Set.image_id, Function.id_comp] at h
    exact h
  · have hs' : IsThick (F.stack G).vertex (F.stack G).prev s :=
      (Foam.isThick_map (F := (F.stack G).toFoam) (F' := (shearStack F G a b).toFoam)
        (ι := id) (φ := shear a b)
        ⟨Function.injective_id, shear_injective a b, fun _ _ => rfl, fun _ => rfl⟩
        (fun x => by
          have e := congrArg Finset.card
            ((F.stack G).toDecoratedFoam.sidesAlong_mapVertices (shear_injective a b) x)
          exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩) s).1 hs
    have h := hS.2.2.2 s hs'
    obtain ⟨upper, hup⟩ : ∃ upper, ∀ x ∈ ({s, (F.stack G).prev s,
        (F.stack G).prev ((F.stack G).prev s)} : Set _), ∀ k,
          InLevel upper ((F.stack G).vertex x.1 k) := by
      rcases F.stackSide_cases G s with ⟨u, hu⟩ | ⟨u, hu⟩
      · refine ⟨false, fun x hx k => ?_⟩
        obtain ⟨y, rfl⟩ : ∃ y, x = F.lowerSide G y := by
          rcases hx with rfl | rfl | rfl
          · exact ⟨u, hu⟩
          · exact ⟨F.prev u, by rw [hu]; exact F.stackNext_lowerSide G u⟩
          · exact ⟨F.prev (F.prev u), by
              rw [hu]; show F.stackNext G (F.stackNext G _) = _
              rw [F.stackNext_lowerSide G, F.stackNext_lowerSide G]⟩
        show InLevel false (F.stackVertex G (Fin.castAdd _ y.1) k)
        rw [F.stackVertex_castAdd G]
        have := (F.height_mem y.1 k).2
        simp only [InLevel, cond_false, lowerHalf]
        linarith
      · refine ⟨true, fun x hx k => ?_⟩
        obtain ⟨y, rfl⟩ : ∃ y, x = F.upperSide G y := by
          rcases hx with rfl | rfl | rfl
          · exact ⟨u, hu⟩
          · exact ⟨G.prev u, by rw [hu]; exact F.stackNext_upperSide G u⟩
          · exact ⟨G.prev (G.prev u), by
              rw [hu]; show F.stackNext G (F.stackNext G _) = _
              rw [F.stackNext_upperSide G, F.stackNext_upperSide G]⟩
        show InLevel true (F.stackVertex G (Fin.natAdd _ y.1) k)
        rw [F.stackVertex_natAdd G]
        have := (G.height_mem y.1 k).1
        simp only [InLevel, cond_true, upperHalf]
        linarith
    have e : ∀ x ∈ ({s, (F.stack G).prev s, (F.stack G).prev ((F.stack G).prev s)} : Set _),
        ∀ k, (shearStack F G a b).vertex x.1 k =
          shearHalf a b upper ((F.stack G).vertex x.1 k) := fun x hx k =>
      shear_eq_shearHalf a b (hup x hx k)
    have hd : ∀ p q : Space, shearHalf a b upper p - shearHalf a b upper q =
        (shearHalf a b upper).linear (p - q) := fun p q =>
      ((shearHalf a b upper).linearMap_vsub p q).symm
    have hlin : (shearHalf a b upper).linear = shearLinear (cond upper b (-a)) := by
      simp [shearHalf]
    simp only [LeftHandOrder, RightHandOrder, id_eq] at h ⊢
    simp only [tail, head, show (shearStack F G a b).prev = (F.stack G).prev from rfl,
      e s (Or.inl rfl), e ((F.stack G).prev s) (Or.inr (Or.inl rfl)),
      e ((F.stack G).prev ((F.stack G).prev s)) (Or.inr (Or.inr rfl)), hd, hlin, det3_shearLinear] at h ⊢
    exact h

theorem shear_of_upper {a : ℝ} {v : Space} (h : 1 / 2 ≤ v.2) : shear a 0 v = v := by
  rw [shear, shearShift, max_eq_left (sub_nonpos.2 h)]
  simp

theorem shear_of_lower {b : ℝ} {v : Space} (h : v.2 ≤ 1 / 2) : shear 0 b v = v := by
  rw [shear, shearShift, max_eq_left (sub_nonpos.2 h)]
  simp

/-- A stack has the lower collar of the lower foam, squeezed. -/
theorem hasLowerCollar_stack {ε : ℝ} (h : F.toFoam.HasLowerCollar Γ₀ ε) :
    (F.stack G).toFoam.HasLowerCollar Γ₀ (ε / 2) := by
  obtain ⟨fan, hfan, honly⟩ := h
  refine ⟨fun x => Fin.castAdd G.numTriangles (fan x), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, r, hr⟩ := hfan e j
    refine ⟨(F.stack_thickness_castAdd G _).trans ht, r, fun k => ?_⟩
    show F.stackVertex G (Fin.castAdd _ (fan (e, j))) (k + r) = _
    rw [F.stackVertex_castAdd G]
    simp only [hr]
    have h := collarFan_map (fun x => x / 2) (fun x y => by ring) (Γ₀.head e) (Γ₀.tail e) 0 ε j k
    simp only [zero_div] at h
    exact h
  · change (F.stackVertex G t k).2 = 0 at hk
    change Fin (F.numTriangles + G.numTriangles) at t
    induction t using Fin.addCases with
    | left t =>
      obtain ⟨x, rfl⟩ := honly t k (by
        simp only [FoamBetween.stackVertex_castAdd, lowerHalf] at hk; linarith)
      exact ⟨x, rfl⟩
    | right t =>
      have h := (G.height_mem t k).1
      simp only [FoamBetween.stackVertex_natAdd, upperHalf] at hk
      linarith

/-- A stack has the upper collar of the upper foam, squeezed. -/
theorem hasUpperCollar_stack {ε : ℝ} (h : G.toFoam.HasUpperCollar Γ₂ ε) :
    (F.stack G).toFoam.HasUpperCollar Γ₂ (ε / 2) := by
  obtain ⟨fan, hfan, honly⟩ := h
  refine ⟨fun x => Fin.natAdd F.numTriangles (fan x), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, r, hr⟩ := hfan e j
    refine ⟨(F.stack_thickness_natAdd G _).trans ht, r, fun k => ?_⟩
    show F.stackVertex G (Fin.natAdd _ (fan (e, j))) (k + r) = _
    rw [F.stackVertex_natAdd G]
    simp only [hr]
    have h := collarFan_map (fun x => (x + 1) / 2) (fun x y => by ring) (Γ₂.tail e) (Γ₂.head e)
      1 (1 - ε) j k
    simp only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      show ((1 : ℝ) - ε + 1) / 2 = 1 - ε / 2 by ring] at h
    exact h
  · change (F.stackVertex G t k).2 = 1 at hk
    change Fin (F.numTriangles + G.numTriangles) at t
    induction t using Fin.addCases with
    | right t =>
      obtain ⟨x, rfl⟩ := honly t k (by
        simp only [FoamBetween.stackVertex_natAdd, upperHalf] at hk; linarith)
      exact ⟨x, rfl⟩
    | left t =>
      have h := (F.height_mem t k).2
      simp only [FoamBetween.stackVertex_castAdd, lowerHalf] at hk
      linarith

/-- A shear below the middle plane keeps the upper collar. -/
theorem hasUpperCollar_shearStack (a : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h : G.toFoam.HasUpperCollar Γ₂ ε) :
    (shearStack F G a 0).toFoam.HasUpperCollar Γ₂ (ε / 2) := by
  obtain ⟨fan, hfan, honly⟩ := hasUpperCollar_stack F G h
  refine ⟨fan, fun e j => ?_, honly⟩
  obtain ⟨ht, r, hr⟩ := hfan e j
  refine ⟨ht, r, fun k => ?_⟩
  show shear a 0 ((F.stack G).vertex (fan (e, j)) (k + r)) = _
  rw [hr k]
  refine shear_of_upper ?_
  obtain ⟨h0, h1⟩ := hε
  fin_cases j <;> fin_cases k <;> simp [collarFan] <;> linarith

/-- A shear above the middle plane keeps the lower collar. -/
theorem hasLowerCollar_shearStack (b : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h : F.toFoam.HasLowerCollar Γ₀ ε) :
    (shearStack F G 0 b).toFoam.HasLowerCollar Γ₀ (ε / 2) := by
  obtain ⟨fan, hfan, honly⟩ := hasLowerCollar_stack F G h
  refine ⟨fan, fun e j => ?_, honly⟩
  obtain ⟨ht, r, hr⟩ := hfan e j
  refine ⟨ht, r, fun k => ?_⟩
  show shear 0 b ((F.stack G).vertex (fan (e, j)) (k + r)) = _
  rw [hr k]
  refine shear_of_lower ?_
  obtain ⟨h0, h1⟩ := hε
  fin_cases j <;> fin_cases k <;> simp [collarFan] <;> linarith

variable {Γ Γ' : PlaneWeb}

/-- A foam into a web under a further foam, sheared below the middle plane. -/
noncomputable def shearBelow (a : ℝ) (F : FoamBetween PlaneWeb.empty Γ)
    (W : FoamBetween Γ Γ') : FoamBetween PlaneWeb.empty Γ' where
  toDecoratedFoam := shearStack F W a 0
  embedded := shearStack_isEmbedded F W a 0
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact (F.stack W).mem_slab (F.stackVertex W t k) (vertex_mem_points _ t k)
  lower_collar := by
    obtain ⟨ε, hε, fan, hfan, honly⟩ := (F.stack W).lower_collar
    exact ⟨ε, hε, fan, fun e => e.elim0, honly⟩
  upper_collar := by
    obtain ⟨ε, hε, h⟩ := W.upper_collar
    exact ⟨ε / 2, ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩,
      hasUpperCollar_shearStack F W a hε h⟩
  boundary_mem_planes s hs := (F.stack W).boundary_mem_planes s
    ((congrArg Finset.card ((F.stack W).toDecoratedFoam.sidesAlong_mapVertices
      (shear_injective a 0) s)).symm.trans hs)

/-- A foam out of a web over a further foam, sheared above the middle plane. -/
noncomputable def shearAbove (b : ℝ) (W : FoamBetween Γ Γ')
    (G : FoamBetween Γ' PlaneWeb.empty) : FoamBetween Γ PlaneWeb.empty where
  toDecoratedFoam := shearStack W G 0 b
  embedded := shearStack_isEmbedded W G 0 b
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact (W.stack G).mem_slab (W.stackVertex G t k) (vertex_mem_points _ t k)
  upper_collar := by
    obtain ⟨ε, hε, fan, hfan, honly⟩ := (W.stack G).upper_collar
    exact ⟨ε, hε, fan, fun e => e.elim0, honly⟩
  lower_collar := by
    obtain ⟨ε, hε, h⟩ := W.lower_collar
    exact ⟨ε / 2, ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩,
      hasLowerCollar_shearStack W G b hε h⟩
  boundary_mem_planes s hs := (W.stack G).boundary_mem_planes s
    ((congrArg Finset.card ((W.stack G).toDecoratedFoam.sidesAlong_mapVertices
      (shear_injective 0 b) s)).symm.trans hs)

/-- The stack moved to the sheared foam. -/
noncomputable def shearMove (a : ℝ) (F : FoamBetween PlaneWeb.empty Γ) (W : FoamBetween Γ Γ') :
    Move (shearBelow a F W).toFoam (F.stack W).toFoam where
  tri := Equiv.refl _
  point := shear a 0
  trans := ⟨Function.injective_id, shear_injective a 0, fun _ _ => rfl, fun _ => rfl⟩
  thickness _ := rfl

theorem keeps_shearMove (a : ℝ) (F : FoamBetween PlaneWeb.empty Γ) (W : FoamBetween Γ Γ') :
    Move.Keeps (F' := (shearBelow a F W).toDecoratedFoam) (F := (F.stack W).toDecoratedFoam)
      (shearMove a F W) := fun N c =>
  (shearMove a F W).relabelling.numerator_colouringEquiv (fun f => by
    induction f using Quot.inductionOn with
    | h t => exact (MvPolynomial.rename_id_apply _).symm) c

/-- The stack moved to the foam sheared above. -/
noncomputable def shearAboveMove (b : ℝ) (W : FoamBetween Γ Γ')
    (G : FoamBetween Γ' PlaneWeb.empty) : Move (shearAbove b W G).toFoam (W.stack G).toFoam where
  tri := Equiv.refl _
  point := shear 0 b
  trans := ⟨Function.injective_id, shear_injective 0 b, fun _ _ => rfl, fun _ => rfl⟩
  thickness _ := rfl

theorem keeps_shearAboveMove (b : ℝ) (W : FoamBetween Γ Γ')
    (G : FoamBetween Γ' PlaneWeb.empty) :
    Move.Keeps (F' := (shearAbove b W G).toDecoratedFoam) (F := (W.stack G).toDecoratedFoam)
      (shearAboveMove b W G) := fun N c =>
  (shearAboveMove b W G).relabelling.numerator_colouringEquiv (fun f => by
    induction f using Quot.inductionOn with
    | h t => exact (MvPolynomial.rename_id_apply _).symm) c

/-- Enough shear pushes finitely many points that are off the middle plane, or in the half space
already, into the half space. -/
theorem exists_shift (σ : ℝ) (hσ : σ ≠ 0) {ι : Type} [Finite ι] (x d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i = 0 → 0 < σ * x i) :
    ∃ a, ∀ i, 0 < σ * (x i + a * d i) := by
  have := Fintype.ofFinite ι
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ i, 0 < d i → -(σ * x i) / d i < A := by
    refine ⟨(∑ i, |σ * x i / d i|) + 1, fun i _ => ?_⟩
    have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun i => |σ * x i / d i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_le_abs (σ * x i / d i)
    rw [neg_div]
    linarith
  refine ⟨A / σ, fun i => ?_⟩
  have e : σ * (x i + A / σ * d i) = σ * x i + A * d i := by field_simp
  rw [e]
  rcases (hd i).lt_or_eq with h | h
  · have := (div_lt_iff₀ h).1 (hA i h)
    linarith
  · rw [← h, mul_zero, add_zero]
    exact hx i h.symm

/-- **Confinement below.**  A large shear puts a foam into a web, under a foam over the half
plane, over the half plane. -/
theorem exists_inHalf_shearBelow {σ : ℝ} (hσ : σ ≠ 0) (F : FoamBetween PlaneWeb.empty Γ)
    {W : FoamBetween Γ Γ'} (hW : InHalf σ W) : ∃ a, InHalf σ (shearBelow a F W) := by
  obtain ⟨a, ha⟩ := exists_shift σ hσ
    (fun p : Fin (F.numTriangles + W.numTriangles) × Fin 3 => (F.stackVertex W p.1 p.2).1.1)
    (fun p => max 0 (1 / 2 - (F.stackVertex W p.1 p.2).2)) (fun _ => le_max_left _ _)
    fun ⟨t, k⟩ h => by
      have hup : 1 / 2 ≤ (F.stackVertex W t k).2 := by
        have := le_max_right (0 : ℝ) (1 / 2 - (F.stackVertex W t k).2)
        simp only at h
        linarith
      induction t using Fin.addCases with
      | left t =>
        have hle := (F.height_mem t k).2
        rw [F.stackVertex_castAdd W] at hup ⊢
        simp only [lowerHalf] at hup ⊢
        obtain ⟨e, he⟩ := (F.exists_segment_upper t).resolve_left fun hn => hn k (by linarith)
        obtain ⟨ε, -, fan, hfan, -⟩ := W.lower_collar
        obtain ⟨-, r, hr⟩ := hfan e 0
        have h0 := hW _ (vertex_mem_points W.vertex (fan (e, 0)) (0 + r))
        have h1 := hW _ (vertex_mem_points W.vertex (fan (e, 0)) (1 + r))
        rw [hr] at h0 h1
        simp only [collarFan, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rcases he k (by linarith) with h' | h' <;> rw [h']
        · exact h1
        · exact h0
      | right t =>
        rw [F.stackVertex_natAdd W]
        exact hW (W.vertex t k) (vertex_mem_points W.vertex t k)
  refine ⟨a, fun v hv => ?_⟩
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  show 0 < σ * (shear a 0 (F.stackVertex W t k)).1.1
  simp only [shear, shearShift, zero_mul, add_zero]
  exact ha (t, k)

/-- **Confinement above.**  A large shear puts a foam out of a web, over a foam over the half
plane, over the half plane. -/
theorem exists_inHalf_shearAbove {σ : ℝ} (hσ : σ ≠ 0) {W : FoamBetween Γ Γ'} (hW : InHalf σ W)
    (G : FoamBetween Γ' PlaneWeb.empty) : ∃ b, InHalf σ (shearAbove b W G) := by
  obtain ⟨b, hb⟩ := exists_shift σ hσ
    (fun p : Fin (W.numTriangles + G.numTriangles) × Fin 3 => (W.stackVertex G p.1 p.2).1.1)
    (fun p => max 0 ((W.stackVertex G p.1 p.2).2 - 1 / 2)) (fun _ => le_max_left _ _)
    fun ⟨t, k⟩ h => by
      have hlo : (W.stackVertex G t k).2 ≤ 1 / 2 := by
        have := le_max_right (0 : ℝ) ((W.stackVertex G t k).2 - 1 / 2)
        simp only at h
        linarith
      induction t using Fin.addCases with
      | right t =>
        have hge := (G.height_mem t k).1
        rw [W.stackVertex_natAdd G] at hlo ⊢
        simp only [upperHalf] at hlo ⊢
        obtain ⟨e, he⟩ := (G.exists_segment_lower t).resolve_left fun hn => hn k (by linarith)
        obtain ⟨ε, -, fan, hfan, -⟩ := W.upper_collar
        obtain ⟨-, r, hr⟩ := hfan e 0
        have h0 := hW _ (vertex_mem_points W.vertex (fan (e, 0)) (0 + r))
        have h1 := hW _ (vertex_mem_points W.vertex (fan (e, 0)) (1 + r))
        rw [hr] at h0 h1
        simp only [collarFan, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rcases he k (by linarith) with h' | h' <;> rw [h']
        · exact h0
        · exact h1
      | left t =>
        rw [W.stackVertex_castAdd G]
        exact hW (W.vertex t k) (vertex_mem_points W.vertex t k)
  refine ⟨b, fun v hv => ?_⟩
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  show 0 < σ * (shear 0 b (W.stackVertex G t k)).1.1
  simp only [shear, shearShift, zero_mul, zero_add]
  exact hb (t, k)

/-- A sheared foam has the class of the stack. -/
theorem foamClass_shearBelow (N : ℕ) (k : Type) [CommRing k] (a : ℝ)
    (F : FoamBetween PlaneWeb.empty Γ) (W : FoamBetween Γ Γ') :
    StateSpace.foamClass N k (shearBelow a F W) = StateSpace.foamClass N k (F.stack W) :=
  foamClass_eq_of_move (keeps_shearMove a F W)
    (fun v _ h => shear_of_upper (by linarith)) (fun v _ h => h) N k

end FurtherProofs.SplitProduct
