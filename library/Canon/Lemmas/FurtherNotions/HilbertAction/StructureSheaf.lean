/-
The structure sheaf and the skyscraper sheaves on the spaces of flags of ideals are coherent.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartIntersections
import Canon.Lemmas.FurtherNotions.HilbertAction.FixedFlags
import Canon.Lemmas.FurtherNotions.HilbertAction.Subsheaves

/-!
# The structure sheaf and the skyscraper sheaves

## Main results

* `Supplements.HilbertKTheory.isCoherent_structureSheaf`: the structure sheaf is coherent.
* `Supplements.HilbertKTheory.FixedFlag.isCoherent_skyscraper`: the skyscraper sheaves are
  coherent.
* `Supplements.HilbertKTheory.FixedFlag.exists_eq_map_one`,
  `Supplements.HilbertKTheory.FixedFlag.map_one_eq_zero`: their sections at the point.
* `Supplements.HilbertKTheory.FixedFlag.eq_zero_of_ne`: they vanish at the other fixed points.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {A B : Site s}

theorem structureSheaf_map (f : A ⟶ B) (x : (structureSheaf s).obj A) :
    ((structureSheaf s).map f x).1 = res (Hom.le f) x.1 * Hom.fn f :=
  rfl

/-- A homogeneous function as a section of the structure sheaf. -/
def ofFunction {w : ℤ × ℤ} {f : Functions A.chart} (hf : f ∈ piece A.chart w) (hw : A.weight = w) :
    (structureSheaf s).obj A :=
  ⟨f, hw ▸ hf⟩

@[simp]
theorem ofFunction_val {w : ℤ × ℤ} {f : Functions A.chart} (hf : f ∈ piece A.chart w)
    (hw : A.weight = w) : (ofFunction hf hw).1 = f :=
  rfl

/-- The structure sheaf is coherent. -/
theorem isCoherent_structureSheaf (s : Finset ℕ) : IsCoherent (structureSheaf s) := by
  refine isCoherent_of (fun c f g h hfg => ?_) (fun {A B} ρ hρ y => ?_) (fun {A B} ρ hρ x hx => ?_)
    fun A => ?_
  · refine ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext ?_
    refine (congrArg (res (Hom.le h) x.1 * ·) hfg).trans ?_
    rw [mul_add, mul_smul_comm]
    rfl
  · have hAB : A.chart ⊆ B.chart := Hom.le ρ
    have h1 := Hom.mem ρ
    rw [hρ] at h1
    have hy := mul_mem_piece y.2 (one_mem_piece_neg h1)
    rw [mul_one, show B.weight + -(B.weight - A.weight) = A.weight by abel] at hy
    obtain ⟨v, Δ, x, hΔ, hu, hx, hmul⟩ := exists_eq_mul hAB (B.image_card.trans A.image_card.symm)
      (subset_refl _) hAB (subset_refl _) Finset.subset_union_right hy
    refine ⟨A.up v, mulHom A hΔ, ofFunction (A := A.up v) hx rfl, ⟨subset_refl _, hAB, hu⟩,
      fun {C} f g hfg => Subtype.ext ?_⟩
    have h2 := congrArg Hom.fn hfg
    rw [comp_fn, comp_fn, hρ, map_one, one_mul] at h2
    have hBC : B.chart ⊆ C.chart := Hom.le g
    have h3 := congrArg (res hBC) hmul
    rw [map_mul, res_res, res_res] at h3
    rw [structureSheaf_map, structureSheaf_map, ← h2, ofFunction_val]
    refine (congrArg (· * _) h3).trans ?_
    rw [mul_right_comm, mul_comm]
    rfl
  · have hAB : A.chart ⊆ B.chart := Hom.le ρ
    obtain ⟨v, Δ, hΔ, hu, hloc, -⟩ := exists_localisation hAB
      (B.image_card.trans A.image_card.symm)
    have hx0 : res hAB x.1 = 0 := by
      have h1 := congrArg Subtype.val hx
      rw [structureSheaf_map, hρ, mul_one] at h1
      exact h1
    obtain ⟨k, hk⟩ := (hloc (subset_refl _) hAB (subset_refl _) Finset.subset_union_right).2 x.1 hx0
    refine ⟨A.up (k • v), mulHom A (pow_mem_piece hΔ k), ⟨subset_refl _, hAB, ?_⟩, Subtype.ext ?_⟩
    · show IsUnit (res hAB (Δ ^ k))
      rw [map_pow]
      exact hu.pow k
    · rw [structureSheaf_map]
      rw [res_self, mul_comm] at hk
      refine (congrArg (· * _) (res_self _ _)).trans hk
  · refine ⟨Unit, inferInstance, fun _ => -A.weight, fun _ => ofFunction (A := A.up (-A.weight))
      one_mem_piece (add_neg_cancel _), fun v y => ⟨fun _ => homOf (A := A.up (-A.weight))
        (B := A.up v) (subset_refl _) y.2 (by
          show A.weight + v - (A.weight + -A.weight) = A.weight + v
          abel), Subtype.ext ?_⟩⟩
    rw [Finset.univ_unique, Finset.sum_singleton, structureSheaf_map, homOf_fn, ofFunction_val,
      map_one, one_mul]

namespace FixedFlag

variable (c : FixedFlag s)

/-- The coefficients at a fixed point. -/
theorem eval_coeff (B : c.frames) (m : ℕ × ℕ) (b : B.1) :
    c.eval (coeff B m b) = if m = b then 1 else 0 := by
  rw [eval, fixedPoint, lift_coeff]

/-- Functions of nonzero weights vanish at a fixed point. -/
theorem eval_eq_zero {v : ℤ × ℤ} (hv : v ≠ 0) {f : Functions c.frames} (hf : f ∈ piece c.frames v) :
    c.eval f = 0 := by
  have h1 : c.eval.comp (scale (subset_refl _) genericPoint) = c.eval := algHom_ext fun B m b => by
    rw [AlgHom.comp_apply, scale_coeff, map_smul, c.eval_coeff]
    split_ifs with h
    · rw [h, sub_self, character_zero, Units.val_one, one_smul]
    · rw [smul_zero]
  have h2 : (character genericPoint v : ℂ) • c.eval f = c.eval f := by
    rw [← map_smul, ← hf genericPoint]
    exact DFunLike.congr_fun h1 f
  have h3 : (character genericPoint 0 : ℂ) = 1 := by rw [character_zero, Units.val_one]
  by_contra h0
  exact hv (character_genericPoint_injective ((smul_left_injective ℂ h0
    (h2.trans (one_smul ℂ _).symm)).trans h3.symm))

/-- The functions that vanish at a fixed point are a subsheaf of the structure sheaf. -/
theorem isSubsheaf_vanishing : IsSubsheaf (structureSheaf s) c.vanishing where
  map_mem {A B} f x hx h := by
    rw [structureSheaf_map, map_mul, map_mul, res_res, hx, zero_mul]
  exists_map_mem {A B} ρ hρ x hx := by
    have hAB : A.chart ⊆ B.chart := Hom.le ρ
    by_cases hB : B.chart ⊆ c.frames
    · refine ⟨A, 𝟙 A, ⟨subset_refl _, hAB, by rw [id_fn, map_one]; exact isUnit_one⟩, fun h => ?_⟩
      have h1 := hx hB
      rw [structureSheaf_map, hρ, mul_one, res_res] at h1
      rwa [structureSheaf_map, id_fn, mul_one, res_res]
    · obtain ⟨v, Δ, hΔ, hu, -, h0⟩ := exists_localisation hAB
        (B.image_card.trans A.image_card.symm)
      refine ⟨A.up v, mulHom A hΔ, ⟨subset_refl _, hAB, hu⟩, fun h => ?_⟩
      have hA : A.chart ⊆ c.frames := h
      have h1 : c.eval (res hA Δ) = 0 := h0 (fun h => hB (h ▸ hA)) (c.eval.comp (res hA))
        fun B m b => by rw [AlgHom.comp_apply, res_coeff, eval_coeff]
      rw [structureSheaf_map]
      refine (map_mul (c.eval.comp (res hA)) _ _).trans ?_
      rw [mul_eq_zero]
      exact Or.inr h1

/-- The skyscraper sheaves are coherent. -/
theorem isCoherent_skyscraper : IsCoherent c.skyscraper :=
  c.isSubsheaf_vanishing.isCoherent_quotient (isCoherent_structureSheaf s)

/-- A fixed point has one diagram of each size. -/
theorem card_eq : c.1.card = s.card := by
  refine (Finset.card_image_of_injOn fun μ hμ ν hν h => ?_).symm.trans (congrArg _ c.2.2)
  rcases c.2.1.total hμ hν with hle | hle
  · exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle h.ge)
  · exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle h.le).symm

/-- The charts of different fixed points are not contained in each other. -/
theorem eq_of_frames_subset {c d : FixedFlag s} (h : d.frames ⊆ c.frames) : d = c := by
  have h1 : d.1 ⊆ c.1 := fun μ hμ => by
    obtain ⟨ν, hν, hμν⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem YoungDiagram.cells hμ))
    rwa [← YoungDiagram.ext hμν]
  exact Subtype.ext (Finset.eq_of_subset_of_card_le h1 (c.card_eq.trans d.card_eq.symm).le)

/-- The section one of the skyscraper sheaf. -/
def one : c.skyscraper.obj (c.site 0) :=
  c.isSubsheaf_vanishing.proj.app (c.site 0) (ofFunction one_mem_piece rfl)

theorem map_one_eq_zero {w : ℤ × ℤ} (h : c.site 0 ⟶ c.site w) :
    c.skyscraper.map h c.one = 0 ↔ c.eval (Hom.fn h) = 0 := by
  have h1 : c.skyscraper.map h c.one = c.isSubsheaf_vanishing.proj.app (c.site w)
      ((structureSheaf s).map h (ofFunction one_mem_piece rfl)) :=
    (app_map (f := c.isSubsheaf_vanishing.proj) h _).symm
  rw [h1]
  refine c.isSubsheaf_vanishing.proj_eq_zero.trans ?_
  have h2 : ∀ h' : c.frames ⊆ c.frames, res h' ((structureSheaf s).map h
      (ofFunction one_mem_piece rfl)).1 = Hom.fn h := fun h' => by
    rw [structureSheaf_map, ofFunction_val, map_one, one_mul]
    exact res_self _ _
  exact ⟨fun h3 => by rw [← h2 (subset_refl _)]; exact h3 (subset_refl _), fun h3 h' => by
    rw [← h3, ← h2 h']⟩

theorem exists_eq_map_one {w : ℤ × ℤ} (y : c.skyscraper.obj (c.site w)) :
    ∃ h : c.site 0 ⟶ c.site w, y = c.skyscraper.map h c.one := by
  obtain ⟨y, rfl⟩ := c.isSubsheaf_vanishing.proj_surjective _ y
  refine ⟨homOf (A := c.site 0) (subset_refl _) y.2 (sub_zero _), ?_⟩
  have h1 : y = (structureSheaf s).map (homOf (A := c.site 0) (B := c.site w) (subset_refl _) y.2
      (sub_zero _)) (ofFunction one_mem_piece rfl) := Subtype.ext (by
    rw [structureSheaf_map, ofFunction_val, map_one, one_mul, homOf_fn])
  exact (congrArg _ h1).trans (app_map (f := c.isSubsheaf_vanishing.proj) _ _)

theorem eq_zero_of_ne {d : FixedFlag s} (h : d ≠ c) {w : ℤ × ℤ} (y : c.skyscraper.obj (d.site w)) :
    y = 0 := by
  obtain ⟨y, rfl⟩ := c.isSubsheaf_vanishing.proj_surjective _ y
  exact c.isSubsheaf_vanishing.proj_eq_zero.2 fun h' => absurd (eq_of_frames_subset h') h

end FixedFlag

end Supplements.HilbertKTheory

end
