/-
Maps of the plane which move the handles of a surface.
-/
import Canon.FurtherTheory.HandleSlide
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsTopChange

/-!
# Maps which move the handles of a surface

A bijection of the plane which is constant outside the square and translates the feet of the handles
of `F_n` to standard places gives a bijection of `F_n`.  Homeomorphisms given by the maps of a
continuous family have equivalent mapping cylinders.

## Main definitions

* `FurtherTheory.MovesHandles P f`: the map `f` moves the handles to the places `P`.
* `FurtherTheory.onSurface f`: the map of three-space given by a map of the plane.

## Main results

* `FurtherTheory.exists_surfaceHomeomorph`: the homeomorphism of `F_n`.
* `FurtherTheory.equivalent_of_family`: the mapping cylinders.
-/

open FiniteTypeFoundations Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

variable {n : ℕ}

/-- The translation of the feet of handle `i` which moves it to the place `x`, where the handles of
the row have the places `(0, 0)`, `(1, 0)` and so on. -/
def footShift (i : Fin n) (x : ℝ × ℝ) : ℝ × ℝ :=
  (2 / ((n : ℝ) + 1) * (x.1 - (i : ℕ)), x.2)

theorem footShift_self (i : Fin n) : footShift i ((i : ℕ), 0) = 0 := by
  simp [footShift]

theorem footShift_add (i j : Fin n) (x : ℝ × ℝ) :
    footShift i ((j : ℕ), 0) + footShift j x = footShift i x :=
  Prod.ext (by simp only [footShift, Prod.fst_add]; ring) (by simp [footShift])

/-- The bijection `f` of the plane is constant outside the square and **moves the handles** of `F_n`
to the places `P`: it translates the feet of every handle. -/
def MovesHandles (P : Fin n → ℝ × ℝ) (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Bijective f ∧ (∀ p, 1 ≤ ‖p‖ → f p = p) ∧
    ∀ i, ∀ p ∈ footRegion n i, f p = p + footShift i (P i)

/-- The map of three-space given by a map of the first two coordinates. -/
def onSurface (f : ℝ × ℝ → ℝ × ℝ) (q : Space) : Space :=
  !₂[(f (q 0, q 1)).1, (f (q 0, q 1)).2, q 2]

variable {π : Equiv.Perm (Fin n)} {f : ℝ × ℝ → ℝ × ℝ}

/-- The places of the handles in a row, in another order. -/
def rowPlaces (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ × ℝ :=
  ((π i : ℕ), 0)

theorem add_mem_footRegion {i : Fin n} (j : Fin n) {p : ℝ × ℝ} (hp : p ∈ footRegion n i) :
    p + footShift i ((j : ℕ), 0) ∈ footRegion n j := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨(congrArg abs ?_).trans_le hp.1, (congrArg abs (add_zero p.2)).trans_le hp.2⟩
  show ((n : ℝ) + 1) / 2 * (p.1 + 2 / ((n : ℝ) + 1) * ((j : ℕ) - (i : ℕ)) + 1) - ((j : ℕ) + 1) =
    ((n : ℝ) + 1) / 2 * (p.1 + 1) - ((i : ℕ) + 1)
  field_simp
  ring

theorem MovesHandles.surjInv (hf : MovesHandles (rowPlaces π) f) :
    MovesHandles (rowPlaces π.symm) (surjInv hf.1.2) := by
  have h := leftInverse_surjInv hf.1
  refine ⟨⟨(rightInverse_surjInv hf.1.2).injective, h.surjective⟩, fun p hp => ?_,
    fun i p hp => ?_⟩
  · conv_lhs => rw [← hf.2.1 p hp]
    exact h p
  · have e : f (p + footShift i ((π.symm i : ℕ), 0)) = p := by
      rw [hf.2.2 _ _ (add_mem_footRegion (π.symm i) hp), rowPlaces, Equiv.apply_symm_apply,
        add_assoc, footShift_add, footShift_self, add_zero]
    conv_lhs => rw [← e]
    exact h _

theorem MovesHandles.coreDistSq_onSurface (hf : MovesHandles (rowPlaces π) f) {q : Space}
    {i : Fin n} (hq : (q 0, q 1) ∈ footRegion n i) :
    coreDistSq n (π i) (onSurface f q) = coreDistSq n i q := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have e := hf.2.2 i _ hq
  have e1 : handleCoord n (π i) (onSurface f q) = handleCoord n i q := by
    show ((n : ℝ) + 1) / 2 * ((f (q 0, q 1)).1 + 1) - ((π i : ℕ) + 1) =
      ((n : ℝ) + 1) / 2 * (q 0 + 1) - ((i : ℕ) + 1)
    rw [e]
    show ((n : ℝ) + 1) / 2 * (q 0 + 2 / ((n : ℝ) + 1) * ((π i : ℕ) - (i : ℕ)) + 1) - _ = _
    field_simp
    ring
  have e2 : onSurface f q 1 = q 1 := (congrArg Prod.snd e).trans (add_zero _)
  rw [coreDistSq, coreDistSq, e1, e2]
  rfl

/-- The feet of a handle lie in its region. -/
theorem mem_footRegion {q : Space} {i : Fin n} (h : coreDistSq n i q ≤ (1 / 12) ^ 2) :
    (q 0, q 1) ∈ footRegion n i :=
  ⟨(abs_handleCoord_le h).trans (by norm_num), by
    have h1 : q 1 ^ 2 ≤ (1 / 12) ^ 2 := (le_add_of_nonneg_left (sq_nonneg _)).trans h
    exact (abs_le_of_sq_le_sq h1 (by norm_num)).trans (by norm_num)⟩

theorem MovesHandles.onSurface_mem (hf : MovesHandles (rowPlaces π) f) {q : Space}
    (hq : q ∈ standardSurface n) : onSurface f q ∈ standardSurface n := by
  have hsq : ‖f (q 0, q 1)‖ ≤ 1 := by
    by_contra h
    have h' := not_le.1 h
    have e := hf.1.1 (hf.2.1 _ h'.le)
    rw [e] at h'
    exact h'.not_ge (max_le hq.1 hq.2.1)
  refine ⟨(le_max_left _ _).trans hsq, (le_max_right _ _).trans hsq, hq.2.2.1, ?_⟩
  rcases hq.2.2.2 with ⟨h0, h⟩ | ⟨i, hi⟩
  · refine Or.inl ⟨h0, fun j => ?_⟩
    by_contra hj
    obtain ⟨i, rfl⟩ := π.surjective j
    have hq' : (q 0, q 1) ∈ footRegion n i := by
      have h1 := mem_footRegion (not_le.1 hj).le
      have e := hf.surjInv.2.2 _ _ h1
      rw [rowPlaces, Equiv.symm_apply_apply] at e
      exact (e.symm.trans (leftInverse_surjInv hf.1 _)) ▸ add_mem_footRegion i h1
    exact hj ((h i).trans_eq (hf.coreDistSq_onSurface hq').symm)
  · exact Or.inr ⟨π i, (hf.coreDistSq_onSurface (mem_footRegion hi.le)).trans hi⟩

theorem onSurface_onSurface (f g : ℝ × ℝ → ℝ × ℝ) (q : Space) :
    onSurface g (onSurface f q) = onSurface (fun p => g (f p)) q :=
  rfl

theorem onSurface_eq_self {f : ℝ × ℝ → ℝ × ℝ} {q : Space} (h : f (q 0, q 1) = (q 0, q 1)) :
    onSurface f q = q := by
  ext i
  fin_cases i
  exacts [congrArg Prod.fst h, congrArg Prod.snd h, rfl]

/-- A continuous family of maps which move the handles to standard places gives a family of
bijections of `F_n`. -/
theorem exists_surfaceFamily (f : C(I × (ℝ × ℝ), ℝ × ℝ))
    (hf : ∀ τ, MovesHandles (rowPlaces π) fun p => f (τ, p)) :
    ∃ Θ : C(I × standardSurface n, standardSurface n), (∀ τ, Bijective fun q => Θ (τ, q)) ∧
      ∀ τ (q : standardSurface n), (Θ (τ, q) : Space) = onSurface (fun p => f (τ, p)) q := by
  refine ⟨⟨fun z => ⟨_, (hf z.1).onSurface_mem z.2.2⟩, Continuous.subtype_mk ?_ _⟩,
    fun τ => ⟨fun q q' e => ?_, fun q => ⟨⟨_, (hf τ).surjInv.onSurface_mem q.2⟩, Subtype.ext ?_⟩⟩,
    fun _ _ => rfl⟩
  · unfold onSurface
    fun_prop
  · have e' := congrArg (onSurface (surjInv (hf τ).1.2)) (congrArg Subtype.val e)
    simp only [ContinuousMap.coe_mk, onSurface_onSurface, leftInverse_surjInv (hf τ).1 _] at e'
    exact Subtype.ext ((onSurface_eq_self rfl).symm.trans (e'.trans (onSurface_eq_self rfl)))
  · exact onSurface_eq_self (f := fun p => f (τ, surjInv (hf τ).1.2 p))
      (rightInverse_surjInv (hf τ).1.2 _)

/-- Homeomorphisms of `F_n` joined by such a family have equivalent mapping cylinders. -/
theorem equivalent_of_family (f : C(I × (ℝ × ℝ), ℝ × ℝ))
    (hf : ∀ τ, MovesHandles (rowPlaces π) fun p => f (τ, p))
    {φ φ' : standardSurface n ≃ₜ standardSurface n} (hφ : FixesRim φ) (hφ' : FixesRim φ')
    (h0 : ∀ q : standardSurface n, (φ q : Space) = onSurface (fun p => f (0, p)) q)
    (h1 : ∀ q : standardSurface n, (φ' q : Space) = onSurface (fun p => f (1, p)) q) :
    (Cobordism.mappingCylinder φ.symm hφ.symm).Equivalent
      (Cobordism.mappingCylinder φ'.symm hφ'.symm) := by
  obtain ⟨Θ, hΘ, e⟩ := exists_surfaceFamily f hf
  have e0 : ∀ q, Θ (0, q) = φ q := fun q => Subtype.ext ((e 0 q).trans (h0 q).symm)
  have e1 : ∀ q, Θ (1, q) = φ' q := fun q => Subtype.ext ((e 1 q).trans (h1 q).symm)
  have hrim : ∀ s (x : standardSurface n), max |(x : Space) 0| |(x : Space) 1| = 1 → Θ (s, x) = x :=
    fun s x hx => Subtype.ext ((e s x).trans (onSurface_eq_self ((hf s).2.1 _ hx.ge)))
  obtain ⟨H, ht, hs, hb⟩ :=
    (Cobordism.mappingCylinder φ.symm hφ.symm).exists_homeomorph_top_of_isotopy
      ⟨fun z => Θ (z.1, φ'.symm z.2), by fun_prop⟩
      (fun x => (e1 _).trans (φ'.apply_symm_apply x)) (fun s => (hΘ s).comp φ'.symm.bijective)
      fun s x hx => (congrArg (fun y => Θ (s, y)) (hφ'.symm x hx)).trans (hrim s x hx)
  refine Cobordism.equivalent_of_homeomorph (M := Cobordism.mappingCylinder φ.symm hφ.symm)
    (N := Cobordism.mappingCylinder φ'.symm hφ'.symm) H fun p => ?_
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · refine (ht x).trans ?_
    rw [Cobordism.mappingCylinder_top, ContinuousMap.coe_mk, e0, φ.symm_apply_apply]
    exact (Cobordism.mappingCylinder_top hφ'.symm x).symm
  · exact (hs x).trans ((Cobordism.mappingCylinder_side hφ.symm x).trans
      (Cobordism.mappingCylinder_side hφ'.symm x).symm)
  · exact (hb x).trans ((Cobordism.mappingCylinder_bottom hφ.symm x).trans
      (Cobordism.mappingCylinder_bottom hφ'.symm x).symm)

/-- A map which moves the handles to standard places gives a homeomorphism of `F_n`. -/
theorem exists_surfaceHomeomorph (f : C(ℝ × ℝ, ℝ × ℝ)) (hf : MovesHandles (rowPlaces π) f) :
    ∃ φ : standardSurface n ≃ₜ standardSurface n, FixesRim φ ∧
      ∀ q : standardSurface n, (φ q : Space) = onSurface f q := by
  obtain ⟨Θ, hb, h⟩ := exists_surfaceFamily (f.comp ContinuousMap.snd) fun _ => hf
  have hc : Continuous (Equiv.ofBijective _ (hb 0)) := by
    show Continuous fun q => Θ (0, q)
    fun_prop
  exact ⟨hc.homeoOfEquivCompactToT2, fun q hq => Subtype.ext ((h 0 q).trans
    (onSurface_eq_self (hf.2.1 _ hq.ge))), h 0⟩

end FurtherTheory

end
