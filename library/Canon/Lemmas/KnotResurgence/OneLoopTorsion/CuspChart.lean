/-
Developing charts of a cusp torus.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspCollar
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.OneLoopValue
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SideShape
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.Charts

/-!
# Charts of a cusp torus

A chart of the cusp torus at `h` is a covering by the plane, whose deck group is a discrete group
of translations, with developed truncation triangles of the given shapes.  Across a glued side the
developed triangles differ by a translation of the group; so the corners of all triangles agree
with the potentials of the side vectors of a decoration, up to one factor.

## Main results

* `TuraevViro.GluedTetrahedra.IsCuspChart.exists_factor`: the corners and the side lengths.
* `TuraevViro.GluedTetrahedra.IsCuspChart.factor_mul_pairing_mem`: the translation of a cycle is
  in the group.
-/

noncomputable section

open Finset Equiv Topology
open UpperHalfSpace (edgeParameters)

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The point at `s` of the side opposite to `π 2` of the truncation triangle at `π 0`, from the
corner on `{π 0, π 3}` to that on `{π 0, π 1}`. -/
def sideCoord (π : Perm (Fin 4)) (s : ℝ) : Fin 4 → ℝ :=
  ![2 / 3, s / 3, 0, (1 - s) / 3] ∘ π.symm

/-- The middle of the side opposite to `b` of the truncation triangle at `a`. -/
def sideMiddle (a b : Fin 4) : Fin 4 → ℝ :=
  fun x => if x = a then 2 / 3 else if x = b then 0 else 1 / 6

theorem sideCoord_mem (J : Fin 4 → Prop) (π : Perm (Fin 4)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    sideCoord π s ∈ truncatedTetrahedron J := by
  obtain ⟨h0, h1⟩ := hs
  refine ⟨⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩
  · generalize hb : π.symm a = b
    simp only [sideCoord, Function.comp_apply, hb]
    fin_cases b <;> simp <;> linarith
  · simp only [sideCoord, Function.comp_apply]
    rw [Equiv.sum_comp π.symm ![2 / 3, s / 3, 0, (1 - s) / 3], Fin.sum_univ_four]
    simp
    ring
  · generalize hb : π.symm a = b
    simp only [sideCoord, Function.comp_apply, hb]
    fin_cases b <;> simp <;> linarith

theorem sideCoord_apply (π : Perm (Fin 4)) (s : ℝ) (x : Fin 4) :
    sideCoord π s (π x) = ![2 / 3, s / 3, 0, (1 - s) / 3] x := by
  simp [sideCoord]

theorem sideCoord_comp (π g : Perm (Fin 4)) (s : ℝ) :
    sideCoord π s ∘ g.symm = sideCoord (g * π) s := by
  funext a
  obtain ⟨x, rfl⟩ := (g * π).surjective a
  rw [sideCoord_apply, Function.comp_apply, Perm.mul_apply, Equiv.symm_apply_apply, sideCoord_apply]

theorem sideCoord_half (π : Perm (Fin 4)) : sideCoord π (1 / 2) = sideMiddle (π 0) (π 2) := by
  funext a
  obtain ⟨x, rfl⟩ := π.surjective a
  rw [sideCoord_apply]
  fin_cases x <;> simp [sideMiddle, π.injective.eq_iff] <;> norm_num

theorem sideCoord_zero (π : Perm (Fin 4)) : sideCoord π 0 = sideCoord (π * swap 1 3) 1 := by
  funext a
  obtain ⟨x, rfl⟩ := π.surjective a
  have : π x = (π * swap 1 3 : Perm (Fin 4)) (swap 1 3 x) := by simp
  conv_rhs => rw [this, sideCoord_apply]
  rw [sideCoord_apply]
  fin_cases x <;> simp [swap_apply_def]

theorem segmentPoint_zero (π : Perm (Fin 4)) :
    CuspLoop.segmentPoint π 0 = sideMiddle (π 0) (π 2) := by
  funext a
  obtain ⟨x, rfl⟩ := π.surjective a
  fin_cases x <;> simp [CuspLoop.segmentPoint, sideMiddle, π.injective.eq_iff]

theorem segmentPoint_one (π : Perm (Fin 4)) :
    CuspLoop.segmentPoint π 1 = sideMiddle (π 0) (π 3) := by
  funext a
  obtain ⟨x, rfl⟩ := π.surjective a
  fin_cases x <;> simp [CuspLoop.segmentPoint, sideMiddle, π.injective.eq_iff]

/-- Corresponding points of two glued sides have one image. -/
theorem tetMap_gluingPerm {t : T.Tet} {b : Fin 4} (p : truncatedTetrahedron (T.ideal t))
    (hp : (p : Fin 4 → ℝ) b = 0) (q : truncatedTetrahedron (T.ideal (T.neighbourSide t b).1))
    (hq : (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.gluingPerm t b).symm) :
    T.tetMap (T.neighbourSide t b).1 q = T.tetMap t p := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · exact (T.tetMap_eq_of_glueStep (p := ⟨_, p⟩) (q := ⟨_, q⟩) ⟨f, rfl, hp,
      congrArg Prod.fst (T.neighbourSide_side_false f), by rw [hq, gluingPerm_side_false]⟩).symm
  · refine T.tetMap_eq_of_glueStep (p := ⟨_, q⟩) (q := ⟨_, p⟩)
      ⟨f, congrArg Prod.fst (T.neighbourSide_side_true f), ?_, rfl, ?_⟩
    · show (q : Fin 4 → ℝ) _ = 0
      rw [hq, gluingPerm_side_true, Function.comp_apply, Equiv.symm_symm, T.perm_apex]
      exact hp
    · show (p : Fin 4 → ℝ) = (q : Fin 4 → ℝ) ∘ (T.perm f).symm
      rw [hq, gluingPerm_side_true]
      funext x
      simp

variable (T) in
/-- A developing chart of the cusp torus at `h` for the shapes `z`. -/
structure IsCuspChart (z : T.Tet → ℂ) (h : T.Cusp) (Λ : AddSubgroup ℂ)
    (q : C(ℂ, ↥(T.cuspTorus h))) (P : T.Tet → Fin 4 → Fin 4 → ℂ)
    (Φ : T.Tet → Fin 4 → (Fin 4 → ℝ) → ℂ) : Prop where
  /-- The group of translations is discrete. -/
  discrete : DiscreteTopology Λ
  /-- The plane covers the torus. -/
  covering : IsCoveringMap q
  /-- It covers all of it. -/
  surjective : Function.Surjective q
  /-- The fibres are the orbits of the translations. -/
  eq_iff : ∀ w w', q w = q w' ↔ w - w' ∈ Λ
  /-- The triangles are developed continuously. -/
  continuousOn : ∀ t a, T.cuspAt t a = h →
    ContinuousOn (Φ t a) {p | p ∈ truncatedTetrahedron (T.ideal t) ∧ p a = 2 / 3}
  /-- The developed triangles lie over the triangles. -/
  apply_chart : ∀ t a (p : truncatedTetrahedron (T.ideal t)), T.cuspAt t a = h →
    (p : Fin 4 → ℝ) a = 2 / 3 → (q (Φ t a p) : M) = T.tetMap t p
  /-- The developed corners. -/
  corner : ∀ t (π : Perm (Fin 4)), T.cuspAt t (π 0) = h →
    Φ t (π 0) (sideCoord π 1) = P t (π 0) (π 1)
  /-- Two corners differ. -/
  ne : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 → T.cuspAt t (π 0) = h →
    P t (π 0) (π 1) ≠ P t (π 0) (π 2)
  /-- The developed triangles have the shapes. -/
  shape : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 → T.cuspAt t (π 0) = h →
    P t (π 0) (π 3) - P t (π 0) (π 1) =
      edgeParameters (z t) (leadingEdge π).parameterIndex * (P t (π 0) (π 2) - P t (π 0) (π 1))

namespace IsCuspChart

variable {z : T.Tet → ℂ} {h : T.Cusp} {Λ : AddSubgroup ℂ} {q : C(ℂ, ↥(T.cuspTorus h))}
  {P : T.Tet → Fin 4 → Fin 4 → ℂ} {Φ : T.Tet → Fin 4 → (Fin 4 → ℝ) → ℂ}

variable (P Φ) in
/-- The developed middle of a side minus the middle of its developed corners. -/
def middleShift (t : T.Tet) (a b : Fin 4) : ℂ :=
  Φ t a (sideMiddle a b) - (∑ x ∈ (univ.erase a).erase b, P t a x) / 2

theorem continuous_comp_sideCoord (hc : T.IsCuspChart z h Λ q P Φ) {t : T.Tet} {π : Perm (Fin 4)}
    (hh : T.cuspAt t (π 0) = h) :
    Continuous fun s : unitInterval => Φ t (π 0) (sideCoord π s) := by
  refine (hc.continuousOn t (π 0) hh).comp_continuous ?_ fun s =>
    ⟨sideCoord_mem _ π s.2, (sideCoord_apply _ _ 0).trans rfl⟩
  refine continuous_pi fun a => ?_
  obtain ⟨x, rfl⟩ := π.surjective a
  simp only [sideCoord_apply]
  fin_cases x <;> simp <;> fun_prop

/-- **Across a glued side the developed triangles differ by one translation.** -/
theorem glue (hc : T.IsCuspChart z h Λ q P Φ) {t : T.Tet} {π : Perm (Fin 4)}
    (hh : T.cuspAt t (π 0) = h) :
    ∃ l ∈ Λ, ∀ g : Perm (Fin 4), g = T.gluingPerm t (π 2) →
      P (T.neighbourSide t (π 2)).1 (g (π 0)) (g (π 1)) = P t (π 0) (π 1) + l ∧
      P (T.neighbourSide t (π 2)).1 (g (π 0)) (g (π 3)) = P t (π 0) (π 3) + l ∧
      Φ (T.neighbourSide t (π 2)).1 (g (π 0)) (sideMiddle (g (π 0)) (g (π 2))) =
        Φ t (π 0) (sideMiddle (π 0) (π 2)) + l := by
  have := hc.discrete
  set t' := (T.neighbourSide t (π 2)).1
  set g := T.gluingPerm t (π 2)
  have hh' : T.cuspAt t' ((g * π) 0) = h :=
    (T.cuspAt_neighbourSide (π.injective.ne (by decide))).trans hh
  have key : ∀ s : unitInterval,
      Φ t' ((g * π) 0) (sideCoord (g * π) s) - Φ t (π 0) (sideCoord π s) ∈ Λ := fun s => by
    refine (hc.eq_iff _ _).1 (Subtype.ext ?_)
    have hm := sideCoord_mem (T.ideal t) π s.2
    have hm' := sideCoord_mem (T.ideal t') (g * π) s.2
    rw [hc.apply_chart t' _ ⟨_, hm'⟩ hh' ((sideCoord_apply _ _ 0).trans rfl),
      hc.apply_chart t _ ⟨_, hm⟩ hh ((sideCoord_apply _ _ 0).trans rfl)]
    exact tetMap_gluingPerm ⟨_, hm⟩ (by simp [sideCoord_apply]) ⟨_, hm'⟩
      (sideCoord_comp π g s).symm
  have hcont : Continuous fun s : unitInterval => (⟨_, key s⟩ : Λ) :=
    ((hc.continuous_comp_sideCoord hh').sub (hc.continuous_comp_sideCoord hh)).subtype_mk _
  have hval : ∀ s : unitInterval, Φ t' ((g * π) 0) (sideCoord (g * π) s) =
      Φ t (π 0) (sideCoord π s) +
        (Φ t' ((g * π) 0) (sideCoord (g * π) 1) - Φ t (π 0) (sideCoord π 1)) := fun s => by
    have e : Φ t' ((g * π) 0) (sideCoord (g * π) s) - Φ t (π 0) (sideCoord π s) =
        Φ t' ((g * π) 0) (sideCoord (g * π) 1) - Φ t (π 0) (sideCoord π 1) :=
      congrArg Subtype.val (PreconnectedSpace.constant (inferInstance : PreconnectedSpace
          unitInterval)
        hcont (x := s) (y := 1))
    linear_combination e
  have h1 : Φ t' ((g * π) 0) (sideCoord (g * π) 1) - Φ t (π 0) (sideCoord π 1) =
      P t' (g (π 0)) (g (π 1)) - P t (π 0) (π 1) := by
    rw [hc.corner t' _ hh', hc.corner t _ hh]
    rfl
  simp only [h1] at hval
  refine ⟨_, h1 ▸ key 1, fun g' hg => ?_⟩
  subst hg
  have hcorner : ∀ (u : T.Tet) (σ : Perm (Fin 4)), T.cuspAt u (σ 0) = h →
      Φ u (σ 0) (sideCoord σ 0) = P u (σ 0) (σ 3) := fun u σ hu => by
    have := hc.corner u (σ * swap 1 3) (by simpa [Perm.mul_apply, swap_apply_def] using hu)
    simpa [sideCoord_zero, Perm.mul_apply, swap_apply_def] using this
  refine ⟨?_, ?_, ?_⟩
  · have := hval 1
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, hc.corner t' _ hh', hc.corner t _ hh] at this
    simp only [Perm.mul_apply] at this ⊢
    exact this
  · have := hval 0
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, hcorner t' _ hh', hcorner t _ hh] at this
    simp only [Perm.mul_apply] at this ⊢
    exact this
  · have := hval ⟨1 / 2, by norm_num, by norm_num⟩
    rw [show ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2 from rfl,
      sideCoord_half, sideCoord_half] at this
    simp only [Perm.mul_apply] at this ⊢
    exact this

/-- An ordering that begins at `a` and has `b` in the third place. -/
theorem exists_ordering {a b : Fin 4} (hab : a ≠ b) :
    ∃ π : Perm (Fin 4), π 0 = a ∧ π 2 = b := by
  obtain ⟨π, -, rfl, rfl⟩ := exists_even_ordering a b hab
  exact ⟨π * swap 1 2, by simp [Perm.mul_apply, swap_apply_def], by simp [Perm.mul_apply]⟩

theorem sum_erase_erase {R : Type*} [AddCommMonoid R] (π : Perm (Fin 4)) (g : Fin 4 → R) :
    ∑ x ∈ (univ.erase (π 0)).erase (π 2), g x = g (π 1) + g (π 3) := by
  have : ∀ π : Perm (Fin 4), (univ.erase (π 0)).erase (π 2) = {π 1, π 3} := by decide +kernel
  rw [this, sum_pair (π.injective.ne (by decide))]

/-- The middles of glued sides differ by a translation of the group, and the shift is the same. -/
theorem middle_glue (hc : T.IsCuspChart z h Λ q P Φ) {t : T.Tet} {a b : Fin 4} (hab : a ≠ b)
    (hh : T.cuspAt t a = h) :
    middleShift P Φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 =
        middleShift P Φ t a b ∧
      q (Φ (T.neighbourSide t b).1 (T.gluingPerm t b a)
          (sideMiddle (T.gluingPerm t b a) (T.neighbourSide t b).2)) =
        q (Φ t a (sideMiddle a b)) := by
  obtain ⟨π, rfl, rfl⟩ := exists_ordering hab
  obtain ⟨l, hl, hg⟩ := hc.glue hh
  obtain ⟨h1, h3, hm⟩ := hg _ rfl
  rw [← T.gluingPerm_apply_self t (π 2)]
  refine ⟨?_, (hc.eq_iff _ _).2 (by rw [hm, add_sub_cancel_left]; exact hl)⟩
  have := sum_erase_erase (T.gluingPerm t (π 2) * π)
    (P (T.neighbourSide t (π 2)).1 (T.gluingPerm t (π 2) (π 0)))
  simp only [Perm.mul_apply] at this
  rw [middleShift, middleShift, hm, this, h1, h3, sum_erase_erase]
  ring

/-- **The corners are the potentials of the side vectors**, up to one factor. -/
theorem exists_factor (hc : T.IsCuspChart z h Λ q P Φ) (D : T.Decoration)
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ t a b c, T.cuspAt t a = h → a ≠ b → a ≠ c →
      P t a b - P t a c = κ * D.sideLen t a b c := by
  classical
  let R : T.Tet × Fin 4 → ℂ → Prop := fun x κ => ∀ b c, x.2 ≠ b → x.2 ≠ c →
    P x.1 x.2 b - P x.1 x.2 c = κ * D.sideLen x.1 x.2 b c
  have hlen : ∀ t (π : Perm (Fin 4)), D.sideLen t (π 0) (π 1) (π 3) ≠ 0 := fun t π =>
    div_ne_zero (D.w_ne t (π.injective.ne (by decide))) (mul_ne_zero
      (D.w_ne t (π.injective.ne (by decide))) (D.w_ne t (π.injective.ne (by decide))))
  have hex : ∀ x : T.Tet × Fin 4, T.cuspAt x.1 x.2 = h → ∃ κ, κ ≠ 0 ∧ R x κ := by
    rintro ⟨t, a⟩ hh
    obtain ⟨π, hπ, rfl, -⟩ := exists_even_ordering a (a + 1) ((by decide : ∀ a : Fin 4, a ≠ a +
        1) a)
    have h1 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h2 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h3 : π 0 ≠ π 3 := π.injective.ne (by decide)
    have hl : D.sideLen t (π 0) (π 2) (π 1) ≠ 0 :=
      div_ne_zero (D.w_ne t (π.injective.ne (by decide))) (mul_ne_zero (D.w_ne t h2) (D.w_ne t h1))
    set κ := (P t (π 0) (π 2) - P t (π 0) (π 1)) / D.sideLen t (π 0) (π 2) (π 1)
    have e2 : P t (π 0) (π 2) - P t (π 0) (π 1) = κ * D.sideLen t (π 0) (π 2) (π 1) :=
      (div_mul_cancel₀ _ hl).symm
    have e3 : P t (π 0) (π 3) - P t (π 0) (π 1) = κ * D.sideLen t (π 0) (π 3) (π 1) := by
      have hp := D.sideLen_shape hz t π
      rw [hπ] at hp
      have hp0 : edgeParameters (z t) (leadingEdge π).parameterIndex ≠ 0 := by
        rw [D.edgeParameters_eq hz]
        exact neg_ne_zero.2 (div_ne_zero (D.pairProd_ne_zero _ _) (D.pairProd_ne_zero _ _))
      rw [hc.shape t π hπ hh, e2, D.sideLen_swap t (π 0) (π 1) (π 2),
        D.sideLen_swap t (π 0) (π 1) (π 3), hp]
      simp only [Units.val_one, zpow_neg, zpow_one]
      field_simp
    have hpot : ∀ b, π 0 ≠ b → P t (π 0) b - P t (π 0) (π 1) = κ * D.sideLen t (π 0) b (π 1) := by
      intro b hb
      obtain ⟨i, rfl⟩ := π.surjective b
      fin_cases i
      · exact absurd rfl hb
      · show P t (π 0) (π 1) - P t (π 0) (π 1) = κ * D.sideLen t (π 0) (π 1) (π 1)
        simp [Decoration.sideLen, Decoration.w, Hyperbolic.Spinor.omega, mul_comm]
      · exact e2
      · exact e3
    refine ⟨κ, div_ne_zero (sub_ne_zero.2 (hc.ne t π hπ hh).symm) hl, fun b c hb hcc => ?_⟩
    have := D.sideLen_add t hb h1 hcc
    linear_combination hpot b hb - hpot c hcc - κ * D.sideLen_swap t (π 0) c (π 1) + κ * this
  have huniq : ∀ x : T.Tet × Fin 4, ∀ κ κ', R x κ → R x κ' → κ = κ' := by
    rintro ⟨t, a⟩ κ κ' hκ hκ'
    obtain ⟨π, -, rfl, -⟩ := exists_even_ordering a (a + 1) ((by decide : ∀ a : Fin 4, a ≠ a + 1) a)
    have h1 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h3 : π 0 ≠ π 3 := π.injective.ne (by decide)
    exact mul_right_cancel₀ (hlen t π) ((hκ _ _ h1 h3).symm.trans (hκ' _ _ h1 h3))
  obtain ⟨x₀⟩ := nonempty_cuspTriangle h
  obtain ⟨κ, hκ, hR⟩ := hex x₀.1 x₀.2
  refine ⟨κ, hκ, fun t a b c hh => ?_⟩
  refine forall_cuspTriangle_of_step (P := fun x => R x κ) (fun f d hd hd' => ?_) x₀ hR
    ⟨(t, a), hh⟩ b c
  obtain ⟨π, hπ0, hπ2⟩ := exists_ordering hd
  subst hπ0
  have hh' : T.cuspAt (T.side (f, true)).1 (T.perm f (π 0)) = h := (cuspAt_perm hd).trans hd'
  obtain ⟨κ₁, -, hR₁⟩ := hex ((T.side (f, false)).1, π 0) hd'
  obtain ⟨κ₂, -, hR₂⟩ := hex ((T.side (f, true)).1, T.perm f (π 0)) hh'
  obtain ⟨l, -, hg⟩ := hc.glue (t := (T.side (f, false)).1) hd'
  obtain ⟨g1, g3, -⟩ := hg _ rfl
  rw [hπ2, gluingPerm_side_false, neighbourSide_side_false] at g1 g3
  have n : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun e => π.injective.ne e
  have m : ∀ {i j : Fin 4}, i ≠ j → T.perm f (π i) ≠ T.perm f (π j) := fun e =>
    (T.perm f).injective.ne (n e)
  have hlen' : D.sideLen (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 1)) (T.perm f (π 3)) =
      D.sideLen (T.side (f, false)).1 (π 0) (π 1) (π 3) := by
    have := D.sideLen_glue (T.side (f, false)).1 (a := π 0) (c := π 1) (d := π 3) (b := π 2)
      (n (by decide)) (n (by decide)) (n (by decide))
    rwa [hπ2, gluingPerm_side_false, neighbourSide_side_false] at this
  have e12 : κ₂ = κ₁ := by
    refine mul_right_cancel₀ (hlen (T.side (f, false)).1 π) ?_
    have e1 := hR₁ (π 1) (π 3) (n (by decide)) (n (by decide))
    have e2 := hR₂ (T.perm f (π 1)) (T.perm f (π 3)) (m (by decide)) (m (by decide))
    rw [hlen'] at e2
    linear_combination e1 - e2 + g1 - g3
  constructor <;> intro hR'
  · rwa [huniq _ _ _ hR' hR₁, ← e12]
  · rwa [huniq _ _ _ hR' hR₂, e12]

/-- Twice the middle of the corners of the side opposite to `b`. -/
theorem sum_erase_erase_eq {R : Type*} [AddCommGroup R] {a b : Fin 4} (hab : a ≠ b)
    (g : Fin 4 → R) :
    ∑ x ∈ (univ.erase a).erase b, g x = ∑ x ∈ univ.erase a, g x - g b :=
  eq_sub_iff_add_eq.2 (sum_erase_add _ _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩))

open Classical in
/-- **The translation of a cycle** on the cusp is in the group. -/
theorem factor_mul_pairing_mem (hc : T.IsCuspChart z h Λ q P Φ) (D : T.Decoration) {κ : ℂ}
    (hκ : ∀ t a b c, T.cuspAt t a = h → a ≠ b → a ≠ c →
      P t a b - P t a c = κ * D.sideLen t a b c)
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.cuspCycles h) :
    κ * T.cuspPairing D.sideVec (T.complexFlux φ) ∈ Λ := by
  have hψ := (isCuspCycle_of_mem hφ).map
  have hne : ∀ a : Fin 4, a ≠ a + 1 := by decide
  rw [cuspPairing_eq_sum (g := fun t a x => D.sideLen t a x (a + 1)) (fun t π hπ => by
    have h2 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h3 : π 0 ≠ π 3 := π.injective.ne (by decide)
    simp only [D.sideVec_of_even t hπ]
    linear_combination D.sideLen_add t h3 h2 (hne _)) hψ]
  -- a point over the middle of each side
  let m : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b => Φ t a (sideMiddle a b)
  let m₀ : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b =>
    Function.surjInv hc.surjective (q (m t a b))
  have hoff : ∀ t a b, T.cuspAt t a ≠ h → φ t a b = 0 := fun t a b ha =>
    eq_zero_of_mem_cuspCycles hφ ha b
  have hinv : ∀ X : T.Tet → Fin 4 → Fin 4 → ℂ,
      (∀ t a b, a ≠ b → T.cuspAt t a = h →
        X (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = X t a b) →
      ∑ t, ∑ a, ∑ b, (φ t a b : ℂ) * X t a b = 0 := fun X hX =>
    sum_eq_zero_of_glue (R := ℂ) (fun t a b => (φ t a b : ℂ) * X t a b)
      (fun t a => by simp [(isCuspCycle_of_mem hφ).apply_self]) fun t a b hab => by
        rw [(isCuspCycle_of_mem hφ).glue t a b hab]
        push_cast
        by_cases ha : T.cuspAt t a = h
        · rw [hX t a b hab ha, neg_mul]
        · simp [hoff t a b ha]
  have h0 : ∑ t, ∑ a, ∑ b, (φ t a b : ℂ) * middleShift P Φ t a b = 0 :=
    hinv _ fun t a b hab ha => (hc.middle_glue hab ha).1
  have h1 : ∑ t, ∑ a, ∑ b, (φ t a b : ℂ) * m₀ t a b = 0 :=
    hinv _ fun t a b hab ha => congrArg (Function.surjInv hc.surjective) (hc.middle_glue hab ha).2
  have hmem : ∀ t a b, m t a b - m₀ t a b ∈ Λ := fun t a b =>
    (hc.eq_iff _ _).1 (Function.surjInv_eq hc.surjective _).symm
  have hX : ∀ t a, ∑ b, (φ t a b : ℂ) * (m t a b - middleShift P Φ t a b) =
      -κ / 2 * ∑ b, (φ t a b : ℂ) * D.sideLen t a b (a + 1) := by
    intro t a
    by_cases ha : T.cuspAt t a = h
    · have e : ∀ b, (φ t a b : ℂ) * (m t a b - middleShift P Φ t a b) = (φ t a b : ℂ) *
          ((∑ x ∈ univ.erase a, P t a x - P t a (a + 1)) / 2) +
            -κ / 2 * ((φ t a b : ℂ) * D.sideLen t a b (a + 1)) := by
        intro b
        by_cases hab : a = b
        · subst hab
          simp [(isCuspCycle_of_mem hφ).apply_self]
        · simp only [m, middleShift, sum_erase_erase_eq hab]
          linear_combination -(φ t a b : ℂ) / 2 * hκ t a b (a + 1) ha hab (hne a)
      simp only [e, sum_add_distrib, ← sum_mul, ← mul_sum]
      have := hψ.sum_eq_zero t a
      simp only [complexFlux] at this
      rw [this]
      ring
    · simp [hoff t a _ ha]
  have key : κ * (-(∑ t, ∑ a, ∑ b, T.complexFlux φ t a b * D.sideLen t a b (a + 1)) / 2) =
      ∑ t, ∑ a, ∑ b, φ t a b • (m t a b - m₀ t a b) := by
    have : ∑ t, ∑ a, ∑ b, (φ t a b : ℂ) * (m t a b - middleShift P Φ t a b) =
        -κ / 2 * ∑ t, ∑ a, ∑ b, (φ t a b : ℂ) * D.sideLen t a b (a + 1) := by
      simp only [hX, mul_sum]
    simp only [zsmul_eq_mul, mul_sub, sum_sub_distrib, h0, h1, sub_zero, complexFlux] at this ⊢
    rw [this]
    ring
  rw [key]
  exact sum_mem fun t _ => sum_mem fun a _ => sum_mem fun b _ => zsmul_mem (hmem t a b) _

end IsCuspChart

end TuraevViro.GluedTetrahedra

end
