/-
An integral basis of the fluxes on all cusps.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspPairing
import Canon.Lemmas.LinearAlgebra.SquareDet

/-!
# An integral frame of the fluxes

With torus cusps the fluxes on the sides of all truncation triangles have an integral basis made
of the boundaries of all vertices but one on each cusp, two cycles on each cusp that give a basis
of its homology, and, for every triangle but one on each cusp, a flux with source at the triangle
and sink at the chosen one.

## Main definitions

* `TuraevViro.GluedTetrahedra.CuspFrame`: such choices.
* `TuraevViro.GluedTetrahedra.CuspFrame.matrix`: their coordinates on the sides.

## Main results

* `TuraevViro.GluedTetrahedra.CuspFrame.sqDet_matrix`: the frame is unimodular.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A side of a truncation triangle in each glued pair: a face and a vertex of its first side. -/
abbrev SideIndex : Type :=
  {x : T.Face × Fin 4 // x.2 ≠ (T.side (x.1, false)).2}

/-- The coordinates of a flux on the sides of the truncation triangles. -/
def sideCoords {R : Type*} (φ : T.Tet → Fin 4 → Fin 4 → R) (x : T.SideIndex) : R :=
  φ (T.side (x.1.1, false)).1 x.1.2 (T.side (x.1.1, false)).2

variable {T}

/-- Fluxes are determined by their coordinates. -/
theorem sideCoords_ext {R : Type*} [AddCommGroup R] {φ ψ : T.Tet → Fin 4 → Fin 4 → R}
    (hφ : ∀ t a, φ t a a = ψ t a a)
    (hgφ : ∀ t a b, a ≠ b →
      φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ t a b)
    (hgψ : ∀ t a b, a ≠ b →
      ψ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -ψ t a b)
    (h : T.sideCoords φ = T.sideCoords ψ) : φ = ψ := by
  funext t a b
  by_cases hab : a = b
  · exact hab ▸ hφ t a
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · exact congrFun h ⟨(f, a), hab⟩
  · obtain ⟨a, rfl⟩ := (T.perm f).surjective a
    have ha : a ≠ (T.side (f, false)).2 := fun e => hab (by rw [e, T.perm_apex])
    have h1 := hgφ (T.side (f, false)).1 a _ ha
    have h2 := hgψ (T.side (f, false)).1 a _ ha
    rw [neighbourSide_side_false, gluingPerm_side_false] at h1 h2
    rw [h1, h2]
    exact congrArg Neg.neg (congrFun h ⟨(f, a), ha⟩)

/-- Fluxes on a cusp are opposite at glued sides. -/
theorem glue_of_mem_cuspFluxes {h : T.Cusp} {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.cuspFluxes h) {t : T.Tet} {a b : Fin 4} (hab : a ≠ b) :
    φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ t a b := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact hφ.2.2 f a hab
  · obtain ⟨a, rfl⟩ := (T.perm f).surjective a
    have ha : a ≠ (T.side (f, false)).2 := fun e => hab (by rw [e, T.perm_apex])
    rw [neighbourSide_side_true, gluingPerm_side_true, Equiv.symm_apply_apply, hφ.2.2 f a ha,
      neg_neg]

variable (T) in
open Classical in
/-- Choices for an integral frame of the fluxes: a triangle and a vertex on each cusp, two cycles
on each cusp that are a basis of its homology, and fluxes with one source and the chosen sink. -/
structure CuspFrame where
  /-- The chosen triangle of a cusp. -/
  root : T.Cusp → T.Tet × Fin 4
  cuspAt_root : ∀ h, T.cuspAt (root h).1 (root h).2 = h
  /-- The chosen vertex of a cusp. -/
  point : T.Cusp → T.CuspVertex
  cusp_point : ∀ h, CuspVertex.cusp T (point h) = h
  /-- The two cycles of a cusp. -/
  cycle : T.Cusp × Bool → T.Tet → Fin 4 → Fin 4 → ℤ
  cycle_mem : ∀ x, cycle x ∈ T.cuspCycles x.1
  cycle_span : ∀ h, ∀ φ ∈ T.cuspCycles h, ∃ a b : ℤ,
    φ - (a • cycle (h, false) + b • cycle (h, true)) ∈ LinearMap.range (T.boundaryMap h)
  cycle_ind : ∀ h, ∀ a b : ℤ,
    a • cycle (h, false) + b • cycle (h, true) ∈ LinearMap.range (T.boundaryMap h) → a = 0 ∧ b = 0
  /-- The flux from a triangle to the chosen one of its cusp. -/
  lift : T.Tet × Fin 4 → T.Tet → Fin 4 → Fin 4 → ℤ
  lift_mem : ∀ x, lift x ∈ T.cuspFluxes (T.cuspAt x.1 x.2)
  sum_lift : ∀ x y : T.Tet × Fin 4, ∑ b, lift x y.1 y.2 b =
    (if y = x then 1 else 0) - if y = root (T.cuspAt x.1 x.2) then 1 else 0

open Classical in
/-- Fluxes from every triangle to any chosen one of its cusp. -/
theorem exists_lift {h : T.Cusp} (x₀ x : T.CuspTriangle h) :
    ∃ φ ∈ T.cuspFluxes h, ∀ y : T.Tet × Fin 4,
      ∑ b, φ y.1 y.2 b = (if y = x.1 then 1 else 0) - if y = x₀.1 then 1 else 0 := by
  refine forall_cuspTriangle_of_step (h := h) (P := fun z => ∃ φ ∈ T.cuspFluxes h, ∀ y,
    ∑ b, φ y.1 y.2 b = (if y = z then 1 else 0) - if y = x₀.1 then 1 else 0) ?_ x₀
    ⟨0, zero_mem _, fun y => by simp⟩ x
  intro f a ha hh
  have hd : ∀ y : T.Tet × Fin 4, ∑ b, sideDelta (f, a) y.1 y.2 b =
      (if y = ((T.side (f, false)).1, a) then 1 else 0) -
        if y = ((T.side (f, true)).1, T.perm f a) then 1 else 0 := by
    rintro ⟨t, c⟩
    simp only [sideDelta, sum_sub_distrib, Prod.mk.injEq, ite_and]
    congr 1 <;> split_ifs <;> simp
  have hm : sideDelta (f, a) ∈ T.cuspFluxes h := sideDelta_mem ⟨(f, a), ha, hh⟩
  constructor <;> rintro ⟨φ, hφ, hs⟩
  · refine ⟨φ - sideDelta (f, a), sub_mem hφ hm, fun y => ?_⟩
    simp only [Pi.sub_apply, sum_sub_distrib, hs, hd]
    ring
  · refine ⟨φ + sideDelta (f, a), add_mem hφ hm, fun y => ?_⟩
    simp only [Pi.add_apply, sum_add_distrib, hs, hd]
    ring

open Classical in
/-- Torus cusps have frames. -/
theorem IsTorusCusped.nonempty_cuspFrame (hT : T.IsTorusCusped) : Nonempty (T.CuspFrame) := by
  let x₀ : ∀ h : T.Cusp, T.CuspTriangle h := fun h => (nonempty_cuspTriangle h).some
  choose φ₁ φ₂ h₁ h₂ hspan hind using hT.exists_cusp_basis
  choose l hl hsum using fun x : T.Tet × Fin 4 => exists_lift (x₀ (T.cuspAt x.1 x.2)) ⟨x, rfl⟩
  have hne : ∀ a : Fin 4, a ≠ a + 1 := by decide
  exact ⟨{
    root := fun h => (x₀ h).1
    cuspAt_root := fun h => (x₀ h).2
    point := fun h => T.vertexAt ⟨((x₀ h).1.1, (x₀ h).1.2, (x₀ h).1.2 + 1), hne _⟩
    cusp_point := fun h => (x₀ h).2
    cycle := fun x => bif x.2 then φ₂ x.1 else φ₁ x.1
    cycle_mem := fun x => by obtain ⟨h, _ | _⟩ := x <;> simp [h₁, h₂]
    cycle_span := hspan
    cycle_ind := hind
    lift := l
    lift_mem := hl
    sum_lift := hsum }⟩

namespace CuspFrame

variable (F : T.CuspFrame)

/-- The vertices that are not chosen. -/
abbrev FreeVertex : Type :=
  {v : T.CuspVertex // v ≠ F.point (CuspVertex.cusp T v)}

/-- The triangles that are not chosen. -/
abbrev FreeTriangle : Type :=
  {x : T.Tet × Fin 4 // x ≠ F.root (T.cuspAt x.1 x.2)}

instance : Fintype F.FreeVertex := Fintype.ofFinite _

instance : Fintype F.FreeTriangle := Fintype.ofFinite _

/-- The index of the frame: free vertices, two cycles on each cusp, free triangles. -/
abbrev Index : Type :=
  F.FreeVertex ⊕ (T.Cusp × Bool ⊕ F.FreeTriangle)

open Classical in
/-- The fluxes of the frame. -/
def flux : F.Index → T.Tet → Fin 4 → Fin 4 → ℤ
  | .inl v => T.boundaryMap (CuspVertex.cusp T v.1) (Pi.single ⟨v.1, rfl⟩ 1)
  | .inr (.inl x) => F.cycle x
  | .inr (.inr x) => F.lift x.1

/-- The coordinates of the frame on the sides. -/
def matrix : Matrix T.SideIndex F.Index ℤ :=
  Matrix.of fun x i => T.sideCoords (F.flux i) x

/-- All but one triangle on each cusp are free. -/
theorem card_freeTriangle :
    Fintype.card F.FreeTriangle + Fintype.card T.Cusp = 4 * Fintype.card T.Tet := by
  classical
  have e : Fintype.card {x : T.Tet × Fin 4 // ¬x ≠ F.root (T.cuspAt x.1 x.2)} =
      Fintype.card T.Cusp := Fintype.card_congr
    { toFun := fun x => T.cuspAt x.1.1 x.1.2
      invFun := fun h => ⟨F.root h, by rw [F.cuspAt_root]; simp⟩
      left_inv := fun x => Subtype.ext (not_not.1 x.2).symm
      right_inv := F.cuspAt_root }
  rw [← e, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _), Fintype.card_prod,
    Fintype.card_fin, mul_comm]

/-- All but one vertex on each cusp are free. -/
theorem card_freeVertex :
    Fintype.card F.FreeVertex + Fintype.card T.Cusp = Fintype.card T.CuspVertex := by
  classical
  have e : Fintype.card {v : T.CuspVertex // ¬v ≠ F.point (CuspVertex.cusp T v)} =
      Fintype.card T.Cusp := Fintype.card_congr
    { toFun := fun x => CuspVertex.cusp T x.1
      invFun := fun h => ⟨F.point h, by rw [F.cusp_point]; simp⟩
      left_inv := fun x => Subtype.ext (not_not.1 x.2).symm
      right_inv := F.cusp_point }
  rw [← e, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _)]

/-- The frame has as many vectors as there are sides. -/
theorem card_index (hT : T.IsTorusCusped) :
    Fintype.card T.SideIndex = Fintype.card F.Index := by
  classical
  have hside : Fintype.card T.SideIndex + Fintype.card T.Face =
      4 * Fintype.card T.Face := by
    have e : Fintype.card {x : T.Face × Fin 4 // ¬x.2 ≠ (T.side (x.1, false)).2} =
        Fintype.card T.Face := Fintype.card_congr
      { toFun := fun x => x.1.1
        invFun := fun f => ⟨(f, (T.side (f, false)).2), by simp⟩
        left_inv := fun x => by
          obtain ⟨⟨f, a⟩, ha⟩ := x
          simp only [not_not] at ha
          simp [ha]
        right_inv := fun f => rfl }
    rw [← e, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _), Fintype.card_prod,
      Fintype.card_fin, e, mul_comm]
  have hface : 4 * Fintype.card T.Tet = 2 * Fintype.card T.Face := by
    have := Fintype.card_congr T.side
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
    omega
  have hroot := F.card_freeTriangle
  have hpoint := F.card_freeVertex
  rw [card_cuspVertex hT.1, hT.card_edge_eq_card_tet] at hpoint
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

open Classical in
/-- Every integral flux is an integral combination of the frame. -/
theorem exists_combination (ψ : T.SideIndex → ℤ) :
    ∃ c : F.Index → ℤ, T.sideCoords (∑ i, c i • F.flux i) = ψ := by
  -- the flux with these coordinates
  let φ : T.Tet → Fin 4 → Fin 4 → ℤ := ∑ x, ψ x • sideDelta x.1
  have hcoords : T.sideCoords φ = ψ := by
    funext y
    simp only [sideCoords, φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single y]
    · simp only [sideDelta, Prod.mk.injEq]
      rw [if_pos trivial, if_neg]
      · ring
      · rintro ⟨e1, -, e3⟩
        simpa using T.side.injective
          (Prod.ext e1 e3 : T.side (y.1.1, false) = T.side (y.1.1, true))
    · intro x _ hxy
      simp only [sideDelta, Prod.mk.injEq]
      rw [if_neg, if_neg]
      · ring
      · rintro ⟨e1, -, e3⟩
        simpa using T.side.injective
          (Prod.ext e1 e3 : T.side (y.1.1, false) = T.side (x.1.1, true))
      · rintro ⟨e1, e2, e3⟩
        have := T.side.injective (Prod.ext e1 e3 : T.side (y.1.1, false) = T.side (x.1.1, false))
        exact hxy (Subtype.ext (Prod.ext (Prod.ext_iff.1 this).1.symm e2.symm))
    · simp
  -- its sums in the triangles, and their sum on each cusp
  let s : T.Tet × Fin 4 → ℤ := fun y => ∑ b, φ y.1 y.2 b
  have hs : ∀ h, ∑ y with T.cuspAt y.1 y.2 = h, s y = 0 := by
    intro h
    simp only [s, φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_congr rfl fun y _ => sum_comm (s := univ) (t := univ), sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp only [← mul_sum]
    rw [show (∑ y with T.cuspAt y.1 y.2 = h, ∑ b, sideDelta x.1 y.1 y.2 b) =
      ∑ y with T.cuspAt y.1 y.2 = h,
        ((if y = ((T.side (x.1.1, false)).1, x.1.2) then 1 else 0) -
          if y = ((T.side (x.1.1, true)).1, T.perm x.1.1 x.1.2) then 1 else 0) from
      sum_congr rfl fun y _ => by
        obtain ⟨t, c⟩ := y
        simp only [sideDelta, sum_sub_distrib, Prod.mk.injEq, ite_and]
        congr 1 <;> split_ifs <;> simp]
    simp [sum_sub_distrib, sum_ite_eq', cuspAt_perm x.2]
  -- take away the lifts
  let φ' : T.Tet → Fin 4 → Fin 4 → ℤ := φ - ∑ x : F.FreeTriangle, s x.1 • F.lift x.1
  have hφ' : ∀ y : T.Tet × Fin 4, ∑ b, φ' y.1 y.2 b = 0 := by
    intro y
    simp only [φ', Pi.sub_apply, sum_sub_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm (s := (univ : Finset (Fin 4))) (t := (univ : Finset F.FreeTriangle))]
    simp only [← mul_sum, F.sum_lift]
    rw [← sum_subtype ({x | x ≠ F.root (T.cuspAt x.1 x.2)} : Finset (T.Tet × Fin 4)) (by simp)
      (fun x => s x * ((if y = x then 1 else 0) -
        if y = F.root (T.cuspAt x.1 x.2) then 1 else 0))]
    rw [sub_eq_zero, sum_filter, sum_congr rfl fun x _ => show (if x ≠ F.root (T.cuspAt x.1 x.2)
      then s x * ((if y = x then 1 else 0) - if y = F.root (T.cuspAt x.1 x.2) then 1 else 0)
      else 0) = (if y = x then s x else 0) -
        (if y = F.root (T.cuspAt x.1 x.2) then s x else 0) by
      by_cases hx : x = F.root (T.cuspAt x.1 x.2)
      · rw [if_neg (not_not.2 hx), ← hx]; simp
      · rw [if_pos hx, mul_sub, mul_ite, mul_ite, mul_one, mul_zero],
      sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)]
    by_cases hy : y = F.root (T.cuspAt y.1 y.2)
    · rw [← sum_filter, sum_congr
        (s₂ := ({x | T.cuspAt x.1 x.2 = T.cuspAt y.1 y.2} : Finset (T.Tet × Fin 4)))
        (Finset.ext fun x => by
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨fun e => ?_, fun e => by rwa [e]⟩
          rw [e, F.cuspAt_root]) (fun _ _ => rfl), hs, sub_zero]
    · rw [sum_eq_zero fun x _ => if_neg fun e => hy ?_, sub_zero]
      rw [e, F.cuspAt_root]
  -- the parts on the cusps are cycles
  let part : T.Cusp → T.Tet → Fin 4 → Fin 4 → ℤ := fun h t a b =>
    if T.cuspAt t a = h then φ' t a b else 0
  have hglue : ∀ f a, a ≠ (T.side (f, false)).2 →
      φ' (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -φ' (T.side (f, false)).1 a (T.side (f, false)).2 := by
    intro f a ha
    simp only [φ', φ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_sub']
    rw [← sum_neg_distrib, ← sum_neg_distrib]
    refine congrArg₂ (· - ·) (sum_congr rfl fun x _ => ?_) (sum_congr rfl fun x _ => ?_)
    · rw [((sideDelta_mem (h := T.cuspAt (T.side (x.1.1, false)).1 x.1.2) ⟨x.1, x.2, rfl⟩).2.2
        f a ha), mul_neg]
    · rw [((F.lift_mem x.1).2.2 f a ha), mul_neg]
  have hself : ∀ t a, φ' t a a = 0 := by
    intro t a
    simp only [φ', φ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_zero fun x _ => by
        rw [(sideDelta_mem (h := T.cuspAt (T.side (x.1.1, false)).1 x.1.2) ⟨x.1, x.2, rfl⟩).1 t a,
          mul_zero],
      sum_eq_zero fun x _ => by rw [(F.lift_mem x.1).1 t a, mul_zero], sub_zero]
  have hpart : ∀ h, part h ∈ T.cuspCycles h := by
    intro h
    refine mem_cuspCycles_of_face (fun t a => ?_) (fun t a => ?_) (fun f a ha => ?_)
      (fun t a hta b => if_neg hta)
    · simp [part, hself]
    · by_cases hta : T.cuspAt t a = h
      · simpa [part, hta] using hφ' (t, a)
      · simp [part, hta]
    · simp only [part, cuspAt_perm ha]
      split_ifs
      · exact hglue f a ha
      · simp
  choose a b hab using fun h => F.cycle_span h (part h) (hpart h)
  choose u hu using hab
  let w : (h : T.Cusp) → T.CuspPoint h → ℤ := fun h v =>
    u h v - u h ⟨F.point h, F.cusp_point h⟩
  have hw : ∀ h, T.boundaryMap h (w h) = T.boundaryMap h (u h) := by
    intro h
    rw [show w h = u h - fun _ => u h ⟨F.point h, F.cusp_point h⟩ from rfl, map_sub,
      boundaryMap_const (fun _ => u h ⟨F.point h, F.cusp_point h⟩) (fun _ _ => rfl), sub_zero]
  refine ⟨Sum.elim (fun v => w (CuspVertex.cusp T v.1) ⟨v.1, rfl⟩)
    (Sum.elim (fun x => bif x.2 then b x.1 else a x.1) fun x => s x.1), ?_⟩
  rw [← hcoords]
  refine congrArg T.sideCoords ?_
  have hsplit : φ = (∑ h, part h) + ∑ x : F.FreeTriangle, s x.1 • F.lift x.1 := by
    rw [← sub_eq_iff_eq_add]
    funext t c d
    simp [part, φ', Finset.sum_apply, Finset.sum_ite_eq]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  refine (congrArg₂ (· + ·) ?_ rfl).trans hsplit.symm
  have e1 : ∀ h, part h = (a h • F.cycle (h, false) + b h • F.cycle (h, true)) +
      T.boundaryMap h (w h) := fun h => by rw [hw, hu, add_sub_cancel]
  rw [sum_congr rfl fun h _ => e1 h, sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun h _ => by rw [Fintype.sum_bool, add_comm]; rfl
  · rw [← sum_fiberwise (g := fun v : F.FreeVertex => CuspVertex.cusp T v.1)]
    refine sum_congr rfl fun h _ => ?_
    conv_rhs => rw [← univ_sum_single (w h), map_sum]
    have hne : ∀ p ∈ (univ : Finset (T.CuspPoint h)),
        T.boundaryMap h (Pi.single p (w h p)) ≠ 0 → p.1 ≠ F.point h := fun p _ hp hv => hp (by
      rw [show p = ⟨F.point h, F.cusp_point h⟩ from Subtype.ext hv, show w h ⟨_, _⟩ = 0 from
        sub_self _, Pi.single_zero, map_zero])
    rw [← sum_filter_of_ne hne]
    refine sum_bij (fun v hv => ⟨v.1, (mem_filter.1 hv).2⟩) ?_ ?_ ?_ ?_
    · intro v hv
      have he := (mem_filter.1 hv).2
      simp only [mem_filter, mem_univ, true_and]
      exact he ▸ v.2
    · intro v₁ _ v₂ _ e
      exact Subtype.ext (congrArg (fun p : T.CuspPoint h => p.1) e)
    · intro p hp
      refine ⟨⟨p.1, by rw [p.2]; exact (mem_filter.1 hp).2⟩, by simp [p.2], Subtype.ext rfl⟩
    · intro v hv
      obtain rfl := (mem_filter.1 hv).2
      show _ • T.boundaryMap _ (Pi.single _ 1) = _
      rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      rfl

/-- **The frame is unimodular.** -/
theorem sqDet_matrix [DecidableEq F.Index]
    (hT : T.IsTorusCusped) : F.matrix.sqDet = 1 := by
  classical
  choose c hc using fun x : T.SideIndex => F.exists_combination (Pi.single x 1)
  refine F.matrix.sqDet_eq_one_of_mul_eq_one (Matrix.of fun i x => c x i) (F.card_index hT) ?_
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, ← Pi.single_apply, ← congrFun (hc x) y]
  simp [matrix, sideCoords, Finset.sum_apply, mul_comm]

end CuspFrame

end TuraevViro.GluedTetrahedra

end
