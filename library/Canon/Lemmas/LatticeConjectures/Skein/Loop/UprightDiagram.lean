/-
An upright coupon over a centred row, with one ribbon on its top base.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeObjects
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCoupon

/-!
# Diagrams of upright coupons

A square of the plane of the centres with horizontal and vertical sides, straight ribbons from
the points of a centred row up to its bottom base and one straight ribbon from its top base up to
a point of the top form a diagram, whatever the profiles of the square and of the ribbons are.

## Main definitions

* `LatticeConjectures.Skein.uprightGraph`: the graph of one coupon with ribbons below it and one
  above it.
* `LatticeConjectures.Skein.uprightPlace`, `LatticeConjectures.Skein.uprightHeight`: the places and
  the heights of its straight ribbons.

## Main results

* `LatticeConjectures.Skein.exists_uprightDiagram`: the diagram and its figure.
* `LatticeConjectures.Skein.curveFigureOn_map_plane`: maps that keep the plane of the centres
  and the figures of ribbons in it.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

open RibbonGraphB

variable {n : ℕ}

/-- The ribbon graph of one coupon with `n` ribbons below it, in order, and one above it. -/
abbrev uprightGraph (dirs : Fin n → Bool) (d : Bool) : RibbonGraphB where
  ribbons := n + 1
  coupons := 1
  dir := Fin.lastCases d dirs
  annular _ := false
  legs _ top := if top then [(Fin.last n, false)]
    else (List.finRange n).map fun j => (j.castSucc, true)
  legs_nodup _ top := by
    cases top
    · exact (List.nodup_finRange n).map fun i j h =>
        Fin.castSucc_injective _ (congrArg Prod.fst h)
    · exact List.nodup_singleton _
  legs_disjoint c top c' top' h := by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp_all
  annular_not_leg r e _ top h := by simp at h

/-- The free bases of an upright coupon are the bottom bases of the ribbons below it and the top
base of the ribbon above it. -/
theorem uprightGraph_isFree_iff (dirs : Fin n → Bool) (d : Bool) (b : Fin (n + 1) × Bool) :
    (uprightGraph dirs d).IsFree b ↔
      (b.2 = true ∧ b.1 = Fin.last n) ∨ (b.2 = false ∧ b.1 ≠ Fin.last n) := by
  have h : (uprightGraph dirs d).IsFree b ↔
      b ∉ (List.finRange n).map (fun j => (j.castSucc, true)) ∧
        b ∉ [((Fin.last n : Fin (n + 1)), false)] := by
    refine ⟨fun h => ⟨h.2 (0 : Fin 1) false, h.2 (0 : Fin 1) true⟩, fun h => ⟨rfl, fun c top => ?_⟩⟩
    cases top
    · exact h.1
    · exact h.2
  rw [h]
  obtain ⟨r, e⟩ := b
  induction r using Fin.lastCases with
  | last => cases e <;> simp [Fin.castSucc_ne_last]
  | cast j => cases e <;> simp [Fin.castSucc_ne_last]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The object on the bottom base of an upright coupon over a row is that of the row. -/
theorem uprightGraph_baseColour_false (A : Boundary V) (X : V) (d : Bool) (c : Fin 1) :
    (uprightGraph (fun j => (A.pointList.get j).2.2.2) d).baseColour
      (Fin.lastCases X fun j => (A.pointList.get j).2.2.1) c false = A.evalObj := by
  refine congrArg tensorList ?_
  change ((List.finRange A.pointList.length).map fun j => (j.castSucc, true)).map _ =
    A.pointList.map Boundary.ptObj
  conv_rhs => rw [← List.map_get_finRange A.pointList, List.map_map]
  refine List.map_map.trans (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp, legColour, Boundary.ptObj]
  have hu : (uprightGraph (fun j => (A.pointList.get j).2.2.2) d).upward (j.castSucc, true)
      (!false) = (A.pointList.get j).2.2.2 := by
    simp only [upward, Fin.lastCases_castSucc]
    cases (A.pointList.get j).2.2.2 <;> rfl
  rw [hu]
  have he : (Fin.lastCases X (fun j => (A.pointList.get j).2.2.1) j.castSucc : V) =
      (A.pointList.get j).2.2.1 := Fin.lastCases_castSucc j
  rcases Bool.eq_false_or_eq_true (A.pointList.get j).2.2.2 with hd | hd
  · simpa only [hd, if_true] using he
  · simpa only [hd, Bool.false_eq_true, if_false] using congrArg (fun Z : V => Zᘁ) he

/-- The object on the top base of an upright coupon is that of its one ribbon. -/
theorem uprightGraph_baseColour_true (dirs : Fin n → Bool) (cols : Fin n → V) (X : V) (d : Bool)
    (c : Fin 1) :
    (uprightGraph dirs d).baseColour (Fin.lastCases X cols) c true =
      TangleB.RibbonCat.signedObj (X, d) := by
  change tensorList ([((Fin.last n : Fin (n + 1)), false)].map _) = _
  simp only [List.map_cons, List.map_nil, legColour]
  have hu : (uprightGraph dirs d).upward ((Fin.last n : Fin (n + 1)), false) (!true) = d := by
    simp only [upward, Fin.lastCases_last]
    cases d <;> rfl
  rw [hu]
  have he : (Fin.lastCases X cols (Fin.last n) : V) = X := Fin.lastCases_last
  cases d
  · exact congrArg (fun Z : V => Zᘁ) he
  · exact he

/-- The derivative of a square of the plane of the centres with horizontal and vertical sides. -/
theorem fderiv_uprightSquare {ρ η : ℝ → ℝ} (hρ : Differentiable ℝ ρ) (hη : Differentiable ℝ η)
    (q w : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => ((1 / 2 : ℝ), ρ q.1, η q.2)) q w =
      (0, deriv ρ q.1 * w.1, deriv η q.2 * w.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ρ q.1)
      (deriv ρ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hρ q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => η q.2)
      (deriv η q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hη q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd
  rw [((hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (h1.prodMk h2)).fderiv]
  simp

/-- A square with horizontal and vertical sides is immersed where its profiles have nonzero
derivatives. -/
theorem injective_fderiv_uprightSquare {ρ η : ℝ → ℝ} (hρ : Differentiable ℝ ρ)
    (hη : Differentiable ℝ η) {q : ℝ × ℝ} (h1 : deriv ρ q.1 ≠ 0) (h2 : deriv η q.2 ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => ((1 / 2 : ℝ), ρ q.1, η q.2)) q) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [fderiv_uprightSquare hρ hη] at hw
  simp only [Prod.mk_eq_zero, mul_eq_zero, h1, h2, false_or] at hw
  exact Prod.ext hw.2.1 hw.2.2

/-! ### The straight ribbons -/

/-- The places of the straight ribbons of an upright coupon: those of the points below it and the
place `y` of the ribbon above it. -/
def uprightPlace (A : Boundary V) (y : ℝ) : Fin (A.pointList.length + 1) → ℝ :=
  Fin.lastCases y fun j => (A.pointList.get j).1.2

/-- The heights of the straight ribbons of an upright coupon: `f` below it and `g` above it. -/
def uprightHeight (f g : ℝ → ℝ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.lastCases g fun _ => f

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The places of the ribbons below an upright coupon are those of their points. -/
@[simp]
theorem uprightPlace_castSucc (A : Boundary V) (y : ℝ) (j : Fin A.pointList.length) :
    uprightPlace A y j.castSucc = (A.pointList.get j).1.2 :=
  Fin.lastCases_castSucc j

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The place of the ribbon above an upright coupon. -/
@[simp]
theorem uprightPlace_last (A : Boundary V) (y : ℝ) :
    uprightPlace A y (Fin.last A.pointList.length) = y :=
  Fin.lastCases_last

/-- The heights of a ribbon below an upright coupon. -/
@[simp]
theorem uprightHeight_castSucc (f g : ℝ → ℝ) (j : Fin n) :
    uprightHeight f g j.castSucc = f :=
  Fin.lastCases_castSucc j

/-- The heights of the ribbon above an upright coupon. -/
@[simp]
theorem uprightHeight_last (f g : ℝ → ℝ) : uprightHeight f g (Fin.last n) = g :=
  Fin.lastCases_last

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- When the points and the top ribbon lie over the square, every ribbon ends at a point of a
base. -/
theorem exists_root_uprightPlace {A : Boundary V} {y : ℝ} {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hwin : ∀ a ∈ A.pts, a.1.2 ∈ Ioo (ρ 0) (ρ 1)) (hy : y ∈ Ioo (ρ 0) (ρ 1)) :
    (∀ r, uprightPlace A y r ∈ Ioo (ρ 0) (ρ 1)) ∧
      ∀ r, ∃ x ∈ Ioo (0 : ℝ) 1, ρ x = uprightPlace A y r := by
  have h : ∀ r, uprightPlace A y r ∈ Ioo (ρ 0) (ρ 1) := fun r => by
    induction r using Fin.lastCases with
    | last => simpa using hy
    | cast j => simpa using hwin _ (A.get_pointList_mem j)
  exact ⟨h, fun r => intermediate_value_Ioo zero_le_one hρ.continuousOn (h r)⟩

/-- The velocity of a straight ribbon in the plane of the centres. -/
theorem deriv_upright {h : ℝ → ℝ} (hh : Differentiable ℝ h) (y s : ℝ) :
    deriv (fun s => ((1 / 2 : ℝ), y, h s)) s = (0, 0, deriv h s) :=
  ((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk (hh s).hasDerivAt)).deriv

/-- A straight ribbon that ends on a base of a square with horizontal and vertical sides, on the
side of that base, is attached to it. -/
theorem isLegAt_upright {ρ η h : ℝ → ℝ} (hρ : Differentiable ℝ ρ) (hη : Differentiable ℝ η)
    (hh : Differentiable ℝ h) {x y : ℝ} (hx : ρ x = y) {top : Bool}
    (hρd : 0 < deriv ρ x) (hηd : 0 < deriv η (level top)) (hhd : 0 < deriv h (level (!top)))
    (he : h (level (!top)) = η (level top)) :
    IsLegAt (fun s => ((1 / 2 : ℝ), y, h s)) (fun _ => (1, 0, 0))
      (fun q => ((1 / 2 : ℝ), ρ q.1, η q.2)) (!top) top x := by
  refine ⟨by simp only [he, hx], ⟨0, deriv h (level (!top)) / deriv η (level top),
    div_pos hhd hηd, ?_⟩, ?_⟩
  · rw [deriv_upright hh]
    simp only [fderiv_uprightSquare hρ hη]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    · cases top <;> simp [outward] <;> field_simp
  · simp only [fderiv_uprightSquare hρ hη]
    simpa [det3] using mul_pos hρd hηd

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The straight ribbons of an upright coupon are attached to its bases in their order. -/
theorem legs_attached_upright {A : Boundary V} (hA : A.IsCentred) {y : ℝ} (d : Bool)
    {f g ρ η : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hρ : Differentiable ℝ ρ) (hη : Differentiable ℝ η)
    (hρd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv ρ x) (hηd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv η x)
    (hfd : 0 < deriv f 1) (hgd : 0 < deriv g 0) (hf1 : f 1 = η 0) (hg0 : g 0 = η 1)
    (hwin : ∀ a ∈ A.pts, a.1.2 ∈ Ioo (ρ 0) (ρ 1)) (hy : y ∈ Ioo (ρ 0) (ρ 1)) (c : Fin 1)
    (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (fun s => ((1 / 2 : ℝ), uprightPlace A y b.1,
          uprightHeight f g b.1 s)) (fun _ => (1, 0, 0))
          (fun q => ((1 / 2 : ℝ), ρ q.1, η q.2)) b.2 top x)
        ((uprightGraph (fun j => (A.pointList.get j).2.2.2) d).legs c top) xs := by
  obtain ⟨-, hroot⟩ := exists_root_uprightPlace hρ.continuous hwin hy
  choose x hxI hx using hroot
  have hρm : StrictMonoOn ρ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    hρ.continuous.continuousOn fun x hx => hρd x (interior_subset hx)
  cases top
  · refine ⟨(List.finRange A.pointList.length).map fun j => x j.castSucc, ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      refine (List.pairwise_lt_finRange A.pointList.length).imp fun {i j} hij => ?_
      refine (hρm.lt_iff_lt (Ioo_subset_Icc_self (hxI _))
        (Ioo_subset_Icc_self (hxI _))).1 ?_
      rw [hx, hx]
      simpa using hA.get_pointList_lt hij
    · intro z hz
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
      exact hxI _
    · change List.Forall₂ _
        ((List.finRange A.pointList.length).map fun j => (j.castSucc, true)) _
      refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun j _ => ?_))
      simp only [uprightPlace_castSucc, uprightHeight_castSucc]
      exact isLegAt_upright (top := false) hρ hη hf ((hx _).trans (uprightPlace_castSucc A y j))
        (hρd _ (Ioo_subset_Icc_self (hxI _))) (hηd _ (level_mem_Icc _))
        (by simpa [level] using hfd) (by simp [level, hf1])
  · refine ⟨[x (Fin.last A.pointList.length)],
      List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
      fun z hz => by rw [List.mem_singleton.1 hz]; exact hxI _, ?_⟩
    change List.Forall₂ _
      [((Fin.last A.pointList.length : Fin (A.pointList.length + 1)), false)] _
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    simp only [uprightPlace_last, uprightHeight_last]
    exact isLegAt_upright (top := true) hρ hη hg ((hx _).trans (uprightPlace_last A y))
      (hρd _ (Ioo_subset_Icc_self (hxI _))) (hηd _ (level_mem_Icc _))
      (by simpa [level] using hgd) (by simp [level, hg0])

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The straight ribbons of an upright coupon have no common points and meet its square only at
their ends on it. -/
theorem upright_disjoint {A : Boundary V} (hA : A.IsCentred) {y : ℝ} (d : Bool)
    {f g ρ η : ℝ → ℝ} (hfm : StrictMonoOn f (Icc 0 1)) (hgm : StrictMonoOn g (Icc 0 1))
    (hηm : StrictMonoOn η (Icc 0 1)) (hf1 : f 1 = η 0) (hg0 : g 0 = η 1) :
    (∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      uprightPlace A y r = uprightPlace A y r' →
      uprightHeight f g r s = uprightHeight f g r' s' → r = r' ∧ s = s') ∧
    ∀ (r : Fin (A.pointList.length + 1)) (c : Fin 1), ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      ((1 / 2 : ℝ), uprightPlace A y r, uprightHeight f g r s) = (1 / 2, ρ q.1, η q.2) →
      ∃ e top, (r, e) ∈ (uprightGraph (fun j => (A.pointList.get j).2.2.2) d).legs c top ∧
        s = level e ∧ q.2 = level top := by
  have hη01 : η 0 < η 1 := hηm (by norm_num) (by norm_num) zero_lt_one
  have hfI : ∀ s ∈ Icc (0 : ℝ) 1, f s ≤ η 0 := fun s hs =>
    hf1 ▸ hfm.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  have hgI : ∀ s ∈ Icc (0 : ℝ) 1, η 1 ≤ g s := fun s hs =>
    hg0 ▸ hgm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  refine ⟨fun r r' s hs s' hs' h2 h3 => ?_, fun r c s hs q hq h => ?_⟩
  · induction r using Fin.lastCases with
    | last =>
      induction r' using Fin.lastCases with
      | last => exact ⟨rfl, hgm.injOn hs hs' (by simpa using h3)⟩
      | cast j =>
        simp only [uprightHeight_last, uprightHeight_castSucc] at h3
        linarith [hgI s hs, hfI s' hs']
    | cast i =>
      induction r' using Fin.lastCases with
      | last =>
        simp only [uprightHeight_last, uprightHeight_castSucc] at h3
        linarith [hfI s hs, hgI s' hs']
      | cast j =>
        simp only [uprightPlace_castSucc] at h2
        simp only [uprightHeight_castSucc] at h3
        exact ⟨by rw [hA.get_pointList_injective h2], hfm.injOn hs hs' h3⟩
  · obtain ⟨-, h3⟩ := Prod.mk.inj (Prod.mk.inj h).2
    have hq0 := hηm.monotoneOn (left_mem_Icc.2 zero_le_one) hq.2 hq.2.1
    have hq1 := hηm.monotoneOn hq.2 (right_mem_Icc.2 zero_le_one) hq.2.2
    induction r using Fin.lastCases with
    | last =>
      simp only [uprightHeight_last] at h3
      have e := hgI s hs
      refine ⟨false, true, by simp, hgm.injOn hs (level_mem_Icc _) ?_,
        hηm.injOn hq.2 (level_mem_Icc true) ?_⟩
      · simp only [level, Bool.false_eq_true, if_false, hg0]
        linarith
      · simp only [level, if_true]
        linarith
    | cast j =>
      simp only [uprightHeight_castSucc] at h3
      have e := hfI s hs
      refine ⟨true, false, List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩,
        hfm.injOn hs (level_mem_Icc _) ?_, hηm.injOn hq.2 (level_mem_Icc false) ?_⟩
      · simp only [level, if_true, hf1]
        linarith
      · simp only [level, Bool.false_eq_true, if_false]
        linarith

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The free ends of the straight ribbons of an upright coupon lie vertically over the points of
the two faces. -/
theorem upright_free_end {A P : Boundary V} (hA : A.IsCentred) {y : ℝ} {X : V} {d : Bool}
    (hP : P.pts = {((1 / 2, y), (1, 0), X, d)}) {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hg1 : g 1 = 1)
    (b : Fin (A.pointList.length + 1) × Bool)
    (hb : (uprightGraph (fun j => (A.pointList.get j).2.2.2) d).IsFree b) :
    ∃ top, ∃ a ∈ (if top then P else A).pts,
      Fin.lastCases (motive := fun _ => V) X (fun j => (A.pointList.get j).2.2.1) b.1 =
        a.2.2.1 ∧
      a.2.2.2 = (uprightGraph (fun j => (A.pointList.get j).2.2.2) d).upward b top ∧
      IsVerticalEnd (fun s => ((1 / 2 : ℝ), uprightPlace A y b.1, uprightHeight f g b.1 s))
        (fun _ => (1, 0, 0)) b.2 top a.1 a.2.1 := by
  obtain ⟨r, e⟩ := b
  rcases (uprightGraph_isFree_iff _ _ _).1 hb with ⟨he, hr⟩ | ⟨he, hr⟩
  · obtain rfl : e = true := he
    obtain rfl : r = Fin.last A.pointList.length := hr
    refine ⟨true, ((1 / 2, y), (1, 0), X, d), by simp [hP], by simp, ?_, ?_, by simp, ?_⟩
    · simp [upward]
    · simp [level, hg1]
    · simp
  · obtain rfl : e = false := he
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hr
    have hmem : A.pointList.get j ∈ A.pts := A.get_pointList_mem j
    obtain ⟨h1, h2⟩ := hA _ hmem
    simp only [List.get_eq_getElem] at h1 h2
    refine ⟨false, A.pointList.get j, hmem, by simp, ?_, ?_, ?_, ?_⟩
    · simp [upward]
    · simp [level, hf0, h1]
    · simp [h2]
    · simp [h1]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Every point of the two faces is the free end of a straight ribbon of an upright coupon. -/
theorem upright_covered {A P : Boundary V} (hA : A.IsCentred) {y : ℝ} {X : V} {d : Bool}
    (hP : P.pts = {((1 / 2, y), (1, 0), X, d)}) {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hg1 : g 1 = 1)
    (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) (ha : a ∈ (if top then P else A).pts) :
    ∃ b : Fin (A.pointList.length + 1) × Bool,
      (uprightGraph (fun j => (A.pointList.get j).2.2.2) d).IsFree b ∧
        ((1 / 2 : ℝ), uprightPlace A y b.1, uprightHeight f g b.1 (level b.2)) =
          (a.1.1, a.1.2, level top) := by
  cases top
  · obtain ⟨j, hj⟩ := List.get_of_mem (A.mem_pointList.2 ha)
    refine ⟨(j.castSucc, false), (uprightGraph_isFree_iff _ _ _).2
      (Or.inr ⟨rfl, Fin.castSucc_ne_last j⟩), ?_⟩
    have h1 := (hA _ (A.get_pointList_mem j)).1
    simp only [List.get_eq_getElem] at h1
    simp [← hj, level, hf0, h1]
  · have ha' : a ∈ P.pts := ha
    rw [hP] at ha'
    obtain rfl := ha'
    refine ⟨(Fin.last A.pointList.length, true),
      (uprightGraph_isFree_iff _ _ _).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
    simp [level, hg1]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Away from its free end a straight ribbon of an upright coupon has heights in the open
interval. -/
theorem uprightHeight_mem_Ioo (dirs : Fin n → Bool) (d : Bool) {f g : ℝ → ℝ}
    (hfm : StrictMonoOn f (Icc 0 1)) (hgm : StrictMonoOn g (Icc 0 1)) (hf0 : f 0 = 0)
    (hg1 : g 1 = 1) (hf1 : f 1 < 1) (hg0 : 0 < g 0) (r : Fin (n + 1)) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (h : ∀ e, (uprightGraph dirs d).IsFree (r, e) → s ≠ level e) :
    uprightHeight f g r s ∈ Ioo (0 : ℝ) 1 := by
  induction r using Fin.lastCases with
  | last =>
    have h1 : s ≠ 1 := by
      simpa [level] using h true ((uprightGraph_isFree_iff _ _ _).2 (Or.inl ⟨rfl, rfl⟩))
    rw [uprightHeight_last]
    exact ⟨hg0.trans_le (hgm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1),
      (hgm hs (right_mem_Icc.2 zero_le_one) (lt_of_le_of_ne hs.2 h1)).trans_eq hg1⟩
  | cast j =>
    have h1 : s ≠ 0 := by
      simpa [level] using h false ((uprightGraph_isFree_iff _ _ _).2
        (Or.inr ⟨rfl, Fin.castSucc_ne_last j⟩))
    rw [uprightHeight_castSucc]
    exact ⟨hf0.symm.trans_lt
        (hfm (left_mem_Icc.2 zero_le_one) hs (lt_of_le_of_ne hs.1 (Ne.symm h1))),
      (hfm.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2).trans_lt hf1⟩

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- The straight ribbons of an upright coupon as curves: those over the points and the one above
the coupon. -/
theorem upright_curveFigure (A : Boundary V) (y : ℝ) (X : V) (d : Bool) (f g : ℝ → ℝ) :
    (⨆ r : Fin (A.pointList.length + 1), curveFigure
        (fun s => ((1 / 2 : ℝ), uprightPlace A y r, uprightHeight f g r s))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward ((uprightGraph (fun j => (A.pointList.get j).2.2.2) d).dir r))
        (Fin.lastCases X (fun j => (A.pointList.get j).2.2.1) r)).1 =
      ((⨆ a ∈ A.pts, curveFigure (fun s => ((1 / 2 : ℝ), a.1.2, f s))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward a.2.2.2) a.2.2.1) ⊔
        curveFigure (fun s => ((1 / 2 : ℝ), y, g s)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (outward d) X).1 := by
  refine congrArg Prod.fst
    (le_antisymm (iSup_le fun r => ?_) (sup_le (iSup₂_le fun a ha => ?_) ?_))
  · induction r using Fin.lastCases with
    | last => exact le_sup_of_le_right (le_of_eq (by simp))
    | cast j => exact le_sup_of_le_left (le_iSup₂_of_le _ (A.get_pointList_mem j)
        (le_of_eq (by simp)))
  · obtain ⟨j, rfl⟩ := List.get_of_mem (A.mem_pointList.2 ha)
    exact le_iSup_of_le j.castSucc (le_of_eq (by simp))
  · exact le_iSup_of_le (Fin.last _) (le_of_eq (by simp))

section Diagrams

open RibbonGraphB.Diagram

/-- **An upright coupon over a row.** Straight ribbons with heights `f` rise from the points of a
centred row to the bottom base of a square of the plane of the centres with horizontal and
vertical sides, and one straight ribbon with heights `g` from its top base to the point of the
top. -/
theorem exists_uprightDiagram {A P : Boundary V} (hA : A.IsCentred) {y : ℝ} {X : V} {d : Bool}
    (hP : P.pts = {((1 / 2, y), (1, 0), X, d)}) (p : A.evalObj ⟶ TangleB.RibbonCat.signedObj (X, d))
    {f g ρ η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hρ : ContDiff ℝ ∞ ρ)
    (hη : ContDiff ℝ ∞ η) (hfd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv f s)
    (hgd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv g s)
    (hρd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv ρ x) (hηd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv η x)
    (hρI : 0 < ρ 0 ∧ ρ 1 < 1) (hf0 : f 0 = 0) (hf1 : f 1 = η 0) (hg0 : g 0 = η 1)
    (hg1 : g 1 = 1) (hwin : ∀ a ∈ A.pts, a.1.2 ∈ Ioo (ρ 0) (ρ 1))
    (hy : y ∈ Ioo (ρ 0) (ρ 1)) :
    ∃ (D : Diagram A P) (c : Fin D.graph.coupons)
      (Y : Fin D.graph.ribbons → ℝ) (H : Fin D.graph.ribbons → ℝ → ℝ),
      (∀ c', c' = c) ∧
      (∀ r, (r, false) ∈ D.graph.legs c true ∨ (r, true) ∈ D.graph.legs c false) ∧
      (∀ r, StrictMonoOn (H r) (Icc 0 1)) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, Y r, H r s)) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.framing r s = (1, 0, 0)) ∧
      (∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)) ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk p ∧
      D.figure = ((⨆ a ∈ A.pts, curveFigure (fun s => ((1 / 2 : ℝ), a.1.2, f s))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward a.2.2.2) a.2.2.1) ⊔
        curveFigure (fun s => ((1 / 2 : ℝ), y, g s)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (outward d) X) ⊔
        ((∅, {(unitSquare.domRestrict (fun q => ((1 / 2 : ℝ), ρ q.1, η q.2)),
          Arrow.mk p)}) : Figure V) := by
  have hmono : ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → (∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv h x) →
      StrictMonoOn h (Icc 0 1) := fun hc hd => strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        hc.continuous.continuousOn fun x hx => hd x (interior_subset hx)
  obtain ⟨hηm, hρm, hfm, hgm⟩ := And.intro (hmono hη hηd)
    (And.intro (hmono hρ hρd) (And.intro (hmono hf hfd) (hmono hg hgd)))
  have hη0 : 0 < η 0 := hf1 ▸ hf0 ▸ hfm (by simp) (by simp) zero_lt_one
  have hη1 : η 1 < 1 := hg0 ▸ hg1 ▸ hgm (by simp) (by simp) zero_lt_one
  have hη01 : η 0 < η 1 := hηm (by norm_num) (by norm_num) zero_lt_one
  have hH : ∀ r : Fin (A.pointList.length + 1), ContDiff ℝ ∞ (uprightHeight f g r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (uprightHeight f g r) s :=
    Fin.lastCases (by simp only [uprightHeight_last]; exact ⟨hg, hgd⟩)
      fun j => by simp only [uprightHeight_castSucc]; exact ⟨hf, hfd⟩
  obtain ⟨hYwin, -⟩ := exists_root_uprightPlace hρ.continuous hwin hy
  obtain ⟨hinj, havoid⟩ := upright_disjoint (ρ := ρ) (y := y) hA d hfm hgm hηm hf1 hg0
  have hsq := fderiv_uprightSquare (hρ.differentiable (by simp)) (hη.differentiable (by simp))
  let D : Diagram A P :=
    { graph := uprightGraph (fun j => (A.pointList.get j).2.2.2) d
      colouring :=
        { ribbon := Fin.lastCases X fun j => (A.pointList.get j).2.2.1
          coupon := fun c => eqToHom (uprightGraph_baseColour_false A X d c) ≫ p ≫
            eqToHom (uprightGraph_baseColour_true _ _ X d c).symm }
      strand := fun r s => (1 / 2, uprightPlace A y r, uprightHeight f g r s)
      framing := fun _ _ => (1, 0, 0)
      plaque := fun _ q => (1 / 2, ρ q.1, η q.2)
      boundary_covered := upright_covered hA hP hf0 hg1
      plaque_upward := fun _ q hq => by rw [hsq]; simpa using hηd _ hq.2
      strand_contDiff := fun r => contDiff_const.prodMk (contDiff_const.prodMk (hH r).1)
      framing_contDiff := fun _ => contDiff_const
      plaque_contDiff := fun _ => contDiff_const.prodMk
        ((hρ.comp contDiff_fst).prodMk (hη.comp contDiff_snd))
      framing_independent := fun r s hs => by
        rw [deriv_upright ((hH r).1.differentiable (by simp))]
        exact linearIndependent_vertical (v := (1, 0)) (by simp) ((hH r).2 s hs).ne'
      plaque_immersion := fun _ q hq =>
        injective_fderiv_uprightSquare (hρ.differentiable (by simp)) (hη.differentiable (by simp))
          (hρd _ hq.1).ne' (hηd _ hq.2).ne'
      annular_periodic := fun r hr => absurd hr (by simp)
      strand_injective := fun r r' s s' hs hs' h =>
        (hinj r r' s hs s' hs' (Prod.mk.inj (Prod.mk.inj h).2).1
          (Prod.mk.inj (Prod.mk.inj h).2).2).imp_right Or.inl
      plaque_injective := fun c c' q q' hq hq' h =>
        ⟨Subsingleton.elim (α := Fin 1) c c',
          Prod.ext (hρm.injOn hq.1 hq'.1 (Prod.mk.inj (Prod.mk.inj h).2).1)
            (hηm.injOn hq.2 hq'.2 (Prod.mk.inj (Prod.mk.inj h).2).2)⟩
      strand_plaque := fun r c s q hs hq h => havoid r c s hs q hq h
      legs_attached := legs_attached_upright hA d (hf.differentiable (by simp))
        (hg.differentiable (by simp)) (hρ.differentiable (by simp)) (hη.differentiable (by simp))
        hρd hηd (hfd 1 (by simp)) (hgd 0 (by simp)) hf1 hg0 hwin hy
      strand_mem_openCube := fun r s hs h =>
        ⟨⟨⟨by norm_num, by norm_num⟩, hρI.1.trans (hYwin r).1, (hYwin r).2.trans hρI.2⟩,
          uprightHeight_mem_Ioo _ d hfm hgm hf0 hg1 (hf1.trans_lt (hη01.trans hη1))
            ((hη0.trans hη01).trans_eq hg0.symm) r s hs h⟩
      plaque_mem_openCube := fun c q hq =>
        ⟨⟨⟨by norm_num, by norm_num⟩, hρI.1.trans_le (hρm.monotoneOn (by simp) hq.1 hq.1.1),
            (hρm.monotoneOn hq.1 (by simp) hq.1.2).trans_lt hρI.2⟩,
          hη0.trans_le (hηm.monotoneOn (by simp) hq.2 hq.2.1),
          (hηm.monotoneOn hq.2 (by simp) hq.2.2).trans_lt hη1⟩
      free_end := upright_free_end hA hP hf0 hg1 }
  refine ⟨D, (0 : Fin 1), uprightPlace A y, uprightHeight f g,
    fun c' => Subsingleton.elim (α := Fin 1) _ _, fun r => ?_,
    fun r => hmono (hH r).1 (hH r).2, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    Assembly.arrow_mk_eqToHom _ _ _, ?_⟩
  · induction (r : Fin (A.pointList.length + 1)) using Fin.lastCases with
    | last => exact Or.inl (by simp [D, uprightGraph])
    | cast j => exact Or.inr (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩)
  · refine Prod.ext ?_ ?_
    · rw [Prod.fst_sup, ← upright_curveFigure A y X d f g]
      ext z
      simp [D, figure, strandFigure, curveFigure, curveFigureOn, Prod.fst_iSup]
    · simp only [Prod.snd_sup, Prod.snd_iSup, curveFigure, curveFigureOn_snd, iSup_eq_iUnion,
        iUnion_empty, sup_eq_union, union_empty, empty_union]
      change range _ = _
      have : Nonempty (Fin D.graph.coupons) := ⟨(0 : Fin 1)⟩
      refine (congrArg range (funext fun c => ?_)).trans range_const
      exact Prod.ext rfl (Assembly.arrow_mk_eqToHom _ _ _)

end Diagrams

/-! ### Maps that keep the plane of the centres -/

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- A map of space that keeps the first coordinate and moves the other two by a map of the plane
carries a ribbon framed by the first coordinate to one framed so. -/
theorem curveFigureOn_map_plane {G : ℝ × ℝ → ℝ × ℝ} (hG : Differentiable ℝ G)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (I : Set ℝ) (σ : ℝ) (X : V) :
    (curveFigureOn I γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ X).map (fun p => (p.1, G p.2)) =
      curveFigureOn I (fun s => ((γ s).1, G (γ s).2)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        σ X := by
  have hΘ : Differentiable ℝ fun p : ℝ × ℝ × ℝ => (p.1, G p.2) :=
    differentiable_fst.prodMk (hG.comp differentiable_snd)
  rw [curveFigureOn_map hΘ hγ]
  refine congrArg (fun ν => curveFigureOn I ((fun p => (p.1, G p.2)) ∘ γ) ν σ X)
    (funext fun s => ?_)
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, G p.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((fderiv ℝ G (γ s).2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (γ s) :=
    hasFDerivAt_fst.prodMk ((hG (γ s).2).hasFDerivAt.comp (γ s) hasFDerivAt_snd)
  rw [h.fderiv]
  have h0 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  simp [h0]

end LatticeConjectures.Skein
