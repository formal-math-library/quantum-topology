/-
The crossings of loose data with the faces of boxes through which they run straight.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StraightThrough
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Crossings of loose data with boxes

Loose data that run straight through collared boxes cross the faces of the boxes only at the
points of the boundaries, each time transversally, and near a crossing a ribbon is the image of a
vertical line of the cube run through with a profile of heights whose derivative does not vanish.
So on one side of a crossing the ribbon is in the box, on the other it is outside all boxes, and
a change of parameter makes it leave the box vertically at unit speed.

## Main definitions

* `LatticeConjectures.Skein.IsCutData`: loose data straight through collared boxes.
* `LatticeConjectures.Skein.IsEndProfile`: a parameter and a framing for the end of a piece.

## Main results

* `LatticeConjectures.Skein.IsCutData.exists_side`: the outer side of a crossing.
* `LatticeConjectures.Skein.IsCutData.exists_profile`: the end of a piece at a crossing.
* `LatticeConjectures.Skein.IsCutData.exists_crossing_between`: between points in and outside
  the boxes there is a crossing.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-! ### The collared cube and profiles of heights -/

/-- The interior of the collared cube. -/
def collarInterior (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-η) (1 + η))

/-- The interior of the collared cube is open. -/
theorem isOpen_collarInterior (η : ℝ) : IsOpen (collarInterior η) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The interior of the collared cube lies in the collared cube. -/
theorem collarInterior_subset (η : ℝ) : collarInterior η ⊆ collaredCube η :=
  prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- A point over the open square is in the interior of the collared cube when its height is
within the collar. -/
theorem mem_collarInterior {η : ℝ} {p : ℝ × ℝ} (hp : p ∈ openSquare) {t : ℝ}
    (ht : t ∈ Ioo (-η) (1 + η)) : (p.1, p.2, t) ∈ collarInterior η :=
  ⟨hp.1, hp.2, ht⟩

/-- The open cube is open and lies in the closed cube. -/
theorem isOpen_openCube_subset : IsOpen openCube ∧ openCube ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  refine ⟨?_, fun p hp => interior_subset (openCube_subset_interior_cube hp)⟩
  exact ((isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
    (p.1, p.2.1))).inter (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
      p.2.2))

/-- A map of the line with a derivative that does not vanish at a point has there a smooth
right inverse, defined on the whole line. -/
theorem exists_profile_inverse {h : ℝ → ℝ} {x : ℝ} (hh : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ h s)
    (hd : deriv h x ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g (h x) = x ∧ deriv g (h x) * deriv h x = 1 ∧
      ∀ᶠ t in 𝓝 (h x), h (g t) = t := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hh
  have hcont : ContinuousOn (deriv h) U :=
    (show ContDiffOn ℝ ∞ h U from fun s hs =>
      (hU s hs).contDiffWithinAt).continuousOn_deriv_of_isOpen hUo (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hcont.isOpen_inter_preimage hUo isOpen_compl_singleton) x ⟨hxU, hd⟩
  have hne : ∀ s ∈ Metric.ball x ε, ContDiffAt ℝ ∞ h s ∧ deriv h s ≠ 0 := fun s hs =>
    ⟨hU s (hball hs).1, (hball hs).2⟩
  have hinj : InjOn h (Metric.ball x ε) := by
    intro s hs s' hs' he
    by_contra hne'
    wlog hlt : s < s' generalizing s s'
    · exact this hs' hs he.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne'))
    have hsub : Icc s s' ⊆ Metric.ball x ε := by
      rw [Real.ball_eq_Ioo] at hs hs' ⊢
      exact fun y hy => ⟨hs.1.trans_le hy.1, hy.2.trans_lt hs'.2⟩
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt
      (fun y hy => (hne y (hsub hy)).1.continuousAt.continuousWithinAt) he
    exact (hne c (hsub (Ioo_subset_Icc_self hc))).2 hc0
  have hder : ∀ s ∈ Metric.ball x ε, Bijective (fderiv ℝ h s) := fun s hs => by
    have he : (fderiv ℝ h s : ℝ → ℝ) = fun y => y * deriv h s := funext fun y => by
      rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [he]
    exact mulRight_bijective₀ _ (hne s hs).2
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv Metric.isOpen_ball
    (fun s hs => (hne s hs).1.contDiffWithinAt) hinj hder
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hopen (h x)
    (mem_image_of_mem h (Metric.mem_ball_self hε))
  let χ : ContDiffBump (h x) := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  set g : ℝ → ℝ := fun t => χ t * invFunOn h (Metric.ball x ε) t with hg
  have hgsm : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ Metric.ball (h x) δ
    · exact χ.contDiffAt.mul (hinv.contDiffAt (hopen.mem_nhds (hδsub ht)))
    · have h0 : t ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall, not_le]
        rw [Metric.mem_ball, not_lt] at ht
        exact lt_of_lt_of_le (show χ.rOut < δ by change δ / 2 < δ; linarith) ht
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 h0).mono fun w hw => by simp [hg, hw])
  have hev : ∀ᶠ t in 𝓝 (h x), g t = invFunOn h (Metric.ball x ε) t ∧
      t ∈ h '' Metric.ball x ε := by
    filter_upwards [χ.eventuallyEq_one, Metric.ball_mem_nhds _ hδ] with t ht htδ
    exact ⟨by simp [hg, ht], hδsub htδ⟩
  have hgx : g (h x) = x := hev.self_of_nhds.1.trans
    (hinj.leftInvOn_invFunOn (Metric.mem_ball_self hε))
  have hright : ∀ᶠ t in 𝓝 (h x), h (g t) = t := hev.mono fun t ht =>
    ht.1.symm ▸ invFunOn_eq ht.2
  refine ⟨g, hgsm, hgx, ?_, hright⟩
  have h1 : HasDerivAt h (deriv h x) (g (h x)) := by
    rw [hgx]
    exact ((hne x (Metric.mem_ball_self hε)).1.differentiableAt (by simp)).hasDerivAt
  have h2 := (h1.comp (h x) (hgsm.differentiable (by simp) _).hasDerivAt).congr_of_eventuallyEq
    (hright.mono fun t ht => ht.symm)
  rw [mul_comm]
  exact h2.unique (hasDerivAt_id _)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The parameters of a ribbon: the line for an annulus, and `[0, 1]` otherwise. -/
def paramDomain (S : Shape C) (r : Fin S.graph.ribbons) : Set ℝ :=
  if S.graph.annular r = true then univ else Icc 0 1

/-- The parameter `g` and the framing `W` are fit for the end `e` of a piece of the ribbon `r` at
the parameter `x`: the parameter increases, and the framing is, up to a positive multiple and a
tangent vector, that of the ribbon. -/
def IsEndProfile (S : Shape C) (r : Fin S.graph.ribbons) (e : Bool) (x : ℝ) (g : ℝ → ℝ)
    (W : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ W ∧ g (level e) = x ∧ 0 < deriv g (level e) ∧
    ∀ᶠ s in 𝓝 (level e), ∃ b > (0 : ℝ), ∃ c : ℝ,
      W s = b • S.framing r (g s) + c • deriv (S.strand r) (g s)

variable {ι : Type}

/-- Loose data that run straight through disjoint collared boxes. -/
structure IsCutData (σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : ι → Boundary C) (η : ℝ)
    (S : Shape C) : Prop where
  boxes : IsBoxes σ
  pos : 0 < η
  injOn : ∀ j, InjOn (σ j) (collaredCube η)
  disjoint : Pairwise fun j j' => Disjoint (σ j '' collaredCube η) (σ j' '' collaredCube η)
  loose : S.IsLoose
  straight : ∀ j, IsStraightThrough (σ j) (A j) η (shapeFigure S)

variable (σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : ι → Boundary C) in
/-- A point of a face of one of the boxes over a point of its boundary. -/
def IsCrossing (x : ℝ × ℝ × ℝ) : Prop :=
  ∃ j top, ∃ a ∈ (A j).pts, x = σ j (facePoint top a.1)

/-- The union of the closed boxes. -/
def filledBoxes (σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  ⋃ j, σ j '' Icc 0 1

variable {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A : ι → Boundary C} {η : ℝ} {S : Shape C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A crossing lies in the boxes. -/
theorem IsCrossing.mem_filledBoxes {x : ℝ × ℝ × ℝ} (hx : IsCrossing σ A x) :
    x ∈ filledBoxes σ := by
  obtain ⟨j, top, a, ha, rfl⟩ := hx
  exact mem_iUnion.2 ⟨j, mem_image_of_mem _ (facePoint_mem ((A j).mem_openSquare a ha))⟩

/-! ### Parameters of ribbons -/

/-- Every parameter in `[0, 1]` is a parameter. -/
theorem Icc_subset_paramDomain (S : Shape C) (r : Fin S.graph.ribbons) :
    Icc (0 : ℝ) 1 ⊆ paramDomain S r := by
  unfold paramDomain
  split_ifs
  exacts [subset_univ _, Subset.rfl]

/-- The parameters of a ribbon that is no annulus. -/
theorem paramDomain_eq_Icc {r : Fin S.graph.ribbons} (hr : S.graph.annular r = false) :
    paramDomain S r = Icc 0 1 :=
  if_neg (by simp [hr])

/-- Every parameter is one of an annulus. -/
theorem mem_paramDomain_of_annular {r : Fin S.graph.ribbons} (hr : S.graph.annular r = true)
    (x : ℝ) : x ∈ paramDomain S r := by
  rw [paramDomain, if_pos hr]
  exact mem_univ x

/-- The parameters of a ribbon form an interval. -/
theorem ordConnected_paramDomain (S : Shape C) (r : Fin S.graph.ribbons) :
    (paramDomain S r).OrdConnected := by
  unfold paramDomain
  split_ifs
  exacts [ordConnected_univ, ordConnected_Icc]

namespace IsCutData

variable (h : IsCutData σ A η S) {r : Fin S.graph.ribbons} {x : ℝ} {j : ι}
include h

/-- An annulus is the same after an integer shift of the parameter. -/
theorem strand_add_int (x : ℝ) {n : ℤ} (hn : S.graph.annular r = false → n = 0) :
    S.strand r (x + n) = S.strand r x ∧ S.framing r (x + n) = S.framing r x ∧
      deriv (S.strand r) (x + n) = deriv (S.strand r) x := by
  cases hr : S.graph.annular r
  · simp [hn hr]
  · obtain ⟨h1, h2⟩ := h.loose.annular_periodic r hr
    have e : (fun y => S.strand r (y + n)) = S.strand r :=
      funext fun y => by simpa using h1.int_mul n y
    refine ⟨by simpa using h1.int_mul n x, by simpa using h2.int_mul n x, ?_⟩
    conv_rhs => rw [← e]
    exact (deriv_comp_add_const (f := S.strand r) (n : ℝ) x).symm

omit h in
/-- Every parameter has a representative in `[0, 1]`. -/
theorem exists_shift (hx : x ∈ paramDomain S r) :
    ∃ n : ℤ, (S.graph.annular r = false → n = 0) ∧ x + n ∈ Icc (0 : ℝ) 1 := by
  cases hr : S.graph.annular r
  · exact ⟨0, fun _ => rfl, by simpa [paramDomain_eq_Icc hr] using hx⟩
  · refine ⟨-⌊x⌋, fun h => by simp at h, ?_, ?_⟩
    · push_cast
      linarith [Int.floor_le x]
    · push_cast
      linarith [Int.lt_floor_add_one x]

/-- Parameters with one point differ by the period of an annulus. -/
theorem exists_shift_of_eq {r' : Fin S.graph.ribbons} {x' : ℝ} (hx : x ∈ paramDomain S r)
    (hx' : x' ∈ paramDomain S r') (he : S.strand r x = S.strand r' x') :
    r = r' ∧ ∃ n : ℤ, x' = x + n ∧ (S.graph.annular r = false → n = 0) := by
  obtain ⟨m, hm, hmI⟩ := exists_shift hx
  obtain ⟨m', hm', hmI'⟩ := exists_shift hx'
  obtain ⟨rfl, h1⟩ := h.loose.strand_injective r r' _ hmI _ hmI'
    (by rw [(h.strand_add_int x hm).1, (h.strand_add_int x' hm').1, he])
  refine ⟨rfl, ?_⟩
  cases hr : S.graph.annular r
  · obtain rfl := hm hr
    obtain rfl := hm' hr
    rcases h1 with h1 | ⟨h1, -⟩
    · exact ⟨0, by simpa using h1.symm, fun _ => rfl⟩
    · simp [hr] at h1
  · rcases h1 with h1 | ⟨-, h1⟩
    · exact ⟨m - m', by push_cast; linarith, fun h => by simp at h⟩
    · rcases (abs_eq zero_le_one).1 h1 with h2 | h2
      · exact ⟨m - m' - 1, by push_cast; linarith, fun h => by simp at h⟩
      · exact ⟨m - m' + 1, by push_cast; linarith, fun h => by simp at h⟩

/-- A base of a ribbon that is no annulus is a leg of a coupon. -/
theorem exists_leg (hr : S.graph.annular r = false) (e : Bool) :
    ∃ c top, (r, e) ∈ S.graph.legs c top := by
  by_contra hne
  push Not at hne
  exact h.loose.closed (r, e) ⟨hr, hne⟩

/-- The ends of ribbons are outside the collared boxes. -/
theorem level_notMem (hr : S.graph.annular r = false) (e : Bool) (j : ι) :
    S.strand r (level e) ∉ σ j '' collaredCube η := by
  obtain ⟨c, top, hl⟩ := h.exists_leg hr e
  obtain ⟨xs, -, hxs, hall⟩ := h.loose.legs_attached c top
  obtain ⟨x, hx, hleg⟩ : ∃ x ∈ xs,
      IsLegAt (S.strand r) (S.framing r) (S.plaque c) e top x := by
    clear hxs
    generalize S.graph.legs c top = l at hl hall
    induction hall with
    | nil => simp at hl
    | cons hab _ ih =>
      rcases List.mem_cons.1 hl with h1 | h1
      · subst h1
        exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨x, hx, hx'⟩ := ih h1
        exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self (hxs x hx), level_mem_Icc top⟩
  rw [hleg.1]
  exact (h.straight j).square (_, _) ⟨c, rfl⟩ ⟨_, hq⟩

/-- The ends of ribbons are outside the boxes. -/
theorem level_notMem_filledBoxes (hr : S.graph.annular r = false) (e : Bool) :
    S.strand r (level e) ∉ filledBoxes σ := fun hm => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  exact h.level_notMem hr e j (image_mono (Icc_subset_collaredCube h.pos.le) hj)

/-- A point in the collared box `j` comes from that box alone. -/
theorem eq_of_mem {j' : ι} {p p' : ℝ × ℝ × ℝ} (hp : p ∈ collaredCube η)
    (hp' : p' ∈ collaredCube η) (he : σ j p = σ j' p') : j = j' ∧ p = p' := by
  obtain rfl : j = j' := by
    by_contra hne
    exact (h.disjoint hne).le_bot ⟨mem_image_of_mem _ hp, he ▸ mem_image_of_mem _ hp'⟩
  exact ⟨rfl, h.injOn j hp hp' he⟩

/-- In a collared box a ribbon is on a vertical line of the boundary, along it. -/
theorem exists_line (hx : x ∈ paramDomain S r) (hm : S.strand r x ∈ σ j '' collaredCube η) :
    ∃ a ∈ (A j).pts, ∃ t ∈ Icc (-η) (1 + η), S.strand r x = σ j (a.1.1, a.1.2, t) ∧
      S.colouring.ribbon r = a.2.2.1 ∧ ∃ k > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        deriv (S.strand r) x = (outward (S.graph.dir r) * outward a.2.2.2 * k) •
            fderiv ℝ (σ j) (a.1.1, a.1.2, t) (0, 0, 1) ∧
          S.framing r x = fderiv ℝ (σ j) (a.1.1, a.1.2, t) (y * a.2.1.1, y * a.2.1.2, w) := by
  obtain ⟨n, hn, hnI⟩ := exists_shift hx
  obtain ⟨h1, h2, h3⟩ := h.strand_add_int x hn
  have hz : (S.strand r x, outward (S.graph.dir r) • deriv (S.strand r) x, S.framing r x,
      S.colouring.ribbon r) ∈
      {z ∈ (shapeFigure S).1 | z.1 ∈ σ j '' collaredCube η} :=
    ⟨⟨r, x + n, hnI, 1, one_pos, 1, one_pos, 0, by simp [h1, h2, h3]⟩, hm⟩
  rw [(h.straight j).line] at hz
  obtain ⟨⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, c⟩, ⟨hcol, hq⟩, he⟩ := hz
  obtain ⟨a, ha, k, hk, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hcol
  dsimp only at e1 e2 e3 e4 e5 e6 e7 e8
  subst e1 e2 e3 e4 e5 e6 e7 e8
  simp only [Prod.mk.injEq] at he
  obtain ⟨he1, he2, he3, he4⟩ := he
  refine ⟨a, ha, p3, hq.2.2, he1.symm, he4.symm, k, hk, y, hy, n3, ?_, he3.symm⟩
  have hdir : outward (S.graph.dir r) * outward (S.graph.dir r) = 1 := outward_mul_self _
  rw [show deriv (S.strand r) x = outward (S.graph.dir r) •
      (outward (S.graph.dir r) • deriv (S.strand r) x) by rw [smul_smul, hdir, one_smul], ← he2,
    ← map_smul, ← map_smul]
  congr 1
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq, true_and]
  ring

/-- A point of a ribbon in the boxes is a crossing or lies in an open box. -/
theorem crossing_or_mem_openCube (hx : x ∈ paramDomain S r)
    (hm : S.strand r x ∈ filledBoxes σ) :
    IsCrossing σ A (S.strand r x) ∨ ∃ j, S.strand r x ∈ σ j '' openCube := by
  obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 hm
  have hpQ := Icc_subset_collaredCube h.pos.le hp
  obtain ⟨a, ha, t, ht, he, -⟩ := h.exists_line hx ⟨p, hpQ, hpe⟩
  have hsq := (A j).mem_openSquare a ha
  obtain rfl : p = (a.1.1, a.1.2, t) := h.injOn j hpQ
    ⟨Ioo_subset_Icc_self hsq.1, Ioo_subset_Icc_self hsq.2, ht⟩ (hpe.trans he)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := (mem_Icc_space_iff.1 hp).2.2
  rcases ht01.1.eq_or_lt with h0 | h0
  · exact Or.inl ⟨j, false, a, ha, by rw [he, ← h0]; rfl⟩
  rcases ht01.2.eq_or_lt with h1 | h1
  · exact Or.inl ⟨j, true, a, ha, by rw [he, h1]; rfl⟩
  exact Or.inr ⟨j, _, ⟨hsq, h0, h1⟩, he.symm⟩

/-- Near a point on a vertical line of a collared box the ribbon stays on that line. -/
theorem eventually_on_line (hx : x ∈ paramDomain S r) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (A j).pts) {t : ℝ} (ht : t ∈ Ioo (-η) (1 + η))
    (he : S.strand r x = σ j (a.1.1, a.1.2, t)) :
    (invFunOn (σ j) (collarInterior η) (S.strand r x)).2.2 = t ∧ ∀ᶠ s in 𝓝 x,
      s ∈ paramDomain S r ∧
      ContDiffAt ℝ ∞ (fun s => (invFunOn (σ j) (collarInterior η) (S.strand r s)).2.2) s ∧
      S.strand r s ∈ σ j '' collarInterior η ∧
      (invFunOn (σ j) (collarInterior η) (S.strand r s)).2.2 ∈ Ioo (-η) (1 + η) ∧
      S.strand r s = σ j (a.1.1, a.1.2,
        (invFunOn (σ j) (collarInterior η) (S.strand r s)).2.2) := by
  set V := collarInterior η with hV
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv
    (isOpen_collarInterior η) (h.boxes.contDiff j).contDiffOn
    ((h.injOn j).mono (collarInterior_subset η))
    fun p _ => bijective_fderiv_of_det3_pos (h.boxes.det_pos j p)
  have hpV : ∀ {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}, a ∈ (A j).pts → ∀ {t : ℝ},
      t ∈ Ioo (-η) (1 + η) → (a.1.1, a.1.2, t) ∈ V := fun {a} ha {t} ht =>
    mem_collarInterior ((A j).mem_openSquare _ ha) ht
  set O := S.strand r ⁻¹' (σ j '' V) with hO
  have hcont := (h.loose.strand_contDiff r).continuous
  have hxO : x ∈ O := by
    change S.strand r x ∈ σ j '' V
    rw [he]
    exact mem_image_of_mem _ (hpV ha ht)
  have hOo : IsOpen O := hopen.preimage hcont
  set P : ℝ → ℝ × ℝ × ℝ := fun s => invFunOn (σ j) V (S.strand r s) with hP
  have hPsm : ∀ s ∈ O, ContDiffAt ℝ ∞ P s := fun s hs =>
    (hinv.contDiffAt (hopen.mem_nhds hs)).comp s (h.loose.strand_contDiff r).contDiffAt
  have hdom : ∀ᶠ s in 𝓝 x, s ∈ paramDomain S r := by
    cases hr : S.graph.annular r
    · have hne : ∀ e, x ≠ level e := fun e hxe => h.level_notMem hr e j
        (hxe ▸ image_mono (collarInterior_subset η) hxO)
      have hx' : x ∈ Icc (0 : ℝ) 1 := paramDomain_eq_Icc hr ▸ hx
      rw [paramDomain_eq_Icc hr]
      exact Icc_mem_nhds (lt_of_le_of_ne hx'.1 fun h0 => hne false h0.symm)
        (lt_of_le_of_ne hx'.2 fun h1 => hne true h1)
    · exact Eventually.of_forall (mem_paramDomain_of_annular hr)
  -- the position is locally constant, as it takes finitely many values
  have hrep : ∀ᶠ s in 𝓝 x, s ∈ paramDomain S r ∧ s ∈ O ∧ ∃ b ∈ (A j).pts,
      P s = (b.1.1, b.1.2, (P s).2.2) ∧ S.strand r s = σ j (b.1.1, b.1.2, (P s).2.2) := by
    filter_upwards [hdom, hOo.mem_nhds hxO] with s hs hsO
    have hPs : P s ∈ V ∧ σ j (P s) = S.strand r s :=
      ⟨invFunOn_mem hsO, invFunOn_eq hsO⟩
    obtain ⟨b, hb, u, hu, hbe, -⟩ := h.exists_line hs
      (image_mono (collarInterior_subset η) hsO)
    have hsq := (A j).mem_openSquare b hb
    have hPb : P s = (b.1.1, b.1.2, u) := h.injOn j (collarInterior_subset η hPs.1)
      ⟨Ioo_subset_Icc_self hsq.1, Ioo_subset_Icc_self hsq.2, hu⟩ (hPs.2.trans hbe)
    exact ⟨hs, hsO, b, hb, by rw [hPb], by rw [hPb]; exact hbe⟩
  have hPx : P x = (a.1.1, a.1.2, t) :=
    h.injOn j (collarInterior_subset η (invFunOn_mem hxO))
      (collarInterior_subset η (hpV ha ht)) ((invFunOn_eq hxO).trans he)
  have hpos : ∀ᶠ s in 𝓝 x, ∀ b ∈ (A j).pts, b.1 ≠ a.1 → ((P s).1, (P s).2.1) ≠ b.1 := by
    refine (A j).finite.eventually_all.2 fun b _ => ?_
    by_cases hb : b.1 = a.1
    · exact Eventually.of_forall fun _ h => absurd hb h
    have hc : ContinuousAt (fun s => ((P s).1, (P s).2.1)) x :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.comp
        (hPsm x hxO).continuousAt
    exact (hc.eventually_ne (by rw [hPx]; exact fun hh => hb hh.symm)).mono fun s hs _ => hs
  have hlt : ∀ᶠ s in 𝓝 x, (P s).2.2 ∈ Ioo (-η) (1 + η) :=
    ((continuous_snd.comp continuous_snd).continuousAt.comp (hPsm x hxO).continuousAt)
      |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by change (P x).2.2 ∈ _; rw [hPx]; exact ht))
  have hline : ∀ᶠ s in 𝓝 x, s ∈ paramDomain S r ∧ s ∈ O ∧ (P s).2.2 ∈ Ioo (-η) (1 + η) ∧
      S.strand r s = σ j (a.1.1, a.1.2, (P s).2.2) := by
    filter_upwards [hrep, hpos, hlt] with s ⟨hs, hsO, b, hb, hPb, hbe⟩ hne hs'
    have hba : b.1 = a.1 := by
      by_contra hba
      exact hne b hb hba (by rw [hPb])
    exact ⟨hs, hsO, hs', by rw [hbe, hba]⟩
  exact ⟨congrArg (fun p => p.2.2) hPx, hline.mono fun s ⟨hs, hsO, h2, h3⟩ =>
    ⟨hs, (hPsm s hsO).snd.snd, hsO, h2, h3⟩⟩

/-- **The local form of a ribbon in a collared box.** -/
theorem exists_local (hx : x ∈ paramDomain S r) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (A j).pts) {t : ℝ} (ht : t ∈ Ioo (-η) (1 + η))
    (he : S.strand r x = σ j (a.1.1, a.1.2, t)) :
    ∃ H : ℝ → ℝ, H x = t ∧ ∀ᶠ s in 𝓝 x, s ∈ paramDomain S r ∧ ContDiffAt ℝ ∞ H s ∧
      H s ∈ Ioo (-η) (1 + η) ∧ S.strand r s = σ j (a.1.1, a.1.2, H s) ∧
      S.colouring.ribbon r = a.2.2.1 ∧
      0 < outward (S.graph.dir r) * outward a.2.2.2 * deriv H s ∧
      deriv (S.strand r) s = deriv H s • fderiv ℝ (σ j) (a.1.1, a.1.2, H s) (0, 0, 1) ∧
      ∃ y > (0 : ℝ), ∃ w : ℝ, S.framing r s =
        fderiv ℝ (σ j) (a.1.1, a.1.2, H s) (y * a.2.1.1, y * a.2.1.2, w) := by
  obtain ⟨hPx, hline⟩ := h.eventually_on_line hx ha ht he
  set P : ℝ → ℝ × ℝ × ℝ := fun s => invFunOn (σ j) (collarInterior η) (S.strand r s) with hP
  refine ⟨fun s => (P s).2.2, hPx, ?_⟩
  filter_upwards [eventually_eventually_nhds.2 hline] with s hs
  obtain ⟨hsd, hsm, hsO, hst, hse⟩ := hs.self_of_nhds
  have hsq := (A j).mem_openSquare a ha
  obtain ⟨b, hb, u, hu, hbe, hcol, k, hk, y, hy, w, hd, hf⟩ :=
    h.exists_line hsd (image_mono (collarInterior_subset η) hsO)
  have heq : (b.1.1, b.1.2, u) = (a.1.1, a.1.2, (P s).2.2) := h.injOn j
    ⟨Ioo_subset_Icc_self ((A j).mem_openSquare b hb).1,
      Ioo_subset_Icc_self ((A j).mem_openSquare b hb).2, hu⟩
    ⟨Ioo_subset_Icc_self hsq.1, Ioo_subset_Icc_self hsq.2, Ioo_subset_Icc_self hst⟩
    (hbe.symm.trans hse)
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h1, h2, rfl⟩ := heq
  obtain rfl : b = a := (A j).position_injective b hb a ha (Prod.ext h1 h2)
  have hderiv : deriv (S.strand r) s =
      deriv (fun s => (P s).2.2) s • fderiv ℝ (σ j) (b.1.1, b.1.2, (P s).2.2) (0, 0, 1) := by
    have hev : S.strand r =ᶠ[𝓝 s] fun u => σ j (b.1.1, b.1.2, (P u).2.2) :=
      hs.mono fun u hu => hu.2.2.2.2
    rw [hev.deriv_eq]
    have hd' : HasDerivAt (fun u => (b.1.1, b.1.2, (P u).2.2))
        ((0 : ℝ), (0 : ℝ), deriv (fun s => (P s).2.2) s) s :=
      (hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk (hsm.differentiableAt (by simp)).hasDerivAt)
    have hcomp := ((h.boxes.differentiable j) _).hasFDerivAt.comp_hasDerivAt s hd'
    rw [show (fun u => σ j (b.1.1, b.1.2, (P u).2.2)) = σ j ∘ fun u => (b.1.1, b.1.2, (P u).2.2)
      from rfl, hcomp.deriv, ← map_smul]
    simp
  refine ⟨hsd, hsm, hst, hse, hcol, ?_, hderiv, y, hy, w, hf⟩
  have hH : deriv (fun s => (P s).2.2) s =
      outward (S.graph.dir r) * outward b.2.2.2 * k := by
    have h3 := hderiv.symm.trans hd
    rw [← map_smul, ← map_smul] at h3
    simpa using congrArg (fun v => v.2.2) (h.boxes.injective_fderiv j _ h3)
  rw [hH]
  calc (0 : ℝ) < k := hk
    _ = (outward (S.graph.dir r) * outward (S.graph.dir r)) *
        (outward b.2.2.2 * outward b.2.2.2) * k := by
      rw [outward_mul_self, outward_mul_self, one_mul, one_mul]
    _ = _ := by ring

/-- Near a crossing the ribbon is in the boxes exactly where its height is on the inner side of
the face. -/
theorem eventually_mem_iff (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (A j).pts) {H : ℝ → ℝ} (hHx : H x = level top)
    (hH : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ H s ∧ H s ∈ Ioo (-η) (1 + η) ∧
      S.strand r s = σ j (a.1.1, a.1.2, H s)) :
    ∀ᶠ s in 𝓝 x,
      (S.strand r s ∈ filledBoxes σ ↔ outward top * (H s - level top) ≤ 0) := by
  have hnear : ∀ᶠ s in 𝓝 x, H s ∈ Ioo (level top - 1) (level top + 1) :=
    hH.self_of_nhds.1.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [hHx]; exact ⟨by linarith, by linarith⟩))
  filter_upwards [hH, hnear] with s ⟨_, hst, hse⟩ hs'
  have hsq := (A j).mem_openSquare a ha
  have key : S.strand r s ∈ filledBoxes σ ↔ H s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · intro hm
      obtain ⟨i, p, hp, hpe⟩ := mem_iUnion.1 hm
      obtain ⟨rfl, rfl⟩ := h.eq_of_mem (Icc_subset_collaredCube h.pos.le hp)
        ⟨Ioo_subset_Icc_self hsq.1, Ioo_subset_Icc_self hsq.2, Ioo_subset_Icc_self hst⟩
        (hpe.trans hse)
      exact (mem_Icc_space_iff.1 hp).2.2
    · intro hm
      exact mem_iUnion.2 ⟨j, _, mem_Icc_space_iff.2 ⟨Ioo_subset_Icc_self hsq.1,
        Ioo_subset_Icc_self hsq.2, hm⟩, hse.symm⟩
  rw [key, mem_Icc]
  cases top <;> simp only [outward, level, Bool.false_eq_true, ↓reduceIte] at hs' ⊢ <;>
    constructor <;> intro h' <;> first
      | (constructor <;> linarith [hs'.1, hs'.2])
      | linarith [h'.1, h'.2]

/-- Near a crossing, the side to which the ribbon runs out of the box is outside the boxes and
the other side is inside. -/
theorem eventually_sides (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (A j).pts) {H : ℝ → ℝ} (hHx : H x = level top)
    (hH : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ H s ∧ H s ∈ Ioo (-η) (1 + η) ∧
      S.strand r s = σ j (a.1.1, a.1.2, H s)) {d : ℝ}
    (hd : 0 < outward top * deriv H x * d) :
    (∀ᶠ τ in 𝓝[>] (0 : ℝ), S.strand r (x + d * τ) ∉ filledBoxes σ) ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), S.strand r (x - d * τ) ∈ filledBoxes σ := by
  have hiff := h.eventually_mem_iff top ha hHx hH
  have htend : ∀ d' : ℝ, Tendsto (fun τ => x + d' * τ) (𝓝[>] (0 : ℝ)) (𝓝 x) := fun d' =>
    ((by fun_prop : Continuous fun τ : ℝ => x + d' * τ).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  have hslope : ∀ d' : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < outward top * deriv H x * d' →
      0 < outward top * (H (x + d' * τ) - level top) := by
    intro d'
    by_cases hd' : 0 < outward top * deriv H x * d'
    · have h1 : HasDerivAt (fun τ => x + d' * τ) d' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d').const_add x
      have h2 := (hH.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
      have h3 := ((h2.comp_of_eq (0 : ℝ) h1 (by simp)).sub_const (level top)).const_mul
        (outward top)
      have hlim := h3.tendsto_slope.mono_left
        (nhdsWithin_mono 0 fun z (hz : (0 : ℝ) < z) => hz.ne')
      filter_upwards [hlim.eventually (eventually_gt_nhds (b := (0 : ℝ)) (by linarith)),
        self_mem_nhdsWithin]
        with τ hτ hτ0 _
      rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hτ0] at hτ
      simpa [hHx] using hτ
    · exact Eventually.of_forall fun _ h' => absurd h' hd'
  constructor
  · filter_upwards [(htend d).eventually hiff, hslope d] with τ h1 h2 hm
    exact absurd (h1.1 hm) (not_le.2 (h2 hd))
  · have hneg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), outward top * (H (x + -d * τ) - level top) < 0 := by
      have h1 : HasDerivAt (fun τ => x + -d * τ) (-d) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-d)).const_add x
      have h2 := (hH.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
      have h3 := ((h2.comp_of_eq (0 : ℝ) h1 (by simp)).sub_const (level top)).const_mul
        (outward top)
      have hlim := h3.tendsto_slope.mono_left
        (nhdsWithin_mono 0 fun z (hz : (0 : ℝ) < z) => hz.ne')
      filter_upwards [hlim.eventually (eventually_lt_nhds (b := (0 : ℝ)) (by linarith)),
        self_mem_nhdsWithin] with τ hτ hτ0
      rw [slope_def_field, sub_zero, div_lt_iff₀ hτ0, zero_mul] at hτ
      simpa [hHx] using hτ
    filter_upwards [(htend (-d)).eventually hiff, hneg] with τ h1 h2
    rw [show x - d * τ = x + -d * τ by ring]
    exact h1.2 h2.le

/-- A crossing gives the local form at a level. -/
theorem exists_local_crossing (hx : x ∈ paramDomain S r) (hc : IsCrossing σ A (S.strand r x)) :
    ∃ j top, ∃ a ∈ (A j).pts, S.strand r x = σ j (facePoint top a.1) ∧ ∃ H : ℝ → ℝ,
      H x = level top ∧ ∀ᶠ s in 𝓝 x, s ∈ paramDomain S r ∧ ContDiffAt ℝ ∞ H s ∧
        H s ∈ Ioo (-η) (1 + η) ∧ S.strand r s = σ j (a.1.1, a.1.2, H s) ∧
        S.colouring.ribbon r = a.2.2.1 ∧
        0 < outward (S.graph.dir r) * outward a.2.2.2 * deriv H s ∧
        deriv (S.strand r) s = deriv H s • fderiv ℝ (σ j) (a.1.1, a.1.2, H s) (0, 0, 1) ∧
        ∃ y > (0 : ℝ), ∃ w : ℝ, S.framing r s =
          fderiv ℝ (σ j) (a.1.1, a.1.2, H s) (y * a.2.1.1, y * a.2.1.2, w) := by
  obtain ⟨j, top, a, ha, he⟩ := hc
  exact ⟨j, top, a, ha, he, h.exists_local hx ha
    (by cases top <;> simp [level] <;> constructor <;> linarith [h.pos]) he⟩

/-- **The sides of a crossing**: on one side the ribbon is outside the boxes, on the other in
them. -/
theorem exists_side (hx : x ∈ paramDomain S r) (hc : IsCrossing σ A (S.strand r x)) :
    (∀ᶠ s in 𝓝 x, s ∈ paramDomain S r) ∧ ∃ e : Bool,
      (∀ᶠ τ in 𝓝[>] (0 : ℝ), S.strand r (x + outward e * τ) ∉ filledBoxes σ) ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), S.strand r (x - outward e * τ) ∈ filledBoxes σ := by
  obtain ⟨j, top, a, ha, -, H, hHx, hH⟩ := h.exists_local_crossing hx hc
  refine ⟨hH.mono fun s hs => hs.1, ?_⟩
  have hne : deriv H x ≠ 0 := fun h0 => by
    have := hH.self_of_nhds.2.2.2.2.2.1
    rw [h0] at this
    simp at this
  obtain ⟨e, he⟩ : ∃ e : Bool, 0 < outward top * deriv H x * outward e := by
    rcases lt_or_gt_of_ne (mul_ne_zero (outward_ne_zero top) hne) with h1 | h1
    · exact ⟨false, by simp [outward] at h1 ⊢; linarith⟩
    · exact ⟨true, by simpa [outward] using h1⟩
  exact ⟨e, h.eventually_sides top ha hHx
    (hH.mono fun s hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩) he⟩

/-- **The end of a piece at a crossing.** If the ribbon is outside the boxes on the side of the
piece, then the colour and the sign of the point are those of the piece, and some parameter and
framing make the piece leave the box vertically at unit speed. -/
theorem exists_profile (hx : x ∈ paramDomain S r) (hc : IsCrossing σ A (S.strand r x)) (e : Bool)
    (hout : ∀ᶠ τ in 𝓝[>] (0 : ℝ), S.strand r (x - outward e * τ) ∉ filledBoxes σ) :
    ∃ j top, ∃ a ∈ (A j).pts, S.colouring.ribbon r = a.2.2.1 ∧
      a.2.2.2 = ((e == S.graph.dir r) == !top) ∧ ∃ (g : ℝ → ℝ) (W : ℝ → ℝ × ℝ × ℝ),
        IsEndProfile S r e x g W ∧
          IsOuterEnd (σ j) (fun s => S.strand r (g s)) W e top a.1 a.2.1 := by
  obtain ⟨j, top, a, ha, -, H, hHx, hH⟩ := h.exists_local_crossing hx hc
  have hH' : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ H s ∧ H s ∈ Ioo (-η) (1 + η) ∧
      S.strand r s = σ j (a.1.1, a.1.2, H s) :=
    hH.mono fun s hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  obtain ⟨-, -, -, -, hcol, hsgn, -⟩ := hH.self_of_nhds
  have hne : deriv H x ≠ 0 := fun h0 => by rw [h0] at hsgn; simp at hsgn
  have hm : 0 < -(outward top * outward e) * deriv H x := by
    rcases lt_or_gt_of_ne (mul_ne_zero (mul_ne_zero (outward_ne_zero top) (outward_ne_zero e))
      hne) with h1 | h1
    · linarith
    · exfalso
      obtain ⟨-, hin⟩ := h.eventually_sides top ha hHx hH' (d := outward e) (by linarith)
      obtain ⟨τ, h2, h3⟩ := (hout.and hin).exists
      exact h2 h3
  refine ⟨j, top, a, ha, hcol, ?_, ?_⟩
  · revert hsgn hm
    cases a.2.2.2 <;> cases S.graph.dir r <;> cases e <;> cases top <;> intros <;>
      simp [outward] at * <;> linarith
  obtain ⟨g₀, hg₀, hg₀x, hg₀d, hg₀r⟩ :=
    exists_profile_inverse (hH.mono fun s hs => hs.2.1) hne
  rw [hHx] at hg₀x hg₀d hg₀r
  set ht : ℝ → ℝ := fun s => level top - outward top * toEnd e s with hht
  have hts : ContDiff ℝ ∞ ht := contDiff_const.sub (contDiff_const.mul (contDiff_toEnd e))
  have ht0 : ht (level e) = level top := by simp [hht, toEnd_level]
  set g : ℝ → ℝ := fun s => g₀ (ht s) with hgdef
  set W : ℝ → ℝ × ℝ × ℝ :=
    fun s => fderiv ℝ (σ j) (a.1.1, a.1.2, ht s) (a.2.1.1, a.2.1.2, 0) with hWdef
  have hgx : g (level e) = x := by simp [hgdef, ht0, hg₀x]
  have hgc : ContDiff ℝ ∞ g := hg₀.comp hts
  have hev : ∀ᶠ s in 𝓝 (level e), S.strand r (g s) = σ j (a.1.1, a.1.2, ht s) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, W s = b • S.framing r (g s) + c • deriv (S.strand r) (g s) := by
    have h1 : Tendsto g (𝓝 (level e)) (𝓝 x) := hgc.continuous.tendsto' _ _ hgx
    have h2 : Tendsto ht (𝓝 (level e)) (𝓝 (level top)) := hts.continuous.tendsto' _ _ ht0
    filter_upwards [h1.eventually hH, h2.eventually hg₀r] with s
      ⟨_, _, _, hse, _, hpos, hd, y, hy, w, hf⟩ hr
    have hHg : H (g s) = ht s := hr
    rw [hHg] at hse hd hf
    refine ⟨hse, y⁻¹, inv_pos.2 hy, -(w / (y * deriv H (g s))), ?_⟩
    have hD : deriv H (g s) ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
    rw [hf, hd, smul_smul, ← map_smul, ← map_smul, ← map_add]
    refine congrArg (fderiv ℝ (σ j) _) ?_
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, mul_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp
    ring
  refine ⟨g, W, ⟨hgc, ?_, hgx, ?_, hev.mono fun s hs => hs.2⟩, ?_⟩
  · exact (((h.boxes.contDiff j).fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk (contDiff_const.prodMk hts))).clm_apply contDiff_const
  · have h1 : HasDerivAt ht (-(outward top * outward e)) (level e) :=
      ((hasDerivAt_toEnd e (level e)).const_mul (outward top)).const_sub (level top)
    have h2 : HasDerivAt g (deriv g₀ (level top) * -(outward top * outward e)) (level e) :=
      (hg₀.differentiable (by simp) (level top)).hasDerivAt.comp_of_eq (level e) h1 ht0.symm
    rw [h2.deriv]
    have hinv : deriv g₀ (level top) = (deriv H x)⁻¹ := eq_inv_of_mul_eq_one_left hg₀d
    rw [hinv, inv_mul_eq_div]
    have hq : -(outward top * outward e) * deriv H x / (deriv H x * deriv H x) =
        -(outward top * outward e) / deriv H x := mul_div_mul_right _ _ hne
    rw [← hq]
    exact div_pos hm (mul_self_pos.2 hne)
  · exact isOuterEnd_of_eventuallyEq (hev.mono fun s hs => hs.1)
      (Eventually.of_forall fun _ => rfl)

/-- **A crossing between points in and outside the boxes.** -/
theorem exists_crossing_between [Finite ι] {y : ℝ} (hx : x ∈ paramDomain S r)
    (hy : y ∈ paramDomain S r) (hxo : S.strand r x ∉ filledBoxes σ)
    (hyi : S.strand r y ∈ filledBoxes σ) :
    ∃ c ∈ uIcc x y, IsCrossing σ A (S.strand r c) := by
  by_contra hne
  push Not at hne
  have hcont := (h.loose.strand_contDiff r).continuous
  have hsub : uIcc x y ⊆ paramDomain S r := (ordConnected_paramDomain S r).uIcc_subset hx hy
  set U := S.strand r ⁻¹' ⋃ j, σ j '' openCube with hU
  set V := S.strand r ⁻¹' (filledBoxes σ)ᶜ with hV
  have hUo : IsOpen U := (isOpen_iUnion fun j =>
    (Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_openCube_subset.1
      (h.boxes.contDiff j).contDiffOn ((h.boxes.injOn j).mono isOpen_openCube_subset.2)
      fun p _ => bijective_fderiv_of_det3_pos (h.boxes.det_pos j p)).1).preimage hcont
  have hVo : IsOpen V := (isClosed_iUnion_of_finite fun j =>
    (isCompact_Icc.image (h.boxes.contDiff j).continuous).isClosed).isOpen_compl.preimage hcont
  have hcover : uIcc x y ⊆ U ∪ V := fun s hs => by
    by_cases hm : S.strand r s ∈ filledBoxes σ
    · exact Or.inl (mem_iUnion.2
        ((h.crossing_or_mem_openCube (hsub hs) hm).resolve_left (hne s hs)))
    · exact Or.inr hm
  obtain ⟨s, -, hsU, hsV⟩ := isPreconnected_uIcc U V hUo hVo hcover
    ⟨y, right_mem_uIcc, mem_iUnion.2
      ((h.crossing_or_mem_openCube hy hyi).resolve_left (hne y right_mem_uIcc))⟩
    ⟨x, left_mem_uIcc, hxo⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hsU
  exact hsV (mem_iUnion.2 ⟨j, image_mono isOpen_openCube_subset.2 hj⟩)

end IsCutData

end LatticeConjectures.Skein
