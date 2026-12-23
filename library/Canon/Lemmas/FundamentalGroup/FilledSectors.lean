/-
The fundamental group of a space with sectors of a solid torus filled in.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Port.Topology.InjectiveUnion
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Group

/-!
# Filled sectors

Let a space contain a closed copy of a sector `closedBall 0 1 ×ˢ A` of a solid torus, `A` a
proper subset of the circle, whose part over the open disc is open.  The rest of the space carries
all of the fundamental group, and a homomorphism of its group that kills the circles at the rim
extends to the group of the space.  So filling in the sector kills exactly these circles.

## Main results

* `FundamentalGroup.Sector.exists_monoidHom`: the extension.
* `FundamentalGroup.Sector.surjective_map`: the rest gives all of the group.
-/

open Set Metric Topology MulOpposite
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace FundamentalGroup.Sector

variable {X : Type*} [TopologicalSpace X] {A : Set Circle}
  {h : ↥(closedBall (0 : ℂ) 1 ×ˢ A) → X}

/-- The space without the part over the open disc. -/
def outside (h : ↥(closedBall (0 : ℂ) 1 ×ˢ A) → X) : Set X := (h '' {p | ‖p.1.1‖ < 1})ᶜ

/-- The space without the cores. -/
def coreless (h : ↥(closedBall (0 : ℂ) 1 ×ˢ A) → X) : Set X := (h '' {p | p.1.1 = 0})ᶜ

omit [TopologicalSpace X] in
theorem outside_subset_coreless : outside h ⊆ coreless h :=
  compl_subset_compl.2 (image_mono fun p hp => by simp [show p.1.1 = 0 from hp])

/-- The rim circle at the angle `θ`. -/
def rim (hh : IsClosedEmbedding h) {θ : Circle} (hθ : θ ∈ A) : C(Circle, outside h) :=
  ⟨fun u => ⟨h ⟨((u : ℂ), θ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le, hθ⟩,
    fun ⟨p, hp, e⟩ => by
      rw [hh.injective e] at hp
      exact lt_irrefl _ (lt_of_eq_of_lt (Circle.norm_coe u).symm hp)⟩,
    (hh.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩

theorem apply_mem_outside_iff (hh : IsClosedEmbedding h) (p : ↥(closedBall (0 : ℂ) 1 ×ˢ A)) :
    h p ∈ outside h ↔ ‖p.1.1‖ = 1 := by
  refine ⟨fun hp => le_antisymm (mem_closedBall_zero_iff.1 p.2.1)
    (not_lt.1 fun hlt => hp ⟨p, hlt, rfl⟩), ?_⟩
  rintro hp ⟨q, hq, e⟩
  rw [hh.injective e] at hq
  exact hq.ne hp

theorem apply_mem_coreless_iff (hh : IsClosedEmbedding h) (p : ↥(closedBall (0 : ℂ) 1 ×ˢ A)) :
    h p ∈ coreless h ↔ p.1.1 ≠ 0 := by
  refine ⟨fun hp h0 => hp ⟨p, h0, rfl⟩, ?_⟩
  rintro hp ⟨q, hq, e⟩
  rw [hh.injective e] at hq
  exact hp hq

omit [TopologicalSpace X] in
theorem mem_range_of_notMem_outside {x : X} (hx : x ∉ outside h) : x ∈ range h := by
  obtain ⟨p, -, e⟩ := not_not.1 hx
  exact ⟨p, e⟩

theorem isOpen_coreless (hh : IsClosedEmbedding h) : IsOpen (coreless h) :=
  (hh.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl

omit [TopologicalSpace X] in
theorem coreless_union (h : ↥(closedBall (0 : ℂ) 1 ×ˢ A) → X) :
    coreless h ∪ h '' {p | ‖p.1.1‖ < 1} = univ := by
  refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
  obtain ⟨p, hp, rfl⟩ := not_not.1 hx
  exact ⟨p, by simp [show p.1.1 = 0 from hp], rfl⟩

/-- The factor that moves a point of the disc towards the rim. -/
def factor (t : ℝ) (z : ℂ) : ℝ := 1 - t + t / ‖z‖

theorem factor_mul_norm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ≠ 0) :
    ‖(factor t z : ℂ) * z‖ = (1 - t) * ‖z‖ + t := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h0 : 0 ≤ factor t z := add_nonneg (by linarith [ht.2]) (div_nonneg ht.1 hn.le)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, factor, add_mul,
    div_mul_cancel₀ _ hn.ne']

theorem factor_mem_closedBall {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : (factor t z : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have hz' := mem_closedBall_zero_iff.1 hz
  rw [mem_closedBall_zero_iff, factor_mul_norm ht h0]
  nlinarith [ht.1, ht.2]

/-- The radial push towards the rim. -/
def push (t : I) (p : ↥(closedBall (0 : ℂ) 1 ×ˢ A)) : ↥(closedBall (0 : ℂ) 1 ×ˢ A) :=
  ⟨((factor t p.1.1 : ℂ) * p.1.1, p.1.2), factor_mem_closedBall t.2 p.2.1, p.2.2⟩

variable (hh : IsClosedEmbedding h) (hopen : IsOpen (h '' {p | ‖p.1.1‖ < 1}))

include hh hopen in
/-- The space without the cores retracts to the outside along the rays. -/
theorem exists_retraction :
    ∃ r : C(coreless h, outside h), (∀ x : outside h,
      r (Set.inclusion outside_subset_coreless x) = x) ∧
      ∃ H : ((⟨Set.inclusion outside_subset_coreless, continuous_inclusion _⟩ :
          C(outside h, coreless h)).comp r).Homotopy (ContinuousMap.id _),
        (∀ (t : I) (x : coreless h), (x : X) ∈ range h → (H (t, x) : X) ∈ range h) ∧
          ∀ (t : I) (x : coreless h), (x : X) ∈ outside h → (H (t, x) : X) = x := by
  classical
  let e := hh.isEmbedding.toHomeomorph
  let G : I × X → X := fun q => if hq : q.2 ∈ range h then h (push q.1 (e.symm ⟨q.2, hq⟩)) else q.2
  have hGr : ∀ t p, G (t, h p) = h (push t p) := fun t p => by
    have hp : e.symm ⟨h p, mem_range_self p⟩ = p := e.symm_apply_apply p
    simp only [G, dif_pos (mem_range_self p), hp]
  have hGo : ∀ t, ∀ x ∈ outside h, G (t, x) = x := fun t x hx => by
    by_cases hr : x ∈ range h
    · obtain ⟨p, rfl⟩ := hr
      rw [hGr]
      refine congrArg h (Subtype.ext (Prod.ext ?_ rfl))
      simp [push, factor, (apply_mem_outside_iff hh p).1 hx]
    · exact dif_neg hr
  have hGr' : ∀ t, ∀ x ∈ range h, G (t, x) ∈ range h := fun t x hx => by
    simp only [G, dif_pos hx]
    exact mem_range_self _
  have hGc : ∀ t, ∀ x ∈ coreless h, G (t, x) ∈ coreless h := fun t x hx => by
    by_cases hr : x ∈ range h
    · obtain ⟨p, rfl⟩ := hr
      rw [hGr, apply_mem_coreless_iff hh]
      have hz := (apply_mem_coreless_iff hh p).1 hx
      intro h0
      have h1 := factor_mul_norm t.2 hz
      rw [show ((factor t p.1.1 : ℝ) : ℂ) * p.1.1 = 0 from h0, norm_zero] at h1
      have hn : 0 < ‖p.1.1‖ := norm_pos_iff.2 hz
      rcases t.2.1.lt_or_eq with ht | ht
      · nlinarith [t.2.2]
      · rw [← ht] at h1; linarith
    · rwa [show G (t, x) = x from dif_neg hr]
  have hG1 : ∀ x ∈ coreless h, G (1, x) ∈ outside h := fun x hx => by
    by_cases hr : x ∈ range h
    · obtain ⟨p, rfl⟩ := hr
      rw [hGr, apply_mem_outside_iff hh]
      show ‖(factor ((1 : I) : ℝ) p.1.1 : ℂ) * p.1.1‖ = 1
      rw [factor_mul_norm (1 : I).2 ((apply_mem_coreless_iff hh p).1 hx)]
      simp
    · rw [show G (1, x) = x from dif_neg hr]
      exact fun ⟨p, _, he⟩ => hr ⟨p, he⟩
  have hc : Continuous fun q : I × coreless h => G (q.1, q.2) := by
    rw [← continuousOn_univ, show (univ : Set (I × coreless h)) =
      {q | (q.2 : X) ∈ outside h} ∪ {q | (q.2 : X) ∈ range h} from (eq_univ_of_forall fun q =>
        or_iff_not_imp_left.2 mem_range_of_notMem_outside).symm]
    have hq : Continuous fun q : I × coreless h => (q.2 : X) := by fun_prop
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hopen.isClosed_compl.preimage hq)
      (hh.isClosed_range.preimage hq)
    · exact hq.continuousOn.congr fun q hq' => hGo q.1 _ hq'
    · rw [continuousOn_iff_continuous_domRestrict]
      let P : {q : I × coreless h // (q.2 : X) ∈ range h} → ↥(closedBall (0 : ℂ) 1 ×ˢ A) :=
        fun q => e.symm ⟨(q.1.2 : X), q.2⟩
      have hP : Continuous P := e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      have hne : ∀ q, (P q).1.1 ≠ 0 := fun q => (apply_mem_coreless_iff hh _).1 (by
        rw [show h (P q) = (q.1.2 : X) from congrArg Subtype.val (e.apply_symm_apply ⟨_, q.2⟩)]
        exact q.1.2.2)
      have hs : Continuous fun q : {q : I × coreless h // (q.2 : X) ∈ range h} =>
          factor q.1.1 (P q).1.1 := by
        have ht : Continuous fun q : {q : I × coreless h // (q.2 : X) ∈ range h} =>
            ((q.1.1 : I) : ℝ) := by fun_prop
        exact (continuous_const.sub ht).add (ht.div (by fun_prop) fun q =>
          norm_ne_zero_iff.2 (hne q))
      have hz : Continuous fun q => ((P q).1.1 : ℂ) :=
        continuous_fst.comp (continuous_subtype_val.comp hP)
      have hθ : Continuous fun q => ((P q).1.2 : Circle) :=
        continuous_snd.comp (continuous_subtype_val.comp hP)
      have hpush : Continuous fun q => push q.1.1 (P q) :=
        (((Complex.continuous_ofReal.comp hs).mul hz).prodMk hθ).subtype_mk _
      refine (hh.continuous.comp hpush).congr fun q => ?_
      show h (push q.1.1 (P q)) = G (q.1.1, (q.1.2 : X))
      rw [← hGr, show h (P q) = (q.1.2 : X) from
        congrArg Subtype.val (e.apply_symm_apply ⟨_, q.2⟩)]
  have hG0 : ∀ x, G (0, x) = x := fun x => by
    by_cases hr : x ∈ range h
    · obtain ⟨p, rfl⟩ := hr
      rw [hGr]
      exact congrArg h (Subtype.ext (Prod.ext (by simp [push, factor]) rfl))
    · exact dif_neg hr
  refine ⟨⟨fun x => ⟨G (1, x), hG1 x x.2⟩,
      (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun x => Subtype.ext (hGo 1 _ x.2), ContinuousMap.Homotopy.symm
      { toFun := fun q => ⟨G (q.1, q.2), hGc _ _ q.2.2⟩
        continuous_toFun := hc.subtype_mk _
        map_zero_left := fun x => Subtype.ext (hG0 _)
        map_one_left := fun x => rfl }, fun t x hx => hGr' _ _ hx, fun t x hx => hGo _ _ hx⟩

/-- In a proper subset of the circle a path lifts to a path of angles that stay over the subset
under all straight changes to a constant. -/
theorem exists_lift (hA : A ≠ univ) {α : C(I, Circle)} (hα : ∀ t, α t ∈ A) (hloop : α 1 = α 0) :
    ∃ L : C(I, ℝ), (∀ t, Circle.exp (L t) = α t) ∧ L 1 = L 0 ∧
      ∀ s t : I, Circle.exp ((1 - (s : ℝ)) * L t + s * L 0) ∈ A := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (α 0)
  obtain ⟨L, hL, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts α a ha.symm
  have hL' : ∀ t, Circle.exp (L t) = α t := congrFun hL
  have hconv : OrdConnected (range L) :=
    (isConnected_range L.continuous).isPreconnected.ordConnected
  refine ⟨L, hL', ?_, fun s t => ?_⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (((hL' 1).trans hloop).trans (hL' 0).symm)
    by_contra hne
    have hk0 : k ≠ 0 := fun h0 => hne (by simpa [h0] using hk)
    refine hA (eq_univ_of_forall fun u => ?_)
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    set m := min (L 0) (L 1)
    obtain ⟨n, hn⟩ : ∃ n : ℤ, x + n * (2 * Real.pi) ∈ Icc m (m + 2 * Real.pi) := by
      refine ⟨-⌊(x - m) / (2 * Real.pi)⌋, ?_⟩
      have h1 := Int.floor_le ((x - m) / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one ((x - m) / (2 * Real.pi))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      push_cast
      constructor <;> nlinarith
    have hlen : m + 2 * Real.pi ≤ max (L 0) (L 1) := by
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : max (L 0) (L 1) - m = |(k : ℝ)| * (2 * Real.pi) := by
        rw [max_sub_min_eq_abs, hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
    obtain ⟨v, hv⟩ : x + n * (2 * Real.pi) ∈ range L := by
      refine hconv.out ?_ ?_ ⟨hn.1, hn.2.trans hlen⟩
      exacts [(min_choice (L 0) (L 1)).elim (fun e => ⟨0, e.symm⟩) fun e => ⟨1, e.symm⟩,
        (max_choice (L 0) (L 1)).elim (fun e => ⟨0, e.symm⟩) fun e => ⟨1, e.symm⟩]
    have e : Circle.exp x = α v := by
      rw [← hL' v, hv]
      exact (Circle.exp_eq_exp.2 ⟨-n, by push_cast; ring⟩)
    exact e ▸ hα v
  obtain ⟨u, hu⟩ : (1 - (s : ℝ)) * L t + s * L 0 ∈ range L := hconv.convex
    (mem_range_self t) (mem_range_self 0) (by linarith [s.2.2]) s.2.1 (by ring)
  exact hu ▸ (hL' u).symm ▸ hα u

/-- A loop in the cylinder over a proper subset of the circle slides to one angle. -/
theorem slide_homotopic (hA : A ≠ univ) {Y : Type*} [TopologicalSpace Y] {D : Set ℂ}
    (F : C(↥(D ×ˢ A), Y)) {q : ↥(D ×ˢ A)} (l : Path q q) :
    (l.map F.continuous).Homotopic ((Path.mk (x := q) (y := q)
      ⟨fun t => ⟨((l t).1.1, q.1.2), (l t).2.1, q.2.2⟩, by fun_prop⟩
      (by ext <;> simp) (by ext <;> simp)).map F.continuous) := by
  obtain ⟨L, hL, hL1, hmem⟩ := exists_lift hA (α := ⟨fun t => (l t).1.2, by fun_prop⟩)
    (fun t => (l t).2.2) (by simp)
  refine (Path.Homotopic.map ⟨?_⟩ F)
  exact
    { toFun := fun x => ⟨((l x.2).1.1, Circle.exp ((1 - (x.1 : ℝ)) * L x.2 + x.1 * L 0)),
        (l x.2).2.1, hmem x.1 x.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun t => Subtype.ext (Prod.ext rfl (by simpa using hL t))
      map_one_left := fun t => Subtype.ext (Prod.ext rfl (by simpa using hL 0))
      prop' := by
        rintro s t (rfl | rfl : t = 0 ∨ t = 1)
        · refine Subtype.ext (Prod.ext rfl ?_)
          show Circle.exp _ = (l 0).1.2
          rw [← add_mul, sub_add_cancel, one_mul]
          exact hL 0
        · refine Subtype.ext (Prod.ext rfl ?_)
          show Circle.exp _ = (l 1).1.2
          rw [hL1, ← add_mul, sub_add_cancel, one_mul, hL 0]
          simp }

variable (x₀ : outside h) [PathConnectedSpace (outside h)]

/-- Paths from the base point to all points of the outside, constant at the base point. -/
theorem exists_spokes : ∃ η : ∀ x : outside h, Path x₀ x, η x₀ = Path.refl x₀ := by
  classical
  exact ⟨fun x => if hx : x = x₀ then (Path.refl x₀).cast rfl hx
    else PathConnectedSpace.somePath x₀ x, dif_pos rfl⟩

include hh hopen in
/-- **Filling in sectors.** A homomorphism of the group of the outside that kills the rim circles
extends to the group of the space. -/
theorem exists_monoidHom {G : Type*} [Group G] (hA : A ≠ univ)
    (f : FundamentalGroup (outside h) x₀ →* G)
    (hf : ∀ θ (hθ : θ ∈ A) (y : Circle) (c : Path x₀ (rim hh hθ y)) (l : Path y y),
      f (FundamentalGroup.fromPath
        (qmk ((c.trans (l.map (rim hh hθ).continuous)).trans c.symm))) = 1) :
    ∃ φ : FundamentalGroup X (x₀ : X) →* G,
      φ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀) = f := by
  classical
  obtain ⟨r, hr, H, hH, -⟩ := exists_retraction hh hopen
  obtain ⟨η, hη⟩ := exists_spokes x₀
  let ΦK : ∀ a b : outside h, Path a b → Gᵐᵒᵖ := fun _ _ p =>
    op (f (FundamentalGroup.fromPath (qmk (VanKampen.conjLoop η p))))
  have hKtrans : ∀ {a b c : outside h} (p : Path a b) (q : Path b c),
      ΦK _ _ (p.trans q) = ΦK _ _ p * ΦK _ _ q := fun p q => by
    simp only [ΦK]
    rw [← op_mul, ← map_mul, FundamentalGroup.mul_def]
    exact congrArg (fun c => op (f c))
      (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.conj_trans _ _ _ _ _))
  have hKhom : ∀ {a b : outside h} {p q : Path a b}, p.Homotopic q → ΦK _ _ p = ΦK _ _ q :=
    fun hpq => congrArg (fun c => op (f (FundamentalGroup.fromPath c)))
      (Path.Homotopic.Quotient.eq.2
        ((Path.Homotopic.refl _).hcomp (hpq.hcomp (Path.Homotopic.refl _))))
  -- loops on the rim are trivial
  have hrim : ∀ (y : outside h) (l : Path y y), (∀ t, (l t : X) ∈ range h) → ΦK _ _ l = 1 := by
    intro y l hl
    let e := hh.isEmbedding.toHomeomorph
    let q : C(I, ↥(closedBall (0 : ℂ) 1 ×ˢ A)) :=
      ⟨fun t => e.symm ⟨(l t : X), hl t⟩,
        e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
    have hq : ∀ t, h (q t) = l t := fun t => congrArg Subtype.val (e.apply_symm_apply ⟨_, hl t⟩)
    have hq1 : ∀ t, ‖(q t).1.1‖ = 1 := fun t =>
      (apply_mem_outside_iff hh _).1 (hq t ▸ (l t).2)
    let F : C(↥(sphere (0 : ℂ) 1 ×ˢ A), outside h) :=
      ⟨fun p => ⟨h ⟨p.1, sphere_subset_closedBall p.2.1, p.2.2⟩,
        (apply_mem_outside_iff hh _).2 (mem_sphere_zero_iff_norm.1 p.2.1)⟩,
        (hh.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩
    let z : ↥(sphere (0 : ℂ) 1 ×ˢ A) := ⟨(q 0).1, mem_sphere_zero_iff_norm.2 (hq1 0), (q 0).2.2⟩
    have hq01 : q 1 = q 0 := hh.injective (by rw [hq, hq]; simp)
    let l' : Path z z := ⟨⟨fun t => ⟨(q t).1, mem_sphere_zero_iff_norm.2 (hq1 t), (q t).2.2⟩,
      by fun_prop⟩, rfl, Subtype.ext (show (q 1).1 = (q 0).1 by rw [hq01])⟩
    have hy : F z = y := Subtype.ext ((hq 0).trans (congrArg Subtype.val l.source))
    have hval : ΦK _ _ l = ΦK _ _ (l'.map F.continuous) :=
      VanKampen.congr_of_forall_eq ΦK _ _ fun t => Subtype.ext (hq t).symm
    rw [hval, hKhom (slide_homotopic hA F l')]
    let u : Circle := ⟨z.1.1, z.2.1⟩
    let w : Path u u := ⟨⟨fun t => ⟨(l' t).1.1, (l' t).2.1⟩, by fun_prop⟩,
      Subtype.ext (by simp [u]), Subtype.ext (by simp [u])⟩
    have hw : ΦK _ _ (w.map (rim hh z.2.2).continuous) = 1 := by
      refine (congrArg op ?_).trans op_one
      refine Eq.trans (congrArg f ?_) (hf z.1.2 z.2.2 u (η _) w)
      simp only [VanKampen.conjLoop, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc]
    exact (VanKampen.congr_of_forall_eq ΦK _ _ fun t => rfl).trans hw
  -- the values on the sectors
  let U := coreless h
  let V := h '' {p | ‖p.1.1‖ < 1}
  let ι : C(↥(U ∩ V), outside h) :=
    r.comp (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ : C(↥(U ∩ V), coreless h))
  have hι : ∀ x, (ι x : X) ∈ range h := fun x => by
    obtain ⟨p, -, hp⟩ := x.2.2
    have := hH 0 (Set.inclusion inter_subset_left x) ⟨p, hp⟩
    rwa [H.apply_zero] at this
  have hS : ∀ {x y : ↥(U ∩ V)} (p q : Path x y),
      ΦK _ _ (p.map ι.continuous) = ΦK _ _ (q.map ι.continuous) := fun {x y} p q => by
    have e : ∀ s : Path x y, ΦK _ _ (s.map ι.continuous) * ΦK _ _ (q.symm.map ι.continuous) = 1 :=
      fun s => by
        rw [← hKtrans]
        exact hrim _ _ fun t => by simp only [Path.trans_apply]; split_ifs <;> exact hι _
    exact mul_right_cancel ((e p).trans (e q).symm)
  let rep : ↥(U ∩ V) → ↥(U ∩ V) := fun x => (Quotient.mk (pathSetoid _) x).out
  have hrep : ∀ x, Joined (rep x) x := fun x =>
    @Quotient.exact _ (pathSetoid _) _ _ (Quotient.out_eq _)
  let g : X → Gᵐᵒᵖ := fun x => if hx : x ∈ U ∩ V then
    ΦK _ _ ((hrep ⟨x, hx⟩).somePath.map ι.continuous) else 1
  have hg : ∀ {a b : ↥(U ∩ V)} (p : Path a b),
      ΦK _ _ (p.map ι.continuous) = (g a)⁻¹ * g b := fun {a b} p => by
    have he : rep a = rep b := congrArg Quotient.out (Quotient.sound ⟨p⟩)
    simp only [g, dif_pos a.2, dif_pos b.2]
    rw [eq_inv_mul_iff_mul_eq, ← hKtrans]
    exact ((congrArg (ΦK _ _) (Path.map_trans _ _ ι.continuous).symm).trans
      (hS _ ((hrep b).somePath.cast he rfl))).trans
      (VanKampen.congr_of_forall_eq ΦK _ _ fun t => rfl)
  let Φ : ∀ a b : X, Path a b → Gᵐᵒᵖ := fun a b p =>
    if hp : ∀ t, p t ∈ U then ΦK _ _ ((p.subtypeMk hp).map r.continuous) else (g a)⁻¹ * g b
  have hcU : VanKampen.IsCocycleOn U Φ := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · simp only [Φ, dif_pos (Path.trans_mem hp hq), dif_pos hp, dif_pos hq]
      rw [Path.subtypeMk_trans p q hp hq, Path.map_trans, hKtrans]
    · simp only [Φ, dif_pos hp, dif_pos hq]
      exact hKhom (hpq.map r)
  have hV : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ V) → Φ _ _ p = (g a)⁻¹ * g b := by
    intro a b p hp
    simp only [Φ]
    split_ifs with hpU
    · exact (VanKampen.congr_of_forall_eq ΦK _ _ fun t => rfl).trans
        (hg (p.subtypeMk (fun t => ⟨hpU t, hp t⟩ : ∀ t, p t ∈ U ∩ V)))
    · rfl
  have hcV : VanKampen.IsCocycleOn V Φ := ⟨fun p q hp hq => by
    rw [hV _ hp, hV _ hq, hV _ (Path.trans_mem hp hq)]; group,
    fun p q hp hq _ => by rw [hV _ hp, hV _ hq]⟩
  obtain ⟨Ψ, hΨ, hΨtrans, hΨhom⟩ :=
    VanKampen.exists_extension (isOpen_coreless hh) hopen (coreless_union h) hcU hcV
  let ψ : FundamentalGroup X (x₀ : X) → G := fun c =>
    Quotient.liftOn c (fun l : Path (x₀ : X) x₀ => (Ψ _ _ l).unop)
      fun l l' hl => congrArg unop (hΨhom l l' hl)
  refine ⟨MonoidHom.mk' ψ fun c c' => ?_, MonoidHom.ext fun c => ?_⟩
  · induction c using Quotient.inductionOn with | _ l =>
    induction c' using Quotient.inductionOn with | _ l' =>
    change (Ψ _ _ (l'.trans l)).unop = (Ψ _ _ l).unop * (Ψ _ _ l').unop
    rw [hΨtrans, unop_mul]
  · induction c using Quotient.inductionOn with | _ l =>
    change (Ψ _ _ (l.map continuous_subtype_val)).unop = _
    have hl : ∀ t, (l.map continuous_subtype_val) t ∈ U := fun t => outside_subset_coreless (l t).2
    rw [hΨ _ (.inl hl)]
    simp only [Φ, dif_pos hl]
    rw [VanKampen.congr_of_forall_eq ΦK _ l fun t => hr (l t)]
    refine congrArg f ?_
    simp only [VanKampen.conjLoop, hη]
    exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.refl_conj l)

include hh hopen in
/-- The outside gives all of the group of the space. -/
theorem surjective_map :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(outside h, X)) x₀) := by
  classical
  obtain ⟨r, hr, H, hH, hH'⟩ := exists_retraction hh hopen
  obtain ⟨η, hη⟩ := exists_spokes x₀
  let ι : C(outside h, X) := ⟨Subtype.val, continuous_subtype_val⟩
  set R := (FundamentalGroup.map ι x₀).range
  let H' : (ι.comp r).Homotopy ⟨Subtype.val, continuous_subtype_val⟩ :=
    { toFun := fun q => (H q : X)
      continuous_toFun := continuous_subtype_val.comp H.continuous
      map_zero_left := fun x => congrArg Subtype.val (H.apply_zero x)
      map_one_left := fun x => congrArg Subtype.val (H.apply_one x) }
  have hex : ∀ x, ∃ (c : outside h) (s : Path (c : X) x),
      (x ∈ range h → ∀ t, s t ∈ range h) ∧
      ∀ hx : x ∈ coreless h, c = r ⟨x, hx⟩ ∧ ∀ t, s t = H (t, ⟨x, hx⟩) := fun x => by
    by_cases hx : x ∈ coreless h
    · exact ⟨r ⟨x, hx⟩, H'.evalAt ⟨x, hx⟩, fun hxr t => hH t ⟨x, hx⟩ hxr,
        fun _ => ⟨rfl, fun t => rfl⟩⟩
    obtain ⟨p, hp0, rfl⟩ := not_not.1 hx
    refine ⟨rim hh p.2.2 1, ⟨⟨fun t => h ⟨(((1 - (t : ℝ) : ℝ) : ℂ), p.1.2),
      mem_closedBall_zero_iff.2 ?_, p.2.2⟩, ?_⟩, ?_, ?_⟩, fun _ t => mem_range_self _,
      fun h' => absurd h' hx⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    · exact hh.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    · exact congrArg h (Subtype.ext (Prod.ext (by simp) rfl))
    · exact congrArg h (Subtype.ext (Prod.ext (by simp [show p.1.1 = 0 from hp0]) rfl))
  choose c s hsr hsc using hex
  let μ : ∀ x, Path (x₀ : X) x := fun x => ((η (c x)).map ι.continuous).trans (s x)
  let L : ∀ a b : X, Path a b → FundamentalGroup X (x₀ : X) := fun _ _ p =>
    FundamentalGroup.fromPath (qmk (VanKampen.conjLoop μ p))
  have key : ∀ {a b : X} (p : Path a b) (q : Path (c a) (c b)),
      qmk (((s a).trans p).trans (s b).symm) = qmk (q.map ι.continuous) → L _ _ p ∈ R := by
    intro a b p q e
    refine ⟨FundamentalGroup.fromPath (qmk (VanKampen.conjLoop η q)), ?_⟩
    show qmk ((VanKampen.conjLoop η q).map ι.continuous) = qmk (VanKampen.conjLoop μ p)
    simp only [VanKampen.conjLoop, μ, Path.map_trans, Path.map_symm, Path.trans_symm,
      Path.Homotopic.Quotient.mk_trans, ← e]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  have hU : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ coreless h) → L _ _ p ∈ R := by
    intro a b p hp
    have ha : a ∈ coreless h := by simpa using hp 0
    have hb : b ∈ coreless h := by simpa using hp 1
    refine key p (((p.subtypeMk hp).map r.continuous).cast (hsc a ha).1 (hsc b hb).1) ?_
    have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H' (p.subtypeMk hp))
    have hsa : s a = (H'.evalAt ⟨a, ha⟩).cast (congrArg Subtype.val (hsc a ha).1) rfl :=
      Path.ext (funext (hsc a ha).2)
    have hsb : s b = (H'.evalAt ⟨b, hb⟩).cast (congrArg Subtype.val (hsc b hb).1) rfl :=
      Path.ext (funext (hsc b hb).2)
    have hgen : ∀ {a' b' : X} (ea : a' = (r ⟨a, ha⟩ : X)) (eb : b' = (r ⟨b, hb⟩ : X)),
        qmk ((((H'.evalAt ⟨a, ha⟩).cast ea rfl).trans p).trans
            ((H'.evalAt ⟨b, hb⟩).cast eb rfl).symm) =
          qmk ((((p.subtypeMk hp).map r.continuous).map ι.continuous).cast ea eb) := by
      intro a' b' ea eb
      subst ea eb
      simp only [Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans] at e ⊢
      rw [show qmk p = qmk ((p.subtypeMk hp).map continuous_subtype_val) from rfl]
      erw [← e]
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
      rfl
    exact ((congrArg₂ (fun u v => qmk ((u.trans p).trans v.symm)) hsa hsb).trans (hgen _ _)).trans
      (congrArg qmk (Path.ext rfl))
  have hV : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ range h) → L _ _ p ∈ R := by
    intro a b p hp
    have hP : ∀ t, (((s a).trans p).trans (s b).symm) t ∈ range h :=
      Path.trans_mem (Path.trans_mem (hsr a (by simpa using hp 0)) hp)
        (Path.symm_mem (hsr b (by simpa using hp 1)))
    let e := hh.isEmbedding.toHomeomorph
    let q : C(I, ↥(closedBall (0 : ℂ) 1 ×ˢ A)) := ⟨fun t => e.symm ⟨_, hP t⟩,
      e.symm.continuous.comp (Continuous.subtype_mk (Path.continuous _) _)⟩
    have hq : ∀ t, h (q t) = (((s a).trans p).trans (s b).symm) t := fun t =>
      congrArg Subtype.val (e.apply_symm_apply ⟨_, hP t⟩)
    have hend : ∀ t : I, (t = 0 ∨ t = 1) → ‖(q t).1.1‖ = 1 := by
      rintro t (rfl | rfl) <;> refine (apply_mem_outside_iff hh _).1 ?_ <;> rw [hq] <;>
        simp [(c a).2, (c b).2]
    let wa : Circle := ⟨(q 0).1.1, mem_sphere_zero_iff_norm.2 (hend 0 (.inl rfl))⟩
    let wb : Circle := ⟨(q 1).1.1, mem_sphere_zero_iff_norm.2 (hend 1 (.inr rfl))⟩
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    let ω := PathConnectedSpace.somePath wa wb
    let q' : C(I, ↥(closedBall (0 : ℂ) 1 ×ˢ A)) :=
      ⟨fun t => ⟨((ω t : ℂ), (q t).1.2), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le,
        (q t).2.2⟩, by fun_prop⟩
    have hq'0 : q' 0 = q 0 := Subtype.ext (Prod.ext (by simp [q', wa]) rfl)
    have hq'1 : q' 1 = q 1 := Subtype.ext (Prod.ext (by simp [q', wb]) rfl)
    refine key p ⟨⟨fun t => ⟨h (q' t), (apply_mem_outside_iff hh _).2 (Circle.norm_coe _)⟩,
      (hh.continuous.comp q'.continuous).subtype_mk _⟩, Subtype.ext ?_, Subtype.ext ?_⟩ ?_
    · show h (q' 0) = _
      rw [hq'0, hq]; simp
    · show h (q' 1) = _
      rw [hq'1, hq]; simp
    refine Path.Homotopic.Quotient.eq.2 ⟨?_⟩
    exact
      { toFun := fun x => h ⟨((1 - (x.1 : ℝ)) • (q x.2).1.1 + (x.1 : ℝ) • ((ω x.2 : ℂ)),
            (q x.2).1.2),
          convex_closedBall (0 : ℂ) 1 (q x.2).2.1
            (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) (by linarith [x.1.2.2]) x.1.2.1
            (by ring), (q x.2).2.2⟩
        continuous_toFun := hh.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
        map_zero_left := fun t => by
          show _ = (((s a).trans p).trans (s b).symm) t
          rw [← hq t]
          exact congrArg h (Subtype.ext (Prod.ext (by simp) rfl))
        map_one_left := fun t => congrArg h (Subtype.ext (Prod.ext (by simp [q']) rfl))
        prop' := by
          intro x t ht
          show _ = (((s a).trans p).trans (s b).symm) t
          rw [← hq t]
          refine congrArg h (Subtype.ext (Prod.ext ?_ rfl))
          rcases (ht : t = 0 ∨ t = 1) with rfl | rfl <;> simp [wa, wb, ← add_mul] }
  have htrans : ∀ {a b d : X} (p : Path a b) (q : Path b d),
      L _ _ (p.trans q) = L _ _ q * L _ _ p := fun p q => by
    simp only [L]
    rw [FundamentalGroup.mul_def]
    exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.conj_trans _ _ _ _ _)
  intro g
  induction g using Path.Homotopic.Quotient.ind with | _ γ =>
  show qmk γ ∈ R
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ :=
    VanKampen.exists_subdivision (isOpen_coreless hh) hopen (coreless_union h) γ
  have hsmall : ∀ k, L _ _ (γ.subpath (t k) (t (k + 1))) ∈ R := fun k => by
    rcases ht k with hk | hk
    · exact hU _ (VanKampen.subpath_mem_of_le γ (htm k.le_succ) hk)
    · exact hV _ fun x =>
        image_subset_range _ _ (VanKampen.subpath_mem_of_le γ (htm k.le_succ) hk x)
  have hind : ∀ k, L _ _ (γ.subpath 0 (t k)) ∈ R := fun k => by
    induction k with
    | zero =>
      rw [ht0, Path.subpath_self]
      refine (?_ : L _ _ (Path.refl (γ 0)) = 1) ▸ one_mem R
      simp only [L, VanKampen.conjLoop, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
      rfl
    | succ k ih =>
      have h1 : L _ _ (γ.subpath 0 (t (k + 1))) =
          L _ _ ((γ.subpath 0 (t k)).trans (γ.subpath (t k) (t (k + 1)))) :=
        congrArg (fun q => FundamentalGroup.fromPath q) (Path.Homotopic.Quotient.eq.2
          ((Path.Homotopic.refl _).hcomp (Path.Homotopic.hcomp
            ⟨(Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))).symm⟩
            (Path.Homotopic.refl _))))
      rw [h1, htrans]
      exact mul_mem (hsmall k) ih
  have h1 := hind n
  rw [hn n le_rfl] at h1
  have h2 : L _ _ γ ∈ R :=
    VanKampen.congr_of_forall_eq L (γ.subpath 0 1) γ (fun x => by
      show γ (Set.Icc.convexComb 0 1 x) = γ x
      rw [Set.Icc.convexComb_zero_one]) ▸ h1
  have hx : (x₀ : X) ∈ coreless h := outside_subset_coreless x₀.2
  have hμ : qmk (μ x₀) = Path.Homotopic.Quotient.refl (x₀ : X) := by
    have hgen : ∀ (y : outside h) (_ : y = x₀) (ρ : Path (y : X) (x₀ : X)),
        (∀ u, ρ u = x₀) → qmk (((η y).map ι.continuous).trans ρ) =
          Path.Homotopic.Quotient.refl (x₀ : X) := by
      rintro y rfl ρ hρ
      rw [hη, show ρ = Path.refl (y : X) from Path.ext (funext hρ)]
      show qmk ((Path.refl (y : X)).trans (Path.refl (y : X))) = _
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
    exact hgen _ ((hsc _ hx).1.trans (hr x₀)) _ fun u => ((hsc _ hx).2 u).trans (hH' u _ x₀.2)
  suffices e : qmk γ = L _ _ γ from Set.mem_of_eq_of_mem e h2
  simp only [L, VanKampen.conjLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ContinuousMap.coe_mk, hμ, Path.Homotopic.Quotient.refl_trans]
  exact (Path.Homotopic.Quotient.trans_refl _).symm

end FundamentalGroup.Sector

end
