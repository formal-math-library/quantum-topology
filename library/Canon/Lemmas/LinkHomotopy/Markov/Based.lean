/-
Every class is that of a based system; closures of based systems.
-/
import Canon.Lemmas.LinkHomotopy.Insertion.Motion
import Canon.Lemmas.LinkHomotopy.Markov.Closure
import Canon.Lemmas.LinkHomotopy.Markov.Squeeze
import Canon.Lemmas.LinkHomotopy.Markov.Star

/-!
# Every class is based

Shrinking the disc towards the centre of a star keeps a based system based if each loop is joined
to its base point along the line to the centre, and carries the loops into the small cylinder.
Every configuration is link-homotopic to that of a based system, and the closure of the latter is
link-homotopic to its loops.

## Main definitions and results

* `LinkHomotopy.Star.shrink`, `LinkHomotopy.Star.shrinkLoop`,
  `LinkHomotopy.Star.homotopic_shrinkLoop`.
* `LinkHomotopy.Star.exists_baseConfig`: every configuration is based up to link homotopy.
* `LinkHomotopy.Star.loopHomotopic_closure`: a strand round a loop closes to the loop.
* `LinkHomotopy.Star.linkHomotopic_closure_baseConfig`: the closure of a based system.
-/

open Set Function Real
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder toSphere)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n ↪ openDisc}

namespace Star

variable (S : Star p)

/-- The shrinking of the disc towards the centre, at every height. -/
def shrink (κ : ℝ) : C(ℂ × ℝ, ℂ × ℝ) :=
  ⟨fun x => (S.center + κ • (x.1 - S.center), x.2), by fun_prop⟩

/-- The value of the shrinking. -/
theorem shrink_apply (κ : ℝ) (x : ℂ × ℝ) :
    S.shrink κ x = (S.center + κ • (x.1 - S.center), x.2) :=
  rfl

/-- Shrinking by a nonzero factor is injective. -/
theorem shrink_injective {κ : ℝ} (hκ : κ ≠ 0) : Injective (S.shrink κ) := fun x y e => by
  simp only [shrink_apply, Prod.mk.injEq, add_right_inj] at e
  exact Prod.ext (sub_left_injective (smul_right_injective ℂ hκ e.1)) e.2

/-- Shrinking keeps the open disc. -/
theorem norm_shrink_lt {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) {x : ℂ × ℝ} (hx : ‖x.1‖ < 1) :
    ‖(S.shrink κ x).1‖ < 1 := by
  have hc : ‖S.center‖ < 1 := by linarith [S.norm_add_lt, S.radius_pos]
  exact mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1).add_smul_sub_mem (mem_ball_zero_iff.2 hc)
    (mem_ball_zero_iff.2 hx) hκ)

/-- The factor that shrinks the disc into the small one. -/
def least : ℝ := S.radius / 2

/-- The least factor lies strictly between zero and one. -/
theorem least_mem : S.least ∈ Ioo (0 : ℝ) 1 :=
  ⟨half_pos S.radius_pos, by
    simp only [least]; linarith [S.norm_add_lt, norm_nonneg S.center, S.radius_pos]⟩

/-- The least factor carries the open disc into the small one. -/
theorem norm_shrink_least {x : ℂ × ℝ} (hx : ‖x.1‖ < 1) :
    ‖(S.shrink S.least x).1 - S.center‖ < S.radius := by
  rw [shrink_apply, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg S.least_mem.1.le, least]
  nlinarith [norm_sub_le x.1 S.center, S.radius_pos, S.norm_add_lt]

/-- Shrinking keeps off the rays. -/
theorem shrink_notMem_ray {κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) {x : ℂ × ℝ} {j : Fin n}
    (hx : x.1 ∉ S.ray j) : (S.shrink κ x).1 ∉ S.ray j := by
  rintro ⟨t, ht, e⟩
  refine hx ⟨t / κ, (le_div_iff₀ hκ.1).2 (by linarith [mem_Ici.1 ht, hκ.2]), ?_⟩
  simp only [shrink_apply, add_right_inj] at e
  show S.center + (t / κ) • (centres p j - S.center) = x.1
  rw [div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ hκ.1.ne', add_sub_cancel]

/-- The edge from the base point to its shrunk image. -/
def edge (κ : ℝ) (j : Fin n) : Path (base p j) (S.shrink κ (base p j)) :=
  Path.segment _ _

/-- The points of an edge. -/
theorem exists_edge_eq {κ : ℝ} (hκ : κ ≤ 1) (j : Fin n) (t : I) :
    ∃ τ ∈ Icc κ 1, S.edge κ j t = (S.center + τ • (centres p j - S.center), 1 / 2) := by
  refine ⟨(1 - (t : ℝ)) + t * κ, ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1]⟩, ?_⟩
  simp only [edge, Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [shrink_apply, base]
  refine Prod.ext ?_ (by simp; ring)
  simp only [Prod.fst_add, Prod.smul_fst]
  module

/-- A based system shrunk and joined to the base points. -/
def shrinkSet (κ : ℝ) (A : Fin n → Set (ℂ × ℝ)) (j : Fin n) : Set (ℂ × ℝ) :=
  range (S.edge κ j) ∪ S.shrink κ '' A j

variable {S}

/-- A shrunk based system is based. -/
theorem IsBased.shrinkSet {A : Fin n → Set (ℂ × ℝ)} (hA : S.IsBased A) {κ : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) 1) : S.IsBased (S.shrinkSet κ A) := by
  have hedge : ∀ j t, (S.edge κ j t ∈ innerCylinder) ∧ ∀ k, j ≠ k → (S.edge κ j t).1 ∉ S.ray k :=
    fun j t => by
    obtain ⟨τ, hτ, e⟩ := S.exists_edge_eq hκ.2 j t
    rw [e]
    refine ⟨⟨mem_ball_zero_iff.2 ?_, by norm_num, by norm_num⟩, fun k hjk ⟨s, hs, e'⟩ => ?_⟩
    · exact S.norm_shrink_lt (x := base p j) ⟨hκ.1.le.trans hτ.1, hτ.2⟩
        (mem_ball_zero_iff.1 (centres_mem_ball p j))
    · have hs0 : s ≠ 0 := by linarith [mem_Ici.1 hs]
      refine S.notMem_line j k hjk (s⁻¹ * τ) ?_
      rw [mul_smul, ← add_left_cancel e', inv_smul_smul₀ hs0, add_sub_cancel]
  have cross : ∀ j k, j ≠ k → ∀ t, ∀ y ∈ A k, S.edge κ j t ≠ S.shrink κ y :=
    fun j k hjk t y hy e => by
    obtain ⟨τ, hτ, e'⟩ := S.exists_edge_eq hκ.2 j t
    rw [e'] at e
    refine hA.notMem_ray k j hjk.symm y hy ⟨τ / κ, (one_le_div hκ.1).2 hτ.1, ?_⟩
    simp only [shrink_apply, Prod.mk.injEq, add_right_inj] at e
    show S.center + (τ / κ) • (centres p j - S.center) = y.1
    rw [div_eq_inv_mul, mul_smul, e.1, inv_smul_smul₀ hκ.1.ne', add_sub_cancel]
  refine ⟨fun j => ?_, fun j k hjk => ?_, fun j k hjk => ?_⟩
  · rintro _ (⟨t, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (hedge j t).1
    · exact ⟨mem_ball_zero_iff.2 (S.norm_shrink_lt ⟨hκ.1.le, hκ.2⟩
        (mem_ball_zero_iff.1 (hA.subset j hx).1)), (hA.subset j hx).2⟩
  · rintro _ (⟨t, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (hedge j t).2 k hjk
    · exact S.shrink_notMem_ray hκ (hA.notMem_ray j k hjk x hx)
  · refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
      disjoint_union_right.2 ⟨?_, ?_⟩⟩
    · rw [disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨t', e⟩
      obtain ⟨τ, hτ, h⟩ := S.exists_edge_eq hκ.2 j t
      obtain ⟨ρ, hρ, h'⟩ := S.exists_edge_eq hκ.2 k t'
      rw [h, h'] at e
      have hρ0 : ρ ≠ 0 := (hκ.1.trans_le hρ.1).ne'
      refine S.notMem_line j k hjk (ρ⁻¹ * τ) ?_
      rw [mul_smul, ← add_left_cancel (congrArg Prod.fst e :), inv_smul_smul₀ hρ0, add_sub_cancel]
    · rw [disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨y, hy, e⟩
      exact cross j k hjk t y hy e.symm
    · rw [disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨t, e⟩
      exact cross k j hjk.symm t y hy e
    · exact (disjoint_image_iff (S.shrink_injective hκ.1.ne')).2 (hA.disjoint j k hjk)

variable (S)

/-- A loop at a base point, shrunk and joined to it. -/
def shrinkLoop (κ : ℝ) (j : Fin n) (a : Path (base p j) (base p j)) :
    Path (base p j) (base p j) :=
  ((S.edge κ j).trans (a.map (S.shrink κ).continuous)).trans (S.edge κ j).symm

variable {S}

/-- The points of a shrunk loop. -/
theorem shrinkLoop_mem {κ : ℝ} {j : Fin n} {a : Path (base p j) (base p j)}
    {A : Fin n → Set (ℂ × ℝ)} (ha : ∀ t, a t ∈ A j) (t : I) :
    S.shrinkLoop κ j a t ∈ S.shrinkSet κ A j := by
  have he : ∀ s, S.edge κ j s ∈ S.shrinkSet κ A j := fun s => Or.inl (mem_range_self s)
  have hm : ∀ s, a.map (S.shrink κ).continuous s ∈ S.shrinkSet κ A j :=
    fun s => Or.inr ⟨a s, ha s, rfl⟩
  exact Path.trans_mem (Path.trans_mem he hm) (Path.symm_mem he) t

/-- Shrinking does not change the configuration of a based system. -/
theorem homotopic_shrinkLoop {a : ∀ j, Path (base p j) (base p j)}
    (ha : S.IsBased fun j => range (a j))
    (h : S.IsBased fun j => range (S.shrinkLoop S.least j (a j))) :
    (baseConfig a ha).Homotopic (baseConfig (fun j => S.shrinkLoop S.least j (a j)) h) := by
  let κ : I → ℝ := fun u => 1 - u * (1 - S.least)
  have hκ : ∀ u, κ u ∈ Ioc (0 : ℝ) 1 := fun u => by
    constructor <;> simp only [κ] <;> nlinarith [u.2.1, u.2.2, S.least_mem.1, S.least_mem.2]
  have hb : ∀ u, S.IsBased fun j => range (S.shrinkLoop (κ u) j (a j)) := fun u =>
    (ha.shrinkSet (hκ u)).mono fun j => range_subset_iff.2 fun t =>
      shrinkLoop_mem (A := fun j => range (a j)) (fun s => mem_range_self s) t
  have hc : ∀ j, Continuous fun w : I × I => S.shrinkLoop (κ w.1) j (a j) w.2 := fun j => by
    have he : Continuous fun w : I × I => S.edge (κ w.1) j w.2 := by
      simp only [edge, Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [shrink_apply, κ]
      fun_prop
    refine Path.trans_continuous_family (a := fun _ : I => base p j)
      (b := fun u => S.shrink (κ u) (base p j)) (c := fun _ => base p j)
      (fun u => (S.edge (κ u) j).trans ((a j).map (S.shrink (κ u)).continuous))
      (Path.trans_continuous_family (a := fun _ : I => base p j)
        (b := fun u => S.shrink (κ u) (base p j)) (c := fun u => S.shrink (κ u) (base p j))
        (fun u => S.edge (κ u) j) he (fun u => (a j).map (S.shrink (κ u)).continuous) ?_)
      (fun u => (S.edge (κ u) j).symm) (Path.symm_continuous_family _ he)
    show Continuous fun w : I × I => S.shrink (κ w.1) (a j w.2)
    simp only [shrink_apply, κ]
    fun_prop
  refine Config.Homotopic.trans ?_ (?_ : (baseConfig _ (hb 1)).Homotopic _)
  · refine Config.Homotopic.trans ?_ (homotopic_baseConfig_family
      (fun u j => S.shrinkLoop (κ u) j (a j)) hc hb)
    refine baseConfig_congr ha (fun j => ?_) ha (hb 0)
    have hm : ∀ t, a j t ∈ range (a j) := fun t => mem_range_self t
    have e : S.shrinkLoop (κ 0) j (a j) =
        ((Path.refl (base p j)).trans (a j)).trans (Path.refl (base p j)) := by
      ext1; funext t
      simp only [shrinkLoop, Path.trans_apply, Path.symm_apply, edge, Path.segment_apply,
        AffineMap.lineMap_apply_module, Path.map_coe, Function.comp_apply, Path.refl_apply]
      split_ifs <;> simp [κ, shrink_apply, ← add_smul]
    rw [e]
    exact ((Path.HomotopicIn.trans_refl (Path.trans_mem
      (fun _ => show base p j ∈ range (a j) from ⟨0, (a j).source⟩) hm)).trans
      (Path.HomotopicIn.refl_trans hm)).symm
  · have e : (fun j => S.shrinkLoop (κ 1) j (a j)) = fun j => S.shrinkLoop S.least j (a j) := by
      rw [show κ 1 = S.least by simp [κ]]
    simp only [e]
    exact Config.Homotopic.refl _

/-- **Every configuration is link-homotopic to that of a based system.** -/
theorem exists_baseConfig (S : Star p) (c : Config (centres p)) :
    ∃ (a : ∀ j, Path (base p j) (base p j)) (h : S.IsBased fun j => range (a j)),
      c.Homotopic (baseConfig a h) := by
  obtain ⟨x, h0, h1, hm, hne, hx, hhom⟩ := Config.exists_ofPlanar_mem Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected subset_rfl (centres_mem_ball p) (centres_injective p) c
  let band : C(ℂ × ℝ, ℂ × ℝ) := Config.band
  have hband : ∀ y : ℂ × ℝ, band y = (y.1, 1 / 2 + y.2 / 4) := Config.band_apply
  let sq : Config (centres p) → Config (centres p) := Config.squeeze
  have hsq : ∀ e, (sq e).Homotopic e := fun e =>
    ConfigClass.mk_eq_mk_iff.1 (Config.mk_squeeze e)
  let up0 : ∀ j, Path ((centres p j, 0) : ℂ × ℝ) (base p j) := fun j => Path.segment _ _
  let mid : ∀ (e : Config (centres p)) j,
      Path (base p j) ((centres p j, 3 / 4) : ℂ × ℝ) := fun e j =>
    ((e.path j).map band.continuous).cast
      (by rw [hband]; simp [base]) (by rw [hband]; norm_num)
  let up1 : ∀ j, Path ((centres p j, 3 / 4) : ℂ × ℝ) (centres p j, 1) := fun j => Path.segment _ _
  have hsqp : ∀ e j, (sq e).path j = (up0 j).trans ((mid e j).trans (up1 j)) := fun e j =>
    Config.squeeze_path e j
  have hmid : ∀ e j t, mid e j t = band (e.path j t) := fun e j t => rfl
  have hup : ∀ j t, up0 j t ∈ column p j ∧ up1 j t ∈ column p j := fun j t => by
    obtain ⟨m0, mb, m1⟩ := mem_column (p := p) j
    exact ⟨Path.segment_mem_of_convex (convex_column j) m0 mb t,
      Path.segment_mem_of_convex (convex_column j)
        (show ((centres p j, 3 / 4) : ℂ × ℝ) ∈ column p j from ⟨rfl, by norm_num, by norm_num⟩)
        m1 t⟩
  -- push the middle into the small disc
  let e := sq (Config.ofPlanar x h0 h1 hm hne)
  have he : ∀ j t, ‖(e.path j t).1‖ < 1 ∧
      ((e.path j t).2 ∈ Icc (1 / 2 : ℝ) (3 / 4) ∨ (e.path j t).1 = centres p j) := fun j t => by
    have hp : ‖centres p j‖ < 1 := mem_ball_zero_iff.1 (centres_mem_ball p j)
    have key : ∀ y ∈ column p j ∪ range (mid (Config.ofPlanar x h0 h1 hm hne) j),
        ‖y.1‖ < 1 ∧ (y.2 ∈ Icc (1 / 2 : ℝ) (3 / 4) ∨ y.1 = centres p j) := by
      rintro y (hy | ⟨s, rfl⟩)
      · rw [show y.1 = centres p j from hy.1]
        exact ⟨hp, Or.inr rfl⟩
      · rw [hmid, hband]
        exact ⟨mem_ball_zero_iff.1 (hx j s), Or.inl
          ⟨by linarith [((Config.ofPlanar x h0 h1 hm hne).mem j s).2.1],
            by linarith [((Config.ofPlanar x h0 h1 hm hne).mem j s).2.2]⟩⟩
    refine key _ ?_
    show (sq _).path j t ∈ _
    rw [hsqp]
    let K : Set (ℂ × ℝ) := column p j ∪ range (mid (Config.ofPlanar x h0 h1 hm hne) j)
    have k0 : ∀ s, up0 j s ∈ K := fun s => Or.inl (hup j s).1
    have k1 : ∀ s, up1 j s ∈ K := fun s => Or.inl (hup j s).2
    have k2 : ∀ s, mid (Config.ofPlanar x h0 h1 hm hne) j s ∈ K :=
      fun s => Or.inr (mem_range_self s)
    exact Path.trans_mem k0 (Path.trans_mem k2 k1) t
  let κ : I → ℝ → ℝ := fun u h =>
    1 - u * (1 - S.least) * max 0 (min (min 1 (2 * h)) (4 * (1 - h)))
  have hκ : ∀ u h, κ u h ∈ Ioc (0 : ℝ) 1 := fun u h => by
    set m := max 0 (min (min 1 (2 * h)) (4 * (1 - h)))
    have m0 : 0 ≤ m := le_max_left _ _
    have m1 : m ≤ 1 := max_le zero_le_one ((min_le_left _ _).trans (min_le_left _ _))
    have um : (u : ℝ) * m ≤ 1 := mul_le_one₀ u.2.2 m0 m1
    constructor <;> simp only [κ] <;>
      nlinarith [mul_nonneg u.2.1 m0, S.least_mem.1, S.least_mem.2]
  let D : I → Config (centres p) := fun u =>
    { path := fun j =>
        { toFun := fun t => S.shrink (κ u (e.path j t).2) (e.path j t)
          continuous_toFun := by
            simp only [shrink_apply, κ]
            fun_prop
          source' := by simp [shrink_apply, κ]
          target' := by simp [shrink_apply, κ] }
      mem := fun j t => ⟨Metric.ball_subset_closedBall (mem_ball_zero_iff.2
        (S.norm_shrink_lt ⟨(hκ u _).1.le, (hκ u _).2⟩ (he j t).1)), (e.mem j t).2⟩
      height_mem := fun j t a b => e.height_mem j t a b
      path_ne := fun j k hjk s t heq => by
        have heq : S.shrink (κ u (e.path j s).2) (e.path j s) =
            S.shrink (κ u (e.path k t).2) (e.path k t) := heq
        have h2 : (e.path j s).2 = (e.path k t).2 := by
          simpa [shrink_apply] using congrArg Prod.snd heq
        refine e.path_ne j k hjk s t (S.shrink_injective (hκ u (e.path j s).2).1.ne' ?_)
        show S.shrink (κ u (e.path j s).2) (e.path j s) = _
        conv_rhs => rw [h2]
        exact heq }
  have hD : e.Homotopic (D 1) := by
    have h0 : D 0 = e := Config.ext fun j t => by
      show S.shrink (κ 0 (e.path j t).2) (e.path j t) = _
      simp [κ, shrink_apply]
    have := Config.homotopic_of_family D fun j => by
      show Continuous fun w : I × I => S.shrink (κ w.1 (e.path j w.2).2) (e.path j w.2)
      simp only [shrink_apply, κ]
      fun_prop
    rwa [h0] at this
  have hD1 : ∀ j k, j ≠ k → ∀ t, ‖((D 1).path j t).1‖ < 1 ∧ ((D 1).path j t).1 ∉ S.ray k :=
    fun j k hjk t => by
    refine ⟨S.norm_shrink_lt ⟨(hκ 1 _).1.le, (hκ 1 _).2⟩ (he j t).1, ?_⟩
    show (S.shrink (κ 1 (e.path j t).2) (e.path j t)).1 ∉ S.ray k
    rcases (he j t).2 with ⟨l, r⟩ | h
    · rw [show κ 1 (e.path j t).2 = S.least by
        have : max 0 (min (min 1 (2 * (e.path j t).2)) (4 * (1 - (e.path j t).2))) = 1 := by
          rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (e.path j t).2),
            min_eq_left (by linarith), max_eq_right zero_le_one]
        simp [κ, this]]
      exact S.ball_notMem_ray (S.norm_shrink_least (he j t).1).le k
    · exact S.shrink_notMem_ray (hκ 1 _) (by rw [h]; exact S.centre_notMem_ray hjk)
  -- close up the middles
  let a : ∀ j, Path (base p j) (base p j) := fun j =>
    (mid (D 1) j).trans (Path.segment ((centres p j, 3 / 4) : ℂ × ℝ) (base p j))
  let A : Fin n → Set (ℂ × ℝ) := fun j =>
    range (mid (D 1) j) ∪ {centres p j} ×ˢ Icc (1 / 2 : ℝ) (3 / 4)
  have hA : S.IsBased A := by
    have hmidh : ∀ j t, (mid (D 1) j t).2 ∈ Ioo (0 : ℝ) 1 := fun j t => by
      rw [hmid, hband]
      exact ⟨by linarith [((D 1).mem j t).2.1], by linarith [((D 1).mem j t).2.2]⟩
    refine ⟨fun j => ?_, fun j k hjk => ?_, fun j k hjk => ?_⟩
    · rintro _ (⟨t, rfl⟩ | hy)
      · refine ⟨mem_ball_zero_iff.2 ?_, hmidh j t⟩
        rw [hmid, hband]
        by_cases hn : ∃ k, j ≠ k
        · obtain ⟨k, hk⟩ := hn
          exact (hD1 j k hk t).1
        · exact S.norm_shrink_lt ⟨(hκ 1 _).1.le, (hκ 1 _).2⟩ (he j t).1
      · exact ⟨hy.1.symm ▸ centres_mem_ball p j, by linarith [hy.2.1], by linarith [hy.2.2]⟩
    · rintro _ (⟨t, rfl⟩ | hy)
      · rw [hmid, hband]
        exact (hD1 j k hjk t).2
      · exact hy.1.symm ▸ S.centre_notMem_ray hjk
    · have hlm : ∀ j k, j ≠ k → ∀ t,
          mid (D 1) j t ∉ ({centres p k} : Set ℂ) ×ˢ Icc (1 / 2 : ℝ) (3 / 4) :=
        fun j k hjk t h => by
        rw [hmid, hband] at h
        exact (hD1 j k hjk t).2 (h.1.symm ▸ S.centre_mem_ray k)
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
        disjoint_union_right.2 ⟨?_, ?_⟩⟩
      · rw [disjoint_left]
        rintro _ ⟨t, rfl⟩ ⟨t', h⟩
        rw [hmid, hmid, hband, hband, Prod.mk.injEq] at h
        exact (D 1).path_ne j k hjk t t' (Prod.ext h.1.symm (by linarith [h.2]))
      · exact disjoint_left.2 fun y ⟨t, ht⟩ h => hlm j k hjk t (ht.symm ▸ h)
      · exact disjoint_left.2 fun y h ⟨t, ht⟩ => hlm k j hjk.symm t (ht.symm ▸ h)
      · exact disjoint_left.2 fun y hy hy' => hjk (centres_injective p (hy.1.symm.trans hy'.1))
  have hseg : ∀ j t, Path.segment ((centres p j, 3 / 4) : ℂ × ℝ) (base p j) t ∈ A j := fun j t => by
    have m0 : ((centres p j, 3 / 4) : ℂ × ℝ) ∈ ({centres p j} : Set ℂ) ×ˢ Icc (1 / 2 : ℝ) (3 / 4) :=
      ⟨rfl, by norm_num, le_rfl⟩
    have m1 : base p j ∈ ({centres p j} : Set ℂ) ×ˢ Icc (1 / 2 : ℝ) (3 / 4) :=
      ⟨rfl, by norm_num [base], by norm_num [base]⟩
    exact Or.inr (Path.segment_mem_of_convex ((convex_singleton _).prod (convex_Icc _ _)) m0 m1 t)
  have hmA : ∀ j s, mid (D 1) j s ∈ A j := fun j s => Or.inl (mem_range_self s)
  have ha : S.IsBased fun j => range (a j) := hA.mono fun j => range_subset_iff.2 fun t =>
    Path.trans_mem (hmA j) (hseg j) t
  refine ⟨a, ha, hhom.trans ((hsq _).symm.trans (hD.trans ((hsq _).symm.trans ?_)))⟩
  refine Config.homotopic_of_homotopicIn (fun j => A j ∪ column p j)
    (fun j k hjk => hA.disjoint_union hjk) fun j => ?_
  have hsub : A j ∪ column p j ⊆ cylinder ∩ (A j ∪ column p j) := subset_inter
    (union_subset ((hA.subset j).trans innerCylinder_subset) (column_subset j)) subset_rfl
  refine Path.HomotopicIn.mono ?_ hsub
  obtain ⟨-, mb, m1⟩ := mem_column (p := p) j
  have hm0 : ∀ t, mid (D 1) j t ∈ A j ∪ column p j := fun t => Or.inl (Or.inl (mem_range_self t))
  have hs0 : ∀ t, Path.segment ((centres p j, 3 / 4) : ℂ × ℝ) (base p j) t ∈ A j ∪ column p j :=
    fun t => Or.inl (hseg j t)
  have hs1 : ∀ t, Path.segment (base p j) ((centres p j, 1) : ℂ × ℝ) t ∈ A j ∪ column p j :=
    fun t => Or.inr (Path.segment_mem_of_convex (convex_column j) mb m1 t)
  rw [hsqp]
  refine (Path.HomotopicIn.refl (S := A j ∪ column p j) fun t => Or.inr (hup j t).1).hcomp
    (Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc hm0 hs0 hs1).symm)
  refine (Path.HomotopicIn.refl hm0).hcomp ?_
  exact Path.HomotopicIn.of_convex (convex_column j) subset_union_right (fun t => (hup j t).2)
    (Path.trans_mem (Path.segment_mem_of_convex (convex_column j)
      (show ((centres p j, 3 / 4) : ℂ × ℝ) ∈ column p j from ⟨rfl, by norm_num, by norm_num⟩) mb)
      (Path.segment_mem_of_convex (convex_column j) mb m1))

/-- **A strand round a loop closes to the loop**: inside a set that contains the loop and the
wall over an arc from its point to the circle the closed strand is freely homotopic to it. -/
theorem loopHomotopic_closure {c : Config (centres p)} {j : Fin n}
    {a : Path (base p j) (base p j)} (hc : c.path j = basePath j a) {α : C(I, ℂ)}
    (h0 : α 0 = centres p j) (h1 : ‖α 1‖ = 1) (hn : ∀ s, ‖α s‖ ≤ 1) {T : Set ThreeSphere}
    (ha : ∀ t, toSphere (a t).1 (a t).2 ∈ T) (hT : ∀ y, shadow y ∈ range α → y ∈ T) :
    LoopHomotopic T (c.closure j) (loopCurve (a.map continuous_toSphere)) := by
  obtain ⟨m0, mb, m1⟩ := mem_column (p := p) j
  have hcol : ∀ {x y : ℂ × ℝ}, x ∈ column p j → y ∈ column p j → ∀ t,
      (Path.segment x y t).1 = centres p j := fun hx hy t =>
    (Path.segment_mem_of_convex (convex_column j) hx hy t).1
  let xt := toSphere (centres p j) 0
  let Q1 : Path xt (toSphere (base p j).1 (base p j).2) :=
    (Path.segment ((centres p j, 0) : ℂ × ℝ) (base p j)).map continuous_toSphere
  let Q2 : Path (toSphere (base p j).1 (base p j).2) xt :=
    ((Path.segment (base p j) ((centres p j, 1) : ℂ × ℝ)).map continuous_toSphere).cast rfl
      (toSphere_eq_iff.2 ⟨rfl, -1, by simp⟩)
  let Qa := a.map continuous_toSphere
  have hw : ∀ {x y : ℂ × ℝ}, x ∈ column p j → y ∈ column p j → ∀ t,
      toSphere (Path.segment x y t).1 (Path.segment x y t).2 ∈ T := fun hx hy t => hT _ ⟨0, by
    rw [shadow_toSphere (by
      rw [hcol hx hy t]; exact (mem_ball_zero_iff.1 (centres_mem_ball p j)).le),
      hcol hx hy t, h0]⟩
  have h1' : ∀ t, Q1 t ∈ T := hw m0 mb
  have h2' : ∀ t, Q2 t ∈ T := hw mb m1
  have h3' : ∀ t, Qa t ∈ T := ha
  have hcl : c.closurePath j = Q1.trans (Qa.trans Q2) := by
    ext1; funext t
    show toSphere (c.path j t).1 (c.path j t).2 = _
    rw [hc]
    simp only [basePath, Path.trans_apply]
    split_ifs <;> rfl
  have hwall : (Q2.trans Q1).HomotopicIn T (Path.refl _) := by
    let up2 := Path.segment (base p j) ((centres p j, 1) : ℂ × ℝ)
    let up1 := Path.segment ((centres p j, 0) : ℂ × ℝ) (base p j)
    let η' : C(I, ℝ) :=
      ⟨fun t => if (t : ℝ) ≤ 1 / 2 then (up2.extend (2 * t)).2 else (up1.extend (2 * t - 1)).2 + 1,
        Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun t ht => by
          norm_num [ht]⟩
    refine (wallLoop_homotopicIn h1 hn _ η' fun t => ?_).mono hT
    rw [h0, Path.trans_apply]
    split_ifs with ht
    · refine toSphere_eq_iff.2 ⟨hcol mb m1 _, 0, ?_⟩
      simp only [η', ContinuousMap.coe_mk, if_pos ht]
      rw [Path.extend_apply _ ⟨by linarith [t.2.1], by linarith⟩]
      simp [up2]
    · refine toSphere_eq_iff.2 ⟨hcol m0 mb _, -1, ?_⟩
      simp only [η', ContinuousMap.coe_mk, if_neg ht]
      rw [Path.extend_apply _ ⟨by linarith, by linarith [t.2.2]⟩]
      simp [up1]
  show LoopHomotopic T (loopCurve (c.closurePath j)) _
  rw [hcl]
  exact (LoopHomotopic.trans_comm h1' (Path.trans_mem h3' h2')).trans
    (LoopHomotopic.of_homotopicIn ((Path.HomotopicIn.assoc h3' h2' h1').trans
      (((Path.HomotopicIn.refl h3').hcomp hwall).trans (Path.HomotopicIn.trans_refl h3'))))

/-- **The closure of a based system is link-homotopic to its loops.** -/
theorem linkHomotopic_closure_baseConfig {a : ∀ j, Path (base p j) (base p j)}
    (ha : S.IsBased fun j => range (a j)) :
    Knot.LinkHomotopic (baseConfig a ha).closure
      fun j => loopCurve ((a j).map continuous_toSphere) := by
  let T : Fin n → Set ThreeSphere := fun j =>
    (fun x => toSphere x.1 x.2) '' range (a j) ∪ {y | shadow y ∈ S.ray j}
  refine LoopHomotopic.linkHomotopic T (fun j k hjk => ?_) fun j => ?_
  · have hn : ∀ j t, ‖(a j t).1‖ ≤ 1 := fun j t =>
      (mem_ball_zero_iff.1 (ha.subset j (mem_range_self t)).1).le
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
      disjoint_union_right.2 ⟨?_, ?_⟩⟩
    · rw [disjoint_left]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, h⟩
      obtain ⟨hz, m, hm⟩ := toSphere_eq_iff.1 h
      have h1 := (ha.subset k (mem_range_self t)).2
      have h2 := (ha.subset j (mem_range_self s)).2
      have hm0 : m = 0 := by
        have h3 : (m : ℝ) < 1 := by linarith [h1.2, h2.1]
        have h4 : (-1 : ℝ) < m := by linarith [h1.1, h2.2]
        have h5 : m < 1 := by exact_mod_cast h3
        have h6 : -1 < m := by exact_mod_cast h4
        omega
      exact (ha.disjoint j k hjk).ne_of_mem (mem_range_self s) (mem_range_self t)
        (Prod.ext hz.symm (by simp [hm, hm0]))
    · rw [disjoint_left]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ h
      exact ha.notMem_ray j k hjk _ (mem_range_self s) (by simpa [shadow_toSphere (hn j s)] using h)
    · rw [disjoint_left]
      rintro _ h ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ha.notMem_ray k j hjk.symm _ (mem_range_self s)
        (by simpa [shadow_toSphere (hn k s)] using h)
    · exact disjoint_left.2 fun y hy hy' => S.ray_ne hjk hy hy' rfl
  obtain ⟨α, hα, hαr, -⟩ := S.exists_rayArc j
  exact loopHomotopic_closure rfl hα.1 hα.2.1
    (fun s => (eq_or_ne s 1).elim (fun h => h ▸ hα.2.1.le) fun h => (hα.2.2.1 s h).le)
    (fun t => Or.inl ⟨a j t, mem_range_self t, rfl⟩) fun y hy => Or.inr (hαr hy)

end Star

end LinkHomotopy

end
