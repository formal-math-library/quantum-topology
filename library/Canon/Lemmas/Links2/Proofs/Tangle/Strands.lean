/-
The strands of a tangle over a region of the plane of projection.
-/
import Canon.Lemmas.Links2.Proofs.Tangle.Box
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Other.Proofs.Knot.Tangle.Reidemeister
import Canon.Tangle.DiagramMoves

/-!
# The strands of a tangle over a disc

In the proofs a strand of a tangle over a disc is a component with an interval of parameters.
Officially it is an arc in space, whose image is a part of the tangle.  The two descriptions agree.

## Main definitions and results

* `Published2.Links.TangleBox.IsStrandOver`: the official strands over any region of the plane, not
  only over a rectangle.
* `Published2.Links.TangleBox.isStrandOver_path`: the pieces of a strand system are such strands.
* `Published2.Links.TangleBox.exists_strandSystem`: all such strands arise in this way.
* `Published2.Links.TangleBox.mem_crossings_inter_iff`: the crossings over the disc are the same.
-/

open Canon Set
open scoped ContDiff

noncomputable section

namespace Published2.Links.TangleBox

variable {n m : ℕ} {T : Tangle n m} {s w b : ℝ}

/-- The closed disc of the plane of projection with centre `z` and radius `r`. -/
def disc (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | Tangle.discSq z p ≤ r ^ 2}

/-- The open disc. -/
def openDisc (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | Tangle.discSq z p < r ^ 2}

theorem discSq_proj_toBox (s b : ℝ) (z : ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Tangle.discSq (z.1 + s, z.2) (TangleB.proj (toBox s b p)) = Tangle.discSq z (p 0, p 2) := by
  simp [Tangle.discSq, TangleB.proj, toBox]

theorem toBox_mem_disc {z : ℝ × ℝ} {r : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    TangleB.proj (toBox s b p) ∈ disc (z.1 + s, z.2) r ↔ Tangle.discSq z (p 0, p 2) ≤ r ^ 2 := by
  rw [← discSq_proj_toBox s b]
  rfl

theorem toBox_mem_openDisc {z : ℝ × ℝ} {r : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    TangleB.proj (toBox s b p) ∈ openDisc (z.1 + s, z.2) r ↔
      Tangle.discSq z (p 0, p 2) < r ^ 2 := by
  rw [← discSq_proj_toBox s b]
  rfl

/-- The official strands, over a region `K` with inner part `U` in place of a rectangle: arcs with
their ends over the boundary and everything else over the inner part. -/
def IsStrandOver (K U : Set (ℝ × ℝ)) (α : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, TangleB.proj (α t) ∈ U) ∧
  TangleB.proj (α 0) ∈ K \ U ∧ TangleB.proj (α 1) ∈ K \ U

theorem isStrandIn_iff {a b : ℝ × ℝ} {α : ℝ → ℝ × ℝ × ℝ} :
    TangleB.IsStrandIn a b α ↔ IsStrandOver (TangleB.rect a b) (TangleB.openRect a b) α :=
  Iff.rfl

/-- Equal points of two components have parameters which differ by a period. -/
theorem exists_period {c d : T.Component} {x y : ℝ} (hx : ∀ i, c = .inl i → x ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i, d = .inl i → y ∈ Icc (0 : ℝ) 1) (e : T.curve c x = T.curve d y) :
    c = d ∧ ∃ k : ℤ, T.IsPeriod c k ∧ y = x + k := by
  have hdom : ∀ (c : T.Component) (u : ℝ), (∀ i, c = .inl i → u ∈ Icc (0 : ℝ) 1) →
      ∃ k : ℤ, T.IsPeriod c k ∧ u + k ∈ Icc (0 : ℝ) 1 := by
    rintro (i | i) u hu
    · exact ⟨0, rfl, by simpa using hu i rfl⟩
    · refine ⟨-⌊u⌋, trivial, ?_⟩
      rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
      exact ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  obtain ⟨k, hk, hk'⟩ := hdom c x hx
  obtain ⟨l, hl, hl'⟩ := hdom d y hy
  obtain ⟨rfl, i, hi, hxy⟩ := T.admits_curve.eq_imp c d _ hk' _ hl'
    (by rw [T.curve_add_period hk, T.curve_add_period hl, e])
  refine ⟨rfl, k + i + -l, (hk.add hi).add hl.neg, ?_⟩
  push_cast
  linarith

/-- The parameters of a strand: less than a period, and for an arc within its parameters. -/
def IsShort (T : Tangle n m) (σ : T.Strand) : Prop :=
  σ.2.1 < σ.2.2 ∧ σ.2.2 < σ.2.1 + 1 ∧ ∀ i, σ.1 = Sum.inl i → 0 ≤ σ.2.1 ∧ σ.2.2 ≤ 1

theorem IsShort.mem_Icc {σ : T.Strand} (h : IsShort T σ) {t : ℝ} (ht : t ∈ Icc σ.2.1 σ.2.2)
    (i : Fin T.numArcs) (hi : σ.1 = .inl i) : t ∈ Icc (0 : ℝ) 1 :=
  ⟨(h.2.2 i hi).1.trans ht.1, ht.2.trans (h.2.2 i hi).2⟩

theorem IsShort.injOn {σ : T.Strand} (h : IsShort T σ) : InjOn (T.curve σ.1) (Icc σ.2.1 σ.2.2) := by
  intro x hx y hy e
  obtain ⟨-, k, -, hk⟩ := exists_period (h.mem_Icc hx) (h.mem_Icc hy) e
  have h₁ : (k : ℝ) < 1 := by linarith [h.2.1, hx.1, hy.2]
  have h₂ : (-1 : ℝ) < k := by linarith [h.2.1, hx.2, hy.1]
  have : k = 0 := by
    have h₁' : k < 1 := by exact_mod_cast h₁
    have h₂' : -1 < k := by exact_mod_cast h₂
    omega
  simpa [this] using hk.symm

theorem IsShort.mem_image {σ : T.Strand} (h : IsShort T σ) {t : ℝ} (ht : t ∈ Icc σ.2.1 σ.2.2) :
    T.curve σ.1 t ∈ T.image := by
  obtain ⟨i | i, t₀, t₁⟩ := σ
  · exact curve_mem_image _ (h.mem_Icc ht i rfl)
  · exact circle_mem_image i t

/-- The arc of a strand. -/
def path (T : Tangle n m) (s b : ℝ) (σ : T.Strand) (u : ℝ) : ℝ × ℝ × ℝ :=
  toBox s b (T.curve σ.1 ((σ.2.2 - σ.2.1) * u + σ.2.1))

theorem path_image {σ : T.Strand} (h : σ.2.1 < σ.2.2) :
    path T s b σ '' Icc 0 1 = toBox s b '' (T.curve σ.1 '' Icc σ.2.1 σ.2.2) := by
  have := image_affine_Icc' (sub_pos.2 h) σ.2.1 0 1
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at this
  rw [← this, image_image, image_image]
  rfl

theorem path_zero (σ : T.Strand) : path T s b σ 0 = toBox s b (T.curve σ.1 σ.2.1) := by simp [path]

theorem path_one (σ : T.Strand) : path T s b σ 1 = toBox s b (T.curve σ.1 σ.2.2) := by simp [path]

/-- Each strand of a system of strands is an arc over the disc. -/
theorem isStrandOver_path (hb : 0 < b) {z : ℝ × ℝ} {r : ℝ} {k : ℕ} {σ : Fin k → T.Strand}
    (hσ : T.IsStrandSystem z r σ) (j : Fin k) :
    IsStrandOver (disc (z.1 + s, z.2) r) (openDisc (z.1 + s, z.2) r) (path T s b (σ j)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hσ.1 j
  have hs : IsShort T (σ j) := ⟨h₁, h₂, h₃⟩
  have hd := sub_pos.2 h₁
  refine ⟨?_, fun x hx y hy e => ?_, fun t ht => ?_, ?_, ?_⟩
  · exact ((contDiff_toBox (σ j).1).continuous.comp (by fun_prop)).continuousOn
  · have hI {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
        ((σ j).2.2 - (σ j).2.1) * x + (σ j).2.1 ∈ Icc (σ j).2.1 (σ j).2.2 :=
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have := hs.injOn (hI hx) (hI hy) (toBox_injective hb e)
    exact mul_left_cancel₀ hd.ne' (add_right_cancel this)
  · exact toBox_mem_openDisc.2 (h₆ _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
  · rw [path_zero]
    exact ⟨toBox_mem_disc.2 h₄.le, fun h => h₄.not_lt (toBox_mem_openDisc.1 h)⟩
  · rw [path_one]
    exact ⟨toBox_mem_disc.2 h₅.le, fun h => h₅.not_lt (toBox_mem_openDisc.1 h)⟩

/-- The strands of a system are the whole part of the tangle over the disc. -/
theorem carrier_inter_disc (h : Fits T s w b) {z : ℝ × ℝ} {r : ℝ} {k : ℕ} {σ : Fin k → T.Strand}
    (hσ : T.IsStrandSystem z r σ) :
    (box T h).carrier ∩ TangleB.proj ⁻¹' disc (z.1 + s, z.2) r =
      ⋃ j, path T s b (σ j) '' Icc 0 1 := by
  rw [carrier_box]
  refine subset_antisymm ?_ (iUnion_subset fun j => ?_)
  · rintro _ ⟨⟨p, hp, rfl⟩, hd⟩
    obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, hj⟩ := hσ.2.2.2 c t ht (toBox_mem_disc.1 hd)
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [path_image (hσ.1 j).1]
    exact mem_image_of_mem _ hj
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hσ.1 j
    rw [path_image h₁]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨mem_image_of_mem _ (IsShort.mem_image ⟨h₁, h₂, h₃⟩ ht), toBox_mem_disc.2 ?_⟩
    rcases ht.1.eq_or_lt with rfl | h₀
    · exact h₄.le
    · rcases ht.2.eq_or_lt with rfl | h₀'
      · exact h₅.le
      · exact (h₆ t ⟨h₀, h₀'⟩).le

theorem carrier_eq_iUnion (h : Fits T s w b) :
    (box T h).carrier = ⋃ c, (fun t => toBox s b (T.curve c t)) '' Icc 0 1 := by
  rw [carrier_box, Tangle.image_eq_iUnion_Icc, image_iUnion]
  simp only [image_image]

/-- The arc `α` runs over the strand `σ`, in its direction or against it, by the change `f` of the
parameter. -/
def RunsBy (T : Tangle n m) (s b : ℝ) (σ : T.Strand) (α : ℝ → ℝ × ℝ × ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧
    (StrictMonoOn f (Icc 0 1) ∧ f 0 = σ.2.1 ∧ f 1 = σ.2.2 ∨
      StrictAntiOn f (Icc 0 1) ∧ f 0 = σ.2.2 ∧ f 1 = σ.2.1) ∧
    f '' Icc 0 1 = Icc σ.2.1 σ.2.2 ∧ ∀ u ∈ Icc (0 : ℝ) 1, toBox s b (T.curve σ.1 (f u)) = α u

/-- The arc `α` runs over the strand `σ`, in its direction or against it. -/
def RunsOver (T : Tangle n m) (s b : ℝ) (σ : T.Strand) (α : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ f, RunsBy T s b σ α f

/-- An arc in the official tangle which contains none of its ends is a piece of a component. -/
theorem exists_strand (h : Fits T s w b) {α : ℝ → ℝ × ℝ × ℝ} (hα : ContinuousOn α (Icc 0 1))
    (hinj : InjOn α (Icc 0 1)) (hsub : α '' Icc 0 1 ⊆ (box T h).carrier)
    (hz : ∀ u ∈ Icc (0 : ℝ) 1, (α u).2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ σ : T.Strand, IsShort T σ ∧ RunsOver T s b σ α := by
  have hcont (c : T.Component) : Continuous fun t => toBox s b (T.curve c t) :=
    (contDiff_toBox c).continuous
  obtain ⟨c, hc⟩ := TangleB.exists_subset_of_isPreconnected
    (isPreconnected_Icc.image α hα) ((nonempty_Icc.2 zero_le_one).image α)
    (fun c => (isCompact_Icc.image (hcont c)).isClosed) (fun c d hcd => by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      exact hcd (T.admits_curve.eq_imp d c y hy x hx (toBox_injective h.depth_pos e)).1.symm)
    (hsub.trans (carrier_eq_iUnion h).subset)
  rcases c with i | i
  · have hend (e : Fin 2) : toBox s b (T.arc i ((e : ℕ) : ℝ)) ∉ α '' Icc 0 1 := by
      rintro ⟨u, hu, hu'⟩
      have := hz u hu
      rw [hu', toBox, T.arc_endpoint] at this
      rcases hj : T.endpoint (i, e) with j | j <;> simp [tangleBoundaryPoint, hj] at this
    have h₀ : toBox s b (T.arc i 0) ∉ α '' Icc 0 1 := by simpa using hend 0
    have h₁ : toBox s b (T.arc i 1) ∉ α '' Icc 0 1 := by simpa using hend 1
    have hi : InjOn (fun t => toBox s b (T.curve (.inl i) t)) (Ioo 0 1) := by
      intro x hx y hy e
      obtain ⟨-, k, hk, rfl⟩ := T.admits_curve.eq_imp _ _ x (Ioo_subset_Icc_self hx) y
        (Ioo_subset_Icc_self hy) (toBox_injective h.depth_pos e)
      simp [show k = 0 from hk]
    have hsub' : α '' Icc 0 1 ⊆ (fun t => toBox s b (T.curve (.inl i) t)) '' Ioo 0 1 := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := hc hp
      refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, rfl⟩
      · rintro rfl
        exact h₀ hp
      · rintro rfl
        exact h₁ hp
    obtain ⟨f, t₀, t₁, ht₀, ht, ht₁, hfc, hf, hf', hfα⟩ :=
      TangleB.exists_window (hcont _).continuousOn hi hα hinj hsub' h₀ h₁
    exact ⟨(.inl i, t₀, t₁), ⟨ht, by linarith, fun _ _ => ⟨ht₀.le, ht₁.le⟩⟩, f, hfc, hf, hf',
      hfα⟩
  · have hi {x y : ℝ} (e : toBox s b (T.circle i x) = toBox s b (T.circle i y)) (h₁ : y < x + 1)
        (h₂ : x < y + 1) : x = y := by
      obtain ⟨-, k, -, rfl⟩ := exists_period (c := .inr i) (d := .inr i) (by simp) (by simp)
        (toBox_injective h.depth_pos e)
      have h₁' : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      have h₂' : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
      simp [show k = 0 by omega]
    obtain ⟨τ, hτ⟩ := TangleB.exists_notMem_iUnion_image (ι := Unit) (hcont (.inr i))
      (fun t => congrArg (toBox s b) (T.periodic_circle i t))
      (fun x hx y hy e => hi e (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1]))
      (α := fun _ => α) (fun _ => hα) (fun _ => hinj) (fun _ _ h => absurd rfl h)
    have hτ' : toBox s b (T.circle i (τ + 1)) ∉ α '' Icc 0 1 := by
      rw [T.periodic_circle]
      exact hτ ()
    have hsub' : α '' Icc 0 1 ⊆ (fun t => toBox s b (T.curve (.inr i) t)) '' Ioo τ (τ + 1) := by
      intro p hp
      obtain ⟨t, -, rfl⟩ := hc hp
      have e : T.circle i (t + ((-⌊t - τ⌋ : ℤ) : ℝ)) = T.circle i t :=
        T.curve_add_period (c := .inr i) trivial t
      have hf : t + ((-⌊t - τ⌋ : ℤ) : ℝ) = τ + Int.fract (t - τ) := by
        rw [Int.fract, Int.cast_neg]
        ring
      rw [hf] at e
      refine ⟨τ + Int.fract (t - τ), ⟨?_, by linarith [Int.fract_lt_one (t - τ)]⟩,
        congrArg (toBox s b) e⟩
      refine lt_add_of_pos_right _ ((Int.fract_nonneg _).lt_of_ne fun h₀ => hτ () ?_)
      rw [← h₀, add_zero] at e
      rwa [show T.curve (.inr i) τ = T.curve (.inr i) t from e]
    obtain ⟨f, t₀, t₁, ht₀, ht, ht₁, hfc, hf, hf', hfα⟩ := TangleB.exists_window
      (γ := fun t => toBox s b (T.circle i t)) (hcont (.inr i)).continuousOn
      (fun x hx y hy e => hi e (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1]))
      hα hinj hsub' (hτ ()) hτ'
    exact ⟨(.inr i, t₀, t₁), ⟨ht, by linarith, fun _ h => by cases h⟩, f, hfc, hf, hf', hfα⟩

theorem RunsOver.image_eq {σ : T.Strand} {α : ℝ → ℝ × ℝ × ℝ} (h : RunsOver T s b σ α) :
    toBox s b '' (T.curve σ.1 '' Icc σ.2.1 σ.2.2) = α '' Icc 0 1 := by
  obtain ⟨f, -, -, hf, hfα⟩ := h
  rw [← hf, image_image, image_image]
  exact image_congr hfα

/-- The ends of the strand are those of the arc. -/
theorem RunsOver.ends {σ : T.Strand} {α : ℝ → ℝ × ℝ × ℝ} (h : RunsOver T s b σ α) :
    toBox s b (T.curve σ.1 σ.2.1) = α 0 ∧ toBox s b (T.curve σ.1 σ.2.2) = α 1 ∨
      toBox s b (T.curve σ.1 σ.2.1) = α 1 ∧ toBox s b (T.curve σ.1 σ.2.2) = α 0 := by
  obtain ⟨f, -, ⟨-, h₀, h₁⟩ | ⟨-, h₀, h₁⟩, -, hfα⟩ := h
  · rw [← h₀, ← h₁]
    exact Or.inl ⟨hfα 0 (by simp), hfα 1 (by simp)⟩
  · rw [← h₀, ← h₁]
    exact Or.inr ⟨hfα 1 (by simp), hfα 0 (by simp)⟩

theorem RunsOver.mem_openDisc {σ : T.Strand} {α : ℝ → ℝ × ℝ × ℝ} (h : RunsOver T s b σ α)
    {K U : Set (ℝ × ℝ)} (hα : IsStrandOver K U α) {t : ℝ} (ht : t ∈ Ioo σ.2.1 σ.2.2) :
    TangleB.proj (toBox s b (T.curve σ.1 t)) ∈ U := by
  obtain ⟨f, -, hf, hf', hfα⟩ := h
  obtain ⟨u, hu, rfl⟩ := hf'.symm.subset (Ioo_subset_Icc_self ht)
  rw [hfα u hu]
  refine hα.2.2.1 u ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩
  · rintro rfl
    rcases hf with ⟨-, h₀, -⟩ | ⟨-, h₀, -⟩
    exacts [ht.1.ne' h₀, ht.2.ne h₀]
  · rintro rfl
    rcases hf with ⟨-, -, h₁⟩ | ⟨-, -, h₁⟩
    exacts [ht.2.ne h₁, ht.1.ne' h₁]

/-- Disjoint official strands which make up the part of the tangle over a disc in the open strip
come from a system of strands, if their ends have different projections. -/
theorem exists_strandSystem (h : Fits T s w b) {z : ℝ × ℝ} {r : ℝ}
    (hz : disc (z.1 + s, z.2) r ⊆ univ ×ˢ Ioo 0 1) {k : ℕ} {α : Fin k → ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ j, IsStrandOver (disc (z.1 + s, z.2) r) (openDisc (z.1 + s, z.2) r) (α j))
    (hdisj : Pairwise fun i j => Disjoint (α i '' Icc 0 1) (α j '' Icc 0 1))
    (hends : Function.Injective fun p : Fin k × Bool => TangleB.proj (α p.1 (if p.2 then 1 else 0)))
    (hcar : (box T h).carrier ∩ TangleB.proj ⁻¹' disc (z.1 + s, z.2) r = ⋃ j, α j '' Icc 0 1) :
    ∃ σ : Fin k → T.Strand, T.IsStrandSystem z r σ ∧ ∀ j, RunsOver T s b (σ j) (α j) := by
  have hsub (j : Fin k) : α j '' Icc 0 1 ⊆
      (box T h).carrier ∩ TangleB.proj ⁻¹' disc (z.1 + s, z.2) r :=
    (subset_iUnion (fun j => α j '' Icc 0 1) j).trans hcar.symm.subset
  choose σ hσ hσα using fun j => exists_strand h (hα j).1 (hα j).2.1
    ((hsub j).trans inter_subset_left) fun u hu => (hz (hsub j (mem_image_of_mem _ hu)).2).2
  have hrim {q : EuclideanSpace ℝ (Fin 3)}
      (hq : TangleB.proj (toBox s b q) ∈ disc (z.1 + s, z.2) r \ openDisc (z.1 + s, z.2) r) :
      Tangle.discSq z (q 0, q 2) = r ^ 2 :=
    (toBox_mem_disc.1 hq.1).antisymm (not_lt.1 fun h => hq.2 (toBox_mem_openDisc.2 h))
  refine ⟨σ, ⟨fun j => ⟨(hσ j).1, (hσ j).2.1, (hσ j).2.2, hrim ?_, hrim ?_, fun u hu =>
    toBox_mem_openDisc.1 ((hσα j).mem_openDisc (hα j) hu)⟩, ?_, fun i j hij => ?_, ?_⟩, hσα⟩
  · rcases (hσα j).ends with ⟨h₀, -⟩ | ⟨h₀, -⟩ <;> rw [h₀]
    exacts [(hα j).2.2.2.1, (hα j).2.2.2.2]
  · rcases (hσα j).ends with ⟨-, h₀⟩ | ⟨-, h₀⟩ <;> rw [h₀]
    exacts [(hα j).2.2.2.2, (hα j).2.2.2.1]
  · have hx (j : Fin k) : ∃ e : Bool → Bool, Function.Injective e ∧ ∀ x,
        toBox s b (T.curve (σ j).1 (if x then (σ j).2.2 else (σ j).2.1)) =
          α j (if e x then 1 else 0) := by
      rcases (hσα j).ends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact ⟨id, Function.injective_id, by simp [h₀, h₁]⟩
      · exact ⟨not, Bool.involutive_not.injective, by simp [h₀, h₁]⟩
    choose e he he' using hx
    rintro ⟨i, x⟩ ⟨j, y⟩ hij
    have := proj_toBox_eq_iff (s := s) (b := b).2 hij
    rw [he', he'] at this
    obtain ⟨rfl, hxy⟩ := Prod.ext_iff.1 (@hends (i, e i x) (j, e j y) this)
    exact Prod.ext rfl (he i hxy)
  · have : Disjoint (α i '' Icc 0 1) (α j '' Icc 0 1) := hdisj hij
    rw [← (hσα i).image_eq, ← (hσα j).image_eq] at this
    exact (disjoint_image_iff (toBox_injective h.depth_pos)).1 this
  · intro c t ht hd
    have : toBox s b (T.curve c t) ∈ ⋃ j, α j '' Icc 0 1 := by
      rw [← hcar, carrier_box]
      exact ⟨mem_image_of_mem _ (mem_iUnion.2 ⟨c, t, ht, rfl⟩), toBox_mem_disc.2 hd⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 this
    rw [← (hσα j).image_eq] at hj
    exact ⟨j, (toBox_injective h.depth_pos).mem_set_image.1 hj⟩

/-- The point of a crossing of two strands in the projection of the official tangle. -/
def site (T : Tangle n m) (s : ℝ) {k : ℕ} (σ : Fin k → T.Strand) (i : Fin k) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((T.shadow (σ i).1 p.1).1 + s, (T.shadow (σ i).1 p.1).2)

section Crossings

variable {z : ℝ × ℝ} {r : ℝ} {k : ℕ} {σ : Fin k → T.Strand}

/-- Points of a tangle on its strands are equal only when strand and parameter are. -/
theorem eq_of_curve_eq (hσ : T.IsStrandSystem z r σ) {i j : Fin k} {t u : ℝ}
    (ht : t ∈ Icc (σ i).2.1 (σ i).2.2) (hu : u ∈ Icc (σ j).2.1 (σ j).2.2)
    (e : T.curve (σ i).1 t = T.curve (σ j).1 u) : i = j ∧ t = u := by
  obtain rfl : i = j := by
    by_contra hij
    exact (hσ.2.2.1 hij).le_bot ⟨mem_image_of_mem _ ht, e ▸ mem_image_of_mem _ hu⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := hσ.1 i
  exact ⟨rfl, IsShort.injOn ⟨h₁, h₂, h₃⟩ ht hu e⟩

/-- The crossings of the official tangle over the disc are those of its strands. -/
theorem mem_crossings_inter_iff (h : Fits T s w b) (hσ : T.IsStrandSystem z r σ) {c : ℝ × ℝ} :
    c ∈ (box T h).crossings ∩ disc (z.1 + s, z.2) r ↔
      ∃ i j, ∃ p ∈ T.strandCrossings σ i j, site T s σ i p = c := by
  have hcar := carrier_inter_disc h hσ
  have hmem {j : Fin k} {t : ℝ} (ht : t ∈ Icc (σ j).2.1 (σ j).2.2) :
      toBox s b (T.curve (σ j).1 t) ∈
        (box T h).carrier ∩ TangleB.proj ⁻¹' disc (z.1 + s, z.2) r := by
    rw [hcar]
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [path_image (hσ.1 j).1]
    exact mem_image_of_mem _ (mem_image_of_mem _ ht)
  constructor
  · rintro ⟨⟨p, hp, q, hq, hne, rfl, hpq⟩, hd⟩
    have hp' : p ∈ ⋃ j, path T s b (σ j) '' Icc 0 1 := hcar ▸ ⟨hp, hd⟩
    have hq' : q ∈ ⋃ j, path T s b (σ j) '' Icc 0 1 :=
      hcar ▸ ⟨hq, show TangleB.proj q ∈ disc _ _ by rwa [hpq]⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq'
    rw [path_image (hσ.1 _).1] at hi hj
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hi
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hj
    have hm : T.Meets ((σ i).1, t) ((σ j).1, u) := proj_toBox_eq_iff.1 hpq.symm
    by_cases hij : i = j
    · subst hij
      rcases lt_trichotomy t u with h | rfl | h
      · exact ⟨i, i, (t, u), ⟨ht, hu, hm, fun _ => h⟩, rfl⟩
      · exact absurd rfl hne
      · exact ⟨i, i, (u, t), ⟨hu, ht, hm.symm, fun _ => h⟩, hpq⟩
    · exact ⟨i, j, (t, u), ⟨ht, hu, hm, fun h => absurd h hij⟩, rfl⟩
  · rintro ⟨i, j, ⟨t, u⟩, ⟨ht, hu, hm, hlt⟩, rfl⟩
    refine ⟨⟨_, (hmem ht).1, _, (hmem hu).1, fun e => ?_, rfl, proj_toBox_eq_iff.2 hm.symm⟩,
      (hmem ht).2⟩
    obtain ⟨hij, htu⟩ := eq_of_curve_eq hσ ht hu (toBox_injective h.depth_pos e)
    exact (hlt hij).ne htu

theorem toBox_mem_carrier (h : Fits T s w b) (hσ : T.IsStrandSystem z r σ) {j : Fin k} {t : ℝ}
    (ht : t ∈ Icc (σ j).2.1 (σ j).2.2) : toBox s b (T.curve (σ j).1 t) ∈ (box T h).carrier := by
  obtain ⟨h₁, h₂, h₃, -⟩ := hσ.1 j
  rw [carrier_box]
  exact mem_image_of_mem _ (IsShort.mem_image ⟨h₁, h₂, h₃⟩ ht)

/-- No two crossings of the strands lie at the same place in the projection. -/
theorem eq_or_eq_of_site_eq (h : Fits T s w b) (hT : T.IsGeneric) (hσ : T.IsStrandSystem z r σ)
    {i j i' j' : Fin k} {p q : ℝ × ℝ} (hp : p ∈ T.strandCrossings σ i j)
    (hq : q ∈ T.strandCrossings σ i' j') (e : site T s σ i p = site T s σ i' q) :
    (i = i' ∧ p.1 = q.1) ∧ (j = j' ∧ p.2 = q.2) ∨ (i = j' ∧ p.1 = q.2) ∧ (j = i' ∧ p.2 = q.1) := by
  obtain ⟨hp₁, hp₂, hm, hlt⟩ := hp
  obtain ⟨hq₁, hq₂, hm', hlt'⟩ := hq
  have hG := ((hasGenericProjection_box h).2 hT).2.2
  have hcar := @toBox_mem_carrier n m T s w b z r k σ h hσ
  have inj {i j : Fin k} {t u : ℝ} (ht : t ∈ Icc (σ i).2.1 (σ i).2.2)
      (hu : u ∈ Icc (σ j).2.1 (σ j).2.2)
      (e : toBox s b (T.curve (σ i).1 t) = toBox s b (T.curve (σ j).1 u)) : i = j ∧ t = u :=
    eq_of_curve_eq hσ ht hu (toBox_injective h.depth_pos e)
  have n₁ (e : i = j ∧ p.1 = p.2) : False := (hlt e.1).ne e.2
  have n₂ (e : i' = j' ∧ q.1 = q.2) : False := (hlt' e.1).ne e.2
  have h₁ := hG _ (hcar hp₁) _ (hcar hp₂) _ (hcar hq₁) (proj_toBox_eq_iff.2 hm)
    ((proj_toBox_eq_iff.2 hm).symm.trans e)
  have h₂ := hG _ (hcar hp₁) _ (hcar hp₂) _ (hcar hq₂) (proj_toBox_eq_iff.2 hm)
    (((proj_toBox_eq_iff.2 hm).symm.trans e).trans (proj_toBox_eq_iff.2 hm'))
  rcases h₁ with h₁ | h₁ | h₁
  · exact (n₁ (inj hp₁ hp₂ h₁)).elim
  · have e₁ := inj hp₂ hq₁ h₁
    rcases h₂ with h₂ | h₂ | h₂
    · exact (n₁ (inj hp₁ hp₂ h₂)).elim
    · have e₂ := inj hp₂ hq₂ h₂
      exact (n₂ ⟨e₁.1.symm.trans e₂.1, e₁.2.symm.trans e₂.2⟩).elim
    · exact Or.inr ⟨inj hp₁ hq₂ h₂, e₁⟩
  · have e₁ := inj hp₁ hq₁ h₁
    rcases h₂ with h₂ | h₂ | h₂
    · exact (n₁ (inj hp₁ hp₂ h₂)).elim
    · exact Or.inl ⟨e₁, inj hp₂ hq₂ h₂⟩
    · have e₂ := inj hp₁ hq₂ h₂
      exact (n₂ ⟨e₁.1.symm.trans e₂.1, e₁.2.symm.trans e₂.2⟩).elim

/-- A crossing of two given strands is determined by its place in the projection. -/
theorem injOn_site (h : Fits T s w b) (hT : T.IsGeneric) (hσ : T.IsStrandSystem z r σ)
    (i j : Fin k) : InjOn (site T s σ i) (T.strandCrossings σ i j) := by
  intro p hp q hq e
  rcases eq_or_eq_of_site_eq h hT hσ hp hq e with h | h
  · exact Prod.ext h.1.2 h.2.2
  · have h₁ := hp.2.2.2 h.1.1
    have h₂ := hq.2.2.2 h.1.1
    rw [h.1.2, h.2.2] at h₁
    exact absurd h₁ h₂.asymm

end Crossings

end Published2.Links.TangleBox
