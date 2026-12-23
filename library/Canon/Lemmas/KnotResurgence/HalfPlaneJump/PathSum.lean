import Canon.Lemmas.KnotResurgence.StokesProduct
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Sums over paths of singular points

The sums of a family of exponential series on the two sides of a sector are connected by the ordered
product of the automorphisms of the rays of the sector, which may be infinitely many.  Multiplied
out, this product is a sum over the paths of singular points with decreasing arguments.

## Main definitions

* `Resurgence.ExponentialFamily.paths`: the paths in a set of points.
* `Resurgence.ExponentialFamily.pathSum`: the sum over the paths.

## Main results

* `Resurgence.ExponentialFamily.pathSum_union`: the composition over two sets.
* `Resurgence.ExponentialFamily.tendsto_pathSum`: the limit of the sums over varying sets.
-/

open Complex Filter Set
open scoped Real Topology

noncomputable section

namespace Resurgence.ExponentialFamily

variable {J : Type*} (F : ExponentialFamily J)

/-- The singular points along a sequence of steps from `σ`. -/
def pathPoints (σ : J) (c : List (J × ℤ)) : List ℂ :=
  List.zipWith (fun a p => F.singularPoint a p.1 p.2) (σ :: c.map Prod.fst) c

/-- The index that a sequence of steps from `σ` reaches. -/
def pathEnd (σ : J) (c : List (J × ℤ)) : J :=
  (σ :: c.map Prod.fst).getLast (List.cons_ne_nil _ _)

/-- The **paths** from `σ` in `H`: sequences of singular points in `H` with decreasing arguments. -/
def paths (H : Set ℂ) (σ : J) : Set (List (J × ℤ)) :=
  {c | (∀ z ∈ F.pathPoints σ c, z ∈ H) ∧
    (F.pathPoints σ c).Pairwise fun z w => 0 < (z * (starRingEnd ℂ) w).im}

/-- The **sum over the paths** in `H` of the products of the weights `w`, applied to `v`. -/
def pathSum (w : J → J → ℤ → ℂ) (H : Set ℂ) (v : J → ℂ) (σ : J) : ℂ :=
  ∑' c : F.paths H σ, chainProduct w σ c * v (pathEnd σ c)

theorem not_im_mul_conj_self_pos (z : ℂ) : ¬ 0 < (z * (starRingEnd ℂ) z).im := by
  rw [mul_conj, ofReal_im]
  exact lt_irrefl _

theorem not_im_mul_conj_pos {z w : ℂ} (h : 0 < (z * (starRingEnd ℂ) w).im) :
    ¬ 0 < (w * (starRingEnd ℂ) z).im := by
  have h' : (w * (starRingEnd ℂ) z).im = -(z * (starRingEnd ℂ) w).im := by
    simp only [mul_im, conj_re, conj_im]
    ring
  rw [h', neg_pos]
  exact h.not_gt

theorem pathEnd_cons (σ : J) (p : J × ℤ) (c : List (J × ℤ)) :
    pathEnd σ (p :: c) = pathEnd p.1 c :=
  List.getLast_cons _

variable {F} {H K : Set ℂ} {σ : J}

theorem nil_mem_paths : [] ∈ F.paths H σ := by
  simp [paths, pathPoints]

theorem cons_mem_paths {p : J × ℤ} {c : List (J × ℤ)} :
    p :: c ∈ F.paths H σ ↔ F.singularPoint σ p.1 p.2 ∈ H ∧
      (∀ z ∈ F.pathPoints p.1 c, 0 < (F.singularPoint σ p.1 p.2 * (starRingEnd ℂ) z).im) ∧
        c ∈ F.paths H p.1 := by
  have h : F.pathPoints σ (p :: c) = F.singularPoint σ p.1 p.2 :: F.pathPoints p.1 c := rfl
  simp only [paths, mem_ofPred_eq, h, List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
  tauto

theorem paths_subset_univ : F.paths H σ ⊆ F.paths univ σ :=
  fun _ hc => ⟨fun _ _ => mem_univ _, hc.2⟩

theorem paths_congr (h : ∀ a b k, F.singularPoint a b k ∈ H ↔ F.singularPoint a b k ∈ K) :
    F.paths H σ = F.paths K σ := by
  ext c
  induction c generalizing σ with
  | nil => exact iff_of_true nil_mem_paths nil_mem_paths
  | cons p c ih => rw [cons_mem_paths, cons_mem_paths, h, ih]

variable {w m : J → J → ℤ → ℂ} {v : J → ℂ}

theorem pathSum_congr (h : ∀ a b k, F.singularPoint a b k ∈ H ↔ F.singularPoint a b k ∈ K) :
    F.pathSum w H v = F.pathSum w K v := by
  funext σ
  rw [pathSum, pathSum, paths_congr h]

/-- The absolute values of the products along paths are summable if those of the weights are. -/
theorem summable_norm_chainProduct (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2) (σ : J) :
    Summable fun c : F.paths univ σ => ‖chainProduct m σ c‖ := by
  classical
  let T (c : List (J × ℤ)) : List (J × J × ℤ) := List.zip (σ :: c.map Prod.fst) c
  let r (q q' : J × J × ℤ) : Prop := 0 < (F.singularPoint q.1 q.2.1 q.2.2 *
    (starRingEnd ℂ) (F.singularPoint q'.1 q'.2.1 q'.2.2)).im
  have hr : Std.Irrefl r := ⟨fun _ => not_im_mul_conj_self_pos _⟩
  have hr' : Std.Antisymm r := ⟨fun _ _ h h' => absurd h' (not_im_mul_conj_pos h)⟩
  have hT (c : F.paths univ σ) : (T c).Pairwise r := by
    have h := c.2.2
    have h' : F.pathPoints σ c = (T c).map fun q => F.singularPoint q.1 q.2.1 q.2.2 := by
      rw [pathPoints, List.map_zip_eq_zipWith]
      rfl
    rw [h', List.pairwise_map] at h
    exact h
  have hinj : Function.Injective fun c : F.paths univ σ => (T c).toFinset := fun c c' h => by
    have h1 := List.Pairwise.eq_of_mem_iff (hT c) (hT c') fun q => by
      rw [← List.mem_toFinset, ← List.mem_toFinset]
      exact iff_of_eq (congrArg (q ∈ ·) h)
    have h2 (c : List (J × ℤ)) : (T c).map Prod.snd = c := List.map_snd_zip (by simp)
    exact Subtype.ext ((h2 c).symm.trans ((congrArg _ h1).trans (h2 c')))
  have hprod (c : List (J × ℤ)) (σ : J) : ‖chainProduct m σ c‖ =
      ((List.zip (σ :: c.map Prod.fst) c).map fun q => ‖m q.1 q.2.1 q.2.2‖).prod := by
    induction c generalizing σ with
    | nil => simp [chainProduct]
    | cons p c ih => simp [chainProduct, ih p.1]
  refine ((summable_finsetProd_of_summable_nonneg (fun _ => norm_nonneg _)
    hm.norm).comp_injective hinj).congr fun c => ?_
  exact (List.prod_toFinset _ (hT c).nodup).trans (hprod c σ).symm

theorem norm_chainProduct_le (hw : ∀ a b k, F.singularPoint a b k ∈ H → ‖w a b k‖ ≤ ‖m a b k‖)
    {c : List (J × ℤ)} (hc : c ∈ F.paths H σ) : ‖chainProduct w σ c‖ ≤ ‖chainProduct m σ c‖ := by
  induction c generalizing σ with
  | nil => exact le_rfl
  | cons p c ih =>
    obtain ⟨h1, -, h2⟩ := cons_mem_paths.1 hc
    rw [chainProduct, chainProduct, norm_mul, norm_mul]
    exact mul_le_mul (hw _ _ _ h1) (ih h2) (norm_nonneg _) (norm_nonneg _)

theorem summable_pathSum [Finite J] (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)
    (hw : ∀ a b k, F.singularPoint a b k ∈ H → ‖w a b k‖ ≤ ‖m a b k‖) (v : J → ℂ) (σ : J) :
    Summable fun c : F.paths H σ => chainProduct w σ c * v (pathEnd σ c) := by
  obtain ⟨V, hV⟩ := (finite_range fun a => ‖v a‖).bddAbove
  have h := (summable_norm_chainProduct (F := F) hm σ).comp_injective
    (inclusion_injective (paths_subset_univ (H := H)))
  refine (h.mul_right V).of_norm_bounded fun c => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_chainProduct_le hw c.2) (hV (mem_range_self _)) (norm_nonneg _)
    (norm_nonneg _)

/-! ### Composition -/

theorem pathEnd_append (σ : J) (c d : List (J × ℤ)) :
    pathEnd σ (c ++ d) = pathEnd (pathEnd σ c) d := by
  induction c generalizing σ with
  | nil => rfl
  | cons p c ih => rw [List.cons_append, pathEnd_cons, pathEnd_cons, ih]

theorem chainProduct_append (w : J → J → ℤ → ℂ) (σ : J) (c d : List (J × ℤ)) :
    chainProduct w σ (c ++ d) = chainProduct w σ c * chainProduct w (pathEnd σ c) d := by
  induction c generalizing σ with
  | nil => exact (one_mul _).symm
  | cons p c ih => rw [List.cons_append, chainProduct, chainProduct, pathEnd_cons, ih, mul_assoc]

theorem pathPoints_append (σ : J) (c d : List (J × ℤ)) :
    F.pathPoints σ (c ++ d) = F.pathPoints σ c ++ F.pathPoints (pathEnd σ c) d := by
  induction c generalizing σ with
  | nil => rfl
  | cons p c ih =>
    rw [pathEnd_cons]
    exact congrArg (F.singularPoint σ p.1 p.2 :: ·) (ih p.1)

/-- If the points of `K` come before those of `H`, a path in `H ∪ K` is a path in `K` followed by
one in `H`. -/
theorem bijective_append (h : ∀ z ∈ K, ∀ w ∈ H, 0 < (z * (starRingEnd ℂ) w).im) (σ : J) :
    ∃ e : (Σ c : F.paths K σ, F.paths H (pathEnd σ c)) ≃ F.paths (H ∪ K) σ,
      ∀ x, (e x : List (J × ℤ)) = x.1 ++ x.2 := by
  have hmem (x : Σ c : F.paths K σ, F.paths H (pathEnd σ c)) :
      (x.1 ++ x.2 : List (J × ℤ)) ∈ F.paths (H ∪ K) σ := by
    obtain ⟨⟨c, hc⟩, d, hd⟩ := x
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [pathPoints_append, List.mem_append] at hz
      exact hz.elim (fun hz => .inr (hc.1 z hz)) fun hz => .inl (hd.1 z hz)
    · rw [pathPoints_append, List.pairwise_append]
      exact ⟨hc.2, hd.2, fun z hz w hw => h z (hc.1 z hz) w (hd.1 w hw)⟩
  -- the first step of the second part of a path decides where it is cut
  have hcut {c c' d d' l : List (J × ℤ)} (hc' : c' ∈ F.paths K σ) (hd : d ∈ F.paths H (pathEnd σ c))
      (h1 : c' = c ++ l) (h2 : d = l ++ d') : l = [] := by
    subst h1 h2
    rcases l with - | ⟨p, l⟩
    · rfl
    have h3 := (cons_mem_paths.1 hd).1
    refine absurd (h _ (hc'.1 (F.singularPoint (pathEnd σ c) p.1 p.2) ?_) _ h3)
      (not_im_mul_conj_self_pos _)
    rw [pathPoints_append]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨Equiv.ofBijective (fun x => ⟨x.1 ++ x.2, hmem x⟩) ⟨?_, ?_⟩, fun x => rfl⟩
  · rintro ⟨⟨c, hc⟩, d, hd⟩ ⟨⟨c', hc'⟩, d', hd'⟩ heq
    have heq : c ++ d = c' ++ d' := congrArg Subtype.val heq
    obtain rfl : c = c' := by
      rcases List.append_eq_append_iff.1 heq with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩
      · rw [h1, hcut hc' hd h1 h2, List.append_nil]
      · rw [h1, hcut hc hd' h1 h2, List.append_nil]
    obtain rfl := List.append_cancel_left heq
    rfl
  · rintro ⟨e, he⟩
    suffices ∀ σ, e ∈ F.paths (H ∪ K) σ → ∃ c ∈ F.paths K σ, ∃ d ∈ F.paths H (pathEnd σ c),
        c ++ d = e by
      obtain ⟨c, hc, d, hd, heq⟩ := this σ he
      exact ⟨⟨⟨c, hc⟩, d, hd⟩, Subtype.ext heq⟩
    clear he hcut hmem
    induction e with
    | nil => exact fun σ _ => ⟨[], nil_mem_paths, [], nil_mem_paths, rfl⟩
    | cons p e ih =>
      intro σ he
      obtain ⟨h1, h2, h3⟩ := cons_mem_paths.1 he
      rcases h1 with h1 | h1
      · refine ⟨[], nil_mem_paths, p :: e, cons_mem_paths.2 ⟨h1, h2, fun z hz => ?_, h3.2⟩, rfl⟩
        exact (h3.1 z hz).resolve_right fun hz' => not_im_mul_conj_pos (h2 z hz) (h z hz' _ h1)
      · obtain ⟨c, hc, d, hd, rfl⟩ := ih p.1 h3
        refine ⟨p :: c, cons_mem_paths.2 ⟨h1, fun z hz => h2 z ?_, hc⟩, d, ?_, rfl⟩
        · rw [pathPoints_append]
          exact List.mem_append_left _ hz
        · rwa [pathEnd_cons]

/-- **Composition**: if the points of `K` have larger arguments than those of `H`, the sum over the
paths in both is the composition. -/
theorem pathSum_union [Finite J] (h : ∀ z ∈ K, ∀ w ∈ H, 0 < (z * (starRingEnd ℂ) w).im)
    (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)
    (hw : ∀ a b k, F.singularPoint a b k ∈ H ∪ K → ‖w a b k‖ ≤ ‖m a b k‖) (v : J → ℂ) :
    F.pathSum w (H ∪ K) v = F.pathSum w K (F.pathSum w H v) := by
  funext σ
  obtain ⟨e, he⟩ := bijective_append (F := F) h σ
  have hs := e.summable_iff.2 (summable_pathSum hm hw v σ)
  rw [pathSum, ← e.tsum_eq, Summable.tsum_sigma (by exact hs)]
  refine tsum_congr fun c => ?_
  rw [pathSum, ← tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [he, chainProduct_append, pathEnd_append, mul_assoc]

/-! ### One ray -/

/-- Over a set without ordered points, such as a ray, a path has at most one point. -/
theorem pathSum_of_hasSum (hK : ∀ z ∈ K, ∀ w ∈ K, ¬ 0 < (z * (starRingEnd ℂ) w).im)
    {R : Set (J × ℤ)} (hR : R = {p | F.singularPoint σ p.1 p.2 ∈ K}) {s : ℂ}
    (h : HasSum (fun p : R => w σ p.1.1 p.1.2 * v p.1.1) s) : F.pathSum w K v σ = v σ + s := by
  subst hR
  have hpaths : F.paths K σ = {[]} ∪ (fun p => [p]) '' {p | F.singularPoint σ p.1 p.2 ∈ K} := by
    ext c
    rcases c with - | ⟨p, - | ⟨q, c⟩⟩
    · exact iff_of_true nil_mem_paths (.inl rfl)
    · simp [cons_mem_paths, nil_mem_paths, pathPoints]
    · refine iff_of_false (fun h => ?_) (by simp)
      obtain ⟨h1, h2, h3⟩ := cons_mem_paths.1 h
      exact hK _ h1 _ (cons_mem_paths.1 h3).1 (h2 _ List.mem_cons_self)
  have h1 : HasSum ((fun c => chainProduct w σ c * v (pathEnd σ c)) ∘
      ((↑) : ({[]} : Set (List (J × ℤ))) → List (J × ℤ))) (v σ) := by
    convert hasSum_unique _
    exact (one_mul _).symm
  have h2 : HasSum ((fun c => chainProduct w σ c * v (pathEnd σ c)) ∘
      ((↑) : ((fun p => [p]) '' {p | F.singularPoint σ p.1 p.2 ∈ K} : Set (List (J × ℤ))) →
        List (J × ℤ))) s := by
    rw [← (Equiv.Set.image _ {p : J × ℤ | F.singularPoint σ p.1 p.2 ∈ K}
      List.singleton_injective).hasSum_iff]
    refine h.congr_fun fun p => ?_
    simp [chainProduct, pathEnd]
  have h3 := h1.add_disjoint (disjoint_left.2 fun c hc => by simp_all) h2
  rw [pathSum, hpaths]
  exact h3.tsum_eq

/-! ### Limits -/

theorem pathSum_eq_tsum_indicator : F.pathSum w H v σ =
    ∑' c, (F.paths H σ).indicator (fun c => chainProduct w σ c * v (pathEnd σ c)) c :=
  tsum_subtype (F.paths H σ) fun c => chainProduct w σ c * v (pathEnd σ c)

theorem eventually_mem_paths_iff {ι : Type*} {l : Filter ι} {H' : ι → Set ℂ}
    (h : ∀ a b k, ∀ᶠ i in l, (F.singularPoint a b k ∈ H' i ↔ F.singularPoint a b k ∈ H))
    (c : List (J × ℤ)) (σ : J) : ∀ᶠ i in l, (c ∈ F.paths (H' i) σ ↔ c ∈ F.paths H σ) := by
  induction c generalizing σ with
  | nil => exact .of_forall fun i => iff_of_true nil_mem_paths nil_mem_paths
  | cons p c ih =>
    filter_upwards [h σ p.1 p.2, ih p.1] with i h1 h2
    rw [cons_mem_paths, cons_mem_paths, h1, h2]

/-- **The limit of sums over paths** in sets which each singular point eventually enters or
leaves. -/
theorem tendsto_pathSum [Finite J] {ι : Type*} {l : Filter ι} {H' : ι → Set ℂ} {v' : ι → J → ℂ}
    (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)
    (hw : ∀ᶠ i in l, ∀ a b k, F.singularPoint a b k ∈ H' i → ‖w a b k‖ ≤ ‖m a b k‖)
    (hH : ∀ a b k, ∀ᶠ i in l, (F.singularPoint a b k ∈ H' i ↔ F.singularPoint a b k ∈ H))
    (hv : ∀ a, Tendsto (fun i => v' i a) l (𝓝 (v a))) (σ : J) :
    Tendsto (fun i => F.pathSum w (H' i) (v' i) σ) l (𝓝 (F.pathSum w H v σ)) := by
  classical
  obtain ⟨V, hV⟩ := (finite_range fun a => ‖v a‖).bddAbove
  have hV' : ∀ᶠ i in l, ∀ a, ‖v' i a‖ ≤ V + 1 := eventually_all.2 fun a =>
    ((hv a).norm.eventually (gt_mem_nhds (lt_of_le_of_lt (hV (mem_range_self a))
      (lt_add_one V)))).mono fun _ => le_of_lt
  have hs : Summable ((F.paths univ σ).indicator fun c => ‖chainProduct m σ c‖ * (V + 1)) :=
    summable_subtype_iff_indicator.1 ((summable_norm_chainProduct hm σ).mul_right (V + 1))
  simp only [pathSum_eq_tsum_indicator]
  refine tendsto_tsum_of_dominated_convergence hs (fun c => ?_) ?_
  · by_cases hc : c ∈ F.paths H σ
    · rw [indicator_of_mem hc]
      refine Tendsto.congr' ?_ ((hv (pathEnd σ c)).const_mul (chainProduct w σ c))
      filter_upwards [eventually_mem_paths_iff hH c σ] with i hi
      rw [indicator_of_mem (hi.2 hc)]
    · rw [indicator_of_notMem hc]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_paths_iff hH c σ] with i hi
      rw [indicator_of_notMem (mt hi.1 hc)]
  · filter_upwards [hw, hV'] with i h1 h2 c
    by_cases hc : c ∈ F.paths (H' i) σ
    · rw [indicator_of_mem hc, indicator_of_mem (paths_subset_univ hc), norm_mul]
      exact mul_le_mul (norm_chainProduct_le h1 hc) (h2 _) (norm_nonneg _) (norm_nonneg _)
    · rw [indicator_of_notMem hc, norm_zero]
      exact indicator_nonneg (fun c _ => mul_nonneg (norm_nonneg _)
        ((norm_nonneg _).trans (h2 σ))) c

/-- A sum over paths with holomorphic weights and values is holomorphic. -/
theorem differentiableOn_pathSum [Finite J] {U : Set ℂ} (hU : IsOpen U) {w : ℂ → J → J → ℤ → ℂ}
    {v : J → ℂ → ℂ} (hw : ∀ a b k, DifferentiableOn ℂ (fun z => w z a b k) U)
    (hv : ∀ a, DifferentiableOn ℂ (v a) U)
    (hm : ∀ x ∈ U, ∃ m : J → J → ℤ → ℂ, (Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2) ∧
      ∀ᶠ z in 𝓝 x, ∀ a b k, F.singularPoint a b k ∈ H → ‖w z a b k‖ ≤ ‖m a b k‖) (σ : J) :
    DifferentiableOn ℂ (fun z => F.pathSum (w z) H (fun a => v a z) σ) U := by
  intro x hx
  obtain ⟨m, hm, hx'⟩ := hm x hx
  obtain ⟨V, hV⟩ := (finite_range fun a => ‖v a x‖).bddAbove
  have hV' : ∀ᶠ z in 𝓝 x, ∀ a, ‖v a z‖ < V + 1 := eventually_all.2 fun a =>
    ((hv a).continuousOn.continuousAt (hU.mem_nhds hx)).norm.eventually
      (gt_mem_nhds (lt_of_le_of_lt (hV (mem_range_self a)) (lt_add_one V)))
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 ((hx'.and hV').and (hU.mem_nhds hx))
  have hprod (c : List (J × ℤ)) (σ : J) :
      DifferentiableOn ℂ (fun z => chainProduct (w z) σ c) W := by
    induction c generalizing σ with
    | nil => exact differentiableOn_const 1
    | cons p c ih => exact ((hw σ p.1 p.2).mono fun z hz => (hW z hz).2).mul (ih p.1)
  have hs := (summable_norm_chainProduct (F := F) hm σ).comp_injective
    (inclusion_injective (paths_subset_univ (H := H)))
  refine ((differentiableOn_tsum_of_summable_norm (hs.mul_right (V + 1)) (fun c =>
    (hprod c σ).fun_mul ((hv (pathEnd σ c)).mono fun z hz => (hW z hz).2)) hWo
      fun c z hz => ?_).differentiableAt (hWo.mem_nhds hxW)).differentiableWithinAt
  rw [norm_mul]
  exact mul_le_mul (norm_chainProduct_le (hW z hz).1.1 c.2) ((hW z hz).1.2 _).le (norm_nonneg _)
    (norm_nonneg _)

/-! ### Sets that lower a height -/

section Height

variable {h : J → ℝ} (hh : ∀ a b k, F.singularPoint a b k ∈ H → h b < h a)

include hh in
theorem height_pathEnd_lt {c : List (J × ℤ)} (hc : c ∈ F.paths H σ) (hc' : c ≠ []) :
    h (pathEnd σ c) < h σ := by
  induction c generalizing σ with
  | nil => exact absurd rfl hc'
  | cons p c ih =>
    obtain ⟨h1, -, h2⟩ := cons_mem_paths.1 hc
    rw [pathEnd_cons]
    rcases eq_or_ne c [] with rfl | hc0
    · exact hh _ _ _ h1
    · exact (ih h2 hc0).trans (hh _ _ _ h1)

include hh in
open Classical in
/-- If every step lowers the height, only the empty path ends at the height of its start. -/
theorem pathSum_eq_add [Finite J] (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)
    (hw : ∀ a b k, F.singularPoint a b k ∈ H → ‖w a b k‖ ≤ ‖m a b k‖) (v : J → ℂ) (σ : J) :
    F.pathSum w H v σ = v σ + F.pathSum w H (fun a => if h a < h σ then v a else 0) σ := by
  rw [pathSum, (summable_pathSum hm hw v σ).tsum_eq_add_tsum_ite ⟨[], nil_mem_paths⟩]
  refine congrArg₂ (· + ·) (one_mul _) (tsum_congr fun c => ?_)
  beta_reduce
  split_ifs with h1 h2 h2
  · subst h1
    exact absurd h2 (lt_irrefl _)
  · rw [mul_zero]
  · rfl
  · exact absurd (height_pathEnd_lt hh c.2 fun h => h1 (Subtype.ext h)) h2

include hh in
/-- If every step lowers the height, the sum over the paths determines the values. -/
theorem eq_of_pathSum_eq [Finite J] (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)
    (hw : ∀ a b k, F.singularPoint a b k ∈ H → ‖w a b k‖ ≤ ‖m a b k‖) {v v' : J → ℂ}
    (heq : F.pathSum w H v = F.pathSum w H v') : v = v' := by
  funext σ
  induction σ using (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) h)).induction with
  | _ σ ih =>
    have h1 := congrFun heq σ
    rw [pathSum_eq_add hh hm hw, pathSum_eq_add hh hm hw v'] at h1
    have h2 : (fun a => if h a < h σ then v a else 0) = fun a => if h a < h σ then v' a else 0 :=
      funext fun a => by
        split_ifs with ha
        · exact ih a ha
        · rfl
    rwa [h2, add_left_inj] at h1

include hh in
/-- If every step lowers the height, all holomorphic values are sums over paths. -/
theorem exists_pathSum_eq [Finite J] {U : Set ℂ} (hU : IsOpen U) {w : ℂ → J → J → ℤ → ℂ}
    {v : J → ℂ → ℂ} (hw : ∀ a b k, DifferentiableOn ℂ (fun z => w z a b k) U)
    (hv : ∀ a, DifferentiableOn ℂ (v a) U)
    (hm : ∀ x ∈ U, ∃ m : J → J → ℤ → ℂ, (Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2) ∧
      ∀ᶠ z in 𝓝 x, ∀ a b k, F.singularPoint a b k ∈ H → ‖w z a b k‖ ≤ ‖m a b k‖) :
    ∃ v' : J → ℂ → ℂ, (∀ a, DifferentiableOn ℂ (v' a) U) ∧
      ∀ z ∈ U, F.pathSum (w z) H (fun a => v' a z) = fun a => v a z := by
  classical
  have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) h)
  let G : J → ℂ → ℂ := wf.fix fun σ ih z =>
    v σ z - F.pathSum (w z) H (fun a => if ha : h a < h σ then ih a ha z else 0) σ
  have hG (σ : J) (z : ℂ) :
      G σ z = v σ z - F.pathSum (w z) H (fun a => if h a < h σ then G a z else 0) σ := by
    refine (congrFun (wf.fix_eq _ σ) z).trans ?_
    simp only [dite_eq_ite]
    rfl
  refine ⟨G, fun σ => ?_, fun z hz => funext fun σ => ?_⟩
  · induction σ using wf.induction with
    | _ σ ih =>
      rw [show G σ = _ from funext (hG σ)]
      refine (hv σ).sub (differentiableOn_pathSum hU hw
        (v := fun a z => if h a < h σ then G a z else 0) (fun a => ?_) hm σ)
      by_cases ha : h a < h σ
      · simpa only [if_pos ha] using ih a ha
      · simpa only [if_neg ha] using differentiableOn_const 0
  · obtain ⟨m, hm, hx⟩ := hm z hz
    rw [pathSum_eq_add hh hm hx.self_of_nhds, hG σ z, sub_add_cancel]

end Height

/-! ### The Stokes matrices -/

/-- **The sum over the paths of a half-plane** is the sum with the coefficients of the Stokes
matrix. -/
theorem hasSum_pathSum [Finite J] {e : ℝ} (he : |e| = 1) (hH : ∀ z ∈ H, 0 ≤ e * z.im)
    (S : J → J → ℤ → ℂ) {x : ℂ}
    (hw : ∀ a b k, w a b k = S a b k * cexp (-(F.singularPoint a b k * x)))
    (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)
    (hwm : ∀ a b k, F.singularPoint a b k ∈ H → ‖w a b k‖ ≤ ‖m a b k‖) (v : J → ℂ) (σ : J) :
    HasSum (fun p : J × ℤ => F.stokesMatrix S H σ p.1 p.2 *
      cexp (-(F.singularPoint σ p.1 p.2 * x)) * v p.1) (F.pathSum w H v σ) := by
  have h1 : HasSum ((F.paths H σ).indicator fun c => chainProduct w σ c * v (pathEnd σ c))
      (F.pathSum w H v σ) := hasSum_subtype_iff_indicator.1 (summable_pathSum hm hwm v σ).hasSum
  have hprod (c : List (J × ℤ)) (σ : J) : chainProduct w σ c =
      chainProduct S σ c * cexp (-((F.pathPoints σ c).sum * x)) := by
    induction c generalizing σ with
    | nil => simp [chainProduct, pathPoints]
    | cons p c ih =>
      have h : F.pathPoints σ (p :: c) = F.singularPoint σ p.1 p.2 :: F.pathPoints p.1 c := rfl
      rw [chainProduct, chainProduct, ih, hw, h, List.sum_cons, add_mul, neg_add, exp_add]
      ring
  refine (h1.tsum_fiberwise fun c => (pathEnd σ c, (c.map Prod.snd).sum)).congr_fun fun p => ?_
  have hfib : (fun c : List (J × ℤ) => (pathEnd σ c, (c.map Prod.snd).sum)) ⁻¹' {p} ∩ F.paths H σ =
      {c | F.IsChain H σ p.1 p.2 c} := by
    ext c
    rw [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.ext_iff, and_assoc]
    rfl
  have hfin := F.finite_setOf_isChain he hH σ p.1 p.2
  rw [tsum_subtype, indicator_indicator, hfib,
    tsum_eq_finsum (hfin.subset support_indicator_subset), ← finsum_mem_def, stokesMatrix,
    finsum_mem_mul, finsum_mem_mul]
  refine finsum_mem_congr rfl fun c hc => ?_
  obtain ⟨h2, h3, -⟩ := hc
  have h4 := FurtherProofs.StokesIntegrality.sum_points F c σ
  rw [h2, h3] at h4
  rw [hprod, ← h4, ← h2]
  rfl

end Resurgence.ExponentialFamily
