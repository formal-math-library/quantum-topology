/-
The straight piece of a third move over its oriented resolution is three strips.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.StraightPieces
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveWebs

/-!
# The three strips

In the oriented resolution of a side of the standard third move each of the three strands in the
disc is a chain of segments along which twice the height plus the abscissa grows, and the strands
lie in three bands.  So the piece of the straight foam over that resolution is three discs, each
reaching from the bottom to the top.

* `FloerLinks.ThirdMove.exists_height_param`: a rising chain of segments is a path.
* `FloerLinks.ThirdMove.isDiscs_straightPiece`: the piece is three strips.
-/

open GlFoam GlFoam.Witness GlFoam.BraidModel FoamCat Set

namespace FloerLinks.ThirdMove

set_option maxSynthPendingDepth 3

/-- The segments of a chain of points. -/
def chainSegments {α : Type*} (ps : List α) : List (α × α) :=
  ps.zip ps.tail

/-- **A chain of segments along which a functional grows is a path**, with the functional as its
parameter. -/
theorem exists_height_param (L : ℝ × ℝ →ₗ[ℝ] ℝ) : ∀ (p : ℝ × ℝ) (ps : List (ℝ × ℝ)),
    List.IsChain (fun a b => L a < L b) (p :: ps) →
    ∃ (f : ℝ → ℝ × ℝ) (b : ℝ), Continuous f ∧ f (L p) = p ∧ L p ≤ b ∧ (ps ≠ [] → L p < b) ∧
      (∀ t ∈ Icc (L p) b, L (f t) = t) ∧
      f '' Icc (L p) b = insert p (⋃ s ∈ chainSegments (p :: ps), segment ℝ s.1 s.2)
  | p, [], _ =>
    ⟨fun _ => p, L p, continuous_const, rfl, le_rfl, fun h => absurd rfl h,
      fun t ht => le_antisymm ht.1 ht.2, by simp [chainSegments]⟩
  | p, q :: ps, hc => by
    obtain ⟨hpq, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨g, b, hg, hgq, hqb, -, hgL, hgim⟩ := exists_height_param L q ps hc
    set r : ℝ → ℝ × ℝ := fun t => AffineMap.lineMap p q ((t - L p) / (L q - L p)) with hr
    have hne : L q - L p ≠ 0 := sub_ne_zero.2 hpq.ne'
    have rp : r (L p) = p := by simp [hr]
    have rq : r (L q) = q := by simp [hr, div_self hne]
    have rL : ∀ t, L (r t) = t := fun t => by
      simp only [hr, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
      rw [div_mul_cancel₀ _ hne, sub_add_cancel]
    have rim : r '' Icc (L p) (L q) = segment ℝ p q := by
      rw [segment_eq_image_lineMap, hr]
      refine subset_antisymm (image_subset_iff.2 fun t ht => ⟨_, ⟨?_, ?_⟩, rfl⟩) ?_
      · exact div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hpq.le)
      · rw [div_le_one (sub_pos.2 hpq)]
        linarith [ht.2]
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨L p + u * (L q - L p), ⟨?_, ?_⟩, ?_⟩
        · nlinarith [hu.1]
        · nlinarith [hu.2]
        · simp [mul_div_cancel_right₀ _ hne]
    classical
    set f : ℝ → ℝ × ℝ := fun t => if t ≤ L q then r t else g t with hf
    have fr : ∀ t ≤ L q, f t = r t := fun t ht => if_pos ht
    have fg : ∀ t, L q ≤ t → f t = g t := fun t ht => by
      rcases ht.eq_or_lt with rfl | h
      · rw [fr _ le_rfl, rq, hgq]
      · exact if_neg h.not_ge
    refine ⟨f, b, ?_, (fr _ hpq.le).trans rp, hpq.le.trans hqb, fun _ => hpq.trans_le hqb,
      fun t ht => ?_, ?_⟩
    · exact Continuous.if_le (by simp only [hr]; fun_prop) hg continuous_id continuous_const
        fun t ht => by rw [show t = L q from ht, rq, hgq]
    · rcases le_total t (L q) with h | h
      · rw [fr t h, rL]
      · rw [fg t h, hgL t ⟨h, ht.2⟩]
    · rw [← Icc_union_Icc_eq_Icc hpq.le hqb, image_union, image_congr fun t ht => fr t ht.2,
        image_congr fun t ht => fg t ht.1, rim, hgim]
      have e : chainSegments (p :: q :: ps) = (p, q) :: chainSegments (q :: ps) := rfl
      ext x
      simp only [e, mem_union, mem_insert_iff, mem_iUnion, List.mem_cons, exists_prop]
      constructor
      · rintro (h | rfl | ⟨s, hs, hx⟩)
        exacts [.inr ⟨_, .inl rfl, h⟩, .inr ⟨_, .inl rfl, right_mem_segment ℝ p x⟩,
          .inr ⟨s, .inr hs, hx⟩]
      · rintro (rfl | ⟨s, rfl | hs, hx⟩)
        exacts [.inl (left_mem_segment ℝ x q), .inl hx, .inr (.inr ⟨s, hs, hx⟩)]

/-- Twice the height plus the abscissa. -/
noncomputable def strandHeight : ℝ × ℝ →ₗ[ℝ] ℝ :=
  (2 : ℝ) • LinearMap.snd ℝ ℝ ℝ + LinearMap.fst ℝ ℝ ℝ

/-- The points along the strands of the oriented resolution in the disc, from the left. -/
def strandPoints : Fin 3 → List (ℤ × ℤ) :=
  ![[(-1, 0), (0, 0), (1, 1), (1, 3), (0, 4), (0, 10), (1, 11), (1, 13), (0, 14), (-1, 24)],
    [(4, -1), (4, 0), (3, 1), (3, 3), (4, 4), (4, 5), (5, 6), (5, 8), (4, 9), (4, 10), (3, 11),
      (3, 13), (4, 14), (4, 15), (5, 16), (5, 18), (4, 19), (4, 20), (5, 21), (5, 23), (4, 24),
      (4, 25)],
    [(9, 0), (8, 5), (7, 6), (7, 8), (8, 9), (8, 15), (7, 16), (7, 18), (8, 19), (8, 20), (7, 21),
      (7, 23), (8, 24), (9, 24)]]

/-- The points of a strand. -/
def strandSupport (i : Fin 3) : Set (ℝ × ℝ) :=
  ⋃ s ∈ chainSegments (strandPoints i), segment ℝ (intPoint s.1) (intPoint s.2)

/-- The band of a strand. -/
def band (i : Fin 3) : Set ((ℝ × ℝ) × ℝ) :=
  {x | 4 * ((i : ℕ) : ℝ) - 2 < x.1.1 ∧ x.1.1 < 4 * ((i : ℕ) : ℝ) + 2}

/-- The bands are open. -/
theorem isOpen_band (i : Fin 3) : IsOpen (band i) :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const)

/-- A strip stays in its band. -/
theorem strandSupport_prod_subset (i : Fin 3) :
    strandSupport i ×ˢ Icc (0 : ℝ) 1 ⊆ band i := by
  have key : ∀ i : Fin 3, ∀ s ∈ chainSegments (strandPoints i),
      4 * (i : ℕ) - 2 < s.1.1 ∧ s.1.1 < 4 * (i : ℕ) + 2 ∧
        4 * (i : ℕ) - 2 < s.2.1 ∧ s.2.1 < (4 * (i : ℕ) + 2 : ℤ) := by
    decide
  rintro ⟨x, z⟩ ⟨hx, -⟩
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := key i s hs
  have hc : Convex ℝ {y : ℝ × ℝ | 4 * ((i : ℕ) : ℝ) - 2 < y.1 ∧ y.1 < 4 * ((i : ℕ) : ℝ) + 2} :=
    (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear _)
  exact hc.segment_subset (x := intPoint s.1) (y := intPoint s.2)
    ⟨by simp only [intPoint]; exact_mod_cast h₁, by simp only [intPoint]; exact_mod_cast h₂⟩
    ⟨by simp only [intPoint]; exact_mod_cast h₃, by simp only [intPoint]; exact_mod_cast h₄⟩ hx

/-- **Each strip is a disc**, connected and reaching from the bottom to the top. -/
theorem isDisc_strandSupport (i : Fin 3) :
    IsPreconnected (strandSupport i ×ˢ Icc (0 : ℝ) 1) ∧
      Nonempty ((strandSupport i ×ˢ Icc (0 : ℝ) 1 : Set ((ℝ × ℝ) × ℝ)) ≃ₜ
        Metric.closedBall (0 : ℝ × ℝ) 1) := by
  obtain ⟨p, q, ps, hps⟩ : ∃ p q ps, (strandPoints i).map intPoint = p :: q :: ps := by
    fin_cases i <;> exact ⟨_, _, _, rfl⟩
  have hmono : List.IsChain (fun a b => strandHeight a < strandHeight b) (p :: q :: ps) := by
    rw [← hps, List.isChain_map]
    have key : ∀ i, List.IsChain (fun a b : ℤ × ℤ => 2 * a.2 + a.1 < 2 * b.2 + b.1)
        (strandPoints i) := by
      decide
    refine (key i).imp fun a b h => ?_
    simp [strandHeight, intPoint]
    exact_mod_cast h
  obtain ⟨f, b, hf, -, -, hlt, hL, him⟩ := exists_height_param strandHeight p (q :: ps) hmono
  have hS : strandSupport i = f '' Icc (strandHeight p) b := by
    have hp : p ∈ ⋃ s ∈ chainSegments (p :: q :: ps), segment ℝ s.1 s.2 :=
      mem_iUnion₂.2 ⟨(p, q), List.mem_cons_self, left_mem_segment ℝ p q⟩
    rw [him, insert_eq_of_mem hp, ← hps]
    simp only [strandSupport, chainSegments, ← List.map_tail, List.zip_map]
    ext x
    simp only [mem_iUnion, exists_prop, List.mem_map]
    exact ⟨fun ⟨s, h, hx⟩ => ⟨_, ⟨s, h, rfl⟩, hx⟩,
      fun ⟨_, ⟨s, h, e⟩, hx⟩ => ⟨s, h, by cases e; exact hx⟩⟩
  let g : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun u => (f u.1, u.2)
  have hg : Continuous g := (hf.comp continuous_fst).prodMk continuous_snd
  have hK : Convex ℝ (Icc (strandHeight p) b ×ˢ Icc (0 : ℝ) 1) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have e : g '' (Icc (strandHeight p) b ×ˢ Icc (0 : ℝ) 1) = strandSupport i ×ˢ Icc (0 : ℝ) 1 := by
    rw [hS, prod_image_left]
  rw [← e]
  refine ⟨hK.isPreconnected.image _ hg.continuousOn,
    nonempty_homeomorph_ball hK (isCompact_Icc.prod isCompact_Icc) ?_ hg fun u hu v hv h => ?_⟩
  · rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ((nonempty_Ioo.2 (hlt (List.cons_ne_nil _ _))).prod (nonempty_Ioo.2 zero_lt_one))
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (by rw [← hL _ hu.1, ← hL _ hv.1, h₁]) h₂

variable {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}

/-- **The piece of a straight foam over the oriented resolution is three strips.** -/
theorem isDiscs_straightPiece {N : ℕ} (h : IsSubdivision Γ Γ' parent)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e'))
    (hΓ : IsClearOutside disc Γ) {g : List ℕ} (hg : g = stateWeb 0)
    (hin : innerSegments disc Γ = {s | ∃ y, innerThickness g y ≠ 0 ∧
      s = (intPoint (innerTail y), intPoint (innerHead y), innerThickness g y)}) :
    LocalTerm.IsDiscs ((1, localPieces disc h.downFoam, []) : LocalTerm N) True := by
  subst hg
  have fact : (∀ y, innerThickness (stateWeb 0) y ≠ 0 →
      ∃ i, (innerTail y, innerHead y) ∈ chainSegments (strandPoints i)) ∧
      ∀ i, ∀ s ∈ chainSegments (strandPoints i),
        ∃ y, innerThickness (stateWeb 0) y ≠ 0 ∧ (innerTail y, innerHead y) = s := by
    decide +kernel
  have hsupp : LocalTerm.support ((1, localPieces disc h.downFoam, []) : LocalTerm N) =
      ⋃ i, strandSupport i ×ˢ Icc (0 : ℝ) 1 := by
    refine (iUnion_hull_localPieces_downFoam h hends convex_disc hΓ).trans ?_
    rw [← iUnion_prod_const]
    congr 1
    refine subset_antisymm (iUnion₂_subset fun s hs => ?_) (iUnion_subset fun i =>
      iUnion₂_subset fun s hs => ?_)
    · rw [hin] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      obtain ⟨i, hi⟩ := fact.1 y hy
      exact fun x hx => mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨_, hi, hx⟩⟩
    · obtain ⟨y, hy, rfl⟩ := fact.2 i s hs
      exact fun x hx => mem_iUnion₂.2 ⟨_, by rw [hin]; exact ⟨y, hy, rfl⟩, hx⟩
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  rw [hsupp] at hx ⊢
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
  obtain ⟨hc, hd⟩ := isDisc_strandSupport i
  have hsub := connectedComponentIn_subset (⋃ j, strandSupport j ×ˢ Icc (0 : ℝ) 1) x
  have hdisj : Disjoint (band i) (⋃ j ∈ {j | j ≠ i}, band j) := by
    refine disjoint_iUnion₂_right.2 fun j (hj : j ≠ i) => Set.disjoint_left.2 fun y hi hj' => hj ?_
    obtain ⟨h₁, h₂⟩ := hi
    obtain ⟨h₃, h₄⟩ := hj'
    have k₁ : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
    have k₂ : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
    norm_cast at k₁ k₂
    omega
  have heq : connectedComponentIn (⋃ j, strandSupport j ×ˢ Icc (0 : ℝ) 1) x =
      strandSupport i ×ˢ Icc (0 : ℝ) 1 := by
    refine subset_antisymm (fun y hy => ?_) (hc.subset_connectedComponentIn hxi
      (subset_iUnion (fun j => strandSupport j ×ˢ Icc (0 : ℝ) 1) i))
    have hband : y ∈ band i := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_band i)
        (isOpen_biUnion fun j _ => isOpen_band j) hdisj (hsub.trans (iUnion_subset fun j => ?_))
        ⟨x, mem_connectedComponentIn hx, strandSupport_prod_subset i hxi⟩ hy
      by_cases hj : j = i
      · exact fun z hz => .inl (hj ▸ strandSupport_prod_subset j hz)
      · exact fun z hz => .inr (mem_iUnion₂.2 ⟨j, hj, strandSupport_prod_subset j hz⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
    by_cases e : j = i
    · exact e ▸ hj
    · exact absurd (mem_iUnion₂.2 ⟨j, e, strandSupport_prod_subset j hj⟩)
        (Set.disjoint_left.1 hdisj hband)
  refine ⟨by rw [heq]; exact hd, fun _ z hz => ⟨(x.1, z), ?_, rfl⟩⟩
  rw [heq]
  exact ⟨hxi.1, by rcases hz with rfl | rfl <;> norm_num⟩

end FloerLinks.ThirdMove
