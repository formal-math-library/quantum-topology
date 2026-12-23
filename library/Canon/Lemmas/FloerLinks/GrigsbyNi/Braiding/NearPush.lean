/-
Annular classes of base paths off a meridian circle.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.PushMap
import Canon.Lemmas.Knot.AnnularIsotopy
import Canon.Lemmas.Knot.Polygon.Move
import Canon.Lemmas.PLAlexander.MapVertices

/-!
# Base paths off a meridian circle

The links near a base path that misses `obstacle a ε` miss it too, and their images under
`pushMap a ε` are annularly isotopic to one another.  Their common class stays the same when the
base path moves without meeting the obstacle, in particular along a triangle move whose triangle
misses it.

## Main definitions and results

* `FloerLinks.GrigsbyNi.Braiding.NearPush`: the class of a base path.
* `FloerLinks.GrigsbyNi.Braiding.NearPush.of_segment`: constant along straight homotopies.
* `FloerLinks.GrigsbyNi.Braiding.NearPush.negMoves`: it follows moves away from the obstacle.
-/

open Knot PolyLink Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {n : ℕ} {a ε : ℝ}

/-- The links near `p` have images under `pushMap a ε` in the annular class of `K`. -/
def NearPush (a ε : ℝ) (p : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ δ, 0 < δ ∧ ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, IsNear p ρ δ L →
    (∀ i t, L i t ∉ obstacle a ε) ∧ ∀ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i t, K' i t = pushMap a ε (L i t)) → K'.AnnularIsotopic K

/-- The obstacle is closed. -/
theorem isClosed_obstacle (a ε : ℝ) : IsClosed (obstacle a ε) :=
  (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop))

/-- A compact family of closed curves off the obstacle has a uniform distance from it. -/
theorem exists_margin {p : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i, Continuous fun x : ℝ × ℝ => p x.1 i x.2)
    (hper : ∀ u i, Function.Periodic (p u i) (2 * π))
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, p u i t ∉ obstacle a ε) :
    ∃ η, 0 < η ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ∀ x, ‖x - p u i t‖ < η → x ∉ obstacle a ε := by
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ i, (fun x : ℝ × ℝ => p x.1 i x.2) '' (Icc 0 1 ×ˢ Icc 0 (2 * π)) with hC
  have hsub : C ⊆ (obstacle a ε)ᶜ := iUnion_subset fun i => by
    rintro _ ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩
    exact hoff u hu i t
  obtain ⟨η, hη, hCη⟩ := (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
    (hc i)).exists_thickening_subset_open (isClosed_obstacle a ε).isOpen_compl hsub
  refine ⟨η, hη, fun u hu i t x hx => hCη (Metric.mem_thickening_iff.2
    ⟨p u i (toIcoMod two_pi_pos 0 t), mem_iUnion.2 ⟨i, ⟨(u, _), ⟨hu, ?_⟩, rfl⟩⟩, ?_⟩)⟩
  · have := toIcoMod_mem_Ico two_pi_pos 0 t
    exact ⟨this.1, this.2.le.trans (zero_add _).le⟩
  · rwa [dist_eq_norm, periodic_toIcoMod (hper u i) t]

/-- Two links whose straight combinations stay near one family of base paths off the obstacle
have annularly isotopic images. -/
theorem annularIsotopic_of_isNear_segment {p : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {δ' c η ρ δ : ℝ} (hρ : δ' / 2 + 2 * ρ ≤ δ') (hδ' : 0 < δ')
    (hfar : ∀ u ∈ Icc (0 : ℝ) 1, FarSep (p u) (δ' / 2) c)
    (hloc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, LocDir (p u i) δ')
    (hmargin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ∀ x, ‖x - p u i t‖ < η → x ∉ obstacle a ε)
    (hδc : δ < c / 2) (hδη : δ < η) (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1, IsNear (p u) ρ δ fun i t => (1 - u) • L i t + u • L' i t)
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hK : ∀ i t, K i t = pushMap a ε (L i t))
    (hK' : ∀ i t, K' i t = pushMap a ε (L' i t)) : K.AnnularIsotopic K' := by
  have hper : ∀ u : ℝ, ∀ i, Function.Periodic (fun t => (1 - u) • L i t + u • L' i t) (2 * π) :=
    fun u i t => by simp only [L.periodic i t, L'.periodic i t]
  have hd : ∀ (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) i, Differentiable ℝ (M i) :=
    fun M i => (M.contDiff i).differentiable (by simp)
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) • L i x.2 + x.1 • L' i x.2 :=
    fun i => ((contDiff_const.sub contDiff_fst).smul ((L.contDiff i).comp contDiff_snd)).add
      (contDiff_fst.smul ((L'.contDiff i).comp contDiff_snd))
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      deriv (fun t => (1 - u) • L i t + u • L' i t) t ≠ 0 := fun u hu i t =>
    (hseg u hu).deriv_ne_zero (by linarith) (hloc u hu) i t
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (fun i t => (1 - u) • L i t + u • L' i t) i s =
        (fun i t => (1 - u) • L i t + u • L' i t) j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) :=
    fun u hu => IsNear.injective (g := fun i t => (1 - u) • L i t + u • L' i t) hρ (hfar u hu)
      (hloc u hu) hδc (fun i => ((hd L i).const_smul (1 - u)).add ((hd L' i).const_smul u)) (hper u)
      (hseg u hu)
  have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, (1 - u) • L i t + u • L' i t ∉ obstacle a ε :=
    fun u hu i t => hmargin u hu i t _ (((hseg u hu).1 i t).trans_lt hδη)
  exact annularIsotopic_of_pushFamily (fun u i t => (1 - u) • L i t + u • L' i t)
    (a := fun _ => a) (ε := fun _ => ε) hsmooth (fun u _ i => hper u i) hne hinj
    contDiff_const contDiff_const hoff
    (fun i t => by rw [hK, sub_zero, one_smul, zero_smul, add_zero])
    (fun i t => by rw [hK', sub_self, one_smul, zero_smul, zero_add])

/-- **Moving the base path.**  The class is constant along a straight homotopy of injective base
paths off the obstacle that advance in some direction on short intervals. -/
theorem NearPush.of_segment {p₀ p₁ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : ∀ i, Continuous (p₀ i)) (hc₁ : ∀ i, Continuous (p₁ i))
    (hper₀ : ∀ i, Function.Periodic (p₀ i) (2 * π)) (hper₁ : ∀ i, Function.Periodic (p₁ i) (2 * π))
    {δ' : ℝ} (hδ' : 0 < δ')
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - u) • p₀ i s + u • p₁ i s = (1 - u) • p₀ j t + u • p₁ j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hloc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, LocDir (fun t => (1 - u) • p₀ i t + u • p₁ i t) δ')
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, (1 - u) • p₀ i t + u • p₁ i t ∉ obstacle a ε)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : NearPush a ε p₀ K) :
    NearPush a ε p₁ K := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      p = fun u i t => (1 - u) • p₀ i t + u • p₁ i t := ⟨_, rfl⟩
  have hp0 : p 0 = p₀ := by subst hp; simp
  have hp1 : p 1 = p₁ := by subst hp; simp
  have hper : ∀ u i, Function.Periodic (p u i) (2 * π) := fun u i t => by
    subst hp; simp only [hper₀ i t, hper₁ i t]
  have hcont : ∀ i, Continuous fun x : ℝ × ℝ => p x.1 i x.2 := fun i => by
    subst hp
    exact ((continuous_const.sub continuous_fst).smul ((hc₀ i).comp continuous_snd)).add
      (continuous_fst.smul ((hc₁ i).comp continuous_snd))
  obtain ⟨η, hη, hmargin⟩ := exists_margin (a := a) (ε := ε) hcont hper
    (fun u hu i t => by subst hp; exact hoff u hu i t)
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Icc (0 : ℝ) 1) (fun u i t => p u i t)
    (fun i => (hcont i).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun u i => hper u i) (fun u i j s t h => hinj u u.2 i j s t (by subst hp; exact h))
    (half_pos hδ')
  have hfar' : ∀ u ∈ Icc (0 : ℝ) 1, FarSep (p u) (δ' / 2) c := fun u hu => hfar ⟨u, hu⟩
  have hloc' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, LocDir (p u i) δ' := by subst hp; exact hloc
  obtain ⟨ρ₀, hρ₀, δ₀, hδ₀, H⟩ := h
  set ρ := min ρ₀ (δ' / 4) with hρdef
  set δ := min (min δ₀ (c / 3)) (η / 2) with hδdef
  have hρ : 0 < ρ := lt_min hρ₀ (by linarith)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (by linarith)) (half_pos hη)
  have hρδ : δ' / 2 + 2 * ρ ≤ δ' := by linarith [min_le_right ρ₀ (δ' / 4)]
  have hδc : δ < c / 2 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith : c / 3 < c / 2)
  have hδη : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨η₀, hη₀, Hη₀⟩ := exists_forall_norm_mollify_sub_le hc₀ hper₀ hδ
  obtain ⟨η₁, hη₁, Hη₁⟩ := exists_forall_norm_mollify_sub_le hc₁ hper₁ hδ
  have hr : 0 < min (min η₀ η₁) (ρ / 2) := lt_min (lt_min hη₀ hη₁) (half_pos hρ)
  let φ : ContDiffBump (0 : ℝ) := ⟨min (min η₀ η₁) (ρ / 2) / 2, min (min η₀ η₁) (ρ / 2),
    half_pos hr, half_lt_self hr⟩
  have hφρ : φ.rOut < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hcl₀ := Hη₀ φ ((min_le_left _ _).trans (min_le_left _ _))
  have hcl₁ := Hη₁ φ ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨M₀, hM₀⟩ := Link.exists_of_isNear (half_pos hδ') hρδ (hp0 ▸ hfar' 0 h0I)
    (hp0 ▸ hloc' 0 h0I) hδc (fun i => contDiff_mollify φ (hc₀ i))
    (fun i => periodic_mollify φ (hper₀ i)) (isNear_mollify φ hc₀ hφρ hcl₀)
  obtain ⟨M₁, hM₁⟩ := Link.exists_of_isNear (half_pos hδ') hρδ (hp1 ▸ hfar' 1 h1I)
    (hp1 ▸ hloc' 1 h1I) hδc (fun i => contDiff_mollify φ (hc₁ i))
    (fun i => periodic_mollify φ (hper₁ i)) (isNear_mollify φ hc₁ hφρ hcl₁)
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, IsNear (p u) ρ δ fun i t => (1 - u) • M₀ i t + u • M₁ i t := by
    intro u hu
    simp only [hM₀, hM₁, hp]
    exact isNear_mollify_segment φ hc₀ hc₁ hφρ hcl₀ hcl₁ hu
  have hn₀ : IsNear p₀ ρ δ M₀ := by have := hseg 0 h0I; simpa [hp0] using this
  have hn₁ : IsNear p₁ ρ δ M₁ := by have := hseg 1 h1I; simpa [hp1] using this
  have hoff₁ : ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, IsNear p₁ ρ δ L →
      ∀ i t, L i t ∉ obstacle a ε := fun L hL i t =>
    hmargin 1 h1I i t _ (by rw [hp1]; exact (hL.1 i t).trans_lt hδη)
  obtain ⟨H0, H0'⟩ := H M₀ (hn₀.mono (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨K₀, hK₀, -⟩ := exists_push (a := a) (ε := ε) M₀ H0
  obtain ⟨K₁, hK₁, -⟩ := exists_push (a := a) (ε := ε) M₁ (hoff₁ M₁ hn₁)
  refine ⟨ρ, hρ, δ, hδ, fun L hL => ⟨hoff₁ L hL, fun K' hK' => ?_⟩⟩
  have hfirst : K'.AnnularIsotopic K₁ := by
    refine annularIsotopic_of_isNear_segment (p := fun _ => p₁) hρδ hδ'
      (fun _ _ => hp1 ▸ hfar' 1 h1I) (fun _ _ => hp1 ▸ hloc' 1 h1I)
      (fun _ _ => hp1 ▸ hmargin 1 h1I) hδc hδη L M₁ (fun u hu => ?_) hK' hK₁
    exact hL.segment hn₁ (fun i => (L.contDiff i).differentiable (by simp))
      (fun i => (M₁.contDiff i).differentiable (by simp)) hu
  exact hfirst.trans ((annularIsotopic_of_isNear_segment hρδ hδ' hfar' hloc' hmargin hδc hδη
    M₀ M₁ hseg hK₀ hK₁).symm.trans (H0' K₀ hK₀))

/-- A point of a path around a polygonal link lies on it. -/
theorem realises_mem_carrier {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ}
    {q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : Realises P B γ q) (i : Fin n) (s : ℝ) :
    q i s ∈ P.carrier := by
  rw [← h.iUnion_range]
  exact mem_iUnion.2 ⟨i, s, rfl⟩

/-- **One move.**  The class follows a move on a clockwise edge away from a set that contains the
obstacle. -/
theorem NearPush.negMove {Q : Set R3} (hQ : obstacle a ε ⊆ Q) {P P' : PolyLink n}
    {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Realises P B γ q) (hP : P.Embedded) (hoff : ∀ x ∈ P.carrier, x ∉ obstacle a ε)
    (hmove : NegMove Q P P') {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hK : NearPush a ε q K) :
    (∀ x ∈ P'.carrier, x ∉ obstacle a ε) ∧
      ∃ B' γ' q', Realises P' B' γ' q' ∧ NearPush a ε q' K := by
  obtain ⟨i, A, Bv, C, l, hrot, rfl, -, hC⟩ := hmove
  have hAB : (A, Bv) ∈ edgeList (P i) :=
    (mem_edgeList_of_isRotated hrot).2 (by simp [edgeList_cons_cons])
  obtain ⟨a₀, b₀, hg, hqa, hqb⟩ := h.edge_mem i _ hAB
  have hba : 0 < b₀ - a₀ := sub_pos.2 hg.2.2.1
  have hseg : ∀ s : ℝ, 0 < s → s < 1 →
      q i (a₀ + s * (b₀ - a₀)) = A + s • (Bv - A) := fun s h0 h1 => by
    rw [h.apply_of_gap hg (by nlinarith) (by nlinarith), hqa, hqb]
    congr 2
    field_simp
    ring
  rcases hC with hC | ⟨hC, hT, hTQ⟩
  · obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSegment_iff.1 hC
    obtain ⟨B₁, γ₁, hR, -, -⟩ := h.insert_time hP hrot hg hqa hqb
      (t := a₀ + s * (b₀ - a₀)) (by nlinarith) (by nlinarith)
    rw [hseg s hs0 hs1] at hR
    rw [carrier_insert_of_mem_segment hP hrot (openSegment_subset_segment ℝ A Bv hC)]
    exact ⟨hoff, B₁, γ₁, q, hR, hK⟩
  have hcar : ∀ X ∈ triangle A Bv C, ∀ x ∈ carrier (Function.update P i (A :: X :: Bv :: l)),
      x ∉ obstacle a ε := fun X hX x hx => by
    rcases carrier_insert_subset hP hrot X hx with hx | hx | hx
    · exact hoff x hx
    · exact fun ho => hTQ x (triangle_subset_of_mem hX (segment_left_subset_triangle _ _ _ hx))
        (hQ ho)
    · exact fun ho => hTQ x (triangle_subset_of_mem hX (segment_right_subset_triangle _ _ _ hx))
        (hQ ho)
  have hCmem : C ∈ triangle A Bv C := ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by simp, by simp⟩
  refine ⟨hcar C hCmem, ?_⟩
  set t := a₀ + 1 / 2 * (b₀ - a₀) with ht
  obtain ⟨B₁, γ₁, hR, hg1, hg2⟩ := h.insert_time hP hrot hg hqa hqb (t := t)
    (by rw [ht]; linarith) (by rw [ht]; linarith)
  obtain ⟨M, hM⟩ : ∃ M, q i t = M := ⟨_, rfl⟩
  have hMeq : M = A + (1 / 2 : ℝ) • (Bv - A) := hM ▸ hseg _ (by norm_num) (by norm_num)
  have hMopen : M ∈ openSegment ℝ A Bv := mem_openSegment_iff.2 ⟨1 / 2, by norm_num, by norm_num, hMeq⟩
  rw [hM] at hR
  obtain ⟨T, hTdef⟩ : ∃ T : Set ℝ, T = {x | ∃ m : ℤ, x = t + m * (2 * π)} := ⟨_, rfl⟩
  have hTper : Function.Periodic (T.indicator fun _ => (1 : ℝ)) (2 * π) := fun x => by
    have hiff : x + 2 * π ∈ T ↔ x ∈ T := by
      rw [hTdef]
      exact ⟨fun ⟨m, hm⟩ => ⟨m - 1, by push_cast; linarith⟩,
        fun ⟨m, hm⟩ => ⟨m + 1, by push_cast; linarith⟩⟩
    by_cases hx : x ∈ T <;> simp [hx, hiff]
  obtain ⟨τ, hτper, hτB, hτpl⟩ := (hR.breaks i).exists_interpolation _ hTper
  have hτt : τ t = 1 := by
    rw [hτB t hg1.2.1]
    exact indicator_of_mem (hTdef ▸ ⟨0, by simp⟩) _
  have hτ0 : ∀ x ∈ B₁ i, (∀ m : ℤ, x ≠ t + m * (2 * π)) → τ x = 0 := fun x hx hxT => by
    rw [hτB x hx]
    exact indicator_of_notMem (fun hm => by rw [hTdef] at hm; exact hm.elim hxT) _
  have hnd : (A :: M :: Bv :: l).Nodup := by
    simpa using (hP.insert_of_mem_openSegment hrot hMopen).nodup i
  have hRu : ∀ u ∈ Icc (0 : ℝ) 1,
      Realises (Function.update P i (A :: AffineMap.lineMap M C u :: Bv :: l)) B₁ γ₁
        (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) ∧
      Embedded (Function.update P i (A :: AffineMap.lineMap M C u :: Bv :: l)) := fun u hu => by
    have hE := hP.insert_lineMap hrot hC hT hMopen hu
    have hnd' := hE.nodup i
    rw [Function.update_self] at hnd'
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd'
    have hCu : AffineMap.lineMap M C u ∉ A :: Bv :: l := by
      intro hmem
      rcases List.mem_cons.1 hmem with hA | hrest
      · exact h1 (hA ▸ List.mem_cons_self)
      · exact (List.nodup_cons.1 h2).1 hrest
    have h3 := hR.replace_vertex (Function.update_self i _ P) hnd hg1 hg2 hqa hM hqb hτper hτt
      hτ0 hτpl hCu
    rw [Function.update_idem] at h3
    exact ⟨h3, hE⟩
  have h1 := (hRu 1 (right_mem_Icc.2 zero_le_one)).1
  rw [AffineMap.lineMap_apply_one] at h1
  refine ⟨B₁, γ₁, _, h1, ?_⟩
  have hfam : ∀ (u : ℝ) (j : Fin n) (x : ℝ),
      (1 - u) • q j x + u • (Function.update q i fun x => q i x + τ x • (C - M)) j x =
        (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) j x := by
    intro u j x
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, AffineMap.lineMap_apply_module']
      module
    · simp only [Function.update_of_ne hj]
      module
  refine NearPush.of_segment (δ' := γ₁ / 2) (fun j => hR.continuous j) (fun j => h1.continuous j)
    hR.periodic h1.periodic (half_pos (hR.pos i)) ?_ ?_ ?_ hK
  · intro u hu j j' s s'
    rw [hfam, hfam]
    exact (hRu u hu).1.injective (hRu u hu).2 j j' s s'
  · intro u hu j
    simp only [hfam]
    exact ((hRu u hu).1.pl j).locDir (hR.pos i) hR.lt_pi fun s s' hss' =>
      ((hRu u hu).1.injective (hRu u hu).2 j j s s' hss').2
  · intro u hu j s
    rw [hfam]
    refine hcar _ ?_ _ (realises_mem_carrier (hRu u hu).1 j s)
    refine ⟨(1 - u) / 2, (1 - u) / 2, u, by linarith [hu.2], by linarith [hu.2], hu.1, by ring, ?_⟩
    rw [AffineMap.lineMap_apply_module, hMeq]
    module

/-- **Several moves.**  The class follows a chain of moves away from a set that contains the
obstacle. -/
theorem NearPush.negMoves {Q : Set R3} (hQ : obstacle a ε ⊆ Q) {P P' : PolyLink n}
    {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Realises P B γ q) (hP : P.Embedded) (hoff : ∀ x ∈ P.carrier, x ∉ obstacle a ε)
    (hmoves : Relation.ReflTransGen (NegMove Q) P P')
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hK : NearPush a ε q K) :
    P'.Embedded ∧ ∃ B' γ' q', Realises P' B' γ' q' ∧ NearPush a ε q' K := by
  suffices key : (∀ x ∈ P'.carrier, x ∉ obstacle a ε) ∧ P'.Embedded ∧
      ∃ B' γ' q', Realises P' B' γ' q' ∧ NearPush a ε q' K from key.2
  induction hmoves with
  | refl => exact ⟨hoff, hP, B, γ, q, h, hK⟩
  | tail _ hm ih =>
    obtain ⟨hoff', hP', B', γ', q', h', hK'⟩ := ih
    obtain ⟨h1, h2⟩ := hK'.negMove hQ h' hP' hoff' hm
    exact ⟨h1, hm.move.embedded hP', h2⟩

end FloerLinks.GrigsbyNi.Braiding

end
