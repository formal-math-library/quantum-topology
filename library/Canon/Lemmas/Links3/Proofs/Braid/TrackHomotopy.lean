import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RowTrack
import Canon.Lemmas.Links3.Proofs.Braid.TrackAppend
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Rows and deformations of tracks as geometric braids

Smooth motions of `n` points of a plane that start and end at the standard positions
(`Canon.StrandSystem.Track`) sweep out geometric braids in `ℂ × [0, 1]` (`Braid.PlaneBraid`). Here
the ways to combine and to deform such motions are compared with those of geometric braids.

## Main results

* `Published3.Links.mk_trackBraid_row`: pure tracks in a row of unit slots give the product of the
  classes of their braids.
* `Published3.Links.trackBraid_row_two`: two tracks in a row give the stack of their braids.
* `Published3.Links.deforms_iff_homotopic`: two tracks deform smoothly into one another exactly when
  their braids are homotopic.
-/

noncomputable section

open Canon.StrandSystem Function Set unitInterval
open Braid (IsStrandFamily strandGraph braidEnds PlaneBraid PlaneBraidGroup)
open scoped ContDiff

namespace Published3.Links

variable {n d : ℕ} {T S : Track n}

/-- The braid of a track only depends on its points. -/
private theorem trackBraid_congr {L : ℝ} (hT : T.len ≤ L) (hS : S.len ≤ L)
    (h : ∀ p t, T.point p t = S.point p t) : trackBraid T L hT = trackBraid S L hS :=
  PlaneBraid.ext (by simp only [trackBraid, PlaneBraid.ofStrands, strandGraph, trackStrand, h])

/-- A row of slots is the row of all slots but the last, with the last track run after it. -/
private theorem row_point_succ (T : Fin (d + 1) → Track n) (hp : ∀ k, (T k).perm = 1)
    (hl : ∀ k, (T k).len ≤ 1) (p : Fin n) (t : ℝ) : (Track.row T hp hl).point p t =
      ((Track.row (fun k : Fin d => T k.castSucc) (fun _ => hp _) fun _ => hl _).appendAt
        (T (Fin.last d)) d le_rfl).point p t := by
  simp only [Track.appendAt, Track.row, Track.rowPoint, Fin.sum_univ_castSucc, Fin.val_castSucc,
    Fin.val_last, Equiv.Perm.one_apply, add_assoc]

/-- **Tracks in a row are stacked braids.** The braid of a row of pure tracks in unit slots has the
class of the product of the braids of the tracks. -/
theorem mk_trackBraid_row : ∀ {d : ℕ} (T : Fin d → Track n) (hp : ∀ k, (T k).perm = 1)
    (hl : ∀ k, (T k).len ≤ 1), PlaneBraidGroup.mk (trackBraid (Track.row T hp hl) d le_rfl) =
      (List.ofFn fun k => PlaneBraidGroup.mk (trackBraid (T k) 1 (hl k))).prod
  | 0, T, hp, hl => by
    rw [List.ofFn_zero, List.prod_nil]
    refine congrArg PlaneBraidGroup.mk (PlaneBraid.ext (Set.ext fun x => exists_congr fun p => ?_))
    have e : Complex.equivRealProdCLM.symm (base p) = ((p : ℕ) : ℂ) + 1 := by
      apply Complex.ext <;> simp [base]
    simp [trackStrand, Track.row, Track.rowPoint, e]
  | d + 1, T, hp, hl => by
    have hle : (d : ℝ) + (T (Fin.last d)).len ≤ (d + 1 : ℕ) := by
      push_cast
      linarith [hl (Fin.last d)]
    rw [List.ofFn_succ', List.prod_concat, ← mk_trackBraid_row (fun k : Fin d => T k.castSucc)
      (fun _ => hp _) fun _ => hl _, trackBraid_congr (L := (d + 1 : ℕ)) le_rfl hle
        (row_point_succ T hp hl)]
    exact mk_trackBraid_appendAt (T := Track.row (fun k : Fin d => T k.castSucc) _ _) (d := (d : ℝ))
      le_rfl hle le_rfl (hl (Fin.last d))

/-- For two tracks, the braid of the row is the stack of their braids. -/
theorem trackBraid_row_two (T : Fin 2 → Track n) (hp : ∀ k, (T k).perm = 1)
    (hl : ∀ k, (T k).len ≤ 1) : trackBraid (Track.row T hp hl) 2 le_rfl =
      (trackBraid (T 0) 1 (hl 0)).stack (trackBraid (T 1) 1 (hl 1)) := by
  have e : ∀ p t, (Track.row T hp hl).point p t =
      ((T 0).appendAt (T 1) 1 (hl 0)).point p t := fun p t => by
    simp only [Track.row, Track.rowPoint, Track.appendAt, Fin.sum_univ_two, hp, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, Equiv.Perm.one_apply]
    abel
  rw [← trackBraid_appendAt (hl 0) (hl 1)]
  exact PlaneBraid.ext (Set.ext fun x => exists_congr fun p => by simp [trackStrand, e])

/-- A track is at rest outside the time from `0` to `M`. -/
private theorem point_projIcc (T : Track n) {M : ℝ} (hM : 0 < M) (hT : T.len ≤ M) (p : Fin n)
    (t : ℝ) : T.point p (projIcc (0 : ℝ) 1 zero_le_one (t / M) * M) = T.point p t := by
  rcases le_total t 0 with h | h
  · rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg h hM.le), zero_mul,
      T.before p t h, T.before p 0 le_rfl]
  rcases le_total M t with h' | h'
  · rw [projIcc_of_right_le _ ((one_le_div hM).2 h'), one_mul, T.after p t (hT.trans h'),
      T.after p M hT]
  · rw [projIcc_of_mem _ ⟨div_nonneg h hM.le, (div_le_one hM).2 h'⟩, div_mul_cancel₀ _ hM.ne']

/-- A continuous homotopy through motions of distinct points can be made smooth. -/
private theorem deforms_of_homotopy {M : ℝ} (hM : 0 < M) (hT : T.len ≤ M) (hS : S.len ≤ M)
    {G : I × I → Fin n → ℝ × ℝ} (hG : Continuous G) (hinj : ∀ x, Injective (G x))
    (h₀ : ∀ t p, G (0, t) p = T.point p (t * M)) (h₁ : ∀ t p, G (1, t) p = S.point p (t * M))
    (hb : ∀ s p, G (s, 0) p = base p) (ha : ∀ s p, G (s, 1) p = base (T.perm p)) :
    T.Deforms S := by
  have hperm : T.perm = S.perm := Equiv.ext fun p => base_injective <| by
    rw [← ha 1 p, h₁, Icc.coe_one, one_mul, S.after p M hS]
  have hopen : IsOpen {v : Fin n → ℝ × ℝ | Injective v} := by
    have : {v : Fin n → ℝ × ℝ | Injective v} =
        ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {v | v i ≠ v j} := by
      ext v
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hij e => hij (h e), fun h i j e => by_contra fun hij => h i j hij e⟩
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range hG).exists_thickening_subset_open hopen
    (range_subset_iff.2 hinj)
  -- the homotopy is run so that it is smooth near the boundary of the square
  let c : ℝ → ℝ := fun u => u * (1 - u)
  let r : ℝ × ℝ → I × I := fun x => (projIcc 0 1 zero_le_one (3 * x.1 - 1),
    projIcc 0 1 zero_le_one ((x.2 - c x.1) / M))
  have hr : Continuous r := by fun_prop
  have hrT : ∀ x : ℝ × ℝ, x.1 < 1 / 3 → G (r x) = fun p => T.point p (x.2 - c x.1) :=
    fun x hx => funext fun p => by
      simp only [r]
      rw [projIcc_of_le_left _ (by linarith)]
      exact (h₀ _ p).trans (point_projIcc T hM hT p _)
  have hrS : ∀ x : ℝ × ℝ, 2 / 3 < x.1 → G (r x) = fun p => S.point p (x.2 - c x.1) :=
    fun x hx => funext fun p => by
      simp only [r]
      rw [projIcc_of_right_le _ (by linarith)]
      exact (h₁ _ p).trans (point_projIcc S hM hS p _)
  have hrb : ∀ x : ℝ × ℝ, x.2 ≤ c x.1 → G (r x) = base := fun x hx => funext fun p => by
    simp only [r]
    rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le)]
    exact hb _ p
  have hra : ∀ x : ℝ × ℝ, c x.1 + M ≤ x.2 → G (r x) = fun p => base (T.perm p) :=
    fun x hx => funext fun p => by
      simp only [r]
      rw [projIcc_of_right_le _ ((one_le_div hM).2 (by linarith))]
      exact ha _ p
  have hc : Continuous c := by fun_prop
  have hU₁ : IsOpen {x : ℝ × ℝ | x.1 < 1 / 3} := isOpen_lt continuous_fst continuous_const
  have hU₂ : IsOpen {x : ℝ × ℝ | 2 / 3 < x.1} := isOpen_lt continuous_const continuous_fst
  have hU₃ : IsOpen {x : ℝ × ℝ | x.2 < c x.1} :=
    isOpen_lt continuous_snd (hc.comp continuous_fst)
  have hU₄ : IsOpen {x : ℝ × ℝ | c x.1 + M < x.2} :=
    isOpen_lt ((hc.comp continuous_fst).add continuous_const) continuous_snd
  have hv : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 - c x.1 := by fun_prop
  have hsq : ({x | x.1 = 0} ∪ {x | x.1 = 1} ∪ (Icc 0 1 ×ˢ Iic 0 ∪ Icc 0 1 ×ˢ Ici (M + 1)) :
      Set (ℝ × ℝ)) ⊆ {x | x.1 < 1 / 3} ∪ {x | 2 / 3 < x.1} ∪
        ({x | x.2 < c x.1} ∪ {x | c x.1 + M < x.2}) := by
    rintro ⟨u, t⟩ h
    simp only [mem_union, mem_ofPred_eq, mem_prod, mem_Icc, mem_Iic, mem_Ici, c] at h ⊢
    by_contra! hn
    rcases h with (h | h) | (h | h)
    · linarith [hn.1.1]
    · linarith [hn.1.2]
    · nlinarith [hn.1.1, hn.1.2, hn.2.1]
    · nlinarith [hn.1.1, hn.1.2, hn.2.2]
  obtain ⟨g, hg, hgf, hgS, -⟩ := (hG.comp hr).exists_contDiff_approx_and_eqOn (⊤ : ℕ∞)
    (continuous_const (y := δ)) (fun _ => hδ)
    (((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const)).union
        ((isClosed_Icc.prod isClosed_Iic).union (isClosed_Icc.prod isClosed_Ici)))
    (((hU₁.union hU₂).union (hU₃.union hU₄)).mem_nhdsSet.2 hsq)
    (ContDiffOn.union_of_isOpen
      (((contDiff_pi.2 fun p => (T.contDiff p).comp hv).contDiffOn.congr hrT).union_of_isOpen
        ((contDiff_pi.2 fun p => (S.contDiff p).comp hv).contDiffOn.congr hrS) hU₁ hU₂)
      ((contDiffOn_const.congr fun x hx => hrb x (le_of_lt hx)).union_of_isOpen
        (contDiffOn_const.congr fun x hx => hra x (le_of_lt hx)) hU₃ hU₄)
      (hU₁.union hU₂) (hU₃.union hU₄))
  refine Track.deforms_of_family hperm (M + 1) (fun u p t => g (u, t) p)
    (fun p => (contDiff_apply ℝ (ℝ × ℝ) p).comp hg)
    (fun u hu p t ht => ?_) (fun u hu p t ht => ?_)
    (fun u _ t => hsub (Metric.mem_thickening_iff.2 ⟨_, mem_range_self _, hgf _⟩)) (fun p t => ?_)
    fun p t => ?_
  · rw [hgS (.inr (.inl (mk_mem_prod hu ht))), comp_apply, hrb]
    exact ht.trans (mul_nonneg hu.1 (sub_nonneg.2 hu.2))
  · rw [hgS (.inr (.inr (mk_mem_prod hu ht))), comp_apply, hra]
    show u * (1 - u) + M ≤ t
    nlinarith [hu.1, hu.2]
  · rw [hgS (.inl (.inl rfl)), comp_apply, hrT _ (by norm_num)]
    simp [c]
  · rw [hgS (.inl (.inr rfl)), comp_apply, hrS _ (by norm_num)]
    simp [c]

/-- **Deformations of tracks are homotopies of braids.** Two tracks deform smoothly into one another
exactly when the braids that they sweep out, in whatever times, are homotopic. -/
theorem deforms_iff_homotopic {L L' : ℝ} (hT : T.len ≤ L) (hS : S.len ≤ L') :
    T.Deforms S ↔ (trackBraid T L hT).Homotopic (trackBraid S L' hS) := by
  rw [← PlaneBraidGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨hp, E, H, hH, hb, ha, hi, h₀, h₁⟩
    set M := max E (max T.len S.len)
    have hTM : T.len ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hSM : S.len ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    let R : I → Track n := fun s =>
      { perm := T.perm
        len := M
        point := H s
        len_nonneg := T.len_nonneg.trans hTM
        contDiff := fun p => (hH p).comp (contDiff_const.prodMk contDiff_id)
        injective := hi s
        before := hb s
        after := fun p t ht => ha s p t ((le_max_left _ _).trans ht) }
    rw [mk_trackBraid_eq T hT hTM, mk_trackBraid_eq S hS hSM]
    refine PlaneBraidGroup.mk_eq_mk_iff.2 ⟨fun p x => Complex.equivRealProdCLM.symm
      (H x.1 p (x.2 * M)), fun p => Complex.equivRealProdCLM.symm.continuous.comp
        ((hH p).continuous.comp (f := fun x : I × I => ((x.1 : ℝ), (x.2 * M : ℝ))) (by fun_prop)),
        fun s => isStrandFamily_trackStrand (R s) le_rfl,
        ?_, ?_⟩
    · simp only [Icc.coe_zero, h₀]
      rfl
    · simp only [Icc.coe_one, h₁]
      rfl
  · intro h
    set M := max 1 (max L L')
    have hTM : T.len ≤ M := hT.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hSM : S.len ≤ M := hS.trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [mk_trackBraid_eq T hT hTM, mk_trackBraid_eq S hS hSM] at h
    obtain ⟨g, hg, hgs, h0, h1⟩ := PlaneBraidGroup.mk_eq_mk_iff.1 h
    obtain ⟨e, he⟩ := PlaneBraid.exists_perm_of_strandGraph_eq (isStrandFamily_trackStrand T hTM)
      (hgs 0) h0.symm
    obtain ⟨e', he'⟩ := PlaneBraid.exists_perm_of_strandGraph_eq (isStrandFamily_trackStrand S hSM)
      (hgs 1) h1.symm
    -- the end points of the strands stay fixed
    have hconst : ∀ u : I → ℂ, Continuous u → (∀ s, u s ∈ braidEnds n) → ∀ s, u s = u 0 :=
      fun u hu hr s => isPreconnected_univ.constant_of_mapsTo (T := braidEnds n)
        (Set.finite_range _).isDiscrete hu.continuousOn (fun x _ => hr x) (mem_univ _) (mem_univ _)
    have hb : ∀ s i, g i (s, 0) = g i (0, 0) := fun s i =>
      hconst (fun s => g i (s, 0)) ((hg i).comp (by fun_prop))
        (fun s => (hgs s).range_zero ▸ mem_range_self i) s
    have ha : ∀ s i, g i (s, 1) = g i (0, 1) := fun s i =>
      hconst (fun s => g i (s, 1)) ((hg i).comp (by fun_prop))
        (fun s => (hgs s).range_one ▸ mem_range_self i) s
    have he₀ : ∀ p t, Complex.equivRealProdCLM (g (e p) (0, t)) = T.point p (t * M) := fun p t => by
      rw [← congrFun (he p) t, trackStrand, ContinuousLinearEquiv.apply_symm_apply]
    have he₁ : ∀ p t, Complex.equivRealProdCLM (g (e' p) (1, t)) = S.point p (t * M) :=
      fun p t => by
        rw [← congrFun (he' p) t, trackStrand, ContinuousLinearEquiv.apply_symm_apply]
    have hb' : ∀ s p, Complex.equivRealProdCLM (g (e p) (s, 0)) = base p := fun s p => by
      rw [hb, he₀, Icc.coe_zero, zero_mul, T.before p 0 le_rfl]
    obtain rfl : e = e' := Equiv.ext fun p => (hgs 1).injective 0 <|
      Complex.equivRealProdCLM.injective <| by
        rw [hb', he₁, Icc.coe_zero, zero_mul, S.before p 0 le_rfl]
    exact deforms_of_homotopy (G := fun x p => Complex.equivRealProdCLM (g (e p) x))
      (one_pos.trans_le (le_max_left _ _)) hTM hSM
      (continuous_pi fun p => Complex.equivRealProdCLM.continuous.comp (hg (e p)))
      (fun x => Complex.equivRealProdCLM.injective.comp
        (((hgs x.1).injective x.2).comp e.injective))
      (fun t p => he₀ p t) (fun t p => he₁ p t) hb' fun s p => by
        rw [ha, he₀, Icc.coe_one, one_mul, T.after p M hTM]

end Published3.Links

end
