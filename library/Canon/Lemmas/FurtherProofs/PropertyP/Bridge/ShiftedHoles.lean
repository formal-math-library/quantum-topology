/-
Only the order of the holes of a cylinder matters, not their times.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Germ
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Replace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Slide

/-!
# Shifting holes

The holes of a cylinder are at different times.  An increasing function maps any times to any other
ones in the same order.  So the cylinder with the holes of one list is mapped to that with the holes
of another list, if only the times are different.

## Main results

* `FurtherProofs.PropertyP.exists_timeChange`: increasing functions with given values.
* `FurtherProofs.PropertyP.IsInvariant.places_eq_of_slab`: insertions early in a slab.
* `FurtherProofs.PropertyP.HoledCylinder.replaces_of_timeChange`: changes of the time.
* `FurtherProofs.PropertyP.IsStack.isReplaceable_of_map_snd`: only the order of the holes matters.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A change of the time** which maps the times of one list to those of another one, and which is
affine with a small slope before the time `u`. -/
theorem exists_timeChange {α : Type*} {L L' : List (ℝ × α)}
    (h : List.Forall₂ (fun h h' => h.2 = h'.2) L L') {u v : ℝ} (hu : u < 1) (hv : v < 1)
    (hL : L.Pairwise fun h h' => h.1 < h'.1) (hL' : L'.Pairwise fun h h' => h.1 < h'.1)
    (huL : ∀ h ∈ L, u < h.1 ∧ h.1 < 1) (hvL : ∀ h ∈ L', v < h.1 ∧ h.1 < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c < c₀ → ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t ≤ u, φ t = v + c * (t - u)) ∧ φ 1 ≤ 1 ∧
        List.Forall₂ (fun h h' => h.2 = h'.2 ∧ φ h.1 = h'.1) L L' := by
  induction h generalizing u v with
  | nil =>
    have hu' : 0 < 1 - u := sub_pos.2 hu
    refine ⟨(1 - v) / (1 - u), div_pos (sub_pos.2 hv) hu', fun c hc hc' =>
      ⟨fun t => v + c * (t - u), by fun_prop, fun t => ?_, fun _ _ => rfl, ?_, .nil⟩⟩
    · have h1 : HasDerivAt (fun t => v + c * (t - u)) (c * 1) t :=
        (((hasDerivAt_id t).sub_const u).const_mul c).const_add v
      rwa [h1.deriv, mul_one]
    · rw [lt_div_iff₀ hu'] at hc'
      linarith
  | @cons p p' L L' hp h ih =>
    obtain ⟨hpL, hL⟩ := List.pairwise_cons.1 hL
    obtain ⟨hpL', hL'⟩ := List.pairwise_cons.1 hL'
    obtain ⟨⟨hup, hp1⟩, huL⟩ := List.forall_mem_cons.1 huL
    obtain ⟨⟨hvp, hp1'⟩, hvL⟩ := List.forall_mem_cons.1 hvL
    obtain ⟨c₀, hc₀, hc⟩ := ih hp1 hp1' hL hL' (fun q hq => ⟨hpL q hq, (huL q hq).2⟩)
      fun q hq => ⟨hpL' q hq, (hvL q hq).2⟩
    have hu' : 0 < p.1 - u := sub_pos.2 hup
    refine ⟨min c₀ ((p'.1 - v) / (p.1 - u)), lt_min hc₀ (div_pos (sub_pos.2 hvp) hu'),
      fun c h0 hcc => ?_⟩
    obtain ⟨φ, hφ, hφ', hφp, hφ1, hφL⟩ := hc c h0 (hcc.trans_le (min_le_left _ _))
    set a := p'.1 - v - c * (p.1 - u)
    have ha : 0 < a := by
      have h3 := (lt_div_iff₀ hu').1 (hcc.trans_le (min_le_right _ _))
      exact sub_pos.2 h3
    have hs : ∀ t, 0 ≤ deriv (stepBetween u p.1) t := fun t =>
      Monotone.deriv_nonneg fun s t hst => Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) hu'.le)
    have heq : ∀ t, p.1 ≤ t → φ t - a * (1 - stepBetween u p.1 t) = φ t := fun t ht => by
      rw [stepBetween_of_ge hup ht, sub_self, mul_zero, sub_zero]
    refine ⟨fun t => φ t - a * (1 - stepBetween u p.1 t), hφ.sub (contDiff_const.mul
      (contDiff_const.sub contDiff_stepBetween)), fun t => ?_, fun t ht => ?_,
      (heq 1 hp1.le).trans_le hφ1, .cons ⟨hp, ?_⟩ ?_⟩
    · have h2 : DifferentiableAt ℝ (stepBetween u p.1) t :=
        contDiff_stepBetween.differentiable (by simp) t
      have h3 := (hφ.differentiable (by simp) t).hasDerivAt.sub
        (((hasDerivAt_const t (1 : ℝ)).sub h2.hasDerivAt).const_mul a)
      refine h3.deriv.symm.subst (motive := (0 < ·)) ?_
      nlinarith [hφ' t, mul_nonneg ha.le (hs t)]
    · simp only [stepBetween_of_le hup ht, hφp t (ht.trans hup.le), a]
      ring
    · exact (heq _ le_rfl).trans (by rw [hφp _ le_rfl, sub_self, mul_zero, add_zero])
    · obtain ⟨h3, h4⟩ := List.forall₂_iff_zip.1 hφL
      exact List.forall₂_iff_zip.2 ⟨h3, fun hq => (h4 hq).imp_right
        ((heq _ (hpL _ (List.of_mem_zip hq).1).le).trans ·)⟩

variable {n : Counting}

/-- **The time is changed**: a cylinder with holes is mapped to one with other holes. -/
theorem HoledCylinder.exists_isPart_of_timeChange {C : HoledCylinder} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t) {F F' : ℝ × C → ℂ}
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region)
    (hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F' C.region)
    (hC : ∀ p ∈ C.region, (φ p.1, p.2) ∈ C.region)
    (hFF : IsSquareTimes {p | p ∈ C.region ∧ F' p ≠ 0} F' fun p => F (φ p.1, p.2)) :
    ∃ m : (C.withHole F' hF').piece → (C.withHole F hF).piece, Piece.IsPart m ∧
      (∀ x, (C.withHole F hF).base (m x) =
        (φ ((C.withHole F' hF').base x).1, ((C.withHole F' hF').base x).2)) ∧
      (∀ p ∈ (C.withHole F' hF').part, ∀ y, (C.withHole F hF).base y = (φ p.1, p.2) →
        y ∈ range m) ∧
      ∀ v : C → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
        Piece.CarriesField m (fun x => v ((C.withHole F' hF').base x).2)
          fun x => v ((C.withHole F hF).base x).2 := by
  obtain ⟨r, hr, hr1⟩ := hFF
  let C₀ := C.withHole F' hF'
  let C₁ := C.withHole F hF
  have he : IsLocalFrameOn (𝓘(ℝ).prod (𝓡 3)) (ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (cylinderFrame C.frame) univ := isLocalFrameOn_cylinderFrame C.isLocalFrameOn
  let P : Opens (ℝ × C) := C₀.part
  let P' : Opens (ℝ × C) := C₁.part
  let g : ℝ × C → ℝ × C := Prod.map φ id
  have hinj : Function.Injective g := (strictMono_of_deriv_pos hφ').injective.prodMap
    Function.injective_id
  let s : Fin 2 → ℝ × C → ℂ := ![r, fun _ => 1]
  have hg : MapsTo g P P' := fun p hp => ⟨hC p hp.1, fun h =>
    mul_ne_zero (pow_ne_zero 2 (hr1 p hp).1) hp.2 ((hr1 p hp).2.symm.trans h)⟩
  have hs : ∀ i, ∀ p ∈ P, C₁.label i (g p) = s i p ^ 2 * C₀.label i p := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p hp => ?_⟩
    · show C.left p.2 * F (φ p.1, p.2) = r p ^ 2 * (C.left p.2 * F' p)
      rw [show F (φ p.1, p.2) = r p ^ 2 * F' p from (hr1 p hp).2]
      ring
    · show C.right p.2 = 1 ^ 2 * C.right p.2
      rw [one_pow, one_mul]
  have hsc : ∀ i, ContinuousOn (s i) P := Fin.forall_fin_two.2 ⟨hr, continuousOn_const⟩
  have hgs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ g :=
    hφ.contMDiff.prodMap contMDiff_id
  let d : ℝ × (ℝ × C) → Fin 4 → ℝ := fun q =>
    Fin.cons (Real.exp (q.1 * Real.log (deriv φ q.2.1))) 1
  have hd : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞ fun q => d q i := by
    refine Fin.cases ?_ fun i => contMDiff_const
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp (q.1 * Real.log (deriv φ q.2)) :=
      (contDiff_fst.mul (((contDiff_infty_iff_deriv.1 hφ).2.log fun t => (hφ' t).ne').comp
        contDiff_snd)).exp
    exact h1.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))
  have hd0 : ∀ q i, d q i ≠ 0 := fun q => Fin.cases (Real.exp_ne_zero _) fun _ => one_ne_zero
  have key := fun (v : C → ℍ[ℝ]) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v)
      (hv1 : ∀ y, v y * v y = -1) =>
    IsLabelling.isPart_and_carriesField_map (hA := C₀.isLabelling) (hA' := C₁.isLabelling)
      (hE := finrank_cylinder) (hE' := finrank_cylinder) (he := he) (he' := he) hg hs
      hgs.contMDiffOn hsc hinj.injOn (P := fun q => Matrix.diagonal (d q)) (fun i j => ?_)
      (fun t p _ => ?_) (fun p _ => ?_) (fun i p _ => ?_) (q := fun q => v q.2.2)
      (hv.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffOn (fun t p _ => hv1 _)
      (s := fun p => v p.2) (s' := fun p => v p.2) (fun _ _ => rfl) fun _ _ => rfl
  · let m : C₀.piece → C₁.piece := IsLabelling.map C₀.isLabelling finrank_cylinder he
      C₁.isLabelling finrank_cylinder he hg hs
    have hm : ∀ x, C₁.base (m x) = g (C₀.base x) := fun x =>
      IsLabelling.base_map (hA := C₀.isLabelling) (hA' := C₁.isLabelling) (hE := finrank_cylinder)
        (hE' := finrank_cylinder) (he := he) (he' := he) hg hs x
    have hmr : range m = C₁.base ⁻¹' (g '' P) :=
      IsLabelling.range_map (hA := C₀.isLabelling) (hA' := C₁.isLabelling) (hE := finrank_cylinder)
        (hE' := finrank_cylinder) (he := he) (he' := he) hg hs
    exact ⟨m, (key (fun _ => Quaternion.ofComplex Complex.I) contMDiff_const fun _ => by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]).1, hm,
      fun p hp y hy => hmr.symm.subset ⟨p, hp, hy.symm⟩, fun v hv hv1 => (key v hv hv1).2⟩
  · rcases eq_or_ne i j with rfl | hij
    · exact (hd i).contMDiffOn.congr fun q _ => Matrix.diagonal_apply_eq _ _
    · exact contMDiffOn_const.congr fun q _ => Matrix.diagonal_apply_ne _ hij
  · rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hd0 _ i
  · have h1 : d (0, p) = fun _ => 1 := funext fun i => Fin.cases (by simp [d]) (fun _ => rfl) i
    rw [h1, Matrix.diagonal_one]
  · have h1 : ∑ j, Matrix.diagonal (d (1, p)) i j •
        (cylinderFrame C.frame j (g p) : ℝ × EuclideanSpace ℝ (Fin 3)) =
          d (1, p) i • cylinderFrame C.frame i (g p) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj, zero_smul])
        fun h => (h (Finset.mem_univ i)).elim, Matrix.diagonal_apply_eq]
    have h2 : mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) g p = (mfderiv 𝓘(ℝ) 𝓘(ℝ) φ p.1).prodMap
        (mfderiv (𝓡 3) (𝓡 3) id (p.2 : C)) := mfderiv_prodMap (p := (p : ℝ × C))
      (hφ.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id
    refine (DFunLike.congr_fun h2 _).trans (Eq.trans ?_ h1.symm)
    rw [mfderiv_id, mfderiv_eq_fderiv]
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · show fderiv ℝ φ p.1 1 = Real.exp (1 * Real.log (deriv φ p.1)) • (1 : ℝ)
      rw [one_mul, Real.exp_log (hφ' _), smul_eq_mul, mul_one, fderiv_apply_one_eq_deriv]
    · exact (smul_zero _).symm
    · exact ((map_zero (fderiv ℝ φ p.1)).trans (smul_zero _).symm)
    · exact (one_smul (α := EuclideanSpace ℝ (Fin 3)) ℝ (C.frame i p.2)).symm

/-- **Surfaces in an early part of a slab** are as good as those in the whole slab. -/
theorem IsInvariant.places_eq_of_slab (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
    {S S' : Slab X.toPiece} {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (har : a + r ≤ 1 / 2)
    (hS : ∀ x, x ∈ S'.region ↔ x ∈ S.region ∧ S.time x ∈ Ioo a (a + r))
    (ht : ∀ x ∈ S'.region, S.time x = a + r * S'.time x) {w : List S.angles} {w' : List S'.angles}
    (hw : List.Forall₂ (fun E E' => ∀ x ∈ S'.region, E.1 x = E'.1 x) w w') {k : ℕ}
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (h : S.IsFree l (slotTime (4 * k)) 1)
    (h' : S'.IsFree l (slotTime (4 * k)) 1) :
    n X (S.places k w ++ l) = n X (S'.places k w' ++ l) := by
  induction hw generalizing k l with
  | nil => rfl
  | @cons E E' w w' hE hw ih =>
    set s := slotTime (4 * k)
    set t := slotTime (4 * k + 1)
    have hst : 0 < s ∧ s < t ∧ t < 1 := slot_mem (Nat.lt_succ_self (4 * k))
    have hs2 : 1 / 2 ≤ s :=
      (show 1 / 2 = slotTime 0 by norm_num [slotTime]).trans_le (monotone_slotTime (Nat.zero_le _))
    have h1 : s < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have h2 : t < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have hst' : 0 < a + r * s ∧ a + r * s < a + r * t ∧ a + r * t < 1 :=
      ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hR : IsSeparated (S.places (k + 1) w ++ l) :=
      Slab.isSeparated_places hl (h.mono h1.le le_rfl)
    have hl' : S.IsFree l (a + r * s) (a + r * t) := fun p hp x hx hxS hxt => by
      have h3 : x ∈ S'.region := (hS x).2 ⟨hxS, by nlinarith [hxt.1], by nlinarith [hxt.2]⟩
      rw [ht x h3] at hxt
      refine h' p hp x hx h3 ⟨?_, ?_⟩
      · nlinarith [hxt.1]
      · nlinarith [hxt.2]
    have hR' : S.IsFree (S.places (k + 1) w ++ l) (a + r * s) (a + r * t) :=
      hl'.places_append (by nlinarith)
    have hRs : S.IsFree (S.places (k + 1) w ++ l) s t :=
      (h.mono le_rfl hst.2.2.le).places_append h2
    let p := S'.place E'.2 hst
    have hp : ∀ x ∈ p.zeros, x ∈ S.region ∧ S.time x ∈ Icc (a + r * s) (a + r * t) := fun x hx => by
      obtain ⟨h3, h4⟩ := Slab.time_mem_of_mem_zeros E'.2 hst hx
      refine ⟨((hS x).1 h3).1, ?_⟩
      rw [ht x h3]
      exact ⟨by nlinarith [h4.1], by nlinarith [h4.2]⟩
    have hpl : IsSeparated (p :: l) := List.pairwise_cons.2 ⟨hl'.disjoint hp, hl⟩
    have M : (S.place E.2 hst').IsMove p := by
      refine Place.isMove_of_eqOn S'.isOpen_region (fun g x hx => S'.smul_mem g hx)
        (fun x hx => ⟨((hS x).1 hx).1, hx⟩) (union_subset (fun x hx => ?_) fun x hx => hx.1)
        fun x hx => ?_
      · obtain ⟨h3, h4⟩ := Slab.time_mem_of_mem_zeros E.2 hst' hx
        exact (hS x).2 ⟨h3, by nlinarith [h4.1], by nlinarith [h4.2]⟩
      · have h3 : stepBetween (a + r * s) (a + r * t) (S.time x) = stepBetween s t (S'.time x) := by
          rw [stepBetween, stepBetween, ht x hx]
          congr 1
          rw [show a + r * S'.time x - (a + r * s) = r * (S'.time x - s) by ring,
            show a + r * t - (a + r * s) = r * (t - s) by ring, mul_div_mul_left _ _ hr.ne']
        show S.placeFun E.1 _ _ x = S'.placeFun E'.1 _ _ x
        rw [Slab.placeFun, Slab.placeFun, h3, hE x hx]
    calc n X (S.place E.2 hst :: (S.places (k + 1) w ++ l))
        = n X (S.place E.2 hst' :: (S.places (k + 1) w ++ l)) :=
          hn.place_eq hX E.2 _ _ hR hRs hR'
      _ = n X (p :: (S.places (k + 1) w ++ l)) := hn.move hX
          (List.pairwise_cons.2 ⟨hR'.disjoint fun _ => Slab.time_mem_of_mem_zeros E.2 hst', hR⟩)
          (List.pairwise_cons.2 ⟨hR'.disjoint hp, hR⟩) M
      _ = n X (S.places (k + 1) w ++ p :: l) := hn.perm hX
          (List.pairwise_cons.2 ⟨hR'.disjoint hp, hR⟩) List.perm_middle.symm
      _ = n X (S'.places (k + 1) w' ++ p :: l) := ih hpl (Slab.isFree_cons.2 ⟨fun x hx hxS hxt =>
          absurd hxt.1 (by nlinarith [(hp x hx).2.2]), h.mono h1.le le_rfl⟩)
          ((h'.mono h1.le le_rfl).cons_place (.inl h2))
      _ = n X (p :: (S'.places (k + 1) w' ++ l)) := hn.perm hX
          (Slab.isSeparated_places hpl ((h'.mono h1.le le_rfl).cons_place (.inl h2)))
          List.perm_middle

/-- **Holes are shifted**: a change of the time which is affine at first replaces the holes. -/
theorem HoledCylinder.replaces_of_timeChange {C : HoledCylinder} [CompactSpace C]
    (hn : IsInvariant n) (hC : (C.region : Set (ℝ × C)) = Ioo (-1 : ℝ) 1 ×ˢ univ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    (hφ0 : ∀ t ≤ -(1 / 2), φ t = -(3 / 4) + c * (t + 1 / 2)) (hφ1 : φ 1 ≤ 1) {F F' : ℝ × C → ℂ}
    (hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F' C.region)
    (h' : (C.withHole F' hF').IsClear)
    (hFF : IsSquareTimes {p | p ∈ C.region ∧ F' p ≠ 0} F' fun p => F (φ p.1, p.2)) :
    C.Replaces n F F' := by
  intro hF h v hv hv1 X j hj l hX hl hlj
  have hmono := strictMono_of_deriv_pos hφ'
  have hα : φ (-1) = -(3 / 4) - c / 2 := by
    rw [hφ0 _ (by norm_num)]
    ring
  have hβ : φ (-(1 / 2)) = -(3 / 4) := by
    rw [hφ0 _ le_rfl]
    ring
  obtain ⟨m, hm, hmb, hmr, hmv⟩ := exists_isPart_of_timeChange hφ hφ' hF hF' (fun p hp => by
    have h1 : p.1 ∈ Ioo (-1 : ℝ) 1 := (hC.subset hp).1
    exact hC.symm.subset ⟨⟨by linarith [hmono h1.1], (hmono h1.2).trans_le hφ1⟩, trivial⟩) hFF
  have hj' : (C.withHole F' hF').IsIn v X (j ∘ m) := hj.comp hm (hmv v hv hv1)
  have hlj' : ∀ p ∈ l, Disjoint p.zeros (range (j ∘ m)) := fun p hp =>
    (hlj p hp).mono_right (range_comp_subset_range m j)
  have hαβ : φ (-1) < φ (-(1 / 2)) := hmono (by norm_num)
  have h₃ : ∀ t ∈ Ioo (φ (-1)) (φ (-(1 / 2))), ∀ y, (t, y) ∈ (C.withHole F hF).part :=
    fun t ht y => h t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
  let S₃ := ((C.withHole F hF).slab hαβ h₃).map hj.isPart
  let E₃ : {E : C → ℂ // IsCircleMap E} → S₃.angles := fun E =>
    ⟨_, ((C.withHole F hF).isAngle_slab hαβ h₃ E.2).map hj.isPart⟩
  have ht₃ : ∀ x, S₃.time (j x) =
      (((C.withHole F hF).base x).1 - φ (-1)) / (φ (-(1 / 2)) - φ (-1)) :=
    fun x => hj.isPart.injective.extend_apply _ _ x
  refine ⟨hF', h', X, j ∘ m, hj', l, 1, hX, hl, hlj', one_ne_zero, fun w => ?_⟩
  have key₁ : number h n hj l w = n X (S₃.places 0 (w.map E₃) ++ l) := by
    have ht : ∀ x, (((C.withHole F hF).slab (neg_one_lt_zero (R := ℝ)) h).map
        hj.isPart).time (j x) = (((C.withHole F hF).base x).1 - -1) / (0 - -1) :=
      fun x => hj.isPart.injective.extend_apply _ _ x
    refine hn.places_eq_of_slab hX (a := φ (-1) + 1) (r := c / 2) (by linarith) (by linarith)
      (by linarith) (fun y => ⟨?_, ?_⟩) ?_ ?_ hl (fun p hp x hx hxS => ?_)
      fun p hp x hx hxS => ?_
    · rintro ⟨x, hx, rfl⟩
      have hx' : ((C.withHole F hF).base x).1 ∈ Ioo (φ (-1)) (φ (-(1 / 2))) := hx
      refine ⟨⟨x, ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, rfl⟩, ?_⟩
      rw [ht]
      norm_num
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxt⟩
      rw [ht] at hxt
      norm_num at hxt
      exact ⟨x, ⟨by linarith [hxt.1], by linarith [hxt.2]⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [ht, ht₃, hα, hβ]
      field_simp
      ring
    · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun E _ x _ => rfl))
    · exact (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
    · exact (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  have key₂ : number h' n hj' l w = n X (S₃.places 0 (w.map E₃) ++ l) := by
    have ht : ∀ x, (((C.withHole F' hF').slab (neg_one_lt_zero (R := ℝ)) h').map
        hj'.isPart).time (j (m x)) = (((C.withHole F' hF').base x).1 - -1) / (0 - -1) :=
      fun x => hj'.isPart.injective.extend_apply _ _ x
    have hz : ∀ z, ((C.withHole F hF).base z).1 ∈ Ioo (φ (-1)) (φ (-(1 / 2))) → ∃ x, m x = z ∧
        ((C.withHole F' hF').base x).1 ∈ Ioo (-1 : ℝ) (-(1 / 2)) := fun z hz => by
      obtain ⟨t, ht, htz⟩ := intermediate_value_Ioo (by norm_num) hφ.continuous.continuousOn hz
      obtain ⟨x, rfl⟩ := hmr (t, ((C.withHole F hF).base z).2)
        (h' t ⟨ht.1, by linarith [ht.2]⟩ _) z (Prod.ext htz.symm rfl)
      refine ⟨x, rfl, ?_⟩
      rw [hmb] at htz
      rwa [← hmono.injective htz]
    refine hn.places_eq_of_slab hX (a := 0) (r := 1 / 2) le_rfl (by norm_num) (by norm_num)
      (fun y => ⟨?_, ?_⟩) ?_ ?_ hl (fun p hp x hx hxS => ?_) fun p hp x hx hxS => ?_
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨x, rfl, hx'⟩ := hz _ hx
      refine ⟨⟨x, ⟨hx'.1, by linarith [hx'.2]⟩, rfl⟩, ?_⟩
      rw [ht]
      norm_num
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxt⟩
      rw [Function.comp_apply, ht] at hxt
      norm_num at hxt
      have hx' : ((C.withHole F' hF').base x).1 ∈ Ioo (-1 : ℝ) 0 := hx
      have h1 : φ ((C.withHole F' hF').base x).1 ∈ Ioo (φ (-1)) (φ (-(1 / 2))) :=
        ⟨hmono hx'.1, hmono (by linarith [hxt.2])⟩
      exact ⟨m x, (congrArg (fun p : ℝ × C => p.1 ∈ Ioo (φ (-1)) (φ (-(1 / 2))))
        (hmb x)).mpr h1, rfl⟩
    · rintro _ ⟨_, hx, rfl⟩
      obtain ⟨x, rfl, hx'⟩ := hz _ hx
      rw [ht, ht₃, hα, hβ, hmb, hφ0 _ hx'.2.le]
      field_simp
      ring
    · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun E _ => ?_))
      rintro _ ⟨_, hx, rfl⟩
      obtain ⟨x, rfl, -⟩ := hz _ hx
      refine (hj'.isPart.injective.extend_apply (fun x => E.1 ((C.withHole F' hF').base x).2) 0
        x).trans (Eq.trans ?_ (hj.isPart.injective.extend_apply
          (fun x => E.1 ((C.withHole F hF).base x).2) 0 (m x)).symm)
      rw [hmb]
    · exact (disjoint_left.1 (hlj' p hp) hx (image_subset_range _ _ hxS)).elim
    · exact (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  rw [key₁, key₂, one_mul]

/-- The functions of two lists of holes whose times are mapped to each other. -/
theorem isSquareTimes_timeChange {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ' : StrictMono φ) {L L' : List (ℝ × (N → ℂ))}
    (h : List.Forall₂ (fun h h' => h.2 = h'.2 ∧ φ h.1 = h'.1) L' L)
    (hL : ∀ h ∈ L', IsCircleMap h.2) {U : Set (ℝ × N)} (hU : ∀ p ∈ U, stackHole L' p ≠ 0) :
    IsSquareTimes U (stackHole L') fun p => stackHole L (φ p.1, p.2) := by
  induction h with
  | nil => exact ⟨fun _ => 1, continuousOn_const, fun p _ => ⟨one_ne_zero, by simp [stackHole]⟩⟩
  | @cons k' k L' L hk h ih =>
    obtain ⟨hk', hL'⟩ := List.forall_mem_cons.1 hL
    have hU' : ∀ p ∈ U, (1 - (p.1 - k'.1) : ℂ) - (1 + (p.1 - k'.1)) * k'.2 p.2 ≠ 0 ∧
        stackHole L' p ≠ 0 := fun p hp => mul_ne_zero_iff.1 (hU p hp)
    let τ : ℝ × (ℝ × N) → ℝ := fun q =>
      (1 - q.1) * (q.2.1 - k'.1) + q.1 * (φ q.2.1 - φ k'.1)
    have hτ : Continuous τ := by fun_prop
    have h1 := IsSquareTimes.of_homotopy (U := U)
      (K := fun q => (1 - (τ q - 0) : ℂ) - (1 + (τ q - 0)) * k'.2 q.2.2)
      (Continuous.continuousOn ?_) fun t ht p hp h0 => ?_
    · refine IsSquareTimes.mul ?_ (ih hL' fun p hp => (hU' p hp).2)
      convert h1 using 2 with p p
      · simp [τ]
      · simp [τ, hk.1, hk.2]
    · have h2 := hk'.contMDiff.continuous
      fun_prop
    · have h2 : τ (t, p) = 0 :=
        eq_of_hole_eq_zero (c := 0) (hk'.norm_eq_one _) (by exact_mod_cast h0)
      have h3 : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - t) * x + t * y := fun hx hy =>
        (convex_Ioi (0 : ℝ)) hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      have h4 : p.1 = k'.1 := by
        rcases lt_trichotomy p.1 k'.1 with h4 | h4 | h4
        · linarith [h3 (sub_pos.2 h4) (sub_pos.2 (hφ' h4)), show _ = (0 : ℝ) from h2]
        · exact h4
        · exact absurd h2 (h3 (sub_pos.2 h4) (sub_pos.2 (hφ' h4))).ne'
      refine (hU' p hp).1 ?_
      rw [h2] at h0
      rw [h4]
      simpa using h0

/-- **Only the order of the holes matters**, not their times. -/
theorem IsStack.isReplaceable_of_map_snd {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {a b : N → ℂ} {L L' : List (ℝ × (N → ℂ))} {n : Counting} (hn : IsInvariant n)
    (H : IsStack a b L) (H' : IsStack a b L') (h : L.map Prod.snd = L'.map Prod.snd)
    (hL : L.Pairwise fun h h' => h.1 < h'.1) (hL' : L'.Pairwise fun h h' => h.1 < h'.1) :
    H.IsReplaceable n H' := by
  refine H.isReplaceable_of_replaces H' fun {f} hf => ?_
  have h1 : List.Forall₂ (fun h h' => h.2 = h'.2) L' L := by
    rw [← List.forall₂_map_right_iff (f := Prod.snd), ← List.forall₂_map_left_iff (f := Prod.snd),
      h, List.forall₂_same]
    exact fun _ _ => rfl
  obtain ⟨c₀, hc₀, hc⟩ := exists_timeChange h1 (u := -(1 / 2)) (v := -(3 / 4)) (by norm_num)
    (by norm_num) hL' hL (fun k hk => ⟨by linarith [(H'.hole k hk).1.1], (H'.hole k hk).1.2⟩)
    fun k hk => ⟨by linarith [(H.hole k hk).1.1], (H.hole k hk).1.2⟩
  obtain ⟨φ, hφ, hφ', hφ0, hφ1, hφL⟩ := hc (min (c₀ / 2) (1 / 2)) (by positivity)
    ((min_le_left _ _).trans_lt (by linarith))
  exact HoledCylinder.replaces_of_timeChange hn rfl hφ hφ' (by positivity) (min_le_right (c₀ / 2) _)
    (fun t ht => (hφ0 t ht).trans (by rw [sub_neg_eq_add])) hφ1 (H'.cylinder hf).contMDiffOn_hole
    (fun t ht y => H'.mem_part hf ht y) (isSquareTimes_timeChange hφ.continuous
      (strictMono_of_deriv_pos hφ') hφL (fun k hk => (H'.hole k hk).2) fun p hp => hp.2)

end FurtherProofs.PropertyP
