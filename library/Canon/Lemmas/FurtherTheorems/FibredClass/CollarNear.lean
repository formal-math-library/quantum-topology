/-
Extending a small isotopy of the boundary of a collared space.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.StableMappingClass.BirmanCraggs.ExtendByIdentity
import Canon.Lemmas.TopologicalFour.Skyscraper.Pattern.MappingTorus
import Mathlib.Topology.UnitInterval

/-!
# Small isotopies along a collar

A homeomorphism of a compact space with a collar is moved, by an isotopy as small as wanted, to one
that is a product near the boundary, whenever its restriction to the boundary is moved by a small
isotopy.

Route: Alexander's trick; a second collar is attached, carries the isotopy of the boundary, and is
pushed into the space.

## Main results

* `FurtherTheorems.FibredClass.exists_isotopy_collar_near`
-/

open Set Filter Function Topology Manifold unitInterval
open StableMappingClass.BirmanCraggs (extendFun)

namespace FurtherTheorems.FibredClass

variable {B W : Type*} [TopologicalSpace B] [CompactSpace B]

/-- A collared space is pushed into itself along the collar, off the part of depth below `u`. -/
theorem exists_collarPushIn [TopologicalSpace W] [T2Space W] {c : EuclideanHalfSpace 1 × B → W}
    (hc : IsOpenEmbedding c) :
    ∃ J : C(I × W, W), (∀ x, J (0, x) = x) ∧ (∀ u, Injective fun x => J (u, x)) ∧
      (∀ (u : I) x z (r : ℝ), 0 ≤ r → r ≤ u →
        (J (u, x) = c (halfLineMk r, z) ↔ r = u ∧ x = c (halfLineMk 0, z))) ∧
      ∀ (u : I) y,
        (∃ x, J (u, x) = y) ∨ ∃ (r : ℝ) (z : B), 0 ≤ r ∧ r ≤ u ∧ c (halfLineMk r, z) = y := by
  let e : Icc (0 : ℝ) 3 × B → W := fun p => c (halfLineMk p.1, p.2)
  have heq : ∀ {r r' : ℝ} {z z' : B}, 0 ≤ r → 0 ≤ r' →
      (c (halfLineMk r, z) = c (halfLineMk r', z') ↔ r = r' ∧ z = z') := fun hr hr' => by
    rw [hc.injective.eq_iff, Prod.mk.injEq]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => h ▸ rfl⟩
    rw [← halfLineCoord_mk_of_nonneg hr, h, halfLineCoord_mk_of_nonneg hr']
  have hec : Continuous e := hc.continuous.comp ((continuous_halfLineMk.comp
    (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hei : Injective e := fun p q h => by
    obtain ⟨h1, h2⟩ := (heq p.1.2.1 q.1.2.1).1 h
    exact Prod.ext (Subtype.ext h1) h2
  have he : IsEmbedding e := (hec.isClosedEmbedding hei).isEmbedding
  let F : I → Icc (0 : ℝ) 3 × B → Icc (0 : ℝ) 3 × B := fun u p =>
    (⟨max p.1 (u + 2 / 3 * p.1), le_max_of_le_left p.1.2.1,
      max_le p.1.2.2 (by linarith [p.1.2.2, u.2.2])⟩, p.2)
  have hF : Continuous fun p : I × Icc (0 : ℝ) 3 × B => F p.1 p.2 := by fun_prop
  have hopen : IsOpen (e '' {p | (p.1 : ℝ) = 3}ᶜ) := by
    have : e '' {p | (p.1 : ℝ) = 3}ᶜ = c '' {p | halfLineCoord p.1 < 3} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨_, ?_, rfl⟩
        show halfLineCoord (halfLineMk p.1) < 3
        rw [halfLineCoord_mk_of_nonneg p.1.2.1]
        exact lt_of_le_of_ne p.1.2.2 hp
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(⟨halfLineCoord p.1, halfLineCoord_nonneg _, le_of_lt hp⟩, p.2), ne_of_lt hp,
          congrArg (fun r => c (r, p.2)) (halfLineMk_coord p.1)⟩
    rw [this]
    exact hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hfix : ∀ u, ∀ p ∈ {p : Icc (0 : ℝ) 3 × B | (p.1 : ℝ) = 3}, F u p = p := fun u p hp =>
    Prod.ext (Subtype.ext (max_eq_left (by rw [show (p.1 : ℝ) = 3 from hp]; linarith [u.2.2]))) rfl
  have hJe : ∀ u p, extendFun e (F u) (e p) = e (F u p) := fun u =>
    StableMappingClass.BirmanCraggs.extendFun_apply hei (F u)
  have hJ : ∀ u {x}, x ∉ range e → extendFun e (F u) x = x := fun u =>
    StableMappingClass.BirmanCraggs.extendFun_of_notMem (F u)
  refine ⟨⟨_, StableMappingClass.BirmanCraggs.continuous_extendFun he hopen hF hfix⟩, fun x => ?_,
    fun u x y h => ?_, fun u x z r hr hru => ?_, fun u y => ?_⟩
  · by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      exact (hJe 0 p).trans (congrArg e (Prod.ext (Subtype.ext (max_eq_left (by
        rw [Icc.coe_zero]; linarith [p.1.2.1]))) rfl))
    · exact hJ 0 hx
  · replace h : extendFun e (F u) x = extendFun e (F u) y := h
    by_cases hx : x ∈ range e <;> by_cases hy : y ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      rw [hJe, hJe, hei.eq_iff, Prod.ext_iff, Subtype.ext_iff] at h
      have hm : StrictMono fun r : ℝ => max r (u + 2 / 3 * r) := fun r s hrs =>
        max_lt_max hrs (by linarith)
      exact congrArg e (Prod.ext (Subtype.ext (hm.injective h.1)) h.2)
    · obtain ⟨p, rfl⟩ := hx
      rw [hJe, hJ u hy] at h
      exact absurd ⟨_, h⟩ hy
    · obtain ⟨q, rfl⟩ := hy
      rw [hJe, hJ u hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [hJ u hx, hJ u hy] at h
  · have hr3 : ∀ {s : ℝ}, 0 ≤ s → s ≤ u → c (halfLineMk s, z) ∈ range e := fun hs hsu =>
      ⟨(⟨_, hs, by linarith [u.2.2]⟩, z), rfl⟩
    show extendFun e (F u) x = _ ↔ _
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hJe]
      refine (heq (le_max_of_le_left p.1.2.1) hr).trans ?_
      rw [heq p.1.2.1 le_rfl]
      constructor
      · rintro ⟨rfl, h2⟩
        have h0 : (p.1 : ℝ) = 0 := by
          linarith [p.1.2.1, le_max_right (p.1 : ℝ) (u + 2 / 3 * p.1)]
        refine ⟨?_, h0, h2⟩
        rw [h0, mul_zero, add_zero, max_eq_right u.2.1]
      · rintro ⟨rfl, h0, h2⟩
        refine ⟨?_, h2⟩
        rw [h0, mul_zero, add_zero, max_eq_right u.2.1]
    · rw [hJ u hx]
      exact ⟨fun h => absurd (h ▸ hr3 hr hru) hx, fun h => absurd (h.2 ▸ hr3 le_rfl u.2.1) hx⟩
  · by_cases hy : y ∈ range e
    · obtain ⟨p, rfl⟩ := hy
      rcases le_or_gt (p.1 : ℝ) u with h | h
      · exact .inr ⟨p.1, p.2, p.1.2.1, h, rfl⟩
      · refine .inl ⟨e (⟨min p.1 (3 / 2 * (p.1 - u)), le_min p.1.2.1 (by linarith),
          min_le_of_left_le p.1.2.2⟩, p.2),
          (hJe u _).trans (congrArg e (Prod.ext (Subtype.ext ?_) rfl))⟩
        show max (min (p.1 : ℝ) (3 / 2 * (p.1 - u)))
          (u + 2 / 3 * min (p.1 : ℝ) (3 / 2 * (p.1 - u))) = p.1
        rcases le_total (p.1 : ℝ) (3 / 2 * (p.1 - u)) with h' | h'
        · rw [min_eq_left h', max_eq_left (by linarith)]
        · rw [min_eq_right h', max_eq_right (by linarith)]
          ring
    · exact .inl ⟨y, hJ u hy⟩

/-- **Pushing a homeomorphism into a product near the boundary.**  A small isotopy of the bottom of
a collar extends to a small isotopy of the collared space. -/
theorem exists_isotopy_collar_near [MetricSpace W] [CompactSpace W]
    {c : EuclideanHalfSpace 1 × B → W} (hc : IsOpenEmbedding c) (b : W ≃ₜ W) {G : C(I × B, B)}
    (hG : ∀ s, Bijective fun z => G (s, z))
    (hG0 : ∀ z, b (c (halfLineMk 0, z)) = c (halfLineMk 0, G (0, z))) {ε : ℝ} (hε : 0 < ε)
    (hGε : ∀ s z, dist (c (halfLineMk 0, G (s, z))) (b (c (halfLineMk 0, z))) < ε) :
    ∃ s₀ > 0, ∃ F : C(I × W, W), (∀ s, Bijective fun x => F (s, x)) ∧ (∀ x, F (0, x) = b x) ∧
      (∀ s x, dist (F (s, x)) (b x) < ε) ∧
      ∀ r z, halfLineCoord r < s₀ → F (1, c (r, z)) = c (r, G (1, z)) := by
  obtain ⟨J, hJ0, hJi, hJc, hJs⟩ := exists_collarPushIn hc
  have hcc : Continuous fun p : ℝ × B => c (halfLineMk p.1, p.2) := hc.continuous.comp
    ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
  -- the depth to which the motion reaches
  obtain ⟨s₀, hs₀, hs₁⟩ : ∃ s₀ : I, 0 < s₀ ∧ ∀ u : I, u ≤ s₀ →
      (∀ x, dist (J (u, b x)) (b (J (u, x))) < ε) ∧
      ∀ q : I × B, dist (c (halfLineMk u, G q)) (b (c (halfLineMk u, q.2))) < ε := by
    have h1 : ∀ᶠ u in 𝓝 (0 : I), ∀ x : W, dist (J (u, b x)) (b (J (u, x))) < ε := by
      simpa using isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : I))
        (P := fun u (x : W) => dist (J (u, b x)) (b (J (u, x))) < ε) fun x _ =>
          ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) continuousAt_const
            (by simpa [hJ0])
    have h2 : ∀ᶠ u in 𝓝 (0 : I), ∀ q : I × B,
        dist (c (halfLineMk u.1, G q)) (b (c (halfLineMk u.1, q.2))) < ε := by
      simpa using isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : I))
        (P := fun u (q : I × B) => dist (c (halfLineMk u.1, G q)) (b (c (halfLineMk u.1, q.2))) < ε)
        fun q _ => ContinuousAt.eventually_lt
          ((hcc.comp (f := fun p : I × I × B => ((p.1 : ℝ), G p.2)) (by fun_prop)).dist
            (b.continuous.comp (hcc.comp (f := fun p : I × I × B => ((p.1 : ℝ), p.2.2))
              (by fun_prop)))).continuousAt continuousAt_const (hGε q.1 q.2)
    obtain ⟨s₀, hs₀, h⟩ := nhds_bot_basis_Iic.eventually_iff.1 (h1.and h2)
    exact ⟨s₀, hs₀, fun u hu => h hu⟩
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  -- the time of the motion of the bottom that is used at a depth
  let g : I × I → I := fun p => ⟨min p.1 (2 * (p.1 * (1 - p.2))), le_min p.1.2.1
    (mul_nonneg zero_le_two (mul_nonneg p.1.2.1 (sub_nonneg.2 p.2.2.2))), min_le_of_left_le p.1.2.2⟩
  have hgc : Continuous g := by fun_prop
  -- the space with a second collar attached, pushed into itself
  let K : C(W, W) → C(I × B, B) → (I × W) ⊕ (I × I × B) → I × W := fun f H =>
    Sum.elim (fun p => (p.1, J (s₀ * p.1, f p.2)))
      fun p => (p.1, c (halfLineMk (s₀ * (p.1 * p.2.1) : I), H (g (p.1, p.2.1), p.2.2)))
  have hKc : ∀ f H, Continuous (K f H) := fun f H => continuous_sumElim.2
    ⟨by fun_prop, continuous_fst.prodMk (hcc.comp
      (f := fun p : I × I × B => (((s₀ * (p.1 * p.2.1) : I) : ℝ), H (g (p.1, p.2.1), p.2.2)))
      (by fun_prop))⟩
  have hKs : ∀ (f : C(W, W)) (H : C(I × B, B)), Surjective f → (∀ s, Surjective fun z => H (s, z)) →
      Surjective (K f H) := fun f H hf hH => by
    rintro ⟨t, y⟩
    rcases hJs (s₀ * t) y with ⟨x, rfl⟩ | ⟨r, z, hr, hrt, rfl⟩
    · obtain ⟨x, rfl⟩ := hf x
      exact ⟨.inl (t, x), rfl⟩
    · obtain ⟨v, rfl⟩ : ∃ v : I, ((s₀ * (t * v) : I) : ℝ) = r := by
        replace hrt : r ≤ s₀ * t := hrt
        rcases t.2.1.eq_or_lt with ht | ht
        · rw [← ht, mul_zero] at hrt
          exact ⟨0, by simpa using hr.antisymm hrt⟩
        · have h0 : (0 : ℝ) < s₀ * t := mul_pos hs₀ ht
          refine ⟨⟨r / (s₀ * t), div_nonneg hr h0.le, (div_le_one h0).2 hrt⟩, ?_⟩
          rw [Icc.coe_mul, Icc.coe_mul, ← mul_assoc]
          exact mul_div_cancel₀ r h0.ne'
      obtain ⟨w, rfl⟩ := hH (g (t, v)) z
      exact ⟨.inr (t, v, w), rfl⟩
  have hmix : ∀ (f : C(W, W)) (H : C(I × B, B)) p q, K f H (.inl p) = K f H (.inr q) ↔
      p.1 = q.1 ∧ q.1 * q.2.1 = q.1 ∧ f p.2 = c (halfLineMk 0, H (g (q.1, q.2.1), q.2.2)) := by
    rintro f H ⟨t, x⟩ ⟨t', v, z⟩
    refine Prod.mk_inj.trans (and_congr_right ?_)
    rintro rfl
    refine (hJc _ _ _ _ (s₀ * (t * v) : I).2.1 ?_).trans (and_congr_left fun _ => ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right t.2.1 v.2.2) s₀.2.1
    · show (s₀ : ℝ) * (t * v) = s₀ * t ↔ t * v = t
      rw [mul_right_inj' hs₀'.ne', Subtype.ext_iff]
      rfl
  have hg0 : ∀ t v : I, t * v = t → g (t, v) = 0 := fun t v h => Subtype.ext <| by
    have : (t : ℝ) * v = t := congrArg Subtype.val h
    show min (t : ℝ) (2 * (t * (1 - v))) = 0
    rw [mul_sub, this, mul_one, sub_self, mul_zero, min_eq_right t.2.1]
  have hbG : ∀ p q, K (.id W) .snd (.inl p) = K (.id W) .snd (.inr q) ↔
      K b G (.inl p) = K b G (.inr q) := fun p q => by
    rw [hmix, hmix]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    rw [hg0 _ _ h, ContinuousMap.coe_coe, ← hG0, b.injective.eq_iff]
    rfl
  have hK : ∀ p q, K (.id W) .snd p = K (.id W) .snd q ↔ K b G p = K b G q := by
    rintro (⟨t, x⟩ | ⟨t, v, z⟩) (⟨t', x'⟩ | ⟨t', v', z'⟩)
    · refine Prod.mk_inj.trans ((and_congr_right ?_).trans Prod.mk_inj.symm)
      rintro rfl
      exact (hJi _).eq_iff.trans (b.injective.eq_iff.symm.trans (hJi _).eq_iff.symm)
    · exact hbG _ _
    · rw [eq_comm, hbG, eq_comm]
    · refine Prod.mk_inj.trans ((and_congr_right ?_).trans Prod.mk_inj.symm)
      rintro rfl
      rw [hc.injective.eq_iff, hc.injective.eq_iff, Prod.mk_inj, Prod.mk_inj]
      refine and_congr_right fun h => ?_
      have hv : g (t, v) = g (t, v') := Subtype.ext <| by
        have h1 := congrArg halfLineCoord h
        rw [halfLineCoord_mk_of_nonneg (s₀ * (t * v) : I).2.1,
          halfLineCoord_mk_of_nonneg (s₀ * (t * v') : I).2.1] at h1
        have h2 : (t : ℝ) * v = t * v' := mul_left_cancel₀ hs₀'.ne' h1
        show min (t : ℝ) (2 * (t * (1 - v))) = min (t : ℝ) (2 * (t * (1 - v')))
        rw [mul_one_sub, mul_one_sub, h2]
      rw [hv]
      exact (hG _).1.eq_iff.symm
  obtain ⟨e, he⟩ := TopologicalFour.Skyscraper.exists_homeomorph_of_fibres_eq (hKc _ _) (hKc _ _)
    (hKs (.id W) .snd surjective_id fun _ z => ⟨z, rfl⟩) (hKs b G b.surjective fun s => (hG s).2) hK
  have hsur := hKs (.id W) .snd surjective_id fun _ z => ⟨z, rfl⟩
  have he1 : ∀ p, (e p).1 = p.1 := fun p => by
    obtain ⟨q, rfl⟩ := hsur p
    rw [he]
    cases q <;> rfl
  refine ⟨s₀ / 2, half_pos hs₀, ⟨fun p => (e p).2, by fun_prop⟩, fun s => ?_, fun x => ?_,
    fun s x => ?_, fun r z hr => ?_⟩
  · refine ⟨fun x y h => (Prod.ext_iff.1 (e.injective (a₁ := (s, x)) (a₂ := (s, y))
      (Prod.ext ((he1 _).trans (he1 (s, y)).symm) h))).2, fun y => ?_⟩
    obtain ⟨⟨s', x⟩, h⟩ := e.surjective (s, y)
    obtain rfl : s' = s := (he1 _).symm.trans (congrArg Prod.fst h)
    exact ⟨x, congrArg Prod.snd h⟩
  · have h := he (.inl (0, x))
    simp only [K, Sum.elim_inl, mul_zero, hJ0] at h
    exact congrArg Prod.snd h
  · obtain ⟨q, hq⟩ := hsur (s, x)
    show dist (e (s, x)).2 (b x) < ε
    rw [← hq, he, show x = (K (.id W) .snd q).2 by rw [hq]]
    rcases q with ⟨t, x⟩ | ⟨t, v, z⟩
    · exact (hs₁ (s₀ * t) (mul_le_of_le_one_right' t.2.2)).1 x
    · exact (hs₁ (s₀ * (t * v)) (mul_le_of_le_one_right' (t * v).2.2)).2 (g (t, v), z)
  · have hr0 := halfLineCoord_nonneg r
    let v : I := ⟨halfLineCoord r / s₀, by positivity, (div_le_one hs₀').2 (by linarith)⟩
    have h := he (.inr (1, v, z))
    have hg1 : g (1, v) = 1 := Subtype.ext <| min_eq_left <| by
      have : halfLineCoord r / s₀ < 1 / 2 := by rw [div_lt_iff₀ hs₀']; linarith
      show (1 : ℝ) ≤ 2 * (1 * (1 - halfLineCoord r / s₀))
      linarith
    simp only [K, v, Sum.elim_inr, hg1, one_mul, Icc.coe_mul, Icc.coe_one,
      mul_div_cancel₀ _ hs₀'.ne', halfLineMk_coord] at h
    exact congrArg Prod.snd h

end FurtherTheorems.FibredClass
