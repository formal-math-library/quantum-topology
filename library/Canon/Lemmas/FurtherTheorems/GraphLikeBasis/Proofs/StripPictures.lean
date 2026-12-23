/-
Flat pictures along webs between cables of any two numbers of strands of one parity.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.CapPictures

/-!
# Pictures along webs

Flat pictures are made along closed curves, so between cables of even numbers of strands.  For two
odd numbers a strand is put beside the others, the picture of the larger cables is made, and the
rectangle of the last strand is taken away again.  What is left is spread over the interval, at
every level by its own factor.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.fibreScale`: scaling every level by its own factor.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_flatPicture_left`: the picture without its last strand.
* `FurtherTheorems.GraphLikeBasis.exists_flatPicture`: the picture along a web.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open GilmerMasbaum FurtherNotions.PointAction

namespace FurtherTheorems.GraphLikeBasis

/-! ### Scaling the levels -/

/-- Every level is scaled about the left end of the interval by its own factor. -/
def fibreScale (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (3 / 2 + f p.2 * (p.1 - 3 / 2), p.2)

variable {f : ℝ → ℝ} {m n : ℕ}

/-- At a level with the factor of a cable the scaling spreads its strands. -/
theorem fibreScale_eq_spread {c : ℕ} {p : ℝ × ℝ} (h : f p.2 = (c + 1) / c) :
    fibreScale f p = spread c p := by
  rw [fibreScale, h, spread]

/-- Scaling by the inverse factors undoes the scaling. -/
theorem fibreScale_inv (hf : ∀ y, f y ≠ 0) (p : ℝ × ℝ) :
    fibreScale (fun y => (f y)⁻¹) (fibreScale f p) = p := by
  refine Prod.ext ?_ rfl
  show 3 / 2 + (f p.2)⁻¹ * (3 / 2 + f p.2 * (p.1 - 3 / 2) - 3 / 2) = p.1
  rw [add_sub_cancel_left, inv_mul_cancel_left₀ (hf _)]
  ring

/-- Scaling is a bijection of the plane. -/
theorem fibreScale_bijective (hf : ∀ y, f y ≠ 0) : Bijective (fibreScale f) :=
  ⟨fun p q h => by rw [← fibreScale_inv hf p, h, fibreScale_inv hf],
    fun p => ⟨fibreScale (fun y => (f y)⁻¹) p, by
      simpa using fibreScale_inv (f := fun y => (f y)⁻¹) (fun y => inv_ne_zero (hf y)) p⟩⟩

/-- Scaling is smooth. -/
theorem contDiff_fibreScale (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fibreScale f) :=
  (contDiff_const.add ((hf.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))).prodMk
    contDiff_snd

/-- Scaling is an immersion. -/
theorem injective_fderiv_fibreScale (hf : ContDiff ℝ ∞ f) (h0 : ∀ y, f y ≠ 0) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (fibreScale f) p) := by
  have hfi : ContDiff ℝ ∞ fun y => (f y)⁻¹ := hf.inv h0
  have hd := (contDiff_fibreScale hf).differentiable (by simp) p
  have hdi := (contDiff_fibreScale hfi).differentiable (by simp) (fibreScale f p)
  have e : fibreScale (fun y => (f y)⁻¹) ∘ fibreScale f = id := funext (fibreScale_inv h0)
  have hc := fderiv_comp p hdi hd
  rw [e, fderiv_id] at hc
  intro v w h
  have h' := congrArg (fderiv ℝ (fibreScale fun y => (f y)⁻¹) (fibreScale f p)) h
  have hv := fun v => congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A v) hc
  exact (hv v).trans (h'.trans (hv w).symm)

/-! ### A picture without its last strand -/

/-- The strands of the smaller cables among those of the larger. -/
def leftEnd (m n : ℕ) : Fin (m + n) → Fin (m + 1 + (n + 1)) :=
  Fin.append (fun r => Fin.castAdd (n + 1) r.castSucc) fun r => Fin.natAdd (m + 1) r.castSucc

section Left

variable (hlow : ∀ y ≤ -22, f y = (m + 1) / m) (hhigh : ∀ y, 22 ≤ y → f y = (n + 1) / n)
include hlow hhigh

/-- Scaling takes the first ends of the larger picture to the ends of the smaller one. -/
theorem fibreScale_pictureEnd (x : Fin (m + n)) (t : ℝ) :
    fibreScale f (pictureEnd (m + 1) (n + 1) (leftEnd m n x) t) = pictureEnd m n x t := by
  refine Fin.addCases (fun r => ?_) (fun r => ?_) x
  · simp only [leftEnd, pictureEnd, Fin.append_left]
    rw [fibreScale_eq_spread (hlow _ (by norm_num)), spread_strandPlace]
  · simp only [leftEnd, pictureEnd, Fin.append_right]
    rw [fibreScale_eq_spread (hhigh _ (by norm_num)), spread_strandPlace]

variable (hm : m ≠ 0) (hn : n ≠ 0)
include hm hn

/-- The strands left of the end of the interval are those of the smaller cables. -/
theorem fst_fibreScale_pictureEnd_lt_iff (x : Fin (m + 1 + (n + 1))) :
    (fibreScale f (pictureEnd (m + 1) (n + 1) x 0)).1 < 9 / 2 ↔ x ∈ range (leftEnd m n) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hl : ∀ r : Fin m, leftEnd m n (Fin.castAdd n r) = Fin.castAdd (n + 1) r.castSucc := fun r =>
    Fin.append_left _ _ r
  have hr : ∀ r : Fin n, leftEnd m n (Fin.natAdd m r) = Fin.natAdd (m + 1) r.castSucc := fun r =>
    Fin.append_right _ _ r
  constructor
  · refine Fin.addCases (fun r h => ?_) (fun r h => ?_) x
    · simp only [pictureEnd, Fin.append_left] at h
      rw [fibreScale_eq_spread (hlow _ (by norm_num)), fst_spread_lt_iff hm] at h
      obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 ((strandPlace_lt_lastGap_iff r h0).1.1 h)
      exact ⟨_, hl r⟩
    · simp only [pictureEnd, Fin.append_right, neg_zero] at h
      rw [fibreScale_eq_spread (hhigh _ (by norm_num)), fst_spread_lt_iff hn] at h
      obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 ((strandPlace_lt_lastGap_iff r h0).1.1 h)
      exact ⟨_, hr r⟩
  · rintro ⟨x, rfl⟩
    rw [fibreScale_pictureEnd hlow hhigh]
    have h := fun {k : ℕ} (r : Fin k) => (abs_lt.1 ((strandPlace_spec k).2 r)).2
    refine Fin.addCases (fun r => ?_) (fun r => ?_) x
    · simp only [pictureEnd, Fin.append_left]
      linarith [h r]
    · simp only [pictureEnd, Fin.append_right, neg_zero]
      linarith [h r]

/-- **A picture without its last strand**: what a flat picture of cables of `m + 1` and `n + 1`
strands has left of the end of the interval, after scaling every level, is a flat picture of
cables of `m` and `n` strands, when nothing lies over the end. -/
theorem exists_flatPicture_left (hf : ContDiff ℝ ∞ f) (hpos : ∀ y, 0 < f y) {S : Set (ℝ × ℝ)}
    {N M : ℕ} {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ}
    (h : IsFlatPicture (m + 1) (n + 1) S b a)
    (hgap : ∀ p ∈ Skein.bandSet b ∪ Skein.arcSet a, (fibreScale f p).1 ≠ 9 / 2) :
    ∃ (N' M' : ℕ) (b' : Fin N' → ℝ × ℝ → ℝ × ℝ) (a' : Fin M' → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture m n (fibreScale f '' S ∩ {p | p.1 < 9 / 2}) b' a' ∧
        Skein.bandSet b' ∪ Skein.arcSet a' =
          fibreScale f '' (Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | p.1 < 9 / 2} := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hne : ∀ y, f y ≠ 0 := fun y => (hpos y).ne'
  have hG := contDiff_fibreScale hf
  set G := fibreScale f with hGdef
  obtain ⟨N', τ, hτ, hτr⟩ := exists_range_eq {i | (G (b i (0, 0))).1 < 9 / 2}
  obtain ⟨M', υ, hυ, hυr⟩ := exists_range_eq {j | (G (a j (0, 0))).1 < 9 / 2}
  have mb : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ Skein.bandSet b ∪ Skein.arcSet a := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have ma : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a j q ∈ Skein.bandSet b ∪ Skein.arcSet a :=
    fun j q hq => Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  -- a band is on one side of the end
  have hb : ∀ i s t, |t| ≤ 1 → ∀ s' t', |t'| ≤ 1 → (G (b i (s, t))).1 < 9 / 2 →
      (G (b i (s', t'))).1 < 9 / 2 := fun i s t ht s' t' ht' =>
    fst_lt_of_isPreconnected ((isPreconnected_univ.prod isPreconnected_Icc).image (G ∘ b i)
      (hG.continuous.comp (h.param.1.1 i).continuous).continuousOn)
      (by rintro _ ⟨q, hq, rfl⟩; exact hgap _ (mb i q.1 q.2 (abs_le.2 hq.2)))
      (mem_image_of_mem (G ∘ b i) ⟨mem_univ s, abs_le.1 ht⟩)
      (mem_image_of_mem (G ∘ b i) ⟨mem_univ s', abs_le.1 ht'⟩)
  have ha : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (G (a j q)).1 < 9 / 2 → (G (a j q')).1 < 9 / 2 := fun j q hq q' hq' =>
    fst_lt_of_isPreconnected ((isPreconnected_Icc.prod isPreconnected_Icc).image (G ∘ a j)
      (hG.continuous.comp_continuousOn (h.param.2.2.1 j).continuousOn))
      (by rintro _ ⟨q, hq, rfl⟩; exact hgap _ (ma j q hq))
      (mem_image_of_mem (G ∘ a j) hq) (mem_image_of_mem (G ∘ a j) hq')
  have q0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have q1 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hτ' : ∀ i, i ∈ range τ ↔ (G (b i (0, 0))).1 < 9 / 2 := fun i => by rw [hτr]; rfl
  have hυ' : ∀ j, j ∈ range υ ↔ (G (a j (0, 0))).1 < 9 / 2 := fun j => by rw [hυr]; rfl
  have hset : Skein.bandSet (fun i => b (τ i)) ∪ Skein.arcSet (fun j => a (υ j)) =
      (Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | (G p).1 < 9 / 2} := by
    ext p
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
      · exact ⟨mb _ s t ht, hb _ 0 0 (by simp) s t ht ((hτ' _).1 ⟨i, rfl⟩)⟩
      · exact ⟨ma _ (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩,
          ha _ _ q0 _ ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩ ((hυ' _).1 ⟨j, rfl⟩)⟩
    · rintro ⟨⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩, hp⟩
      · obtain ⟨i, rfl⟩ := (hτ' _).2 (hb _ s t ht 0 0 (by simp) hp)
        exact Or.inl ⟨i, s, t, ht, rfl⟩
      · obtain ⟨j, rfl⟩ := (hυ' _).2 (ha _ _ ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩ _ q0 hp)
        exact Or.inr ⟨j, s, t, hs0, hs1, ht, rfl⟩
  have hendl : ∀ x, (G (pictureEnd (m + 1) (n + 1) x 0)).1 < 9 / 2 ↔ x ∈ range (leftEnd m n) :=
    fst_fibreScale_pictureEnd_lt_iff hlow hhigh hm hn
  -- the part is a link with the framed points left of the end
  have hpart : Skein.IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) pictureRegion
      (fun x => pictureEnd (m + 1) (n + 1) (leftEnd m n x)) (fun i => b (τ i))
      fun j => a (υ j) := by
    obtain ⟨hbf, hbN, hsm, hder, hemb, hba, haN, hend, hall⟩ := h.param
    refine ⟨hbf.reindex hτ, fun i => hbN _, fun j => hsm _, fun j => hder _,
      fun j j' q hq q' hq' e => ?_, fun i j => hba _ _, fun j => haN _, fun j => ?_, fun x => ?_⟩
    · obtain ⟨e₁, e₂⟩ := hemb _ _ q hq q' hq' e
      exact ⟨hυ e₁, e₂⟩
    · obtain ⟨x, x', hx⟩ := hend (υ j)
      obtain ⟨e, e'⟩ := hx 0 h0
      rw [neg_zero] at e
      have hl := (hυ' _).1 ⟨j, rfl⟩
      obtain ⟨y, rfl⟩ := (hendl x).1 (e ▸ hl)
      obtain ⟨y', rfl⟩ := (hendl x').1 (e' ▸ ha _ _ q0 _ q1 hl)
      exact ⟨y, y', hx⟩
    · obtain ⟨j, hj⟩ := hall (leftEnd m n x)
      have hx := (hendl _).2 ⟨x, rfl⟩
      obtain ⟨j, rfl⟩ := (hυ' j).2 (hj.elim (fun e => e ▸ hx) fun e => ha _ _ q1 _ q0 (e ▸ hx))
      exact ⟨j, hj⟩
  have hreg : ∀ x ∈ Skein.bandSet b ∪ Skein.arcSet a, x ∈ pictureRegion := by
    rintro _ (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · exact interior_subset (h.param.2.1 i s t ht)
    · exact (h.param.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1
  have hmap : ∀ x ∈ Skein.bandSet (fun i => b (τ i)) ∪ Skein.arcSet (fun j => a (υ j)),
      G x ∈ pictureRegion ∧ (G x ∈ Skein.regionBoundary 𝓘(ℝ, ℝ × ℝ) pictureRegion ↔
        x ∈ Skein.regionBoundary 𝓘(ℝ, ℝ × ℝ) pictureRegion) := fun x hx =>
    ⟨hreg x (hset.le hx).1, by rw [mem_regionBoundary_pictureRegion,
      mem_regionBoundary_pictureRegion]; rfl⟩
  obtain ⟨b', hp, hval, hset'⟩ := hpart.exists_map_on (I' := 𝓘(ℝ, ℝ × ℝ)) (N' := pictureRegion)
    (ξ' := pictureEnd m n) (f := G) (K := univ) (subset_univ _) (by simp)
    hG.contMDiff.contMDiffOn
    (fun x _ => by
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_univ]
      exact injective_fderiv_fibreScale hf hne x)
    (fibreScale_bijective hne).1.injOn hmap fun x t _ => fibreScale_pictureEnd hlow hhigh x t
  have hset'' : Skein.bandSet b' ∪ Skein.arcSet (fun j q => G (a (υ j) q)) =
      G '' (Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | p.1 < 9 / 2} := by
    rw [← image_inter_preimage]
    exact hset'.trans (congrArg (G '' ·) hset)
  have hpre : ∀ {V : Set ℝ} {B : Set (ℝ × ℝ)}, G '' B ∩ {p | p.1 < 9 / 2} ∩ {p | p.2 ∈ V} =
      G '' (B ∩ {p | p.2 ∈ V}) ∩ {p | p.1 < 9 / 2} := fun {V B} => by
    rw [show B ∩ {p | p.2 ∈ V} = B ∩ G ⁻¹' {p | p.2 ∈ V} from rfl, image_inter_preimage,
      inter_right_comm]
  have hedge : ∀ {c : ℕ} {V : Set ℝ}, c ≠ 0 → (∀ y ∈ V, f y = (c + 1) / c) →
      G '' strandBands (c + 1) V ∩ {p | p.1 < 9 / 2} = strandBands c V := fun {c V} hc hV => by
    have e : G '' strandBands (c + 1) V = spread c '' strandBands (c + 1) V :=
      image_congr fun p hp => fibreScale_eq_spread (hV _ hp.1)
    rw [e, ← image_inter_preimage, show spread c ⁻¹' {p | p.1 < 9 / 2} = {p | p.1 < lastGap c} from
      ext fun p => fst_spread_lt_iff hc p, strandBands_inter_lastGap hc,
      image_preimage_eq _ (spread_bijective hc).2]
  refine ⟨N', M', b', fun j q => G (a (υ j) q), ⟨hp, ?_, ?_, ?_, ?_, ?_⟩, hset''⟩
  · rw [← h.core_eq]
    ext p
    constructor
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · rw [hval i s 0 (by simp)]
        exact ⟨⟨_, Or.inl ⟨_, s, rfl⟩, rfl⟩, hb _ 0 0 (by simp) s 0 (by simp) ((hτ' _).1 ⟨i, rfl⟩)⟩
      · exact ⟨⟨_, Or.inr ⟨_, s, hs, rfl⟩, rfl⟩, ha _ _ q0 _ ⟨hs, h0⟩ ((hυ' _).1 ⟨j, rfl⟩)⟩
    · rintro ⟨⟨_, ⟨i, s, rfl⟩ | ⟨j, s, hs, rfl⟩, rfl⟩, hp⟩
      · obtain ⟨i, rfl⟩ := (hτ' _).2 (hb _ s 0 (by simp) 0 0 (by simp) hp)
        exact Or.inl ⟨i, s, hval i s 0 (by simp)⟩
      · obtain ⟨j, rfl⟩ := (hυ' _).2 (ha _ _ ⟨hs, h0⟩ _ q0 hp)
        exact Or.inr ⟨j, s, hs, rfl⟩
  · rw [hset'']
    rintro _ ⟨⟨p, hp, rfl⟩, hl⟩
    have h₁ := (abs_lt.1 (h.over_interval p hp)).1
    have h₃ : 0 < f p.2 * (p.1 - 3 / 2) := mul_pos (hpos _) (by linarith)
    have h₄ : 3 / 2 < (G p).1 := lt_add_of_pos_right _ h₃
    have h₅ : (G p).1 < 9 / 2 := hl
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [hset'']
    refine (hpre (V := Iic (-23))).trans ?_
    rw [show (Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | p.2 ∈ Iic (-23)} = _ from h.below]
    exact hedge hm fun y hy => hlow y (by linarith [hy.2])
  · rw [hset'']
    refine (hpre (V := Ici 23)).trans ?_
    rw [show (Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | p.2 ∈ Ici 23} = _ from h.above]
    exact hedge hn fun y hy => hhigh y (by linarith [hy.1])
  · intro j e
    obtain ⟨σ, δ, hσ, hδ, hs⟩ := h.ends (υ j) e
    have hcomp : ∀ q, Skein.endGerm (fun q => G (a (υ j) q)) e q =
        G (Skein.endGerm (a (υ j)) e q) := fun q => by cases e <;> rfl
    have hlev : ∀ t ∈ Icc (-1 : ℝ) 1, |(Skein.endGerm (a (υ j)) e (0, t)).2| = 24 := fun t ht => by
      have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
      have hbd := fun q hq => (h.param.2.2.2.2.2.2.1 (υ j) q hq).2
      refine abs_eq (by norm_num) |>.2 (mem_regionBoundary_pictureRegion.1 ?_).symm
      cases e
      · exact (hbd (0, -t) ⟨by norm_num, ht'⟩).2 (Or.inl rfl)
      · exact (hbd (1 - 0, t) ⟨by norm_num, ht⟩).2 (Or.inr (sub_zero 1))
    refine ⟨σ, min δ 1, hσ, lt_min hδ one_pos, fun s hs' t ht => ?_⟩
    rw [hcomp, hcomp, hs s ⟨hs'.1, hs'.2.trans (min_le_left _ _)⟩ t ht]
    have hσs : |σ * s| ≤ 1 := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg hs'.1]
      exact hs'.2.trans (min_le_right _ _)
    obtain ⟨l₁, l₂⟩ := abs_le.1 hσs
    refine Prod.ext ?_ rfl
    set z := Skein.endGerm (a (υ j)) e (0, t)
    have e₁ : f (z.2 + σ * s) = f z.2 := by
      rcases (abs_eq (by norm_num)).1 (hlev t ht) with e | e <;> rw [e]
      · rw [hhigh _ (by linarith), hhigh _ (by norm_num)]
      · rw [hlow _ (by linarith), hlow _ (by norm_num)]
    simp [hGdef, fibreScale, e₁]

end Left

/-! ### Webs of graphs -/

/-- Graphs over the levels which are upright near both edges and meet nowhere make a web. -/
theorem hasWeb_graphs {a : ℕ} {ξ : Fin a → ℝ → ℝ} {lo hi : ℝ} (hξ : ∀ r, ContDiff ℝ ∞ (ξ r))
    (hinj : ∀ v ∈ Icc lo hi, Injective fun r => ξ r v) (hlh : lo < hi)
    (hlo : ∀ r, ∀ᶠ v in 𝓝 lo, ξ r v = ξ r lo) (hhi : ∀ r, ∀ᶠ v in 𝓝 hi, ξ r v = ξ r hi)
    (hfar : ∀ v ∈ Icc lo hi, |v| ≠ 24) :
    HasWeb (range fun r => ξ r lo) (range fun r => ξ r hi) lo hi
      {p | p.2 ∈ Icc lo hi ∧ ∃ r, p.1 = ξ r p.2} := by
  set lev : Fin a ⊕ Fin a → ℝ → ℝ := Sum.elim (fun _ t => lo + (hi - lo) * t)
    fun _ t => hi - (hi - lo) * t with hlev
  set str : Fin a ⊕ Fin a → Fin a := Sum.elim id id with hstr
  set ln : Fin a ⊕ Fin a → ℝ → ℝ × ℝ := fun z t => (ξ (str z) (lev z t), lev z t) with hln
  have hd : ∀ z t, HasDerivAt (lev z) (Sum.elim (fun _ => hi - lo) (fun _ => lo - hi) z) t := by
    rintro (r | r) t
    · exact ((hasDerivAt_id t).const_mul (hi - lo)).const_add lo |>.congr_deriv (mul_one _)
    · exact (((hasDerivAt_id t).const_mul (hi - lo)).const_sub hi).congr_deriv (by simp)
  have hd0 : ∀ z : Fin a ⊕ Fin a, Sum.elim (fun _ => hi - lo) (fun _ => lo - hi) z ≠ (0 : ℝ) := by
    rintro (r | r) <;> simp [sub_eq_zero, hlh.ne, hlh.ne']
  have hlevs : ∀ z, ContDiff ℝ ∞ (lev z) := by
    rintro (r | r)
    · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · exact contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hlns : ∀ z, ContDiff ℝ ∞ (ln z) := fun z => ((hξ _).comp (hlevs z)).prodMk (hlevs z)
  have hsnd : ∀ z t, (deriv (ln z) t).2 = Sum.elim (fun _ => hi - lo) (fun _ => lo - hi) z :=
    fun z t => ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hlns z).differentiable (by simp) t).hasDerivAt).unique (hd z t)
  have hslope : ∀ z, startSlope (ln z) = Sum.elim (fun _ => hi - lo) (fun _ => lo - hi) z :=
    fun z => (hd z 0).deriv
  have hmem : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, lev z t ∈ Icc lo hi := by
    rintro (r | r) t ⟨t0, t1⟩ <;>
      simp only [hlev, Sum.elim_inl, Sum.elim_inr, mem_Icc] <;> constructor <;> nlinarith
  have hswap : ∀ z t, lev z.swap t = lev z (1 - t) := by
    rintro (r | r) t <;> simp [hlev] <;> ring
  have hsw : ∀ z, str z.swap = str z := by rintro (r | r) <;> rfl
  refine ⟨Fin a ⊕ Fin a, inferInstance, ln, Sum.swap, id, ?_, ?_⟩
  swap
  · ext p
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, t, ht, rfl⟩
      exact ⟨hmem z t ht, str z, rfl⟩
    · rintro ⟨⟨h₁, h₂⟩, r, e⟩
      refine ⟨.inl r, (p.2 - lo) / (hi - lo),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      have hl : lev (.inl r) ((p.2 - lo) / (hi - lo)) = p.2 := by
        simp only [hlev, Sum.elim_inl]
        rw [mul_div_cancel₀ _ (by linarith : hi - lo ≠ 0)]
        ring
      exact Prod.ext (by rw [hln]; simp only [hl]; exact e.symm) hl
  have hinj' : ∀ z z' s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → ln z s = ln z' t →
      (z' = z ∧ t = s) ∨ (z' = z.swap ∧ t = 1 - s) := fun z z' s t hs ht e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have e₂ : lev z s = lev z' t := e₂
    have e₃ : str z = str z' := hinj _ (hmem z s hs) (by
      show ξ (str z) (lev z s) = ξ (str z') (lev z s)
      rw [show ξ (str z) (lev z s) = ξ (str z') (lev z' t) from e₁, e₂])
    rcases z with r | r <;> rcases z' with r' | r' <;>
      simp only [hlev, hstr, Sum.elim_inl, Sum.elim_inr, id] at e₂ e₃ <;> subst e₃
    · exact .inl ⟨rfl, mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith)⟩
    · exact .inr ⟨rfl, mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith)⟩
    · exact .inr ⟨rfl, mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith)⟩
    · exact .inl ⟨rfl, mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith)⟩
  refine
    { contDiff := hlns, immersed := fun z t _ e => hd0 z (by rw [← hsnd z t, e]; rfl)
      rev_ne := Sum.rec (fun r => Sum.inr_ne_inl) fun r => Sum.inl_ne_inr
      rev_rev := Sum.swap_swap
      rev_apply := fun z t => by simp only [hln, hswap, hsw]
      upright := ?_
      mate_mate := fun _ => rfl, mate_apply := fun _ => rfl
      turn := fun z hz => absurd rfl hz
      start_eq := fun z z' e => .inl <| by
        rcases hinj' z z' 0 0 (by simp) (by simp) e with h' | h'
        exacts [h'.1, absurd h'.2 (by norm_num)]
      eq_or_eq := fun z z' s hs t ht => hinj' z z' s t (Ioo_subset_Icc_self hs) ht
      inner := ?_, start_inner := fun z hz => absurd rfl hz
      free := ?_, bottom := ?_, top := ?_
      crossing := fun z t ht e => absurd e (hfar _ (hmem z t ht)) }
  · have hc : ∀ z, Filter.Tendsto (lev z) (𝓝 0) (𝓝 (lev z 0)) := fun z =>
      (hlevs z).continuous.tendsto 0
    rintro (r | r)
    · have e : lev (.inl r) 0 = lo := by simp [hlev]
      filter_upwards [(e ▸ hc (.inl r)).eventually (hlo r)] with t ht
      exact ht.trans (congrArg (ξ r) e.symm)
    · have e : lev (.inr r) 0 = hi := by simp [hlev]
      filter_upwards [(e ▸ hc (.inr r)).eventually (hhi r)] with t ht
      exact ht.trans (congrArg (ξ r) e.symm)
  · rintro (r | r) t ⟨t0, t1⟩ <;>
      simp only [hln, hlev, Sum.elim_inl, Sum.elim_inr, mem_Ioo] <;> constructor <;> nlinarith
  · rintro (r | r) -
    · exact .inl ⟨⟨r, by simp [hln, hlev, hstr]⟩, by simp [hln, hlev],
        by rw [hslope]; simpa using hlh⟩
    · exact .inr ⟨⟨r, by simp [hln, hlev, hstr]⟩, by simp [hln, hlev],
        by rw [hslope]; simpa using hlh⟩
  · rintro _ ⟨r, rfl⟩; exact ⟨.inl r, rfl, by simp [hln, hlev, hstr]⟩
  · rintro _ ⟨r, rfl⟩; exact ⟨.inr r, rfl, by simp [hln, hlev, hstr]⟩

/-! ### The picture along a web -/

/-- The share of the interval left of the last strand at the levels of a strip, between the shares
in a cable of `m + 1` and in one of `n + 1` strands. -/
def leftShare (m n : ℕ) (y : ℝ) : ℝ :=
  m / (m + 1) + Real.smoothTransition ((y - 12) / 6) * (n / (n + 1) - m / (m + 1))

/-- The share is smooth and between `0` and `1`, and constant below and above. -/
theorem leftShare_spec (hm : m ≠ 0) (hn : n ≠ 0) : ContDiff ℝ ∞ (leftShare m n) ∧
    (∀ y, leftShare m n y ∈ Ioo (0 : ℝ) 1) ∧ (∀ y ≤ 12, leftShare m n y = m / (m + 1)) ∧
      ∀ y, 18 ≤ y → leftShare m n y = n / (n + 1) := by
  have hc : ∀ {c : ℕ}, c ≠ 0 → (0 : ℝ) < c / (c + 1) ∧ (c : ℝ) / (c + 1) < 1 := fun {c} h => by
    have : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h)
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  obtain ⟨m₀, m₁⟩ := hc hm
  obtain ⟨n₀, n₁⟩ := hc hn
  refine ⟨contDiff_const.add (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (by fun_prop)).mul contDiff_const), fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h₀ := Real.smoothTransition.nonneg ((y - 12) / 6)
    have h₁ := Real.smoothTransition.le_one ((y - 12) / 6)
    have h := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem ⟨m₀, m₁⟩ ⟨n₀, n₁⟩ ⟨h₀, h₁⟩
    rwa [smul_eq_mul] at h
  · rw [leftShare, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [leftShare, Real.smoothTransition.one_of_one_le (by linarith)]
    ring

/-- The places of the strands of a cable of `c` in the share `κ` of the interval, and of one more
strand right of them. -/
def shareRow (κ : ℝ) (c : ℕ) (r : Fin (c + 1)) : ℝ :=
  if (r : ℕ) = c then 3 / 2 + 3 / 2 * (1 + κ) else 3 / 2 + κ * (3 / (4 * c) * (4 * r + 2))

/-- The places in order. -/
theorem shareRow_spec {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (c : ℕ) : StrictMono (shareRow κ c) ∧
    range (shareRow κ c) =
      (fun u => κ * u + 3 / 2 * (1 - κ)) '' (range fun r => strandPlace c r 0) ∪
        range fun _ : Fin 1 => 3 / 2 + 3 / 2 * (1 + κ) := by
  constructor
  · intro r r' h
    have h₁ : (r : ℕ) < r' := h
    have h₂ : (r : ℕ) < c := h₁.trans_le (Nat.lt_succ_iff.1 r'.isLt)
    have hc : (0 : ℝ) < c := Nat.cast_pos.2 (by omega)
    have h₂' : (r : ℝ) + 1 ≤ c := by exact_mod_cast h₂
    have h₁' : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h₁
    have h₃ : 0 < κ * (3 / (4 * c)) := mul_pos hκ.1 (by positivity)
    rw [shareRow, shareRow, if_neg h₂.ne]
    split_ifs with h'
    · have h₄ : 3 / (4 * (c : ℝ)) * (4 * r + 2) < 3 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      nlinarith [hκ.1, hκ.2]
    · nlinarith
  · ext u
    have e : ∀ r : Fin c, κ * strandPlace c r 0 + 3 / 2 * (1 - κ) = shareRow κ c r.castSucc :=
      fun r => by
        rw [shareRow, if_neg (by simpa using r.isLt.ne), strandPlace_eq]
        simp
        ring
    simp only [mem_union, mem_image, mem_range, exists_exists_eq_and, e, exists_const,
      Fin.exists_fin_succ']
    refine or_congr Iff.rfl ?_
    rw [shareRow, if_pos (Fin.val_last c)]

/-- In the share of a cable of `c + 1` strands these are its strands. -/
theorem shareRow_eq_strandPlace {c : ℕ} (hc : c ≠ 0) (r : Fin (c + 1)) :
    shareRow (c / (c + 1)) c r = strandPlace (c + 1) r 0 := by
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
  rw [shareRow, strandPlace_eq]
  split_ifs with h
  · rw [h]
    push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring

/-- **The picture along a web** between two cables whose numbers of strands have one parity: with
the lines to both edges it makes a flat picture, which keeps away from the edges to any
neighbourhood of it. -/
theorem exists_flatPicture (hmn : Even (m + n)) {T : Set (ℝ × ℝ)}
    (hT : HasWeb (range fun r => strandPlace m r 0) (range fun r => strandPlace n r 0) (-2) 9 T)
    (hwin : ∀ z ∈ T, |z.1 - 3| < 3 / 2) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hS : T ∪ strandLines m (Icc (-24) (-2)) ∪ strandLines n (Icc 9 24) ⊆ U) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture m n (T ∪ strandLines m (Icc (-24) (-2)) ∪ strandLines n (Icc 9 24)) b a ∧
        Skein.bandSet b ∪ Skein.arcSet a ⊆
          U ∪ strandBands m (Icc (-24) (-22)) ∪ strandBands n (Icc 22 24) := by
  rcases Nat.even_or_odd m with he | ho
  · exact exists_flatPicture_of_even he ((Nat.even_add.1 hmn).1 he) (by norm_num) (by norm_num)
      (by norm_num) hT hwin hU hS
  have hon : Odd n := by
    rw [← Nat.not_even_iff_odd] at ho ⊢
    exact fun h => ho ((Nat.even_add.1 hmn).2 h)
  have hm : m ≠ 0 := ho.pos.ne'
  have hn : n ≠ 0 := hon.pos.ne'
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨hκs, hκ, hκlow, hκhigh⟩ := leftShare_spec hm hn
  set κ := leftShare m n with hκdef
  set f : ℝ → ℝ := fun y => (κ y)⁻¹ with hf
  have hfs : ContDiff ℝ ∞ f := hκs.inv fun y => (hκ y).1.ne'
  have hpos : ∀ y, 0 < f y := fun y => inv_pos.2 (hκ y).1
  have hflow : ∀ y ≤ 12, f y = (m + 1) / m := fun y hy => by
    simp only [hf]
    rw [hκlow y hy, inv_div]
  have hfhigh : ∀ y, 18 ≤ y → f y = (n + 1) / n := fun y hy => by
    simp only [hf]
    rw [hκhigh y hy, inv_div]
  set G := fibreScale f with hG
  -- the last strand goes off the interval, the others go back to their places
  have hGlast : ∀ {p : ℝ × ℝ}, p.1 = 3 / 2 + 3 / 2 * (1 + κ p.2) → 9 / 2 < (G p).1 := by
    intro p hp
    have h1 : 1 < f p.2 := (one_lt_inv₀ (hκ _).1).2 (hκ _).2
    have h2 : f p.2 * κ p.2 = 1 := inv_mul_cancel₀ (hκ _).1.ne'
    show 9 / 2 < 3 / 2 + f p.2 * (p.1 - 3 / 2)
    rw [hp]
    nlinarith
  have hGsub : ∀ {p : ℝ × ℝ} {u : ℝ}, p.1 = κ p.2 * u + 3 / 2 * (1 - κ p.2) → G p = (u, p.2) :=
    fun {p u} hp => by
      refine Prod.ext ?_ rfl
      show 3 / 2 + (κ p.2)⁻¹ * (p.1 - 3 / 2) = u
      rw [hp, show κ p.2 * u + 3 / 2 * (1 - κ p.2) - 3 / 2 = κ p.2 * (u - 3 / 2) by ring,
        inv_mul_cancel_left₀ (hκ _).1.ne']
      ring
  -- the web
  have hl := hT.image (by norm_num) (α := κ 9) (β := 3 / 2 * (1 - κ 9)) (ψ := fun v => v)
    (lo' := -2) (hi' := 9) (hκ 9).1.ne' contDiff_id (fun v => by simp) rfl rfl
    fun v hv e => by rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have hr := hasWeb_lines (x := fun _ : Fin 1 => 3 / 2 + 3 / 2 * (1 + κ 9))
    (injective_of_subsingleton _) (lo := -2) (hi := 9) (by norm_num)
    fun v hv e => by rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have hg := hasWeb_graphs (ξ := fun r y => shareRow (κ y) n r) (lo := 9) (hi := 20) (fun r => by
      simp only [shareRow]
      split_ifs
      exacts [contDiff_const.add (contDiff_const.mul (contDiff_const.add hκs)),
        contDiff_const.add (hκs.mul contDiff_const)])
    (fun v _ => (shareRow_spec (hκ v) n).1.injective) (by norm_num)
    (fun r => by
      filter_upwards [gt_mem_nhds (show (9 : ℝ) < 12 by norm_num)] with v hv
      rw [hκlow v hv.le, hκlow 9 (by norm_num)])
    (fun r => by
      filter_upwards [lt_mem_nhds (show (18 : ℝ) < 20 by norm_num)] with v hv
      rw [hκhigh v hv.le, hκhigh 20 (by norm_num)])
    fun v hv e => by rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have hd := Set.disjoint_left.2 fun (p : ℝ × ℝ) (hp : p ∈ _) (hp' : p ∈ {p : ℝ × ℝ |
      p.2 ∈ Icc (-2 : ℝ) 9 ∧ ∃ _ : Fin 1, p.1 = 3 / 2 + 3 / 2 * (1 + κ 9)}) => by
    obtain ⟨q, hq, rfl⟩ := (show p ∈ (fun p : ℝ × ℝ => (κ 9 * p.1 + 3 / 2 * (1 - κ 9), p.2)) '' T
      from hp)
    obtain ⟨-, -, h⟩ := hp'
    have h₁ := (abs_lt.1 (hwin q hq)).2
    have h₂ : κ 9 * q.1 + 3 / 2 * (1 - κ 9) = 3 / 2 + 3 / 2 * (1 + κ 9) := h
    nlinarith [(hκ 9).1, (hκ 9).2]
  have hW := (hl.beside hr hd).stack (by
    rw [← (shareRow_spec (hκ 9) n).2]
    exact hg) (by norm_num) (by norm_num)
  rw [← (shareRow_spec (hκ 9) m).2, hκlow 9 (by norm_num), hκhigh 20 (by norm_num)] at hW
  simp only [shareRow_eq_strandPlace hn] at hW
  rw [show shareRow (m / (m + 1)) m = fun r => strandPlace (m + 1) r 0 from
    funext (shareRow_eq_strandPlace hm)] at hW
  set S₀ := T ∪ strandLines m (Icc (-24) (-2)) ∪ strandLines n (Icc 9 24) with hS₀
  -- a row of places in the share of its level
  have hrow : ∀ {c : ℕ} {p : ℝ × ℝ} {r : Fin (c + 1)}, p.1 = shareRow (κ p.2) c r →
      (∃ r, G p = (strandPlace c r 0, p.2)) ∨ 9 / 2 < (G p).1 := fun {c p r} hp => by
    rcases (shareRow_spec (hκ p.2) c).2.le ⟨r, hp.symm⟩ with ⟨_, ⟨r', rfl⟩, h⟩ | ⟨_, h⟩
    exacts [.inl ⟨r', hGsub h.symm⟩, .inr (hGlast h.symm)]
  have hrow' : ∀ {c : ℕ} (r : Fin c) (v : ℝ), ∃ u, G (u, v) = (strandPlace c r 0, v) ∧
      ∃ r', u = shareRow (κ v) c r' := fun {c} r v => by
    obtain ⟨r', hr'⟩ := (shareRow_spec (hκ v) c).2.ge (.inl ⟨_, ⟨r, rfl⟩, rfl⟩)
    exact ⟨_, hGsub (p := (_, v)) rfl, r', hr'.symm⟩
  have hlow : ∀ {v : ℝ} (r : Fin (m + 1)), v ≤ 12 → strandPlace (m + 1) r 0 = shareRow (κ v) m r :=
    fun r hv => by rw [hκlow _ hv, shareRow_eq_strandPlace hm]
  have hhigh : ∀ {v : ℝ} (r : Fin (n + 1)), 18 ≤ v → strandPlace (n + 1) r 0 = shareRow (κ v) n r :=
    fun r hv => by rw [hκhigh _ hv, shareRow_eq_strandPlace hn]
  obtain ⟨T₁, hT₁, hW⟩ : ∃ T₁, _ = T₁ ∧ HasWeb _ _ (-2) 20 T₁ := ⟨_, rfl, hW⟩
  have hfwd : ∀ p ∈ T₁ ∪ strandLines (m + 1) (Icc (-24) (-2)) ∪ strandLines (n + 1) (Icc 20 24),
      G p ∈ S₀ ∨ 9 / 2 < (G p).1 := by
    rw [← hT₁]
    rintro p ((((⟨q, hq, rfl⟩ | ⟨hp, _, h⟩) | ⟨hp, r, h⟩) | ⟨hp, r, h⟩) | ⟨hp, r, h⟩)
    · have hv := (hT.snd_mem (by norm_num) hq).2
      refine .inl (.inl (.inl ?_))
      rwa [hGsub (u := q.1) (by rw [hκlow _ (by linarith)])]
    · exact .inr (hGlast (by rw [hκlow _ (by linarith [hp.2])]; exact h))
    · refine (hrow h).imp_left fun ⟨r, h⟩ => .inr ?_
      rw [h]
      exact ⟨⟨hp.1, by linarith [hp.2]⟩, r, rfl⟩
    · refine (hrow (h.trans (hlow r (by linarith [hp.2])))).imp_left fun ⟨r, h⟩ => .inl (.inr ?_)
      rw [h]
      exact ⟨hp, r, rfl⟩
    · refine (hrow (h.trans (hhigh r (by linarith [hp.1])))).imp_left fun ⟨r, h⟩ => .inr ?_
      rw [h]
      exact ⟨⟨by linarith [hp.1], hp.2⟩, r, rfl⟩
  have hback : ∀ q ∈ S₀, ∃ p ∈ T₁ ∪ strandLines (m + 1) (Icc (-24) (-2)) ∪
      strandLines (n + 1) (Icc 20 24), G p = q := by
    rw [← hT₁]
    rintro q ((hq | ⟨hq, r, h⟩) | ⟨hq, r, h⟩)
    · have hv := (hT.snd_mem (by norm_num) hq).2
      exact ⟨_, .inl (.inl (.inl (.inl ⟨q, hq, rfl⟩))), hGsub (u := q.1) (by
        rw [hκlow _ (by linarith)])⟩
    · obtain ⟨u, hu, r', hr'⟩ := hrow' r q.2
      refine ⟨(u, q.2), .inl (.inr ⟨hq, r', ?_⟩), hu.trans (Prod.ext h.symm rfl)⟩
      exact hr'.trans (hlow r' (by linarith [hq.2])).symm
    · obtain ⟨u, hu, r', hr'⟩ := hrow' r q.2
      rcases le_total q.2 20 with h20 | h20
      · exact ⟨(u, q.2), .inl (.inl (.inr ⟨⟨hq.1, h20⟩, r', hr'⟩)), hu.trans (Prod.ext h.symm rfl)⟩
      · refine ⟨(u, q.2), .inr ⟨⟨h20, hq.2⟩, r', ?_⟩, hu.trans (Prod.ext h.symm rfl)⟩
        exact hr'.trans (hhigh r' (by linarith)).symm
  have hwinS : ∀ q ∈ S₀, |q.1 - 3| < 3 / 2 := by
    rintro q ((hq | ⟨-, r, h⟩) | ⟨-, r, h⟩)
    exacts [hwin q hq, h ▸ (strandPlace_spec m).2 r, h ▸ (strandPlace_spec n).2 r]
  have hin : ∀ {k u : ℝ}, k ∈ Ioo (0 : ℝ) 1 → |u - 3| < 3 / 2 →
      |k * u + 3 / 2 * (1 - k) - 3| < 3 / 2 := fun {k u} hk hu => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hu
    exact abs_lt.2 ⟨by nlinarith [hk.1, hk.2], by nlinarith [hk.1, hk.2]⟩
  have hin' : ∀ {k : ℝ}, k ∈ Ioo (0 : ℝ) 1 → |3 / 2 + 3 / 2 * (1 + k) - 3| < 3 / 2 := fun {k} hk =>
    abs_lt.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hwin₁ : ∀ z ∈ T₁, |z.1 - 3| < 3 / 2 := by
    rw [← hT₁]
    rintro z ((⟨q, hq, rfl⟩ | ⟨-, _, h⟩) | ⟨-, r, h⟩)
    · exact hin (hκlow 9 (by norm_num) ▸ hκ 9) (hwin q hq)
    · exact h ▸ hin' (hκlow 9 (by norm_num) ▸ hκ 9)
    · rcases (shareRow_spec (hκ z.2) n).2.le ⟨r, h.symm⟩ with ⟨_, ⟨r', rfl⟩, h⟩ | ⟨_, h⟩
      exacts [h ▸ hin (hκ _) ((strandPlace_spec n).2 r'), h ▸ hin' (hκ _)]
  have hGc : Continuous fun p => (G p).1 := continuous_fst.comp (contDiff_fibreScale hfs).continuous
  have hU' : IsOpen (G ⁻¹' U ∩ {p | (G p).1 < 9 / 2} ∪ {p | 9 / 2 < (G p).1}) :=
    ((hU.preimage (contDiff_fibreScale hfs).continuous).inter
      (isOpen_lt hGc continuous_const)).union (isOpen_lt continuous_const hGc)
  obtain ⟨N, M, b, a, hp, hsub⟩ := exists_flatPicture_of_even ho.add_one hon.add_one (by norm_num)
    (by norm_num) (by norm_num) hW hwin₁ hU' fun p hp => by
      rcases hfwd p hp with h | h
      · exact .inl ⟨hS h, by
          have := (abs_lt.1 (hwinS _ h)).2
          show (G p).1 < 9 / 2
          linarith⟩
      · exact .inr h
  have hband : ∀ {c : ℕ} {V : Set ℝ} {p : ℝ × ℝ}, c ≠ 0 → (∀ v ∈ V, f v = (c + 1) / c) →
      p ∈ strandBands (c + 1) V → (G p).1 ≠ 9 / 2 ∧ ((G p).1 < 9 / 2 → G p ∈ strandBands c V) :=
    fun {c V p} hc hV hp => by
      obtain ⟨hv, r, t, ht, hr⟩ := hp
      have e : G p = spread c p := fibreScale_eq_spread (hV _ hv)
      have hc' : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
      have e' : (spread c p).1 - 9 / 2 = (c + 1) / c * (p.1 - lastGap c) := by
        simp only [spread, lastGap]
        field_simp
        ring
      rw [e]
      refine ⟨fun h => (strandPlace_lt_lastGap_iff r ht).2 ?_, fun h => ?_⟩
      · rw [h, sub_self, eq_comm, mul_eq_zero, sub_eq_zero, hr] at e'
        exact e'.resolve_left (by positivity)
      · exact (strandBands_inter_lastGap hc V).le
          ⟨⟨hv, r, t, ht, hr⟩, (fst_spread_lt_iff hc p).1 h⟩
  have hb₁ := fun {p} => hband (p := p) hm (V := Icc (-24) (-22)) fun v hv =>
    hflow v (by linarith [hv.2])
  have hb₂ := fun {p} => hband (p := p) hn (V := Icc 22 24) fun v hv =>
    hfhigh v (by linarith [hv.1])
  obtain ⟨N', M', b', a', hp', hset⟩ := exists_flatPicture_left (fun y hy => hflow y (by linarith))
    (fun y hy => hfhigh y (by linarith)) hm hn hfs hpos hp fun p h => by
      rcases hsub h with ((h | h) | h) | h
      exacts [h.2.ne, ne_of_gt h, (hb₁ h).1, (hb₂ h).1]
  refine ⟨N', M', b', a', ?_, hset.le.trans ?_⟩
  · convert hp' using 1
    refine Subset.antisymm (fun q hq => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := hback q hq
      exact ⟨⟨p, hp, rfl⟩, by
        have := (abs_lt.1 (hwinS _ hq)).2
        show (G p).1 < 9 / 2
        linarith⟩
    · rintro _ ⟨⟨p, hp, rfl⟩, h⟩
      exact (hfwd p hp).resolve_right (not_lt.2 (le_of_lt h))
  · rintro _ ⟨⟨p, hp, rfl⟩, h⟩
    rcases hsub hp with ((h' | h') | h') | h'
    · exact .inl (.inl h'.1)
    · exact (lt_asymm (show (G p).1 < 9 / 2 from h) h').elim
    · exact .inl (.inr ((hb₁ h').2 h))
    · exact .inr ((hb₂ h').2 h)

end FurtherTheorems.GraphLikeBasis
