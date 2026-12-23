/-
Lemmas only: the greatest total Alexander grading of tilde homology of a layered link diagram.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerCount.TwistedLayer
import Canon.Lemmas.FloerLinks.Detection.Layers.LinkCount
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.TotalGrading

/-!
# The top of tilde homology on a layered link diagram

Over a field the complex of the decorations on a closed set of states is read as a matrix, and it
is exact there exactly if tilde homology vanishes in the bidegrees of the set.  States that are
all crowded in the tiles of a layer form an exact set, so on a layered system tilde homology
vanishes above the total Alexander grading of the top states; in that grading the nonzero count
of the top states keeps it from vanishing.

## Main results

* `Grid.Diagram.IsLayeredSystem.tilde_top`
-/

open Finset Grid Function Matrix

namespace FloerLinks.Detection

variable {n : ℕ} {G : Grid.Diagram n} {k : Type*} [Field k] (S : SignAssignment n)
  {Q : Set (Fin n × Fin n)} {C : Set (Equiv.Perm (Fin n))}

/-- The differential of the rectangles avoiding `Q` is the weighted matrix with weight zero on
`Q` and one elsewhere. -/
theorem avoidingBoundary_apply_eq_vecMul (z : Equiv.Perm (Fin n) →₀ k) (y : Equiv.Perm (Fin n)) :
    avoidingBoundary k S.sign Q z y = (⇑z ᵥ* weightedMatrix S (forbidWeight Q 1)) y := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single z, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  show _ = z x * weightedMatrix S (forbidWeight Q 1) x y
  rw [← Finsupp.smul_single_one x, map_smul, Finsupp.smul_apply, smul_eq_mul,
    avoidingBoundary_single, Finsupp.finsetSum_apply, weightedMatrix, rectMatrix_apply,
    ← Finset.filter_filter, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r.rect.Avoids Q
  · have h1 : cellWeight (forbidWeight Q (1 : Fin n × Fin n → k)) r.rect.chain = 1 :=
      Finset.prod_eq_one fun p _ => by
        by_cases hp : p ∈ Q
        · rw [hr p hp, Int.toNat_zero, pow_zero]
        · rw [forbidWeight, Set.indicator_of_mem (Set.mem_compl hp), Pi.one_apply, one_pow]
    rw [if_pos hr, h1, Finsupp.single_apply, zsmul_one]
  · rw [if_neg hr, show cellWeight (forbidWeight Q (1 : Fin n × Fin n → k)) r.rect.chain = 0 from
      by_contra fun h => hr (avoids_of_cellWeight_ne_zero h), smul_zero, ite_self]

variable {S}

/-- A complex that is exact on a closed set is exact in each degree. -/
theorem isExactAt_of_isExactOn (hQ : G.ContainsMarks Q) (hC : IsClosedUnder Q C)
    (hex : IsExactOn (weightedMatrix S (forbidWeight Q (1 : Fin n × Fin n → k))) C) (d : ℤ) :
    G.IsExactAt k S.sign Q C d := by
  classical
  intro z hz hdz
  obtain ⟨w, hw, hwz⟩ := hex z (fun x hx => (hz (Finsupp.mem_support_iff.2 hx)).1) fun y _ => by
    rw [← avoidingBoundary_apply_eq_vecMul, hdz, Finsupp.zero_apply]
  set w₁ : Equiv.Perm (Fin n) →₀ k :=
    Finsupp.equivFunOnFinite.symm fun x => if G.maslov x = d + 1 then w x else 0
  have hw₁ : w₁ ∈ Finsupp.supported k k (G.degreePart C (d + 1)) := fun x hx => by
    have hx : (if G.maslov x = d + 1 then w x else 0) ≠ 0 := Finsupp.mem_support_iff.1 hx
    split_ifs at hx with h
    · exact ⟨hw hx, h⟩
    · exact absurd rfl hx
  refine ⟨w₁, hw₁, Finsupp.ext fun y => ?_⟩
  have hmem := Diagram.avoidingBoundary_mem hQ S.sign (fun r hr h => (hC r hr).1 h) hw₁
  by_cases hy : y ∈ G.degreePart C d
  · rw [avoidingBoundary_apply_eq_vecMul, ← hwz y hy.1]
    refine vecMul_congr_of_ne_zero fun x hx => ?_
    obtain ⟨r, rfl, rfl, hr⟩ := exists_rect_of_weightedMatrix_ne_zero S hx
    show (if G.maslov r.src = d + 1 then w r.src else 0) = w r.src
    rw [if_pos (by linarith [(hQ.grading_tgt r (avoids_of_cellWeight_ne_zero hr)).1, hy.2])]
  · have h1 : avoidingBoundary k S.sign Q w₁ y = 0 := by
      by_contra h
      have := hmem (Finsupp.mem_support_iff.2 h)
      rw [add_sub_cancel_right] at this
      exact hy this
    rw [h1]
    exact (by_contra fun h => hy (hz (Finsupp.mem_support_iff.2 (Ne.symm h))))

/-- A complex that is exact on the states of each bidegree in a set of states closed under the
bidegree is exact on the set. -/
theorem isExactOn_of_isExactAt (hQ : G.ContainsMarks Q)
    (hC : ∀ x y, G.alexander x = G.alexander y → x ∈ C → y ∈ C)
    (hex : ∀ x₀ ∈ C, ∀ d, G.IsExactAt k S.sign Q {x | G.alexander x = G.alexander x₀} d) :
    IsExactOn (weightedMatrix S (forbidWeight Q (1 : Fin n × Fin n → k))) C := by
  classical
  intro z hz hcyc
  let deg : Equiv.Perm (Fin n) → ℤ × (G.Component → ℚ) := fun x => (G.maslov x, G.alexander x)
  let step : ℤ × (G.Component → ℚ) → ℤ × (G.Component → ℚ) := fun b => (b.1 - 1, b.2)
  let part : ℤ × (G.Component → ℚ) → (Equiv.Perm (Fin n) →₀ k) := fun b =>
    Finsupp.equivFunOnFinite.symm fun x => if deg x = b then z x else 0
  have hdeg : ∀ x y, weightedMatrix S (forbidWeight Q (1 : Fin n × Fin n → k)) x y ≠ 0 →
      deg y = step (deg x) := fun x y h => by
    obtain ⟨r, rfl, rfl, hr⟩ := exists_rect_of_weightedMatrix_ne_zero S h
    obtain ⟨h1, h2⟩ := hQ.grading_tgt r (avoids_of_cellWeight_ne_zero hr)
    exact Prod.ext h1 h2
  -- each part is the boundary of a chain on the set
  have hone : ∀ b, ∃ v : Equiv.Perm (Fin n) → k, support v ⊆ C ∧
      ∀ y ∈ C, (v ᵥ* weightedMatrix S (forbidWeight Q 1)) y = part b y := by
    intro b
    by_cases hb : part b = 0
    · exact ⟨0, by simp, fun y _ => by simp [hb]⟩
    obtain ⟨x₁, hx₁⟩ : ∃ x, part b x ≠ 0 := by
      by_contra! h
      exact hb (Finsupp.ext h)
    have hx₁' : (if deg x₁ = b then z x₁ else 0) ≠ 0 := hx₁
    split_ifs at hx₁' with hxb
    swap
    · exact absurd rfl hx₁'
    obtain ⟨v, hv, hvz⟩ := hex x₁ (hz hx₁') b.1 (part b) (fun x hx => by
      have hx : (if deg x = b then z x else 0) ≠ 0 := Finsupp.mem_support_iff.1 hx
      split_ifs at hx with h
      · exact ⟨(congrArg Prod.snd (h.trans hxb.symm) : _), congrArg Prod.fst h⟩
      · exact absurd rfl hx) (Finsupp.ext fun y => by
      rw [avoidingBoundary_apply_eq_vecMul, Finsupp.zero_apply]
      by_contra hne
      obtain ⟨x, hx, hM⟩ : ∃ x, part b x ≠ 0 ∧
          weightedMatrix S (forbidWeight Q (1 : Fin n × Fin n → k)) x y ≠ 0 := by
        by_contra! h
        exact hne (vecMul_eq_zero_of_forall h)
      have hx' : (if deg x = b then z x else 0) ≠ 0 := hx
      split_ifs at hx' with hxb'
      swap
      · exact absurd rfl hx'
      have hyC : y ∈ C := hC x₁ y
        (congrArg Prod.snd ((hdeg x y hM).trans (congrArg step (hxb'.trans hxb.symm)))).symm
        (hz hx₁')
      refine hne (Eq.trans ?_ (hcyc y hyC))
      refine vecMul_congr_of_ne_zero fun x' hM' => ?_
      show (if deg x' = b then z x' else 0) = z x'
      rw [if_pos]
      have := (hdeg x' y hM').symm.trans (hdeg x y hM)
      rw [← hxb']
      exact Prod.ext (by simpa [step] using congrArg Prod.fst this)
        (by simpa [step] using congrArg Prod.snd this))
    refine ⟨v, fun x hx => hC x₁ x (hv (Finsupp.mem_support_iff.2 hx)).1.symm (hz hx₁'),
      fun y _ => ?_⟩
    rw [← avoidingBoundary_apply_eq_vecMul, hvz]
  choose v hv hvz using hone
  refine ⟨∑ b ∈ univ.image deg, v b, fun x hx => ?_, fun y hy => ?_⟩
  · rw [mem_support, Finset.sum_apply] at hx
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact hv b hb
  · rw [Matrix.sum_vecMul, Finset.sum_apply, Finset.sum_congr rfl fun b _ => hvz b y hy]
    exact (Finset.sum_eq_single (deg y) (fun b _ hb => if_neg hb.symm)
      (fun h => absurd (mem_image_of_mem deg (mem_univ y)) h)).trans (if_pos rfl)

variable {ι : Type*} [Fintype ι] [Nonempty ι] {T : ι → RectB n} {σ : ι → ℤˣ} {a : ι → ℤ}

/-- **States that are all crowded in the tiles of a layer form an exact set.** -/
theorem isExactOn_of_isCrowded (hQ : G.ContainsMarks Q) (hL : IsLayer Q T σ a)
    (hC : IsClosedUnder Q C) (hcr : ∀ x ∈ C, IsCrowded T x) :
    IsExactOn (weightedMatrix S (forbidWeight Q (1 : Fin n × Fin n → k))) C := by
  classical
  set M := weightedMatrix S (forbidWeight Q (1 : Fin n × Fin n → k))
  set Ψ : Equiv.Perm (Fin n) → ℤ := fun x => ∑ t, a t * (tileColumns (T t) x).card
  have hΨ : IsCornerDrop Q T Ψ := hL.isCornerDrop
  set κ := layerKey G T Ψ
  have hcl : ∀ x y, M x y ≠ 0 → (x ∈ C ↔ y ∈ C) := fun x y h =>
    mem_iff_of_weightedMatrix_ne_zero S hC h
  have hκ : ∀ x ∈ C, ∀ y ∈ C, M x y ≠ 0 → κ y ≤ κ x := by
    intro x _ y _ h
    obtain ⟨r, rfl, rfl, hr⟩ := exists_rect_of_weightedMatrix_ne_zero S h
    exact layerKey_tgt_le hQ hΨ r (avoids_of_cellWeight_ne_zero hr)
  have hlev : ∀ c ∈ (Set.univ : Set (ℤ ×ₗ (ℤ ×ₗ ℤ))), IsExactOn M {x | x ∈ C ∧ κ x = c} := by
    intro c _
    refine isExactOn_of_matched (fun x hx => ?_) fun x _ => ?_
    · obtain ⟨r, ⟨hrQ, hor, heq⟩, huniq⟩ :=
        existsUnique_rect_layerKey_eq hQ hΨ hL.blocks (hcr x hx.1)
      have hs : (r.src ∈ C ∧ r.tgt ∈ C) ∧ κ r.src = c := by
        rcases hor with h | h
        · exact ⟨⟨h ▸ hx.1, (hC r hrQ).1 (h ▸ hx.1)⟩, h ▸ hx.2⟩
        · exact ⟨⟨(hC r hrQ).2 (h ▸ hx.1), h ▸ hx.1⟩, (h ▸ heq).symm.trans hx.2⟩
      have hval : M r.src r.tgt ≠ 0 := by
        rw [show M r.src r.tgt = weightedMatrix S (forbidWeight Q 1) r.src r.tgt from rfl,
          weightedMatrix, rectMatrix_apply,
          Finset.sum_eq_single r (fun r' hr' hne => ?_) (fun h => absurd (by simp) h), if_pos rfl]
        · rcases Int.units_eq_one_or (S.sign r) with e | e <;>
            simp [e, cellWeight_ne_zero_of_avoids (k := k) (w := 1) (fun _ _ => one_ne_zero) hrQ]
        · split_ifs with ht
          · by_cases hz : cellWeight (forbidWeight Q (1 : Fin n × Fin n → k)) r'.rect.chain = 0
            · rw [hz, smul_zero]
            have hsrc : r'.src = r.src := (mem_filter.1 hr').2
            refine absurd (huniq r' ⟨avoids_of_cellWeight_ne_zero hz, ?_, ?_⟩) hne
            · rw [hsrc, ht]
              exact hor
            · rw [hsrc, ht]
              exact heq
          · rfl
      refine ⟨(r.src, r.tgt), ⟨⟨hs.1.1, hs.2⟩, ⟨hs.1.2, heq.trans hs.2⟩, hval,
        hor.imp Eq.symm Eq.symm⟩, fun e ⟨h1, h2, h3, h4⟩ => ?_⟩
      obtain ⟨r', hs', ht', hr'⟩ := exists_rect_of_weightedMatrix_ne_zero S h3
      obtain rfl : r' = r := huniq r' ⟨avoids_of_cellWeight_ne_zero hr',
        h4.imp (fun h => hs'.trans h.symm) (fun h => ht'.trans h.symm),
        by rw [ht', hs']; exact h2.2.trans h1.2.symm⟩
      exact Prod.ext hs'.symm ht'.symm
    · by_contra h
      obtain ⟨r, hs, ht, -⟩ := exists_rect_of_weightedMatrix_ne_zero S h
      exact r.tgt_ne_src (ht.trans hs.symm)
  intro z hz hcyc
  obtain ⟨w, hw, hres⟩ := exists_strip hcl hκ (forbidWeight_mul_self S hQ) isLowerSet_univ
    (fun _ _ b _ _ => Set.mem_univ b) hlev z (fun x hx => ⟨hz hx, Set.mem_univ _⟩)
    fun y hy _ => hcyc y hy
  refine ⟨w, fun x hx => (hw hx).1, fun y hy => ?_⟩
  have : (z - w ᵥ* M) y = 0 := by_contra fun h => (hres h).2.2 (Set.mem_univ _)
  exact (sub_eq_zero.1 this).symm

end FloerLinks.Detection

namespace Grid.Diagram

open FloerLinks.Detection

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : Diagram n} {T : ι → RectB n} {σ : ι → ℤˣ}
  {a : ι → ℤ} {lev : ι → ℕ}

/-- The tiles of level `0` of a layered system are a layer over the decorations. -/
theorem IsLayeredSystem.isLayer_zero (h : G.IsLayeredSystem T σ a lev) :
    IsLayer G.markCells (fun t : {t // lev t = 0} => T t) (fun t => σ t) fun t => a t := by
  have h0 : layeredCells G T lev 0 = G.markCells := by simp [layeredCells]
  have hsum : ∀ f : ι → ℤ, ∑ t : {t // lev t = 0}, f t =
      ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), f t := fun f =>
    (Finset.sum_subtype _ (fun t => by simp) f).symm
  refine ⟨fun t p hp => ⟨fun hm => h.free_marks t p hm hp, fun ⟨t', ht'⟩ => h.free t t' p ht' hp⟩,
    fun p hp => ?_, fun p hp hp' => ?_⟩
  · rw [hsum fun t => (σ t : ℤ) * cornerChain (T t) p]
    exact h.balanced 0 p (by rwa [h0])
  · rw [hsum fun t => a t * cornerChain (T t) p]
    obtain ⟨t, ht⟩ := hp
    exact h.weights 0 p (by rwa [h0]) ⟨t, t.2, ht⟩

open Classical in
/-- **The top of tilde homology of a layered link diagram.**  If the signed count of the top
states is not zero, their total Alexander grading is the greatest in which tilde homology over a
field is not zero. -/
theorem IsLayeredSystem.tilde_top (h : G.IsLayeredSystem T σ a lev)
    (hcount : ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T σ Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0)
    {x₀ : Equiv.Perm (Fin n)} (hx₀ : x₀ ∈ topStates T σ Set.univ)
    (k : Type*) [Field k] (S : SignAssignment n) :
    (∀ d s, (G.totalAlexander x₀ : ℚ) < ∑ c, s c →
      Subsingleton (G.gridHomology k S.sign Finset.univ d s)) ∧
      ∃ d s, ∑ c, s c = (G.totalAlexander x₀ : ℚ) ∧
        Nontrivial (G.gridHomology k S.sign Finset.univ d s) := by
  obtain ⟨c, hc⟩ := h.isTiling.exists_totalAlexander_eq_tiles
  set t₀ := G.totalAlexander x₀
  have htop : c + ((Finset.univ.filter fun t : {t // lev t = 0} => σ t = 1).card : ℤ) = t₀ := by
    rw [show t₀ = G.totalAlexander x₀ from rfl, hc, Finset.natCast_card_filter]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hx₀.2 t]
    rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e]
  have hQ := G.containsMarks_markCells
  refine ⟨fun d s hs => (G.subsingleton_gridHomology_univ_iff (S.isSignFunction k) d s).2
    (isExactAt_of_isExactOn hQ ?_ ?_ d), ?_⟩
  · intro r hr
    simp only [Set.mem_ofPred_eq, (hQ.grading_tgt r hr).2]
  · have hcr : ∀ x ∈ {x | G.alexander x = s},
        IsCrowded (fun t : {t // lev t = 0} => T t) x := fun x (hx : G.alexander x = s) => by
      by_contra hnc
      have hle := (sum_mem_Icc_of_not_isCrowded (σ := fun t : {t // lev t = 0} => σ t) hnc).2
      rw [← hx, ← totalAlexander_cast, Int.cast_lt] at hs
      linarith [hc x]
    rcases isEmpty_or_nonempty {t // lev t = 0} with he | he
    · intro z hz _
      refine ⟨0, by simp, fun y hy => ?_⟩
      obtain ⟨t, -⟩ := hcr y hy
      exact isEmptyElim t
    · exact isExactOn_of_isCrowded hQ h.isLayer_zero
        (fun r hr => by simp only [Set.mem_ofPred_eq, (hQ.grading_tgt r hr).2]) hcr
  · by_contra hno
    push Not at hno
    set C₀ : Set (Equiv.Perm (Fin n)) := {x | G.totalAlexander x = t₀}
    have hA : ∀ x y, G.alexander x = G.alexander y → G.totalAlexander x = G.totalAlexander y :=
      fun x y hxy => Int.cast_injective (α := ℚ) (by
        simp only [totalAlexander_cast, hxy])
    have hC₀ : IsClosedUnder G.markCells C₀ := fun r hr => by
      simp only [C₀, Set.mem_ofPred_eq, hA _ _ (hQ.grading_tgt r hr).2]
    have hex : IsExactOn
        (weightedMatrix S (forbidWeight G.markCells (1 : Fin n × Fin n → k))) C₀ := by
      refine isExactOn_of_isExactAt hQ (fun x y hxy hx => (hA x y hxy).symm.trans hx)
        fun x hx d => (G.subsingleton_gridHomology_univ_iff (S.isSignFunction k) d _).1
          (hno d _ ?_)
      rw [← totalAlexander_cast]
      exact congrArg _ hx
    obtain ⟨j, hj⟩ : ∃ j, ∀ t, lev t < j :=
      ⟨Finset.univ.sup lev + 1, fun t => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ t))⟩
    have href : ∀ i, G.RefinesTo G.markCells C₀ (layeredCells G T lev i)
        (C₀ ∩ levelTopStates T σ lev i) := fun i => by
      induction i with
      | zero =>
        rw [levelTopStates_zero, Set.inter_univ, show layeredCells G T lev 0 = G.markCells by
          simp [layeredCells]]
        exact .refl
      | succ i ih =>
        obtain ⟨r, T', σ', a', hL, hcells, hstates⟩ := h.exists_level_isLayer i
        have : C₀ ∩ levelTopStates T σ lev (i + 1) =
            topStates T' σ' (C₀ ∩ levelTopStates T σ lev i) := by
          rw [← hstates]
          ext x
          simp only [topStates, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
        rw [this, ← hcells]
        exact .layer T' σ' a' ih hL
    have hend := href j
    rw [levelTopStates_eq_topStates T σ lev hj, Set.inter_eq_right.2 fun x hx => by
      show G.totalAlexander x = t₀
      simp only [t₀, hc, hx.2, hx₀.2]] at hend
    obtain ⟨hx, -⟩ := isExactOn_of_refinesTo S (w := (1 : Fin n × Fin n → k)) hend hQ hC₀
      (fun _ _ => one_ne_zero) hex
    exact hcount (hx.sum_sign_eq_zero
      (fun x y hxy => mem_iff_of_weightedMatrix_ne_zero S (hend.isClosedUnder hC₀) hxy)
      (forbidWeight_mul_self S (hend.containsMarks hQ)) (fun x => Equiv.Perm.sign x)
      fun x y hxy => by
        obtain ⟨r, rfl, rfl, -⟩ := exists_rect_of_weightedMatrix_ne_zero S hxy
        rw [r.tgt_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap r.rect.left_ne_right, mul_neg,
          mul_one])

end Grid.Diagram
