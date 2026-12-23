/-
Layers of tiles with a nonzero count keep twisted tilde complexes of links from being exact.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerCount.CrowdedKey
import Canon.Lemmas.FloerLinks.Detection.LayerCount.LevelExact
import Canon.Lemmas.Grid.TileSurface.RankTwo

/-!
# Layers keep twisted complexes from being exact

Let the weights vanish on forbidden cells `Q` with all decorations and nowhere else; the weighted
boundary squares to zero.  If it is exact on the states of a closed set, it is exact on the top
states of a layer over `Q` for the weights that also vanish at its corners: the crowded states of
every other level are matched in pairs (`FloerLinks.Detection.isExactOn_topStates`).  So a
refinement of the decorations with an end of nonzero signed count keeps every twisted tilde
complex of the diagram, over any field, from being exact
(`FloerLinks.Detection.not_twistedTildeVanishes_of_refinesTo`).
-/

open Matrix Finset Grid Function

namespace FloerLinks.Detection

variable {n : ℕ} {k : Type*} [Field k] {G : Grid.Diagram n} (S : SignAssignment n)

/-- An exact set stays exact for a matrix with the same entries in it. -/
theorem IsExactOn.congr {α R : Type*} [Fintype α] [CommRing R] {M M' : Matrix α α R} {s : Set α}
    (hex : IsExactOn M s) (h : ∀ x ∈ s, ∀ y ∈ s, M' x y = M x y) : IsExactOn M' s := by
  have e : ∀ z : α → R, support z ⊆ s → ∀ y ∈ s, (z ᵥ* M') y = (z ᵥ* M) y := fun z hz y hy =>
    Finset.sum_congr rfl fun x _ => by
      by_cases hx : z x = 0
      · simp [hx]
      · show z x * M' x y = z x * M x y
        rw [h x (hz hx) y hy]
  intro z hz hcyc
  obtain ⟨w, hw, hwz⟩ := hex z hz fun y hy => (e z hz y hy).symm.trans (hcyc y hy)
  exact ⟨w, hw, fun y hy => (e w hw y hy).trans (hwz y hy)⟩

/-- The weights with the forbidden cells `Q` weighted zero. -/
noncomputable def forbidWeight (Q : Set (Fin n × Fin n)) (w : Fin n × Fin n → k) :
    Fin n × Fin n → k :=
  Qᶜ.indicator w

variable {Q : Set (Fin n × Fin n)} {w : Fin n × Fin n → k} {r : EmptyRectB n}

omit S in
/-- A rectangle of nonzero weight avoids the forbidden cells. -/
theorem avoids_of_cellWeight_ne_zero (h : cellWeight (forbidWeight Q w) r.rect.chain ≠ 0) :
    r.rect.Avoids Q := by
  intro p hp
  by_contra hne
  refine h (prod_eq_zero (mem_univ p) ?_)
  rw [forbidWeight, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hp), zero_pow]
  have := r.rect.chain_nonneg p
  omega

omit S in
/-- A rectangle avoiding the forbidden cells has nonzero weight if only those have weight zero. -/
theorem cellWeight_ne_zero_of_avoids (hw : ∀ p, p ∉ Q → w p ≠ 0) (h : r.rect.Avoids Q) :
    cellWeight (forbidWeight Q w) r.rect.chain ≠ 0 :=
  prod_ne_zero_iff.2 fun p _ => by
    by_cases hp : p ∈ Q
    · rw [h p hp, Int.toNat_zero, pow_zero]
      exact one_ne_zero
    · rw [forbidWeight, Set.indicator_of_mem (Set.mem_compl hp)]
      exact pow_ne_zero _ (hw p hp)

omit [Field k] in
variable {A : Type*} [CommRing A] in
/-- A nonzero entry of a weighted matrix comes from a rectangle of nonzero weight. -/
theorem exists_rect_of_weightedMatrix_ne_zero {v : Fin n × Fin n → A} {x y : Equiv.Perm (Fin n)}
    (h : weightedMatrix S v x y ≠ 0) :
    ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ cellWeight v r.rect.chain ≠ 0 := by
  by_contra hc
  refine h ?_
  rw [weightedMatrix, rectMatrix_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  split_ifs with ht
  · have : cellWeight v r.rect.chain = 0 :=
      by_contra fun hne => hc ⟨r, (mem_filter.1 hr).2, ht, hne⟩
    rw [this, smul_zero]
  · rfl

/-- A weighted boundary with forbidden cells containing all decorations squares to zero. -/
theorem forbidWeight_mul_self (hQ : G.ContainsMarks Q) :
    weightedMatrix S (forbidWeight Q w) * weightedMatrix S (forbidWeight Q w) = 0 := by
  rcases lt_or_ge n 2 with hn | hn
  · suffices weightedMatrix S (forbidWeight Q w) = 0 by rw [this, Matrix.mul_zero]
    ext x y
    by_contra h
    obtain ⟨r, -⟩ := exists_rect_of_weightedMatrix_ne_zero S h
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    exact r.rect.left_ne_right (Subsingleton.elim _ _)
  rw [weightedMatrix_mul_self S hn, Grid.potential, Finset.sum_eq_zero fun i _ => ?_, zero_smul]
  rw [prod_eq_zero (mem_univ (G.X.symm i)) ?_, prod_eq_zero (mem_univ (G.X i)) ?_, sub_self]
  · exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hQ i).1) _
  · refine Set.indicator_of_notMem (Set.notMem_compl_iff.2 ?_) _
    have := (hQ (G.X.symm i)).1
    rwa [G.X.apply_symm_apply] at this

/-- A set closed under the rectangles avoiding `Q` is closed under the entries of the matrix. -/
theorem mem_iff_of_weightedMatrix_ne_zero {C : Set (Equiv.Perm (Fin n))}
    (hC : IsClosedUnder Q C) {x y : Equiv.Perm (Fin n)}
    (h : weightedMatrix S (forbidWeight Q w) x y ≠ 0) : x ∈ C ↔ y ∈ C := by
  obtain ⟨r, rfl, rfl, hr⟩ := exists_rect_of_weightedMatrix_ne_zero S h
  exact hC r (avoids_of_cellWeight_ne_zero hr)

variable {r₀ : ℕ} {T : Fin r₀ → RectB n} {σ : Fin r₀ → ℤˣ} {a : Fin r₀ → ℤ}

/-- **Exactness descends to the top states of a layer.** -/
theorem isExactOn_topStates (hQ : G.ContainsMarks Q) (hw : ∀ p, p ∉ Q → w p ≠ 0)
    (hL : IsLayer Q T σ a) {C : Set (Equiv.Perm (Fin n))} (hC : IsClosedUnder Q C)
    (hex : IsExactOn (weightedMatrix S (forbidWeight Q w)) C) :
    IsExactOn (weightedMatrix S (forbidWeight (Q ∪ cornerCells T) w)) (topStates T σ C) := by
  classical
  rcases isEmpty_or_nonempty (Fin r₀) with hι | hι
  · rw [show Q ∪ cornerCells T = Q from Set.union_eq_left.2 fun p ⟨t, _⟩ => isEmptyElim t,
      show topStates T σ C = C by ext x; simp [topStates]]
    exact hex
  set M := weightedMatrix S (forbidWeight Q w) with hM
  set A : Equiv.Perm (Fin n) → ℤ := fun x => ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card with hA
  set Ψ : Equiv.Perm (Fin n) → ℤ := fun x => ∑ t, a t * (tileColumns (T t) x).card
  set ψ : ℤ := ∑ t, a t * if σ t = 1 then 1 else 0
  set P : ℤ := ((Finset.univ.filter fun t => σ t = 1).card : ℤ)
  set κ := layerKey G T Ψ
  set s : Set (Equiv.Perm (Fin n)) := {x | x ∈ C ∧ A x = P}
  have hΨ : IsCornerDrop Q T Ψ := hL.isCornerDrop
  have hsC : IsClosedUnder Q s := fun r hr =>
    and_congr (hC r hr) (by simp only [hA, hL.sum_sign_card_eq r hr])
  have hcl : ∀ x y, M x y ≠ 0 → (x ∈ s ↔ y ∈ s) := fun x y h =>
    mem_iff_of_weightedMatrix_ne_zero S hsC h
  have hκ : ∀ x ∈ s, ∀ y ∈ s, M x y ≠ 0 → κ y ≤ κ x := by
    intro x _ y _ h
    obtain ⟨r, rfl, rfl, hr⟩ := exists_rect_of_weightedMatrix_ne_zero S h
    exact layerKey_tgt_le hQ hΨ r (avoids_of_cellWeight_ne_zero hr)
  have htop : ∀ x ∈ topStates T σ C, x ∈ s ∧ κ x = toLex (2 * ψ, toLex (0, 0)) := by
    rintro x ⟨hxC, hx⟩
    refine ⟨⟨hxC, ?_⟩, ?_⟩
    · simp only [hA, P, Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hx t]
      rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e]
    · have hnc : ¬ IsCrowded T x := fun ⟨t, ht⟩ => by
        rw [hx t] at ht
        split_ifs at ht <;> omega
      simp only [κ, layerKey_of_not_isCrowded hnc, Ψ, ψ]
      congr 3
      exact Finset.sum_congr rfl fun t _ => by simp only [hx t, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
  have hcrowd : ∀ x ∈ s, κ x ≠ toLex (2 * ψ, toLex (0, 0)) → IsCrowded T x := fun x hx hne =>
    isCrowded_of_not_top hx.2 fun h => hne (htop x ⟨hx.1, h⟩).2
  have hlev : ∀ c, c ≠ toLex (2 * ψ, toLex (0, 0)) → IsExactOn M {x | x ∈ s ∧ κ x = c} := by
    intro c hc
    refine isExactOn_of_matched (fun x hx => ?_) fun x _ => ?_
    · obtain ⟨r, ⟨hrQ, hor, heq⟩, huniq⟩ :=
        existsUnique_rect_layerKey_eq hQ hΨ hL.blocks (hcrowd x hx.1 (hx.2 ▸ hc))
      have hsame : κ r.tgt = κ r.src := heq
      have hs : r.src ∈ s ∧ r.tgt ∈ s ∧ κ r.src = c := by
        rcases hor with h | h
        · exact ⟨h ▸ hx.1, (hsC r hrQ).1 (h ▸ hx.1), h ▸ hx.2⟩
        · exact ⟨(hsC r hrQ).2 (h ▸ hx.1), h ▸ hx.1, by rw [← hsame, h]; exact hx.2⟩
      have hval : M r.src r.tgt ≠ 0 := by
        rw [hM, weightedMatrix, rectMatrix_apply,
          Finset.sum_eq_single r (fun r' hr' hne => ?_) (fun h => absurd (by simp) h), if_pos rfl]
        · rcases Int.units_eq_one_or (S.sign r) with e | e <;>
            simp [e, cellWeight_ne_zero_of_avoids hw hrQ]
        · split_ifs with ht
          · have hsrc : r'.src = r.src := (mem_filter.1 hr').2
            by_cases hz : cellWeight (forbidWeight Q w) r'.rect.chain = 0
            · rw [hz, smul_zero]
            refine absurd (huniq r' ⟨avoids_of_cellWeight_ne_zero hz, ?_, ?_⟩) hne
            · rw [hsrc, ht]
              exact hor
            · rw [hsrc, ht]
              exact heq
          · rfl
      refine ⟨(r.src, r.tgt), ⟨⟨hs.1, hs.2.2⟩, ⟨hs.2.1, hsame.trans hs.2.2⟩, hval,
        hor.imp Eq.symm Eq.symm⟩, fun e ⟨h1, h2, h3, h4⟩ => ?_⟩
      obtain ⟨r', hs', ht', hr'⟩ := exists_rect_of_weightedMatrix_ne_zero S h3
      obtain rfl : r' = r := huniq r' ⟨avoids_of_cellWeight_ne_zero hr',
        h4.imp (fun h => hs'.trans h.symm) (fun h => ht'.trans h.symm),
        by rw [ht', hs']; exact h2.2.trans h1.2.symm⟩
      exact Prod.ext hs'.symm ht'.symm
    · by_contra h
      obtain ⟨r, hs, ht, -⟩ := exists_rect_of_weightedMatrix_ne_zero S h
      have e := congrArg (fun f : Equiv.Perm (Fin n) => f r.rect.left) (ht.trans hs.symm)
      simp only [r.tgt_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at e
      exact r.rect.left_ne_right (r.src.injective e).symm
  have hexs : IsExactOn M s := hex.of_summand (fun x hx => hx.1) fun x _ y _ h => hcl x y h
  have hlevel := IsExactOn.level hcl hκ (forbidWeight_mul_self S hQ) hexs hlev
  rw [show {x | x ∈ s ∧ κ x = toLex (2 * ψ, toLex (0, 0))} = topStates T σ C from
    Set.ext fun x => ⟨fun ⟨hx, hk⟩ => ⟨hx.1, by_contra fun h => by
      have hc := isCrowded_of_not_top hx.2 h
      rw [show κ x = _ from layerKey_of_isCrowded hc] at hk
      have := congrArg (fun p => (ofLex p).1) hk
      simp at this
      omega⟩, htop x⟩] at hlevel
  refine hlevel.congr fun x hx y hy => ?_
  rw [hM, weightedMatrix, weightedMatrix, rectMatrix_apply, rectMatrix_apply]
  refine Finset.sum_congr rfl fun r hr => ?_
  split_ifs with ht
  swap
  · rfl
  congr 1
  by_cases hrQ : r.rect.Avoids Q
  · have hc : r.rect.Avoids (cornerCells T) := by
      refine avoids_of_layerKey_eq (G := G) hΨ r hrQ ?_
      rw [(mem_filter.1 hr).2, ht]
      exact (htop y hy).2.trans (htop x hx).2.symm
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : r.rect.chain p = 0
    · simp [hp]
    · have h1 : p ∉ Q := fun h => hp (hrQ p h)
      have h2 : p ∉ cornerCells T := fun h => hp (hc p h)
      rw [forbidWeight, forbidWeight, Set.indicator_of_mem (Set.mem_compl h1),
        Set.indicator_of_mem (by simp [h1, h2])]
  · have h1 : cellWeight (forbidWeight Q w) r.rect.chain = 0 :=
      by_contra fun h => hrQ (avoids_of_cellWeight_ne_zero h)
    have h2 : cellWeight (forbidWeight (Q ∪ cornerCells T) w) r.rect.chain = 0 :=
      by_contra fun h => hrQ (RectB.avoids_union.1 (avoids_of_cellWeight_ne_zero h)).1
    rw [h1, h2]

/-- Exactness descends along a refinement. -/
theorem isExactOn_of_refinesTo {C C' : Set (Equiv.Perm (Fin n))} {Q' : Set (Fin n × Fin n)}
    (h : G.RefinesTo Q C Q' C') (hQ : G.ContainsMarks Q) (hC : IsClosedUnder Q C)
    (hw : ∀ p, p ∉ Q → w p ≠ 0) (hex : IsExactOn (weightedMatrix S (forbidWeight Q w)) C) :
    IsExactOn (weightedMatrix S (forbidWeight Q' w)) C' ∧ ∀ p, p ∉ Q' → w p ≠ 0 := by
  induction h with
  | refl => exact ⟨hex, hw⟩
  | layer T σ a h hL ih =>
    exact ⟨isExactOn_topStates S (h.containsMarks hQ) ih.2 hL (h.isClosedUnder hC) ih.1,
      fun p hp => ih.2 p fun hp' => hp (Or.inl hp')⟩

omit [Field k] in
variable {R : Type*} [CommRing R] in
/-- The weighted boundary of a chain, read as a row vector times the weighted matrix. -/
theorem weightedBoundary_apply_eq_vecMul (v : Fin n × Fin n → R) (f : Equiv.Perm (Fin n) →₀ R)
    (y : Equiv.Perm (Fin n)) : weightedBoundary S v f y = (⇑f ᵥ* weightedMatrix S v) y := by
  conv_lhs => rw [← Finsupp.univ_sum_single f, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finsupp.smul_single_one x, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

open Classical in
/-- **Layers with a nonzero count keep every twisted tilde complex from being exact.** -/
theorem not_isExactMap_of_refinesTo {C₀ C : Set (Equiv.Perm (Fin n))}
    (hC₀ : IsClosedUnder G.markCells C₀) (h : G.RefinesTo G.markCells C₀ Q C)
    (hcount : ∑ x ∈ univ.filter (fun x => x ∈ C), (Equiv.Perm.sign x : ℤ) ≠ 0)
    (hw : IsTwist G w) : ¬ IsExactMap (weightedBoundary S w) := by
  intro hex
  have hmark : ∀ p, p ∉ G.markCells → w p ≠ 0 := fun p hp h0 =>
    hp (((hw p).1 h0).elim (fun e => Or.inr e.symm) fun e => Or.inl e.symm)
  have hforbid : forbidWeight G.markCells w = w := Set.indicator_eq_self.2 fun p hp hmem =>
    hp ((hw p).2 (hmem.elim (fun e => Or.inr e.symm) fun e => Or.inl e.symm))
  have huniv : IsExactOn (weightedMatrix S w) Set.univ := by
    intro z _ hz
    obtain ⟨b, hb⟩ := hex (show weightedBoundary S w (Finsupp.equivFunOnFinite.symm z) = 0 from
      Finsupp.ext fun y => by
        rw [weightedBoundary_apply_eq_vecMul]
        exact hz y (Set.mem_univ y))
    refine ⟨b, Set.subset_univ _, fun y _ => ?_⟩
    rw [← weightedBoundary_apply_eq_vecMul, hb]
    rfl
  have hcl : ∀ x y, weightedMatrix S w x y ≠ 0 → (x ∈ C₀ ↔ y ∈ C₀) := fun x y hxy =>
    mem_iff_of_weightedMatrix_ne_zero S hC₀ (by rwa [hforbid])
  obtain ⟨hend, -⟩ := isExactOn_of_refinesTo S (w := w) h G.containsMarks_markCells hC₀ hmark
    (by rw [hforbid]; exact huniv.of_summand (Set.subset_univ _) fun x _ y _ => hcl x y)
  have hsum := hend.sum_sign_eq_zero
    (fun x y hxy => mem_iff_of_weightedMatrix_ne_zero S (h.isClosedUnder hC₀) hxy)
    (forbidWeight_mul_self S (h.containsMarks G.containsMarks_markCells))
    (fun x => Equiv.Perm.sign x) fun x y hxy => by
      obtain ⟨r, rfl, rfl, -⟩ := exists_rect_of_weightedMatrix_ne_zero S hxy
      rw [r.tgt_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap r.rect.left_ne_right, mul_neg,
        mul_one]
  exact hcount hsum

open Classical in
/-- **Layers with a nonzero count keep the twisted tilde homology from vanishing**, whatever the
pairings with the components. -/
theorem not_twistedTildeVanishes_of_refinesTo {C₀ C : Set (Equiv.Perm (Fin n))}
    (hC₀ : IsClosedUnder G.markCells C₀) (h : G.RefinesTo G.markCells C₀ Q C)
    (hcount : ∑ x ∈ univ.filter (fun x => x ∈ C), (Equiv.Perm.sign x : ℤ) ≠ 0)
    {l : ℕ} (e : G.Component ≃ Fin l) (τ : Fin l → k) : ¬ TwistedTildeVanishes G e τ :=
  fun ⟨S, _, hw, _, hex⟩ => not_isExactMap_of_refinesTo S hC₀ h hcount hw hex

end FloerLinks.Detection
