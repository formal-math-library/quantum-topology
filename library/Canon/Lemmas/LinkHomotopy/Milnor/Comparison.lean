/-
Longitude words of link-homotopic configurations agree in the reduced free group.
-/
import Canon.Lemmas.LinkHomotopy.Braid
import Canon.Lemmas.LinkHomotopy.Milnor.Longitude
import Canon.Lemmas.LinkHomotopy.Plane.Deletion

/-!
# Comparing longitude words

Read in the reduced free group of the other punctures, the longitude words of the last strands of
`c` and `c'` differ by the value of the horizontal loop of any configuration with vertical other
strands that is link homotopic to the stack of `c` and the reflection of `c'`.  So link-homotopic
configurations have equal words there, for every strand.

## Main results

* `LinkHomotopy.pathValue_horizontal_eq_one_iff`.
* `LinkHomotopy.mk_deleteWord_eq_of_homotopic`.
-/

open Set Filter Metric
open scoped Topology unitInterval
open DiscStringLink (cylinder puncturedDisc IsArcSystem IsMeridianHom)

noncomputable section

namespace LinkHomotopy

/-- The points of a system of arcs are distinct. -/
theorem Plane.injective_of_isArcSystem {n : ℕ} {p : Fin n → ℂ} {b : ℂ} {a : Fin n → C(I, ℂ)}
    (ha : IsArcSystem p b a) : Function.Injective p :=
  fun i j e => ha.2.2.2.2.2 j i 1 ((ha.2.1 j).2.trans e.symm)

/-- A strand that stays over its point has the vertical segment as its range. -/
theorem Config.range_eq_segment_of_fst {n : ℕ} {p : Fin n → ℂ} (c : Config p) {i : Fin n}
    (h : ∀ t, (c.path i t).1 = p i) :
    range (c.path i) = segment ℝ ((p i, 0) : ℂ × ℝ) (p i, 1) := by
  rw [← Prod.image_mk_segment_right, segment_eq_Icc zero_le_one]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, (c.mem i t).2, Prod.ext (h t).symm rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := c.exists_height_eq i hs
    exact ⟨t, Prod.ext (h t) ht⟩

variable {m : ℕ} {p : Fin (m + 1) → ℂ}

/-- **The longitude words agree exactly when the loop of the difference has trivial value.** -/
theorem pathValue_horizontal_eq_one_iff (hp : ∀ i : Fin m, ‖p i.castSucc‖ < 1)
    {bq : puncturedDisc fun i : Fin m => p i.castSucc} (hb : ‖(bq : ℂ)‖ = 1)
    {aq : Fin m → C(I, ℂ)} (ha : IsArcSystem (fun i : Fin m => p i.castSucc) bq aq)
    {e : FreeGroup (Fin m) →*
      (FundamentalGroup (puncturedDisc fun i : Fin m => p i.castSucc) bq)ᵐᵒᵖ}
    (he : IsMeridianHom aq e) {l : List (Fin m)}
    (hl : l.Pairwise fun i j => (p i.castSucc).re ≤ (p j.castSucc).re) (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) {c c' Y : Config p}
    (hc : ∀ (i : Fin m) t, ‖(c.path i.castSucc t).1‖ < 1)
    (hc' : ∀ (i : Fin m) t, ‖(c'.path i.castSucc t).1‖ < 1)
    (hY : ∀ (i : Fin m) t, (Y.path i.castSucc t).1 = p i.castSucc)
    (h : Y.Homotopic (c.stack c'.reflect)) {γ : Path (bq : ℂ) (p (Fin.last m))}
    (hγ : ∀ t (i : Fin m), γ t ≠ p i.castSucc) {w w' : FreeGroup (Fin m)}
    {δ δ' : Path (bq : ℂ) bq} (hδ : ∀ t, δ t ∈ puncturedDisc fun i : Fin m => p i.castSucc)
    (hδ' : ∀ t, δ' t ∈ puncturedDisc fun i : Fin m => p i.castSucc)
    (hw : e w = Plane.loopClass δ hδ) (hw' : e w' = Plane.loopClass δ' hδ')
    (hlong : c.IsLongitudeWord (Fin.last m) γ δ m)
    (hlong' : c'.IsLongitudeWord (Fin.last m) γ δ' m) :
    pathValue (planeValue (fun i : Fin m => p i.castSucc) l
        fun i => ReducedFreeGroup.mk _ (FreeGroup.of i)) _ _ (Y.horizontal (Fin.last m)) = 1 ↔
      ReducedFreeGroup.mk _ w = ReducedFreeGroup.mk _ w' := by
  obtain ⟨Φ, hΦ, hdetect⟩ := exists_planeHom (b := bq) hl hnd hall
  obtain ⟨C₀, hC₀⟩ :=
    exists_reducedColouring_vertical (p := fun i : Fin m => p i.castSucc) hl
  set P := planeValue (fun i : Fin m => p i.castSucc) l
    fun i => ReducedFreeGroup.mk _ (FreeGroup.of i)
  have hN : (⊤ : Subgroup (ReducedFreeGroup (Fin m))).lowerCentralSeries m = ⊥ := by
    rw [← Subgroup.map_top_of_surjective (ReducedFreeGroup.mk (Fin m))
        ReducedFreeGroup.exists_mk_eq, ← Subgroup.map_lowerCentralSeries, Subgroup.map_eq_bot_iff]
    intro g hg
    exact ReducedFreeGroup.mk_eq_one_iff.2
      (FreeGroup.lowerCentralSeries_le_reducedRelators (Fintype.card_fin m).le hg)
  obtain ⟨T, x, lam, ω, hT, hl₀, hω, hmem⟩ := hlong
  obtain ⟨T', x', lam', ω', hT', hl₁, hω', hmem'⟩ := hlong'
  have hval : ∀ (δ : Path (bq : ℂ) bq)
      (hδ : ∀ t, δ t ∈ puncturedDisc fun i : Fin m => p i.castSucc),
      pathValue P _ _ δ = Φ (Plane.loopClass δ hδ) := fun δ hδ => by
    rw [Plane.loopClass, VanKampen.loopClass, hΦ]
    exact VanKampen.congr_of_forall_eq (pathValue P) _ _ fun t => rfl
  have hC : ∀ x y, C₀.value x y = P x.1 y.1 := fun x y => C₀.value_eq_of_val_eq (hC₀ ∅ x y)
  have key := pathValue_last_eq (fun _ _ hx _ hy => FreeGroup.reducedNormal_commute hx hy) hN
    (fun i => mem_ball_zero_iff.2 (hp i)) C₀ (isFlatOn_compl_punctures hl) hC hc hc'
    (fun i => Y.range_eq_segment_of_fst (hY i)) h hb γ hγ hT hT' hl₀ hl₁ hω hω' hmem hmem'
  have e1 : pathValue C₀.value _ _ (Y.path (Fin.last m)) =
      pathValue P _ _ (Y.horizontal (Fin.last m)) := by
    rw [show C₀.value = fun x y => P x.1 y.1 from funext fun x => funext (hC x),
      pathValue_map P continuous_fst]
    exact VanKampen.congr_of_forall_eq (pathValue P) _ _ fun t => rfl
  have hconj : ∀ A x : ReducedFreeGroup (Fin m), A⁻¹ * x * A = 1 ↔ x = 1 := fun A x => by
    simpa using conj_eq_one_iff (a := A⁻¹) (b := x)
  rw [← e1, key, hval δ hδ, hval δ' hδ', ← hw, ← hw', mul_assoc (_⁻¹), hconj, ← map_inv,
    ← map_mul, ← map_inv, ← map_mul, hdetect aq e ha he, map_mul, map_inv, mul_inv_eq_one]

/-- **Link-homotopic configurations have the same longitude words in the reduced free group of
the other strands.** -/
theorem mk_deleteWord_eq_of_homotopic (hp : ∀ i, ‖p i‖ < 1) {b : puncturedDisc p}
    (hb : ‖(b : ℂ)‖ = 1) {a : Fin (m + 1) → C(I, ℂ)} (ha : IsArcSystem p b a)
    {e : FreeGroup (Fin (m + 1)) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ}
    (he : IsMeridianHom a e) {c c' : Config p} (hc : ∀ i t, ‖(c.path i t).1‖ < 1)
    (hc' : ∀ i t, ‖(c'.path i t).1‖ < 1) (h : c.Homotopic c') (j : Fin (m + 1))
    {w w' : FreeGroup (Fin (m + 1))} {δ δ' : Path (b : ℂ) b} (hδ : ∀ t, δ t ∈ puncturedDisc p)
    (hδ' : ∀ t, δ' t ∈ puncturedDisc p) (hw : e w = Plane.loopClass δ hδ)
    (hw' : e w' = Plane.loopClass δ' hδ')
    (hlong : c.IsLongitudeWord j (Plane.arcPath ha j) δ m)
    (hlong' : c'.IsLongitudeWord j (Plane.arcPath ha j) δ' m) :
    ReducedFreeGroup.mk _ (ReducedFreeGroup.deleteWord j w) =
      ReducedFreeGroup.mk _ (ReducedFreeGroup.deleteWord j w') := by
  -- renumber so that the strand comes last
  set f : Fin (m + 1) → Fin (m + 1) := Fin.lastCases j j.succAbove 
  have hfl : f (Fin.last m) = j := by simp [f]
  have hfc : (fun i : Fin m => f i.castSucc) = j.succAbove := by simp [f]
  have hf : Function.Injective f := by
    intro x y
    induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
      simp [f, Fin.succAbove_ne, (Fin.succAbove_ne j _).symm, Fin.succAbove_right_injective.eq_iff]
  have key : ∀ g : Fin m → Fin (m + 1), g = j.succAbove →
      ∃ (bq : puncturedDisc fun i => p (g i)) (e' : FreeGroup (Fin m) →*
        (FundamentalGroup (puncturedDisc fun i => p (g i)) bq)ᵐᵒᵖ) (aq : Fin m → C(I, ℂ))
        (hbq : (bq : ℂ) = b), IsArcSystem (fun i => p (g i)) bq aq ∧ IsMeridianHom aq e' ∧
      ∀ (v : FreeGroup (Fin (m + 1))) (η : Path (b : ℂ) b) (hη : ∀ t, η t ∈ puncturedDisc p),
        e v = Plane.loopClass η hη → e' (ReducedFreeGroup.deleteWord j v) =
          Plane.loopClass (η.cast hbq hbq) fun t => Plane.puncturedDisc_subset p g (hη t) := by
    rintro _ rfl
    obtain ⟨e', he', hdel⟩ := Plane.exists_isMeridianHom_delete ha he j
      (bq := ⟨b, Plane.puncturedDisc_subset p _ b.2⟩) rfl
    exact ⟨⟨b, _⟩, e', _, rfl, Plane.isArcSystem_comp ha Fin.succAbove_right_injective, he', hdel⟩
  obtain ⟨bq, e', aq, hbq, haq, he', hdel⟩ := key _ hfc
  obtain ⟨l, hl, hnd, hall⟩ := exists_sorted_list fun i : Fin m => p (f i.castSucc)
  let γ : Path (bq : ℂ) (p (f (Fin.last m))) := (Plane.arcPath ha j).cast hbq (congrArg p hfl)
  have hd : ∀ (c : Config p), (∀ i t, ‖(c.path i t).1‖ < 1) → ∀ (δ : Path (b : ℂ) b),
      c.IsLongitudeWord j (Plane.arcPath ha j) δ m →
      (c.restrict f hf).IsLongitudeWord (Fin.last m) γ (δ.cast hbq hbq) m := by
    intro c hc δ hlong
    have h1 := hlong.restrict hf hfl (γ' := (Plane.arcPath ha j).cast rfl (congrArg p hfl))
      fun t => rfl
    obtain ⟨T, x, lam, ω, hT, hl₀, hω, hmem⟩ := h1
    exact ⟨T, x, lam, ω, hT, fun t => (hl₀ t).trans (by
      simp only [Config.longitudeLoop, Path.trans_apply, γ]
      split_ifs <;> simp [Path.segment_apply, hbq]), hω, hmem⟩
  have hr : (c.restrict f hf).Homotopic (c'.restrict f hf) := h.restrict f hf
  have hstr : ((Config.straight (fun i => p (f i)) (fun i => mem_closedBall_zero_iff.2 (hp _).le)
      ((Plane.injective_of_isArcSystem ha).comp hf))).Homotopic
      ((c.restrict f hf).stack (c'.restrict f hf).reflect) :=
    ((hr.stack (Config.Homotopic.refl _)).trans (Config.stack_reflect_homotopic_straight
      (fun i => mem_ball_zero_iff.2 (hp _)) ((Plane.injective_of_isArcSystem ha).comp hf) _)).symm
  refine (pathValue_horizontal_eq_one_iff (p := fun i => p (f i)) (fun i => hp _) (hbq ▸ hb)
    haq he' hl hnd hall (fun i t => hc _ t) (fun i t => hc' _ t) (fun i t => rfl) hstr
    (fun t i => ?_) _ _ (hdel w δ hδ hw) (hdel w' δ' hδ' hw') (hd c hc δ hlong)
    (hd c' hc' δ' hlong')).1 ?_
  · exact Plane.arcPath_ne ha (fun e => Fin.castSucc_lt_last i |>.ne (hf (e.trans hfl.symm))) t
  · exact ((isFlatOn_compl_punctures hl).isCocycleOn_pathValue
      (isOpen_compl_punctures _)).of_forall_eq_const
        (fun ⟨i, hi⟩ => (Fin.castSucc_lt_last i).ne (hf (Plane.injective_of_isArcSystem ha hi)))
        _ fun t => rfl

end LinkHomotopy

end
