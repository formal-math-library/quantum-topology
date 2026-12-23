/-
Lollipops below a hole, reflected, are curves round the hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchCells
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.GatedTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PetalCurves

/-!
# Lollipops as curves round a hole

A gated tangle consists of arcs of a diagram on a stick, of arcs from the stick to the outer legs of
a petal, and of arcs of a diagram at the outer legs on the right.  With the strands of the petal and
reflected it is a picture of curves round the hole with these two diagrams, and the inner strands of
the petal, whose legs are joined below the hole, are rings round the hole.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_gatedPictures`
-/

open Set Function Sum Topology
open Canon (PlanarMatching)
open Canon.BHMVPlanar (legX mirror petalRow petalStrand)
open Canon.PlanarMatching (petalPlace petalSize)
open Canon.Skein (IsArcSystem stripEnd)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-! ### Reflected curves -/

theorem mirror_zero (p : ℝ × ℝ) : mirror 0 p = (p.1, -p.2) := Prod.ext rfl (zero_sub _)

theorem involutive_mirror : Involutive (mirror 0) := fun p =>
  Prod.ext rfl (sub_sub_cancel 0 p.2)

theorem continuous_mirror : Continuous (mirror 0) :=
  continuous_fst.prodMk (continuous_const.sub continuous_snd)

theorem isEmbedding_mirror : IsEmbedding (mirror 0) :=
  (Homeomorph.mk involutive_mirror.toPerm continuous_mirror continuous_mirror).isEmbedding

theorem mem_image_mirror {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} : p ∈ mirror 0 '' S ↔ mirror 0 p ∈ S := by
  rw [involutive_mirror.image_eq_preimage_symm, mem_preimage]

/-- Curves above the level `-1` and curves below it, turned over, are a picture of curves round a
hole. -/
theorem isArchPicture_mirror {n c : ℕ} {δ₀ : Fin n ⊕ Bool × Fin c → Fin n ⊕ Bool × Fin c}
    {δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c} {r : Bool → Fin c → ℝ} {U L : Set (ℝ × ℝ)}
    (hUc : IsClosed U) (hLc : IsClosed L) (hr : ∀ b i, r b i ∈ Icc (21 / 20 : ℝ) (3 / 2))
    (hri : ∀ b, Injective (r b)) (hU : ∀ p ∈ U, |p.1 - 3| ≤ 3 / 2 ∧ p.2 ∈ Icc (-4 : ℝ) (-1))
    (hL : ∀ p ∈ L, |p.1 - 3| ≤ 3 / 2 ∧ p.2 ∈ Icc (-1 : ℝ) 2 ∧
      (21 / 20 ≤ |p.1 - 3| ∨ 1 / 2 ≤ p.2))
    (hUg : ∀ p : ℝ × ℝ, p.2 = -1 → (p ∈ U ↔ mirror 0 p ∈ range (archGate r)))
    (hLg : ∀ p : ℝ × ℝ, p.2 = -1 → (p ∈ L ↔ mirror 0 p ∈ range (archGate r)))
    (hrim : ∀ p : ℝ × ℝ, p.2 = -4 →
      (p ∈ U ↔ ∃ k : Fin n, p.1 = 3 + 3 / 2 * Skein.cableCentre n k))
    (hJU : JoinsEnds (mirror 0 '' U) (archUpperEnd r) δ₀)
    (hJL : JoinsEnds (mirror 0 '' L) (archLowerEnd r) δ₁) :
    IsArchPicture δ₀ δ₁ r (mirror 0 '' (U ∪ L)) := by
  have hstep : ∀ x : ℝ, 21 / 20 ≤ |x - 3| → archStep x = 1 := fun x hx =>
    archStep_eq_one (by rw [← sq_abs]; nlinarith)
  have hgate : ∀ q, archGate r q ∈ archUpper ∩ archLower ∧ (archGate r q).2 = 1 := fun q => by
    have h1 : |(archGate r q).1 - 3| ∈ Icc (21 / 20 : ℝ) (3 / 2) := by
      rcases q with ⟨_ | _, i⟩
      · have h := hr false i
        simp only [archGate, Bool.false_eq_true, if_false, add_sub_cancel_left]
        rwa [abs_of_pos (by linarith [h.1])]
      · have h := hr true i
        simp only [archGate, if_true, sub_sub_cancel_left, abs_neg]
        rwa [abs_of_pos (by linarith [h.1])]
    have h2 := hstep _ h1.1
    refine ⟨⟨⟨h1.2, ?_⟩, h1.2, ?_⟩, rfl⟩
    · rw [h2]
      exact ⟨by norm_num [archGate], by norm_num [archGate]⟩
    · rw [h2]
      exact ⟨by norm_num [archGate], by norm_num [archGate]⟩
  have hUsub : mirror 0 '' U ⊆ archUpper := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hU _ (mem_image_mirror.1 hp)
    have h4 := (archStep_mem p.1).2
    simp only [mirror_zero] at h1 h2 h3
    exact ⟨h1, by linarith, by linarith⟩
  have hLsub : mirror 0 '' L ⊆ archLower := fun p hp => by
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hL _ (mem_image_mirror.1 hp)
    simp only [mirror_zero] at h1 h2 h3 h4
    refine ⟨h1, by linarith, ?_⟩
    rcases h4 with h4 | h4
    · rw [hstep _ h4]
      linarith
    · linarith [(archStep_mem p.1).1]
  have hboth : ∀ p ∈ archUpper, p ∈ archLower → (mirror 0 p).2 = -1 := fun p h1 h2 => by
    rw [mirror_zero, (eq_one_of_mem_archUpper h1 h2).2]
  have hupper : mirror 0 '' (U ∪ L) ∩ archUpper = mirror 0 '' U := by
    rw [image_union]
    refine Subset.antisymm ?_ fun p hp => ⟨Or.inl hp, hUsub hp⟩
    rintro p ⟨hp | hp, h1⟩
    · exact hp
    · have h2 := hboth p h1 (hLsub hp)
      rw [mem_image_mirror] at hp ⊢
      exact (hUg _ h2).2 ((hLg _ h2).1 hp)
  have hlower : mirror 0 '' (U ∪ L) ∩ archLower = mirror 0 '' L := by
    rw [image_union]
    refine Subset.antisymm ?_ fun p hp => ⟨Or.inr hp, hLsub hp⟩
    rintro p ⟨hp | hp, h1⟩
    · have h2 := hboth p (hUsub hp) h1
      rw [mem_image_mirror] at hp ⊢
      exact (hLg _ h2).2 ((hUg _ h2).1 hp)
    · exact hp
  refine ⟨?_, ?_, hr, hri, ?_, ?_, hupper ▸ hJU, hlower ▸ hJL⟩
  · rw [involutive_mirror.image_eq_preimage_symm]
    exact (hUc.union hLc).preimage continuous_mirror
  · rw [image_union]
    exact union_subset_union hUsub hLsub
  · ext p
    constructor
    · rintro ⟨hp, h4⟩
      have h1 : (mirror 0 p).2 = -4 := by rw [mirror_zero, h4]
      rcases mem_image_mirror.1 hp with h | h
      · obtain ⟨k, hk⟩ := (hrim _ h1).1 h
        exact ⟨k, Prod.ext hk.symm h4.symm⟩
      · linarith [(hL _ h).2.1.1]
    · rintro ⟨k, rfl⟩
      exact ⟨mem_image_mirror.2 (Or.inl ((hrim _ (by simp [mirror_zero])).2 ⟨k, rfl⟩)), rfl⟩
  · rw [hupper]
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp, h1⟩
      have h2 := (hUg _ (hboth p (hUsub hp) h1)).1 (mem_image_mirror.1 hp)
      rwa [involutive_mirror p] at h2
    · rintro _ ⟨q, rfl⟩
      refine ⟨mem_image_mirror.2 ((hUg _ ?_).2 ?_), (hgate q).1.2⟩
      · rw [mirror_zero, (hgate q).2]
      · rw [involutive_mirror]
        exact mem_range_self q

/-! ### Rings -/

section Ring

variable {e m : ℕ} {i : Fin e} {E : PlanarMatching m (petalSize ![e])} {x : Fin m → ℝ}
  {γ : _ → ℝ → ℝ × ℝ}

/-- An arc which joins the legs of an inner strand reaches the level `-1` in their ends. -/
theorem mem_ringArc_iff
    (hE : E.partner (inr (petalPlace ![e] 0 false i)) = inr (petalPlace ![e] 0 true i.rev))
    (h : IsArcSystem x (petalRow ![e]) (-(5 / 3)) (-1) 3 (3 / 2) E γ) {p : ℝ × ℝ}
    (hp : p.2 = -1) : p ∈ γ (inr (petalPlace ![e] 0 false i)) '' Icc 0 1 ↔
      p.1 = legX ![e] 0 false i ∨ p.1 = legX ![e] 0 true i.rev := by
  have hend := petalRow_petalPlace e false i
  have hend' := petalRow_petalPlace e true i.rev
  constructor
  · intro h1
    obtain ⟨z, rfl | rfl, rfl⟩ := (arc_bounds h (by norm_num) h1).2.2 (Or.inr hp)
    · exact Or.inl hend
    · rw [hE]
      exact Or.inr hend'
  · have h1 := arc_spec h (inr (petalPlace ![e] 0 false i))
    have h2 := (arc_spec h (inr (petalPlace ![e] 0 true i.rev))).2.2
    rw [← hE, h1.2.1, hE] at h2
    rintro (h3 | h3)
    · convert h1.2.2
      exact Prod.ext (h3.trans hend.symm) hp
    · convert h2
      exact Prod.ext (h3.trans hend'.symm) hp

/-- An arc which joins the legs of an inner strand stays above the level `-5/3`. -/
theorem lt_of_mem_ringArc
    (hE : E.partner (inr (petalPlace ![e] 0 false i)) = inr (petalPlace ![e] 0 true i.rev))
    (h : IsArcSystem x (petalRow ![e]) (-(5 / 3)) (-1) 3 (3 / 2) E γ) {p : ℝ × ℝ}
    (hp : p ∈ γ (inr (petalPlace ![e] 0 false i)) '' Icc 0 1) : -(5 / 3) < p.2 := by
  obtain ⟨-, h1, h2⟩ := arc_bounds h (by norm_num) hp
  refine lt_of_le_of_ne h1.1 fun h3 => ?_
  obtain ⟨z, rfl | rfl, rfl⟩ := h2 (Or.inl h3.symm)
  · norm_num [stripEnd] at h3
  · norm_num [hE, stripEnd] at h3

/-- An inner strand of a petal whose legs are joined by an arc below the hole is a ring round the
hole. -/
theorem isArchPicture_ring
    (hE : E.partner (inr (petalPlace ![e] 0 false i)) = inr (petalPlace ![e] 0 true i.rev))
    (h : IsArcSystem x (petalRow ![e]) (-(5 / 3)) (-1) 3 (3 / 2) E γ) :
    IsArchPicture (n := 0) (c := 1) (Sum.map id (Prod.map not id)) Sum.swap
      (fun b _ => if b then 3 - legX ![e] 0 false i else legX ![e] 0 true i.rev - 3)
      (mirror 0 '' (γ (inr (petalPlace ![e] 0 false i)) '' Icc 0 1 ∪ legStrand e i)) := by
  have hL := (legX_mem_Ioo i).1
  have hR := (legX_mem_Ioo i.rev).2
  set r : Bool → Fin 1 → ℝ :=
    fun b _ => if b then 3 - legX ![e] 0 false i else legX ![e] 0 true i.rev - 3 with hr
  have hgt : archGate r (true, 0) = mirror 0 (legX ![e] 0 false i, -1) := by
    simp [archGate, r, mirror_zero]
  have hgf : archGate r (false, 0) = mirror 0 (legX ![e] 0 true i.rev, -1) := by
    simp [archGate, r, mirror_zero]
  have hgates : range (archGate r) = {archGate r (true, 0), archGate r (false, 0)} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_ | _, k⟩, rfl⟩ <;> simp [Subsingleton.elim k 0]
    · rintro _ (rfl | rfl) <;> exact mem_range_self _
  obtain ⟨⟨ha1, ha2⟩, -, -⟩ := arc_spec h (inr (petalPlace ![e] 0 false i))
  obtain ⟨hs1, hs2⟩ := legStrand_spec i
  have hmem : ∀ p : ℝ × ℝ, p.2 = -1 → (mirror 0 p ∈ range (archGate r) ↔
      p.1 = legX ![e] 0 false i ∨ p.1 = legX ![e] 0 true i.rev) := fun p hp => by
    rw [hgates, hgt, hgf, mem_insert_iff, mem_singleton_iff,
      involutive_mirror.injective.eq_iff, involutive_mirror.injective.eq_iff]
    simp [hp, Prod.ext_iff]
  refine isArchPicture_mirror ha1.isClosed hs1.isClosed ?_
    (fun b => injective_of_subsingleton _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | _) -
    · simp only [r, Bool.false_eq_true, if_false]
      constructor <;> linarith [hR.1, hR.2]
    · simp only [r, if_true]
      constructor <;> linarith [hL.1, hL.2]
  · intro p hp
    obtain ⟨h1, h2, -⟩ := arc_bounds h (by norm_num) hp
    exact ⟨h1.le, by linarith [h2.1], h2.2⟩
  · intro p hp
    obtain ⟨h1, h2, h3, -⟩ := legStrand_bounds hp
    exact ⟨by linarith, ⟨h2.1, by linarith [h2.2]⟩, h3.imp_right fun h => by linarith⟩
  · exact fun p hp => (mem_ringArc_iff hE h hp).trans (hmem p hp).symm
  · exact fun p hp => (mem_legStrand_iff hp).trans (hmem p hp).symm
  · intro p hp
    constructor
    · intro h1
      linarith [(arc_bounds h (by norm_num) h1).2.1.1]
    · rintro ⟨k, -⟩
      exact k.elim0
  · refine joinsEnds_of_isPreconnected (a := inr (true, 0))
      (ha2.image _ continuous_mirror.continuousOn) ?_ ?_ ?_
    · refine Eq.trans ?_ hgates
      exact Subset.antisymm (by rintro _ ⟨k | k, rfl⟩; exacts [k.elim0, mem_range_self k])
        (by rintro _ ⟨k, rfl⟩; exact ⟨inr k, rfl⟩)
    · exact mem_of_eq_of_mem hgt (mem_image_of_mem _ ((mem_ringArc_iff hE h rfl).2 (Or.inl rfl)))
    · exact mem_of_eq_of_mem hgf (mem_image_of_mem _ ((mem_ringArc_iff hE h rfl).2 (Or.inr rfl)))
  · refine joinsEnds_of_isPreconnected (a := inl 0)
      (hs2.image _ continuous_mirror.continuousOn) ?_ ?_ ?_
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨k | k, rfl⟩ <;> rw [Subsingleton.elim k 0]
        exacts [Or.inl rfl, Or.inr rfl]
      · rintro _ (rfl | rfl) <;> exact mem_range_self _
    · exact mem_of_eq_of_mem hgf (mem_image_of_mem _ ((mem_legStrand_iff rfl).2 (Or.inr rfl)))
    · exact mem_of_eq_of_mem hgt (mem_image_of_mem _ ((mem_legStrand_iff rfl).2 (Or.inl rfl)))

end Ring

/-! ### The pictures -/

variable {c j : ℕ}

/-- The distances of the outer legs of a petal from the middle, from the hole outwards. -/
def outerDistance (c j : ℕ) (b : Bool) (i : Fin c) : ℝ :=
  if b then 3 - legX ![c + j] 0 false (i.rev.castAdd j) else outerLeg c j i - 3

theorem archGate_outerDistance (b : Bool) (i : Fin c) : archGate (outerDistance c j) (b, i) =
    mirror 0 (if b then legX ![c + j] 0 false (i.rev.castAdd j) else outerLeg c j i, -1) := by
  cases b <;> simp [archGate, outerDistance, mirror_zero]

theorem rev_castAdd_rev (i : Fin c) : (i.rev.castAdd j).rev = i.addNat j :=
  Fin.ext (by simp [Fin.val_rev]; omega)

/-- A line on the left goes to an outer left leg. -/
theorem gatedMatching_line_left (i : Fin c) :
    (gatedMatching c j (PlanarMatching.id c)).partner (inl (i.castAdd c)) =
      inr (petalPlace ![c + j] 0 false (i.castAdd j)) :=
  gatedMatching_partner_left _ (inl i)

/-- A line on the right goes to an outer right leg. -/
theorem gatedMatching_line_right (i : Fin c) :
    (gatedMatching c j (PlanarMatching.id c)).partner (inl (i.natAdd c)) =
      inr (petalPlace ![c + j] 0 true (i.addNat j)) :=
  gatedMatching_partner_right _ (inl i)

variable {D₀ : PlanarMatching (c + c) (c + c)} {D₁ : PlanarMatching c c}
  {γ₀ γ₁ γ₂ : _ → ℝ → ℝ × ℝ} {x : Fin (c + c) → ℝ} {u w : ℝ}

/-- The curves of a lollipop on its stick and at the outer legs of its petal are curves round the
hole. -/
theorem isArchPicture_outer (hx : x = fun k => 3 + 3 / 2 * Skein.cableCentre (c + c) k)
    (h₀ : IsArcSystem x x (-2) (-(5 / 3)) 3 (3 / 2) D₀ γ₀)
    (h₁ : IsArcSystem x (petalRow ![c + j]) (-(5 / 3)) (-1) 3 (3 / 2)
      (gatedMatching c j (PlanarMatching.id c)) γ₁) (hu : 81 / 20 ≤ u - w) (hw : u + w ≤ 9 / 2)
    (h₂ : IsArcSystem (outerLeg c j) (outerLeg c j) (-1) (-(4 / 5)) u w D₁ γ₂) :
    IsArchPicture (archPairing rfl D₀.partner) D₁.partner (outerDistance c j)
      (mirror 0 '' (((⋃ z, γ₀ z '' Icc 0 1) ∪ ({p | (∃ k, p.1 = x k) ∧ p.2 ∈ Icc (-4) (-2)} ∪
        ⋃ k, γ₁ (inl k) '' Icc 0 1)) ∪ ((⋃ z, γ₂ z '' Icc 0 1) ∪ ⋃ i : Fin c,
          ({p | p.1 = legX ![c + j] 0 false (i.rev.castAdd j) ∧ p.2 ∈ Icc (-1) (-(4 / 5))} ∪
            petalStrand ![c + j] 0 (i.rev.castAdd j))))) := by
  have hleft := fun i : Fin (c + j) => (legX_mem_Ioo i).1
  have hright := fun i : Fin (c + j) => (legX_mem_Ioo i).2
  obtain ⟨hxm, hxl⟩ := GilmerMasbaum.strandPlace_spec (c + c)
  simp only [GilmerMasbaum.strandPlace_zero] at hxm hxl
  rw [← hx] at hxm
  replace hxl : ∀ k, |x k - 3| < 3 / 2 := fun k => by rw [hx]; exact hxl k
  let l : Fin (c + c) → Fin (petalSize ![c + j]) :=
    Fin.addCases (fun i => petalPlace ![c + j] 0 false (i.castAdd j)) fun i =>
      petalPlace ![c + j] 0 true (i.addNat j)
  have hl : ∀ k, (gatedMatching c j (.id c)).partner (inl k) = inr (l k) := fun k => by
    induction k using Fin.addCases with
    | left i => simp only [gatedMatching_line_left, l, Fin.addCases_left]
    | right i => simp only [gatedMatching_line_right, l, Fin.addCases_right]
  have hgate : ∀ k, archGate (outerDistance c j) (archSide rfl k) =
      mirror 0 (petalRow ![c + j] (l k), -1) := fun k => by
    induction k using Fin.addCases with
    | left i =>
      have h1 : archSide rfl (i.castAdd c) = (true, i.rev) := by simp [archSide]
      have h2 := petalRow_petalPlace (c + j) false (i.castAdd j)
      simp only [l, Fin.addCases_left, h1, archGate_outerDistance, if_true, Fin.rev_rev]
      rw [h2]
    | right i =>
      have h1 : archSide rfl (i.natAdd c) = (false, i) := by
        simp [archSide, -Fin.natAdd_eq_addNat]
      have h2 := petalRow_petalPlace (c + j) true (i.addNat j)
      simp only [l, Fin.addCases_right, h1, archGate_outerDistance, Bool.false_eq_true, if_false]
      rw [h2, outerLeg]
  have hrange : range (archGate (outerDistance c j)) =
      range fun k => mirror 0 (petalRow ![c + j] (l k), -1) := by
    rw [← (archSide (rfl : c + c = c + c)).surjective.range_comp]
    exact congrArg range (funext hgate)
  have hlev : (-1 : ℝ) < -(4 / 5) := by norm_num
  refine isArchPicture_mirror ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : {p : ℝ × ℝ | (∃ k, p.1 = x k) ∧ p.2 ∈ Icc (-4) (-2)} =
        ⋃ k, {p | p.1 = x k ∧ p.2 ∈ Icc (-4) (-2)} := by
      ext p
      simp
    rw [h1]
    exact (isClosed_iUnion_of_finite fun z => (arc_spec h₀ z).1.1.isClosed).union
      ((isClosed_iUnion_of_finite fun k => (segment_spec _ _ _).1.isClosed).union
        (isClosed_iUnion_of_finite fun k => (arc_spec h₁ _).1.1.isClosed))
  · exact (isClosed_iUnion_of_finite fun z => (arc_spec h₂ z).1.1.isClosed).union
      (isClosed_iUnion_of_finite fun k => (segment_spec _ _ _).1.isClosed.union
        (petalStrand_spec _).1.1.isClosed)
  · rintro (_ | _) i
    · simp only [outerDistance, outerLeg, Bool.false_eq_true, if_false]
      constructor <;> linarith [(hright (i.addNat j)).1, (hright (i.addNat j)).2]
    · simp only [outerDistance, if_true]
      constructor <;> linarith [(hleft (i.rev.castAdd j)).1, (hleft (i.rev.castAdd j)).2]
  · rintro (_ | _) i i' h
    · have h1 := injective_legX (c + j) true (sub_left_injective h)
      simpa using h1
    · exact Fin.rev_injective (Fin.castAdd_injective _ _
        (injective_legX (c + j) false (sub_right_injective h)))
  · rintro p (hp | ⟨⟨k, hk⟩, h1, h2⟩ | hp)
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      obtain ⟨h1, h2, -⟩ := arc_bounds h₀ (by norm_num) hz
      exact ⟨h1.le, by linarith [h2.1], by linarith [h2.2]⟩
    · rw [hk]
      exact ⟨(hxl k).le, h1, by linarith⟩
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      obtain ⟨h1, h2, -⟩ := arc_bounds h₁ (by norm_num) hz
      exact ⟨h1.le, by linarith [h2.1], h2.2⟩
  · rintro p (hp | hp)
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      obtain ⟨h1, h2, -⟩ := arc_bounds h₂ hlev.le hz
      obtain ⟨h3, h4⟩ := abs_lt.1 h1
      rw [abs_of_pos (by linarith)]
      exact ⟨by linarith, ⟨h2.1, by linarith [h2.2]⟩, Or.inl (by linarith)⟩
    · obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hp
      · have h1 := hleft (i.rev.castAdd j)
        rw [hi.1, abs_of_neg (by linarith [h1.2])]
        exact ⟨by linarith [h1.1], ⟨hi.2.1, by linarith [hi.2.2]⟩, Or.inl (by linarith [h1.2])⟩
      · obtain ⟨h1, h2, h3, -⟩ := petalStrand_bounds hi
        exact ⟨by linarith, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
          h3.imp_right fun h => by linarith⟩
  · intro p hp
    rw [hrange]
    constructor
    · rintro (h | h | h)
      · obtain ⟨z, hz⟩ := mem_iUnion.1 h
        linarith [(arc_bounds h₀ (by norm_num) hz).2.1.2]
      · linarith [h.2.2]
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        obtain ⟨z, rfl | rfl, rfl⟩ := (arc_bounds h₁ (by norm_num) hk).2.2 (Or.inr hp)
        · exact absurd hp (by norm_num [stripEnd])
        · exact ⟨k, by rw [hl]; rfl⟩
    · rintro ⟨k, hk⟩
      have h1 := (arc_spec h₁ (inr (l k))).2.2
      rw [← hl, (arc_spec h₁ _).2.1, hl] at h1
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨k, involutive_mirror.injective hk ▸ h1⟩))
  · intro p hp
    constructor
    · rintro (h | h)
      · obtain ⟨z, hz⟩ := mem_iUnion.1 h
        obtain ⟨k | k, -, rfl⟩ := (arc_bounds h₂ hlev.le hz).2.2 (Or.inl hp)
        · exact ⟨(false, k), by simp [archGate_outerDistance, stripEnd]⟩
        · exact absurd hp hlev.ne'
      · obtain ⟨i, hi | hi⟩ := mem_iUnion.1 h
        · exact ⟨(true, i), by simp [archGate_outerDistance, mirror_zero, hp, hi.1]⟩
        · linarith [(petalStrand_bounds hi).2.1.1]
    · rintro ⟨⟨_ | _, i⟩, hi⟩ <;> rw [archGate_outerDistance] at hi <;>
        obtain rfl := involutive_mirror.injective hi
      · exact Or.inl (mem_iUnion.2 ⟨inl i, (arc_spec h₂ (inl i)).2.2⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, Or.inl ⟨rfl, le_rfl, hlev.le⟩⟩)
  · intro p hp
    constructor
    · rintro (h | ⟨⟨k, hk⟩, -⟩ | h)
      · obtain ⟨z, hz⟩ := mem_iUnion.1 h
        linarith [(arc_bounds h₀ (by norm_num) hz).2.1.1]
      · exact ⟨k, by rw [hk, hx]⟩
      · obtain ⟨z, hz⟩ := mem_iUnion.1 h
        linarith [(arc_bounds h₁ (by norm_num) hz).2.1.1]
    · rintro ⟨k, hk⟩
      exact Or.inr (Or.inl ⟨⟨k, by rw [hk, hx]⟩, by rw [hp]; norm_num⟩)
  · have h := (joinsEnds_stick (a := -4) hxm.injective hl (by norm_num) (by norm_num)
      (by norm_num) h₀ h₁).image isEmbedding_mirror
    refine joinsEnds_archPairing rfl ?_
    convert h using 1
    funext k
    rcases k with k | k
    · simp [mirror_zero, hx]
    · exact hgate k
  · have h := (joinsEnds_legs (s := fun i : Fin c => i.rev.castAdd j)
      (fun i i' h => Fin.rev_injective (Fin.castAdd_injective _ _ h)) (x := outerLeg c j)
      (fun i => congrArg _ (rev_castAdd_rev i)) (by linarith) h₂).image isEmbedding_mirror
    convert h using 1
    funext k
    rcases k with k | k <;> simp [archLowerEnd, archGate_outerDistance]

/-- A leg of a petal with `c` outer and `j` inner strands belongs to an outer or an inner one. -/
theorem forall_strand {P : Fin (c + j) → Prop} (h : ∀ i : Fin c, P (i.rev.castAdd j))
    (h' : ∀ i : Fin j, P (i.natAdd c)) (k : Fin (c + j)) : P k := by
  induction k using Fin.addCases with
  | left i => exact Fin.rev_rev i ▸ h i.rev
  | right i => exact h' i

/-- The arcs from the stick to the legs of a petal are those to the outer legs and those which join
the legs of the inner strands. -/
theorem iUnion_gatedArcs {A : _ → Set (ℝ × ℝ)}
    (hA : ∀ z, A ((gatedMatching c j (PlanarMatching.id c)).partner z) = A z) : ⋃ z, A z =
      (⋃ k, A (inl k)) ∪ ⋃ i : Fin j, A (inr (petalPlace ![c + j] 0 false (i.natAdd c))) := by
  refine Subset.antisymm (iUnion_subset fun z => ?_) (union_subset
    (iUnion_subset fun k => subset_iUnion A _) (iUnion_subset fun i => subset_iUnion A _))
  rcases z with k | r
  · exact subset_union_of_subset_left (subset_iUnion (fun k => A (inl k)) k) _
  have hleft : ∀ t : Fin (c + j), A (inr (petalPlace ![c + j] 0 false t)) ⊆
      (⋃ k, A (inl k)) ∪ ⋃ i : Fin j, A (inr (petalPlace ![c + j] 0 false (i.natAdd c))) :=
    fun t => by
      induction t using Fin.addCases with
      | left i =>
        rw [← gatedMatching_line_left, hA]
        exact subset_union_of_subset_left (subset_iUnion (fun k => A (inl k)) _) _
      | right i => exact subset_union_of_subset_right (subset_iUnion (fun i : Fin j =>
          A (inr (petalPlace ![c + j] 0 false (i.natAdd c)))) i) _
  obtain ⟨_ | _, t, rfl⟩ := exists_petalPlace_eq r
  · exact hleft t
  · obtain ⟨t, rfl⟩ := Fin.rev_surjective t
    induction t using forall_strand with
    | h i =>
      rw [rev_castAdd_rev, ← gatedMatching_line_right, hA]
      exact subset_union_of_subset_left (subset_iUnion (fun k => A (inl k)) _) _
    | h' i =>
      rw [← gatedMatching_partner_inner, hA]
      exact hleft _

/-- The legs other than the outer right ones are those on the left and the inner ones. -/
theorem exists_eq_otherLeg_iff {v : ℝ} : (∃ r, v = otherLeg c j r) ↔
    (∃ i : Fin (c + j), v = legX ![c + j] 0 false i) ∨
      ∃ i : Fin j, v = legX ![c + j] 0 true (i.natAdd c).rev := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨b, t, ht⟩ := exists_petalPlace_eq (Fin.cast (size_eq_petalSize c j) (r.castAdd c))
    have h1 : otherLeg c j r = legX ![c + j] 0 b t := by rw [← petalRow_petalPlace, ht, otherLeg]
    rw [h1]
    cases b
    · exact Or.inl ⟨t, rfl⟩
    · obtain ⟨t, rfl⟩ := Fin.rev_surjective t
      induction t using forall_strand with
      | h i =>
        rw [rev_castAdd_rev] at h1
        have h2 := injective_petalRow _ (h1.trans (outerLeg_eq c j i))
        exact absurd (congrArg Fin.val h2) (by simp; omega)
      | h' i => exact Or.inr ⟨i, rfl⟩
  · have key : ∀ b, ∀ t : Fin (c + j), (∀ k : Fin c, b = true → t ≠ k.addNat j) →
        ∃ r, legX ![c + j] 0 b t = otherLeg c j r := fun b t ht => by
      obtain ⟨r, hr⟩ := (finCongr (size_eq_petalSize c j)).surjective (petalPlace ![c + j] 0 b t)
      induction r using Fin.addCases with
      | left r => exact ⟨r, by rw [← petalRow_petalPlace, ← hr]; rfl⟩
      | right k =>
        have h1 : legX ![c + j] 0 b t = outerLeg c j k := by
          rw [← petalRow_petalPlace, ← hr, outerLeg_eq]
          rfl
        obtain ⟨h2, h3⟩ := eq_of_legX_eq h1
        exact absurd h3 (ht k h2)
    rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact key false i fun _ h => nomatch h
    · exact key true _ fun k _ h => absurd (congrArg Fin.val h) (by simp [Fin.val_rev]; omega)

/-- The lines at the left legs and at the inner right legs form with the strands of the petal the
curves at the outer strands and the inner strands with their legs. -/
theorem legs_union_strands : {p : ℝ × ℝ | p.2 ∈ Icc (-1) (-(4 / 5)) ∧ ∃ r, p.1 = otherLeg c j r} ∪
      ⋃ i, petalStrand ![c + j] 0 i =
    (⋃ i : Fin c, ({p | p.1 = legX ![c + j] 0 false (i.rev.castAdd j) ∧
      p.2 ∈ Icc (-1) (-(4 / 5))} ∪ petalStrand ![c + j] 0 (i.rev.castAdd j))) ∪
      ⋃ i : Fin j, legStrand (c + j) (i.natAdd c) := by
  simp only [exists_eq_otherLeg_iff]
  refine Subset.antisymm ?_ ?_
  · rintro p (⟨hp, ⟨i, hi⟩ | ⟨i, hi⟩⟩ | hp)
    · induction i using forall_strand with
      | h i => exact Or.inl (mem_iUnion.2 ⟨i, Or.inl ⟨hi, hp⟩⟩)
      | h' i => exact Or.inr (mem_iUnion.2 ⟨i, Or.inl ⟨Or.inl hi, hp⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, Or.inl ⟨Or.inr hi, hp⟩⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      induction i using forall_strand with
      | h i => exact Or.inl (mem_iUnion.2 ⟨i, Or.inr hi⟩)
      | h' i => exact Or.inr (mem_iUnion.2 ⟨i, Or.inr hi⟩)
  · rintro p (hp | hp) <;> obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hp
    · exact Or.inl ⟨hi.2, Or.inl ⟨_, hi.1⟩⟩
    · exact Or.inr (mem_iUnion.2 ⟨_, hi⟩)
    · exact Or.inl ⟨hi.2, hi.1.imp (fun h => ⟨_, h⟩) fun h => ⟨i, h⟩⟩
    · exact Or.inr (mem_iUnion.2 ⟨_, hi⟩)

/-- **Lollipops as curves round a hole.**  Any matchings of the lines of a stick and of the outer
right legs of a petal are drawn by a gated tangle.  With the strands of the petal and reflected it
consists, below the level `4`, of curves round the hole with these two matchings and of a ring round
the hole for each inner strand of the petal, all disjoint. -/
theorem exists_gatedPictures (c j : ℕ) (D₀ : PlanarMatching (c + c) (c + c))
    (D₁ : PlanarMatching c c) : ∃ T : Set (ℝ × ℝ),
      (Canon.Skein.IsPlanarTangle (fun r => 3 + 3 / 2 * Skein.cableCentre (c + c) r)
          (petalRow ![c + j]) (-2) (-(4 / 5)) T (D₀.comp (gatedMatching c j D₁))
          (Canon.PlanarMatching.loopCount D₀ (gatedMatching c j D₁)) ∧
        (∀ z ∈ T, |z.1 - 3| < 3 / 2) ∧
        (∀ z ∈ GilmerMasbaum.lowerSet (c + j) (c + c) T,
          z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2) ∧
        ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (δ : ι → ℝ → ℝ × ℝ),
          GilmerMasbaum.IsPictureTrack (c + c) 0 (GilmerMasbaum.lowerSet (c + j) (c + c) T)
            succ δ) ∧
      ∃ (r : Bool → Fin c → ℝ) (M : Set (ℝ × ℝ)) (r' : Fin j → Bool → Fin 1 → ℝ)
        (N : Fin j → Set (ℝ × ℝ)), IsArchPicture (archPairing rfl D₀.partner) D₁.partner r M ∧
        (∀ i, IsArchPicture (n := 0) (Sum.map id (Prod.map not id)) Sum.swap (r' i) (N i)) ∧
        (∀ i, Disjoint M (N i)) ∧ Pairwise (Disjoint on N) ∧
        mirror 0 '' GilmerMasbaum.lowerSet (c + j) (c + c) T ∩ {p | p.2 ≤ 4} = M ∪ ⋃ i, N i := by
  obtain ⟨γ₁, h₁, -, h⟩ := exists_gatedArcs c j
  obtain ⟨γ₀, γ₂, h₀, ⟨u, w, hu, huw, hin, h₂⟩, hT⟩ := h D₀ D₁
  refine ⟨_, hT, ?_⟩
  have hlev : (-1 : ℝ) < -(4 / 5) := by norm_num
  have hE := gatedMatching_partner_inner (c := c) (j := j) (PlanarMatching.id c)
  have harc : ∀ {i : Fin j} {p : ℝ × ℝ}, p.2 = -1 →
      (p ∈ γ₁ (inr (petalPlace ![c + j] 0 false (i.natAdd c))) '' Icc 0 1 ↔
        p ∈ legStrand (c + j) (i.natAdd c)) := fun {i p} hp =>
    (mem_ringArc_iff (hE i) h₁ hp).trans (mem_legStrand_iff hp).symm
  have hlow : ∀ (i : Fin j) {p : ℝ × ℝ}, p ∈ γ₁ (inr (petalPlace ![c + j] 0 false
      (i.natAdd c))) '' Icc 0 1 ∪ legStrand (c + j) (i.natAdd c) → -(5 / 3) < p.2 := fun i p hp =>
    hp.elim (lt_of_mem_ringArc (hE i) h₁) fun h => by linarith [(legStrand_bounds h).2.1.1]
  have hlong : ∀ (i : Fin j) {p : ℝ × ℝ}, p ∈ γ₁ (inr (petalPlace ![c + j] 0 false
      (i.natAdd c))) '' Icc 0 1 ∪ legStrand (c + j) (i.natAdd c) → -1 ≤ p.2 →
      p ∈ legStrand (c + j) (i.natAdd c) := fun i p hp h1 =>
    hp.elim (fun h => (harc (le_antisymm (arc_bounds h₁ (by norm_num) h).2.1.2 h1)).1 h) id
  refine ⟨_, _, _, fun i => _, isArchPicture_outer rfl h₀ h₁ hu (by linarith) h₂,
    fun i => isArchPicture_ring (hE i) h₁, fun i => ?_, fun i i' hi => ?_, ?_⟩
  · rw [disjoint_image_iff involutive_mirror.injective]
    refine disjoint_left.2 ?_
    rintro p ((hp | ⟨-, hp⟩ | hp) | hp | hp) hq
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      have h3 := (arc_bounds h₀ (by norm_num) hz).2.1.2
      linarith [hlow i hq]
    · linarith [hp.2, hlow i hq]
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      have h3 : p ∈ γ₁ (inr (petalPlace ![c + j] 0 false (i.natAdd c))) '' Icc 0 1 :=
        hq.elim id fun h4 => (harc (le_antisymm (arc_bounds h₁ (by norm_num) hk).2.1.2
          (legStrand_bounds h4).2.1.1)).2 h4
      refine disjoint_left.1 (disjoint_arc h₁ inr_ne_inl fun h4 => ?_) hk h3
      have h5 := congrArg (gatedMatching c j (PlanarMatching.id c)).partner h4
      rw [(gatedMatching c j (PlanarMatching.id c)).partner_involutive] at h5
      exact inr_ne_inl ((hE i).symm.trans h5)
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      obtain ⟨h3, h4, -⟩ := arc_bounds h₂ hlev.le hz
      have h5 := (legStrand_bounds (hlong i hq h4.1)).2.2.2 (by linarith [h4.2])
      obtain ⟨r, hr⟩ := exists_eq_otherLeg_iff.2 (h5.imp (fun h => ⟨_, h⟩) fun h => ⟨i, h⟩)
      linarith [(abs_lt.1 h3).1, hin r]
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      have h3 : p ∈ legStrand (c + j) (k.rev.castAdd j) :=
        hk.imp_left fun h => ⟨Or.inl h.1, h.2⟩
      refine disjoint_left.1 (disjoint_legStrand fun h4 => ?_) h3
        (hlong i hq (legStrand_bounds h3).2.1.1)
      exact absurd (congrArg Fin.val h4) (by simp; omega)
  · show Disjoint (mirror 0 '' _) (mirror 0 '' _)
    rw [disjoint_image_iff involutive_mirror.injective]
    refine disjoint_left.2 fun p hp hq => ?_
    have hne : i.natAdd c ≠ i'.natAdd c := fun h => hi (by simpa using h)
    rcases le_or_gt (-1) p.2 with h3 | h3
    · exact disjoint_left.1 (disjoint_legStrand hne) (hlong i hp h3) (hlong i' hq h3)
    · replace hp := hp.resolve_right fun h => absurd (legStrand_bounds h).2.1.1 (not_le.2 h3)
      replace hq := hq.resolve_right fun h => absurd (legStrand_bounds h).2.1.1 (not_le.2 h3)
      refine disjoint_left.1 (disjoint_arc h₁ (fun h => hne ?_) fun h => ?_) hp hq
      · exact (eq_of_petalPlace_eq (inr_injective h)).2.symm
      · rw [hE] at h
        exact Bool.noConfusion (eq_of_petalPlace_eq (inr_injective h)).1
  · ext p
    have e1 := Set.ext_iff.1 (iUnion_gatedArcs (c := c) (j := j) (A := fun z => γ₁ z '' Icc 0 1)
      fun z => (arc_spec h₁ z).2.1) (mirror 0 p)
    have e2 := Set.ext_iff.1 (legs_union_strands (c := c) (j := j)) (mirror 0 p)
    have e3 : mirror 0 p ∈ GilmerMasbaum.strandLines (c + c) (Icc (-24) (-2)) ∧ p.2 ≤ 4 ↔
        mirror 0 p ∈ {p : ℝ × ℝ | (∃ k, p.1 = 3 + 3 / 2 * Skein.cableCentre (c + c) k) ∧
          p.2 ∈ Icc (-4) (-2)} := by
      simp only [GilmerMasbaum.strandLines, GilmerMasbaum.strandPlace_zero, mirror_zero,
        mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
        exact ⟨h2, by linarith, h1⟩
      · rintro ⟨h2, h1, h3⟩
        exact ⟨⟨⟨by linarith, h3⟩, h2⟩, by linarith⟩
    have hp2 : p.2 = -(mirror 0 p).2 := by rw [mirror_zero, neg_neg]
    have b0 : mirror 0 p ∈ ⋃ z, γ₀ z '' Icc 0 1 → p.2 ≤ 4 := fun h => by
      obtain ⟨z, hz⟩ := mem_iUnion.1 h
      linarith [(arc_bounds h₀ (by norm_num) hz).2.1.1]
    have b1 : mirror 0 p ∈ ⋃ z, γ₁ z '' Icc 0 1 → p.2 ≤ 4 := fun h => by
      obtain ⟨z, hz⟩ := mem_iUnion.1 h
      linarith [(arc_bounds h₁ (by norm_num) hz).2.1.1]
    have b2 : mirror 0 p ∈ ⋃ z, γ₂ z '' Icc 0 1 → p.2 ≤ 4 := fun h => by
      obtain ⟨z, hz⟩ := mem_iUnion.1 h
      linarith [(arc_bounds h₂ hlev.le hz).2.1.1]
    have b3 : mirror 0 p ∈ ⋃ i, petalStrand ![c + j] 0 i → p.2 ≤ 4 := fun h => by
      obtain ⟨z, hz⟩ := mem_iUnion.1 h
      linarith [(petalStrand_bounds hz).2.1.1]
    have b4 : mirror 0 p ∈ {p : ℝ × ℝ | p.2 ∈ Icc (-1) (-(4 / 5)) ∧ ∃ r, p.1 = otherLeg c j r} →
        p.2 ≤ 4 := fun h => by linarith [h.1.1]
    rw [mem_inter_iff, mem_image_mirror, mem_union, mem_image_mirror, mem_iUnion]
    simp only [mem_image_mirror, GilmerMasbaum.lowerSet, mem_union, exists_or] at e1 e2 ⊢
    rw [← mem_iUnion (s := fun i : Fin j => legStrand (c + j) (i.natAdd c)),
      ← mem_iUnion (s := fun i : Fin j =>
        γ₁ (inr (petalPlace ![c + j] 0 false (i.natAdd c))) '' Icc 0 1)]
    have key : ∀ {A A' B B₀ B₁ C D L L' M M₀ M₁ : Prop}, (B ↔ B₀ ∨ B₁) → (M ∨ C ↔ M₀ ∨ M₁) →
        (L ∧ D ↔ L') → (A → D) → (B → D) → (A' → D) → (C → D) → (M → D) →
        (((((A ∨ B) ∨ M ∨ A') ∨ C) ∨ L) ∧ D ↔
          ((A ∨ L' ∨ B₀) ∨ A' ∨ M₀) ∨ B₁ ∨ M₁) := by
      clear * -
      grind
    exact key e1 e2 e3 b0 b1 b2 b3 b4

end FurtherTheorems.GraphLikeBasis
