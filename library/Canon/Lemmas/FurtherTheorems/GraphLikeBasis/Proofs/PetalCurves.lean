/-
Arcs below a petal, continued along its strands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureVector
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureTracks
import Canon.Lemmas.Topology.JoinedArcs

/-!
# Arcs below a petal

Systems of arcs in strips are continued by straight lines, by arcs of another system, or by the
strands of a petal.  The curves which arise join the new ends as the arcs join theirs.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.legStrand`: a strand of a petal with its legs down to the level `-1`.

## Main results

* `FurtherTheorems.GraphLikeBasis.joinsEnds_stick`: arcs continued by lines and by arcs.
* `FurtherTheorems.GraphLikeBasis.joinsEnds_legs`: arcs continued by the strands of a petal.
-/

open Set Function Sum Topology
open Canon (PlanarMatching)
open Canon.BHMVPlanar (legX longStrand_spec mem_strandLeg petalRow petalStrand
  petalStrand_subset_longStrand)
open Canon.PlanarMatching (petalPlace petalSize)
open Canon.Skein (IsArcSystem stripEnd)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-! ### Arcs of a system as sets -/

section Arcs

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {lo hi u w : ℝ} {D : PlanarMatching m n}
  {γ : Fin m ⊕ Fin n → ℝ → ℝ × ℝ}

/-- An arc of a system is compact, connected and that of its other end, and contains its end. -/
theorem arc_spec (h : IsArcSystem x y lo hi u w D γ) (z : Fin m ⊕ Fin n) :
    (IsCompact (γ z '' Icc 0 1) ∧ IsPreconnected (γ z '' Icc 0 1)) ∧
      γ (D.partner z) '' Icc 0 1 = γ z '' Icc 0 1 ∧ stripEnd x y lo hi z ∈ γ z '' Icc 0 1 := by
  refine ⟨⟨isCompact_Icc.image (h.contDiff z).continuous,
    isPreconnected_Icc.image _ (h.contDiff z).continuous.continuousOn⟩, ?_,
    0, left_mem_Icc.2 zero_le_one, h.apply_zero z⟩
  ext p
  simp only [mem_image, h.apply_partner]
  constructor <;> rintro ⟨t, ht, rfl⟩ <;>
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

/-- An arc of a system reaches the sides of the strip only in its two ends. -/
theorem arc_bounds (h : IsArcSystem x y lo hi u w D γ) (hlh : lo ≤ hi) {z : Fin m ⊕ Fin n}
    {p : ℝ × ℝ} (hp : p ∈ γ z '' Icc 0 1) : |p.1 - u| < w ∧ p.2 ∈ Icc lo hi ∧
      (p.2 = lo ∨ p.2 = hi → ∃ z', (z' = z ∨ z' = D.partner z) ∧ p = stripEnd x y lo hi z') := by
  obtain ⟨t, ht, rfl⟩ := hp
  refine ⟨h.abs_fst_lt z t, ?_⟩
  have hone : γ z 1 = stripEnd x y lo hi (D.partner z) := by
    have := h.apply_partner z 0
    rw [sub_zero, h.apply_zero] at this
    exact this.symm
  have hmem : ∀ z', (stripEnd x y lo hi z').2 ∈ Icc lo hi := fun z' => by
    rcases z' with i | i <;> simp [stripEnd, hlh]
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · rw [h.apply_zero]
    exact ⟨hmem _, fun _ => ⟨z, Or.inl rfl, rfl⟩⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · rw [hone]
    exact ⟨hmem _, fun _ => ⟨_, Or.inr rfl, rfl⟩⟩
  obtain ⟨ha, hb⟩ := h.mem_strip z t ⟨h0, h1⟩
  exact ⟨⟨ha.le, hb.le⟩, fun e => absurd e (not_or.2 ⟨ha.ne', hb.ne⟩)⟩

/-- Different arcs of a system are disjoint. -/
theorem disjoint_arc (h : IsArcSystem x y lo hi u w D γ) {z z' : Fin m ⊕ Fin n} (h1 : z' ≠ z)
    (h2 : z' ≠ D.partner z) : Disjoint (γ z '' Icc 0 1) (γ z' '' Icc 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  rcases h.eq_or_eq z z' s t hs ht e.symm with ⟨e', -⟩ | ⟨e', -⟩
  exacts [h1 e', h2 e']

end Arcs

/-- A vertical segment is compact and connected. -/
theorem segment_spec (u lo hi : ℝ) : IsCompact {p : ℝ × ℝ | p.1 = u ∧ p.2 ∈ Icc lo hi} ∧
    IsPreconnected {p : ℝ × ℝ | p.1 = u ∧ p.2 ∈ Icc lo hi} := by
  have h : {p : ℝ × ℝ | p.1 = u ∧ p.2 ∈ Icc lo hi} = (fun y => (u, y)) '' Icc lo hi := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨b, h2, Prod.ext h1.symm rfl⟩
    · rintro ⟨b', h2, h3⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h3
      exact ⟨rfl, h2⟩
  rw [h]
  exact ⟨isCompact_Icc.image (by fun_prop), isPreconnected_Icc.image _ (by fun_prop)⟩

/-- Arcs of a diagram, continued by lines below and by arcs to legs above, join the ends as the
diagram does. -/
theorem joinsEnds_stick {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {u w u' w' a b b' d : ℝ}
    (hx : Injective x) {D : PlanarMatching m m} {E : PlanarMatching m n} {l : Fin m → Fin n}
    (hE : ∀ k, E.partner (inl k) = inr (l k)) {γ γ' : _ → ℝ → ℝ × ℝ} (hab : a ≤ b) (hbb : b < b')
    (hbd : b' < d) (h : IsArcSystem x x b b' u w D γ) (h' : IsArcSystem x y b' d u' w' E γ') :
    JoinsEnds ((⋃ z, γ z '' Icc 0 1) ∪ ({p | (∃ k, p.1 = x k) ∧ p.2 ∈ Icc a b} ∪
      ⋃ k, γ' (inl k) '' Icc 0 1)) (Sum.elim (fun k => (x k, a)) fun k => (y (l k), d))
      D.partner := by
  let W : Fin m ⊕ Fin m → Set (ℝ × ℝ) :=
    Sum.elim (fun k => {p | p.1 = x k ∧ p.2 ∈ Icc a b}) fun k => γ' (inl k) '' Icc 0 1
  have key := joinsEnds_iUnion (A := fun z => γ z '' Icc 0 1) (W := W)
    (e := Sum.elim (fun k => (x k, a)) fun k => (y (l k), d)) D.partner_involutive
    (fun z => (arc_spec h z).1) ?_ (fun z => (arc_spec h z).2.1) ?_ ?_ ?_ ?_
  · convert key using 1
    ext p
    simp only [W, mem_union, mem_iUnion, Sum.exists, elim_inl, elim_inr, mem_ofPred_eq]
    grind
  · rintro (k | k)
    exacts [segment_spec _ _ _, (arc_spec h' _).1]
  · rintro (k | k)
    · exact ⟨_, (arc_spec h (inl k)).2.2, rfl, hab, le_rfl⟩
    · exact ⟨_, (arc_spec h (inr k)).2.2, (arc_spec h' (inl k)).2.2⟩
  · rintro (k | k)
    · exact ⟨rfl, le_rfl, hab⟩
    · have h1 := (arc_spec h' (inr (l k))).2.2
      rwa [← hE, (arc_spec h' _).2.1, hE] at h1
  · intro z z' h1 h2
    refine ⟨disjoint_arc h h1 h2, disjoint_left.2 fun p hp hp' => ?_⟩
    have h3 : ∀ z'', (z'' = z ∨ z'' = D.partner z) → z'' ≠ z' := by
      rintro _ (rfl | rfl)
      exacts [h1.symm, h2.symm]
    obtain ⟨-, h4, h5⟩ := arc_bounds h hbb.le hp
    rcases z' with k | k
    · obtain ⟨h6, h7⟩ := hp'
      obtain ⟨k' | k', hk, rfl⟩ := h5 (Or.inl (le_antisymm h7.2 h4.1))
      · exact h3 _ hk (congrArg inl (hx h6))
      · exact absurd h7.2 (not_le.2 hbb)
    · obtain ⟨-, h6, h7⟩ := arc_bounds h' hbd.le hp'
      have h8 := le_antisymm h4.2 h6.1
      obtain ⟨k' | k', hk, rfl⟩ := h5 (Or.inr h8)
      · exact absurd h8 hbb.ne
      · obtain ⟨z'', rfl | rfl, hk'⟩ := h7 (Or.inl h8)
        · exact h3 _ hk (congrArg inr (hx (Prod.ext_iff.1 hk').1))
        · rw [hE] at hk'
          exact absurd (Prod.ext_iff.1 hk').2 hbd.ne
  · rintro (k | k) (k' | k') hk
    · exact disjoint_left.2 fun p hp hp' => hk (congrArg inl (hx (hp.1.symm.trans hp'.1)))
    · exact disjoint_left.2 fun p hp hp' =>
        absurd ((arc_bounds h' hbd.le hp').2.1.1.trans hp.2.2) (not_le.2 hbb)
    · exact disjoint_left.2 fun p hp hp' =>
        absurd ((arc_bounds h' hbd.le hp).2.1.1.trans hp'.2.2) (not_le.2 hbb)
    · refine disjoint_arc h' (fun h1 => hk (congrArg inr (inl_injective h1).symm)) ?_
      rw [hE]
      exact inl_ne_inr

/-! ### The strands of a petal -/

variable {e : ℕ} {i i' : Fin e}

/-- The legs of a petal at a row. -/
theorem petalRow_petalPlace (e : ℕ) (b : Bool) (i : Fin e) :
    petalRow ![e] (petalPlace ![e] 0 b i) = legX ![e] 0 b i := by
  have h : petalPlace ![e] 0 b i = Canon.PlanarMatching.petalEquiv ![e] ⟨0, b, i⟩ := rfl
  rw [h, petalRow, Equiv.symm_apply_apply]

/-- The places of the legs of a petal. -/
theorem legX_eq (i : Fin e) :
    legX ![e] 0 false i = 9 / 5 + 3 / 20 * (((i : ℝ) + 1) / (e + 1)) ∧
      legX ![e] 0 true i = 81 / 20 + 3 / 20 * (((i : ℝ) + 1) / (e + 1)) := by
  have h : Canon.BHMVPlanar.petalCentre (0 : Fin 1) = 3 := by
    rw [Canon.BHMVPlanar.petalCentre, Fin.val_zero]
    norm_num
  have h1 : Canon.BHMVPlanar.legPos e i = 1 / 20 + 3 / 20 * (((i : ℝ) + 1) / (e + 1)) := by
    rw [Canon.BHMVPlanar.legPos, mul_div_assoc]
  constructor
  · show Canon.BHMVPlanar.petalCentre (0 : Fin 1) - 5 / 4 + Canon.BHMVPlanar.legPos e i = _
    rw [h, h1]
    ring
  · show Canon.BHMVPlanar.petalCentre (0 : Fin 1) + 1 + Canon.BHMVPlanar.legPos e i = _
    rw [h, h1]
    ring

/-- The left and the right legs of a petal are beside the hole. -/
theorem legX_mem_Ioo (i : Fin e) : legX ![e] 0 false i ∈ Ioo (9 / 5 : ℝ) (39 / 20) ∧
    legX ![e] 0 true i ∈ Ioo (81 / 20 : ℝ) (21 / 5) := by
  have h1 : ((i : ℝ) + 1) / (e + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast Nat.succ_lt_succ i.2)⟩
  rw [(legX_eq i).1, (legX_eq i).2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2]

theorem injective_legX (e : ℕ) (b : Bool) : Injective (legX ![e] 0 b) := fun (i i' : Fin e) h => by
  have h1 : ((i : ℝ) + 1) / (e + 1) = ((i' : ℝ) + 1) / (e + 1) := by
    cases b
    · rw [(legX_eq i).1, (legX_eq i').1] at h
      linarith
    · rw [(legX_eq i).2, (legX_eq i').2] at h
      linarith
  have h2 := (div_left_inj' (by positivity)).1 h1
  exact Fin.ext (by exact_mod_cast add_right_cancel h2)

/-- The legs of a petal are at different places. -/
theorem eq_of_legX_eq {b b' : Bool} (h : legX ![e] 0 b i = legX ![e] 0 b' i') :
    b = b' ∧ i = i' := by
  have h1 := legX_mem_Ioo i
  have h2 := legX_mem_Ioo i'
  cases b <;> cases b'
  · exact ⟨rfl, injective_legX e false h⟩
  · linarith [h1.1.2, h2.2.1]
  · linarith [h1.2.1, h2.1.2]
  · exact ⟨rfl, injective_legX e true h⟩

/-- Equal places in the row of a petal have the same side and number. -/
theorem eq_of_petalPlace_eq {b b' : Bool}
    (h : petalPlace ![e] 0 b i = petalPlace ![e] 0 b' i') : b = b' ∧ i = i' :=
  eq_of_legX_eq (by rw [← petalRow_petalPlace, h, petalRow_petalPlace])

/-- Every leg of a petal is one of a strand, on the left or on the right. -/
theorem exists_petalPlace_eq (r : Fin (petalSize ![e])) :
    ∃ b, ∃ i : Fin e, petalPlace ![e] 0 b i = r := by
  obtain ⟨⟨j, b, i⟩, rfl⟩ := (Canon.PlanarMatching.petalEquiv ![e]).surjective r
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨b, i, rfl⟩

theorem injective_petalRow (e : ℕ) : Injective (petalRow ![e]) := fun r r' h => by
  obtain ⟨b, i, rfl⟩ := exists_petalPlace_eq r
  obtain ⟨b', i', rfl⟩ := exists_petalPlace_eq r'
  rw [petalRow_petalPlace, petalRow_petalPlace] at h
  obtain ⟨rfl, rfl⟩ := eq_of_legX_eq h
  rfl

/-- The legs of different strands of a petal differ. -/
theorem legX_ne (h : i ≠ i') : legX ![e] 0 false i ≠ legX ![e] 0 false i' ∧
    legX ![e] 0 true i.rev ≠ legX ![e] 0 true i'.rev ∧
      legX ![e] 0 false i ≠ legX ![e] 0 true i'.rev :=
  ⟨(injective_legX e false).ne h, (injective_legX e true).ne (Fin.rev_injective.ne h), fun h1 => by
    linarith [(legX_mem_Ioo i).1.2, (legX_mem_Ioo i'.rev).2.1]⟩

/-- Where a strand of a petal is. -/
theorem petalStrand_bounds {p : ℝ × ℝ} (hp : p ∈ petalStrand ![e] 0 i) :
    |p.1 - 3| < 6 / 5 ∧ p.2 ∈ Icc (-(4 / 5) : ℝ) (3 / 2) ∧
      (21 / 20 ≤ |p.1 - 3| ∨ 21 / 20 ≤ p.2) ∧
      (p.2 < 4 / 5 → p.1 = legX ![e] 0 false i ∨ p.1 = legX ![e] 0 true i.rev) := by
  have h1 : p ∈ ⋃ i, petalStrand ![e] 0 i := mem_iUnion.2 ⟨i, hp⟩
  obtain ⟨h2, h3⟩ := GilmerMasbaum.strands_bounds h1
  obtain ⟨top, h4, h5⟩ := GilmerMasbaum.exists_web_strands e
  have h6 := h5.snd_mem (by linarith [h4.1]) h1
  exact ⟨h2, ⟨h6.1, h6.2.trans h4.2.le⟩, h3.imp_left le_of_lt,
    ((longStrand_spec (a := ![e]) (j := 0) i).2.2.2.2 p
      (petalStrand_subset_longStrand (a := ![e]) (j := 0) i hp)).2⟩

/-- A strand of a petal is compact and connected and contains the lower ends of its legs. -/
theorem petalStrand_spec (i : Fin e) :
    (IsCompact (petalStrand ![e] 0 i) ∧ IsPreconnected (petalStrand ![e] 0 i)) ∧
      (legX ![e] 0 false i, -(4 / 5)) ∈ petalStrand ![e] 0 i ∧
      (legX ![e] 0 true i.rev, -(4 / 5)) ∈ petalStrand ![e] 0 i := by
  obtain ⟨h1, h2, -⟩ := longStrand_spec (a := ![e]) (j := 0) i
  have h3 : petalStrand ![e] 0 i = (fun p : ℝ × ℝ => (p.1, max p.2 (-(4 / 5)))) ''
      Canon.BHMVPlanar.longStrand ![e] 0 i := by
    refine Subset.antisymm (fun p hp => ⟨p,
      petalStrand_subset_longStrand (a := ![e]) (j := 0) i hp,
      Prod.ext rfl (max_eq_left (petalStrand_bounds hp).2.1.1)⟩) ?_
    have h4 : ∀ v : ℝ, v ≤ 4 / 5 → max v (-(4 / 5)) ∈ Icc (-(4 / 5) : ℝ) (4 / 5) := fun v hv =>
      ⟨le_max_right _ _, max_le hv (by norm_num)⟩
    rintro _ ⟨p, (hp | hp) | hp, rfl⟩
    · obtain ⟨h5, h6⟩ := mem_strandLeg.1 hp
      exact Or.inl (Or.inl ⟨h5, h4 _ h6.2⟩)
    · have h5 : p ∈ petalStrand ![e] 0 i := Or.inl (Or.inr hp)
      show (p.1, max p.2 (-(4 / 5))) ∈ _
      rwa [max_eq_left (petalStrand_bounds h5).2.1.1]
    · obtain ⟨h5, h6⟩ := mem_strandLeg.1 hp
      exact Or.inr ⟨h5, h4 _ h6.2⟩
  have h4 : Continuous fun p : ℝ × ℝ => (p.1, max p.2 (-(4 / 5))) := by fun_prop
  exact ⟨h3 ▸ ⟨h1.image h4, h2.isPreconnected.image _ h4.continuousOn⟩,
    Or.inl (Or.inl ⟨rfl, le_rfl, by norm_num⟩), Or.inr ⟨rfl, le_rfl, by norm_num⟩⟩

/-- Different strands of a petal are disjoint. -/
theorem disjoint_petalStrand (h : i ≠ i') :
    Disjoint (petalStrand ![e] 0 i) (petalStrand ![e] 0 i') :=
  (Canon.BHMVPlanar.disjoint_longStrand (a := ![e]) (j := 0) h).mono
    (petalStrand_subset_longStrand _) (petalStrand_subset_longStrand _)

/-- A point on a left leg below the petal does not lie on another strand. -/
theorem notMem_petalStrand {p : ℝ × ℝ} (h : i ≠ i') (h1 : p.1 = legX ![e] 0 false i)
    (h2 : p.2 < 4 / 5) : p ∉ petalStrand ![e] 0 i' := fun hp => by
  rcases (petalStrand_bounds hp).2.2.2 h2 with h3 | h3
  · exact (legX_ne h).1 (h1.symm.trans h3)
  · exact (legX_ne h).2.2 (h1.symm.trans h3)

/-- Arcs of a diagram at right legs of a petal, continued along the strands of the petal to the
ends of the left legs, join the ends as the diagram does. -/
theorem joinsEnds_legs {c : ℕ} {s : Fin c → Fin e} (hs : Injective s) {x : Fin c → ℝ}
    (hx : ∀ k, legX ![e] 0 true (s k).rev = x k) {D : PlanarMatching c c} {u w : ℝ}
    (hu : 3 ≤ u - w) {γ : _ → ℝ → ℝ × ℝ} (h : IsArcSystem x x (-1) (-(4 / 5)) u w D γ) :
    JoinsEnds ((⋃ z, γ z '' Icc 0 1) ∪ ⋃ k, ({p | p.1 = legX ![e] 0 false (s k) ∧
      p.2 ∈ Icc (-1) (-(4 / 5))} ∪ petalStrand ![e] 0 (s k)))
      (Sum.elim (fun k => (x k, -1)) fun k => (legX ![e] 0 false (s k), -1)) D.partner := by
  have hxi : Injective x := fun k k' hk => by
    rw [← hx, ← hx] at hk
    exact hs (Fin.rev_injective (injective_legX e true hk))
  have hlt : ∀ k, legX ![e] 0 false (s k) < 3 := fun k => by
    linarith [(legX_mem_Ioo (s k)).1.2]
  have hxc : ∀ k, 3 < x k := fun k => by
    linarith [(legX_mem_Ioo (s k).rev).2.1, hx k]
  have hlev : (-1 : ℝ) < -(4 / 5) := by norm_num
  let W : Fin c ⊕ Fin c → Set (ℝ × ℝ) := Sum.elim (fun k => {(x k, -1)}) fun k =>
    {p | p.1 = legX ![e] 0 false (s k) ∧ p.2 ∈ Icc (-1) (-(4 / 5))} ∪ petalStrand ![e] 0 (s k)
  have key := joinsEnds_iUnion (A := fun z => γ z '' Icc 0 1) (W := W)
    (e := Sum.elim (fun k => (x k, -1)) fun k => (legX ![e] 0 false (s k), -1))
    D.partner_involutive (fun z => (arc_spec h z).1) ?_ (fun z => (arc_spec h z).2.1) ?_ ?_ ?_ ?_
  · convert key using 1
    ext p
    constructor
    · rintro (hp | hp)
      · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨z, Or.inl hz⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨inr k, Or.inr hk⟩
    · intro hp
      obtain ⟨k | k, hz | hz⟩ := mem_iUnion.1 hp
      · exact Or.inl (mem_iUnion.2 ⟨_, hz⟩)
      · rw [mem_singleton_iff.1 hz]
        exact Or.inl (mem_iUnion.2 ⟨inl k, (arc_spec h (inl k)).2.2⟩)
      · exact Or.inl (mem_iUnion.2 ⟨_, hz⟩)
      · exact Or.inr (mem_iUnion.2 ⟨k, hz⟩)
  · rintro (k | k)
    · exact ⟨isCompact_singleton, isPreconnected_singleton⟩
    · obtain ⟨⟨h1, h2⟩, h3, -⟩ := petalStrand_spec (s k)
      obtain ⟨h4, h5⟩ := segment_spec (legX ![e] 0 false (s k)) (-1) (-(4 / 5))
      exact ⟨h4.union h1, h5.union _ ⟨rfl, hlev.le, le_rfl⟩ h3 h2⟩
  · rintro (k | k)
    · exact ⟨_, (arc_spec h (inl k)).2.2, rfl⟩
    · refine ⟨_, (arc_spec h (inr k)).2.2, Or.inr ?_⟩
      have h1 := (petalStrand_spec (s k)).2.2
      rwa [hx] at h1
  · rintro (k | k)
    · exact rfl
    · exact Or.inl ⟨rfl, le_rfl, hlev.le⟩
  · intro z z' h1 h2
    refine ⟨disjoint_arc h h1 h2, disjoint_left.2 fun p hp hp' => ?_⟩
    have h3 : ∀ z'', (z'' = z ∨ z'' = D.partner z) → z'' ≠ z' := by
      rintro _ (rfl | rfl)
      exacts [h1.symm, h2.symm]
    obtain ⟨h4, h5, h6⟩ := arc_bounds h hlev.le hp
    rcases z' with k | k
    · rw [mem_singleton_iff.1 hp'] at h6
      obtain ⟨k' | k', hk, h7⟩ := h6 (Or.inl rfl)
      · exact h3 _ hk (congrArg inl (hxi (Prod.ext_iff.1 h7).1.symm))
      · exact absurd (Prod.ext_iff.1 h7).2 hlev.ne
    · have h7 := (abs_lt.1 h4).1
      rcases hp' with hp' | hp'
      · linarith [hlt k, hp'.1]
      · have h8 := petalStrand_bounds hp'
        obtain ⟨k' | k', hk, h9⟩ := h6 (Or.inr (le_antisymm h5.2 h8.2.1.1))
        · have h10 : p.2 = -1 := by rw [h9]; rfl
          linarith [h8.2.1.1]
        · have h10 : p.1 = x k' := by rw [h9]; rfl
          rcases h8.2.2.2 (by linarith [h5.2]) with h11 | h11
          · linarith [hlt k, hxc k']
          · rw [hx] at h11
            exact h3 _ hk (congrArg inr (hxi (h10.symm.trans h11)))
  · rintro (k | k) (k' | k') hk
    · refine disjoint_singleton.2 fun h1 => hk (congrArg inl (hxi (Prod.ext_iff.1 h1).1))
    · refine disjoint_singleton_left.2 ?_
      rintro (h1 | h1)
      · exact absurd h1.1 ((hlt k').trans (hxc k)).ne'
      · exact absurd (petalStrand_bounds h1).2.1.1 (not_le.2 hlev)
    · refine disjoint_singleton_right.2 ?_
      rintro (h1 | h1)
      · exact absurd h1.1 ((hlt k).trans (hxc k')).ne'
      · exact absurd (petalStrand_bounds h1).2.1.1 (not_le.2 hlev)
    · have h1 : s k ≠ s k' := hs.ne fun h1 => hk (congrArg inr h1)
      refine disjoint_left.2 ?_
      rintro p (hp | hp) (hp' | hp')
      · exact (legX_ne h1).1 (hp.1.symm.trans hp'.1)
      · exact notMem_petalStrand h1 hp.1 (by linarith [hp.2.2]) hp'
      · exact notMem_petalStrand h1.symm hp'.1 (by linarith [hp'.2.2]) hp
      · exact disjoint_left.1 (disjoint_petalStrand h1) hp hp'

/-- A strand of a petal with its legs down to the level `-1`. -/
def legStrand (e : ℕ) (i : Fin e) : Set (ℝ × ℝ) :=
  {p | (p.1 = legX ![e] 0 false i ∨ p.1 = legX ![e] 0 true i.rev) ∧ p.2 ∈ Icc (-1) (-(4 / 5))} ∪
    petalStrand ![e] 0 i

/-- Where a strand with its legs is. -/
theorem legStrand_bounds {p : ℝ × ℝ} (hp : p ∈ legStrand e i) :
    |p.1 - 3| < 6 / 5 ∧ p.2 ∈ Icc (-1 : ℝ) (3 / 2) ∧ (21 / 20 ≤ |p.1 - 3| ∨ 21 / 20 ≤ p.2) ∧
      (p.2 < 4 / 5 → p.1 = legX ![e] 0 false i ∨ p.1 = legX ![e] 0 true i.rev) := by
  rcases hp with ⟨h1, h2⟩ | hp
  · have hL := (legX_mem_Ioo i).1
    have hR := (legX_mem_Ioo i.rev).2
    have h3 : |p.1 - 3| ∈ Ioo (21 / 20 : ℝ) (6 / 5) := by
      rcases h1 with h1 | h1 <;> rw [h1]
      · rw [abs_of_neg (by linarith [hL.2])]
        constructor <;> linarith [hL.1, hL.2]
      · rw [abs_of_pos (by linarith [hR.1])]
        constructor <;> linarith [hR.1, hR.2]
    exact ⟨h3.2, ⟨h2.1, by linarith [h2.2]⟩, Or.inl h3.1.le, fun _ => h1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := petalStrand_bounds hp
    exact ⟨h1, ⟨by linarith [h2.1], h2.2⟩, h3, h4⟩

/-- A strand with its legs is compact and connected. -/
theorem legStrand_spec (i : Fin e) :
    IsCompact (legStrand e i) ∧ IsPreconnected (legStrand e i) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := petalStrand_spec i
  obtain ⟨h5, h6⟩ := segment_spec (legX ![e] 0 false i) (-1) (-(4 / 5))
  obtain ⟨h7, h8⟩ := segment_spec (legX ![e] 0 true i.rev) (-1) (-(4 / 5))
  have h9 : legStrand e i = ({p | p.1 = legX ![e] 0 false i ∧ p.2 ∈ Icc (-1) (-(4 / 5))} ∪
      petalStrand ![e] 0 i) ∪ {p | p.1 = legX ![e] 0 true i.rev ∧ p.2 ∈ Icc (-1) (-(4 / 5))} := by
    ext p
    simp only [legStrand, mem_union, mem_ofPred_eq]
    tauto
  rw [h9]
  refine ⟨(h5.union h1).union h7, (h6.union _ ?_ h3 h2).union _ (Or.inr h4) ?_ h8⟩ <;>
    exact ⟨rfl, by norm_num, le_rfl⟩

/-- Different strands with their legs are disjoint. -/
theorem disjoint_legStrand (h : i ≠ i') : Disjoint (legStrand e i) (legStrand e i') := by
  have h0 := legX_ne h
  have h0' := legX_ne h.symm
  refine disjoint_left.2 fun p hp hp' => ?_
  rcases lt_or_ge p.2 (4 / 5) with h1 | h1
  · rcases (legStrand_bounds hp).2.2.2 h1 with h2 | h2 <;>
      rcases (legStrand_bounds hp').2.2.2 h1 with h3 | h3
    · exact h0.1 (h2.symm.trans h3)
    · exact h0.2.2 (h2.symm.trans h3)
    · exact h0'.2.2 (h3.symm.trans h2)
    · exact h0.2.1 (h2.symm.trans h3)
  · rcases hp with hp | hp
    · linarith [hp.2.2]
    rcases hp' with hp' | hp'
    · linarith [hp'.2.2]
    exact disjoint_left.1 (disjoint_petalStrand h) hp hp'

/-- A strand with its legs reaches the level `-1` in the ends of the legs. -/
theorem mem_legStrand_iff {p : ℝ × ℝ} (hp : p.2 = -1) : p ∈ legStrand e i ↔
    p.1 = legX ![e] 0 false i ∨ p.1 = legX ![e] 0 true i.rev :=
  ⟨fun h => (legStrand_bounds h).2.2.2 (by linarith), fun h => Or.inl ⟨h, by
    rw [hp]
    constructor <;> norm_num⟩⟩

end FurtherTheorems.GraphLikeBasis
