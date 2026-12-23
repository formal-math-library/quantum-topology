/-
A turnback pushed through the seam of a gluing.
-/
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherNotions.FlatCrossing.Push
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# A turnback pushed through the seam of a gluing

Let a 3-manifold `F` with a turnback at a banded point be glued with a 3-manifold with a tangle.
The turnback lies in a flat rectangle in the collar of `F`, and an isotopy near this rectangle
pushes it through the surface along which the two are glued.  Afterwards the union of the two
tangles crosses this surface in the other strands only.

## Main results

* `FurtherNotions.JointFaithful.exists_bicollar_mem_iff`: the union near the seam.
* `FurtherNotions.JointFaithful.exists_push_turnback`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set Skein WRT FurtherNotions.FlatCrossing

noncomputable section

namespace FurtherNotions.JointFaithful

/-- Over the piece of an interval covered by two neighbouring strands of its cable there are no
other strands. -/
theorem eq_or_eq_of_cableStrand_mem {n : ℕ} {k k' l : Fin n} (hk : (k : ℕ) + 1 = k') {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (h : cableStrand n l t ∈ Icc (cableStrand n k (-1)) (cableStrand n k' 1)) : l = k ∨ l = k' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast l.pos
  have hk' : (k : ℝ) + 1 = k' := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := h
  simp only [cableStrand, cableCentre] at h1 h2
  have e1 : ∀ (a : Fin n) (s : ℝ), -1 + (2 * (a : ℝ) + 1) / n + s / (2 * n) =
      -1 + (2 * (a : ℝ) + 1 + s / 2) / n := fun a s => by
    field_simp
    ring
  rw [e1, e1, add_le_add_iff_left, div_le_div_iff_of_pos_right hn] at h1 h2
  have h3 : (k : ℝ) < l + 1 := by linarith [ht.1, ht.2]
  have h4 : (l : ℝ) < k' + 1 := by linarith [ht.1, ht.2]
  have h5 : (k : ℕ) < l + 1 := by exact_mod_cast h3
  have h6 : (l : ℕ) < k' + 1 := by exact_mod_cast h4
  rcases Nat.lt_or_ge (k : ℕ) l with h | h
  · exact Or.inr (Fin.ext (by omega))
  · exact Or.inl (Fin.ext (by omega))

/-- Two neighbouring strands lie over the piece of the interval that they cover. -/
theorem cableStrand_mem_of_eq_or_eq {n : ℕ} {k k' l : Fin n} (hk : (k : ℕ) + 1 = k') {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hl : l = k ∨ l = k') :
    cableStrand n l t ∈ Icc (cableStrand n k (-1)) (cableStrand n k' 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast l.pos
  have hk' : (k : ℝ) + 1 = k' := by exact_mod_cast hk
  have e1 : ∀ (a : Fin n) (s : ℝ), cableStrand n a s = -1 + (2 * (a : ℝ) + 1 + s / 2) / n :=
    fun a s => by
      simp only [cableStrand, cableCentre]
      field_simp
      ring
  rw [e1, e1, e1, mem_Icc, add_le_add_iff_left, add_le_add_iff_left,
    div_le_div_iff_of_pos_right hn, div_le_div_iff_of_pos_right hn]
  obtain ⟨h1, h2⟩ := ht
  rcases hl with rfl | rfl <;> constructor <;> linarith

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The strands of the cables that meet the piece of an interval covered by two neighbouring
strands. -/
theorem eq_or_eq_of_cable_eq {i : Fin P.count} {k k' : Fin (P.colour i)} (hk : (k : ℕ) + 1 = k')
    {l : Fin P.strandCount} {t u : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1)) (h : P.cable l t = P.interval i u) :
    l = finSigmaFinEquiv ⟨i, k⟩ ∨ l = finSigmaFinEquiv ⟨i, k'⟩ := by
  obtain ⟨⟨i', l⟩, rfl⟩ := finSigmaFinEquiv.surjective l
  have h' : P.interval i' (cableStrand _ l t) = P.interval i u := (congrArg
    (fun p : Σ i, Fin (P.colour i) => P.interval p.1 (cableStrand _ p.2 t))
    (finSigmaFinEquiv.symm_apply_apply ⟨i', l⟩)).symm.trans h
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨rfl, rfl⟩ := P.interval_injective i' i _ (cableStrand_mem_Icc l ht) u
    ⟨(cableStrand_mem_Icc k h1).1.trans hu.1, hu.2.trans (cableStrand_mem_Icc k' h2).2⟩ h'
  exact (eq_or_eq_of_cableStrand_mem hk ht hu).imp (fun e => by rw [e]) fun e => by rw [e]

/-- Two tangles at the same cables are together the product of the strands with the line near the
seam of a gluing. -/
theorem exists_bicollar_mem_iff {M R : ClosedOrientedManifold 2} {W₁ : BordismB M S.surface}
    {W₂ : BordismB S.surface R} {X : BordismB M R} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) {L : Set W₁.carrier}
    {K : Set W₂.carrier} (hL : P.IsTangle W₁.outCollar L) (hK : P.IsTangle W₂.inCollar K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z y, |z| < ε →
      (bicollar W₁ W₂ j₁ j₂ (z, y) ∈ j₁ '' L ∪ j₂ '' K ↔ y ∈ P.cableSet) := by
  obtain ⟨-, ε₁, hε₁, hL⟩ := hL
  obtain ⟨-, ε₂, hε₂, hK⟩ := hK
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z y hz => ?_⟩
  obtain ⟨hz₁, hz₂⟩ := lt_min_iff.1 hz
  have h0 : ∀ {ε : ℝ} {y' : S.surface.carrier}, 0 < ε →
      halfLineCoord ((halfLineMk 0, y') : EuclideanHalfSpace 1 × S.surface.carrier).1 < ε :=
    fun hε => by simpa using hε
  rcases le_total z 0 with hz0 | hz0
  · rw [IsGluing.bicollar_of_nonpos hz0]
    have h1 := hL (halfLineMk (-z), y) (by
      rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hz0)]
      exact (neg_le_abs z).trans_lt hz₁)
    refine ⟨?_, fun hy => Or.inl (mem_image_of_mem _ (h1.2 hy))⟩
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · exact h1.1 (h.injective_left he ▸ hw)
    · obtain ⟨y', e1, rfl⟩ := (h.eq_iff _ _).1 he.symm
      rw [(Prod.mk.inj (W₁.injective_outCollar e1)).2]
      exact (hK _ (h0 hε₂)).1 hw
  · rw [h.bicollar_of_nonneg hz0]
    have h1 := hK (halfLineMk z, y) (by
      rw [halfLineCoord_mk_of_nonneg hz0]
      exact (le_abs_self z).trans_lt hz₂)
    refine ⟨?_, fun hy => Or.inr (mem_image_of_mem _ (h1.2 hy))⟩
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · obtain ⟨y', rfl, e1⟩ := (h.eq_iff _ _).1 he
      rw [(Prod.mk.inj (W₂.injective_inCollar e1)).2]
      exact (hL _ (h0 hε₁)).1 hw
    · exact h1.1 (h.injective_right he ▸ hw)

/-- The part of the union of two tangles in the first piece is the first tangle. -/
theorem mem_of_left_mem_union {M R : ClosedOrientedManifold 2} {W₁ : BordismB M S.surface}
    {W₂ : BordismB S.surface R} {X : BordismB M R} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) {L : Set W₁.carrier}
    {K : Set W₂.carrier} (hL : P.IsTangle W₁.outCollar L) (hK : P.IsTangle W₂.inCollar K)
    {w : W₁.carrier} (hw : j₁ w ∈ j₁ '' L ∪ j₂ '' K) : w ∈ L := by
  obtain ⟨-, ε₁, hε₁, hL⟩ := hL
  obtain ⟨-, ε₂, hε₂, hK⟩ := hK
  rcases hw with ⟨w', hw', he⟩ | ⟨w', hw', he⟩
  · exact h.injective_left he ▸ hw'
  · obtain ⟨y, rfl, rfl⟩ := (h.eq_iff _ _).1 he.symm
    exact (hL _ (by simpa using hε₁)).2 ((hK _ (by simpa using hε₂)).1 hw')

/-- Disjoint planes in the surface make tubes across the seam of a gluing. -/
theorem isTubes_bicollar {M R : ClosedOrientedManifold 2} {W₁ : BordismB M S.surface}
    {W₂ : BordismB S.surface R} {X : BordismB M R} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) {ι : Type*}
    {E : ι → ℂ → S.surface.carrier} (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i))
    (hEi : ∀ i, Injective (E i)) (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (O : Set (ℂ × ℝ)) :
    IsTubes (𝓡∂ (2 + 1)) O fun i q => bicollar W₁ W₂ j₁ j₂ (q.2, E i q.1) := by
  refine ⟨fun i q _ => ?_, fun i j q _ q' _ he => ?_⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (E i) (id : ℝ → ℝ)) q := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (hE i).prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q
    exact (h1.comp _ _ ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) S.surface.carrier ℝ
      ∞).isLocalDiffeomorph _)).comp _ _ (h.isLocalDiffeomorph_bicollar _)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (h.injective_bicollar he)
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hEd hij) ⟨_, h2⟩ (mem_range_self _)
    exact ⟨rfl, Prod.ext (hEi i h2) h1⟩

/-- **The turnback is pushed through the seam.**  The diffeomorphism `G` moves the union `J` of two
tangles, the first one with a turnback at the strands `k` and `k'` of a banded point, inside the
tube over a plane round the interval of this point.  The moved link crosses the surfaces near the
seam in the other strands only, and there it has not been moved. -/
theorem exists_push_turnback {F : PointFilling P} {i : Fin P.count} {k k' : Fin (P.colour i)}
    {δ : ℝ} (hk : (k : ℕ) + 1 = k') (hδ : 0 < δ) {U : Set F.2.1.toBordismB.carrier} (hU : IsOpen U)
    (hLU : F.2.2.1 ∩ U =
      F.2.2.1 ∩ F.flatRectangle i (cableStrand _ k (-1)) (cableStrand _ k' 1) δ)
    {R : ClosedOrientedManifold 2} {W₂ : BordismB S.surface R} {X : BordismB F.1.1.surface R}
    {j₁ : F.2.1.toBordismB.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing F.2.1.toBordismB W₂ X j₁ j₂) {K : Set W₂.carrier}
    (hK : P.IsTangle W₂.inCollar K) {J : FramedLink (𝓡∂ (2 + 1)) X.carrier}
    (hJ : (J : Set X.carrier) = j₁ '' F.2.2.1 ∪ j₂ '' K) {e : ℂ → S.surface.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hei : Injective e) {m r : ℝ}
    (het : ∀ t ∈ Icc (-1 : ℝ) 1, e ((m + r * t : ℝ) : ℂ) = P.interval i t) {T : ℂ × ℝ → X.carrier}
    (hT : T = fun q => bicollar F.2.1.toBordismB W₂ j₁ j₂ (q.2, e q.1)) :
    ∃ (B : ℝ) (C : Set (ℂ × ℝ)) (G : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier), 0 < B ∧
      IsClosed (T '' C) ∧ (∀ x ∉ T '' C, G x = x) ∧
      (∀ L L' : FramedLink (𝓡∂ (2 + 1)) X.carrier, (L' : Set X.carrier) = G '' (L : Set X.carrier) →
        MovesIn (T '' C) L L') ∧
      (∀ x ∈ (J : Set X.carrier), ∀ z y, |z| < B →
        G x = bicollar F.2.1.toBordismB W₂ j₁ j₂ (z, y) → x ∉ T '' C ∧ ∃ l, ∃ t ∈ Icc (-1 : ℝ) 1,
          l ≠ finSigmaFinEquiv ⟨i, k⟩ ∧ l ≠ finSigmaFinEquiv ⟨i, k'⟩ ∧ P.cable l t = y) ∧
      ∀ z l, l ≠ finSigmaFinEquiv ⟨i, k⟩ → l ≠ finSigmaFinEquiv ⟨i, k'⟩ →
        ∀ t ∈ Icc (-1 : ℝ) 1, bicollar F.2.1.toBordismB W₂ j₁ j₂ (z, P.cable l t) ∉ T '' C := by
  obtain ⟨ε, hε, hJε⟩ := exists_bicollar_mem_iff h F.2.2.2 hK
  rw [← hJ] at hJε
  have hJL : ∀ w, j₁ w ∈ (J : Set X.carrier) → w ∈ F.2.2.1 := fun w hw =>
    mem_of_left_mem_union h F.2.2.2 hK (hJ ▸ hw)
  -- the other strands
  let A : Set S.surface.carrier := ⋃ l : {l : Fin P.strandCount //
    l ≠ finSigmaFinEquiv ⟨i, k⟩ ∧ l ≠ finSigmaFinEquiv ⟨i, k'⟩}, P.cable l '' Icc (-1) 1
  have hA : IsClosed A := isClosed_iUnion_of_finite fun l =>
    (isCompact_Icc.image_of_continuousOn (P.contMDiffOn_cable l).continuousOn).isClosed
  -- the turnback and its two strands lie over the piece of the interval
  set I := Icc (cableStrand _ k (-1)) (cableStrand _ k' 1) with hI
  have hI1 : ∀ u ∈ I, u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨(cableStrand_mem_Icc k (by norm_num)).1.trans hu.1,
      hu.2.trans (cableStrand_mem_Icc k' (by norm_num)).2⟩
  let Q : Set ℂ := (fun u : ℝ => ((m + r * u : ℝ) : ℂ)) '' I
  have hQ : IsCompact Q := isCompact_Icc.image (by fun_prop)
  have hTz : ∀ v z, T (v, z) = bicollar F.2.1.toBordismB W₂ j₁ j₂ (z, e v) := fun v z => by rw [hT]
  have hTc : Continuous T := hT ▸ h.contMDiff_bicollar.continuous.comp
    (continuous_snd.prodMk (he.contMDiff.continuous.comp continuous_fst))
  let O : Set (ℂ × ℝ) :=
    {q | q.2 < ε} ∩ (T ⁻¹' ((J : Set X.carrier) ∩ j₁ '' Uᶜ)ᶜ ∩ (fun q => e q.1) ⁻¹' Aᶜ)
  have hO : IsOpen O := (isOpen_lt continuous_snd continuous_const).inter
    (((J.isClosed_coe.inter (hU.isClosed_compl.isCompact.image
      h.contMDiff_left.continuous).isClosed).isOpen_compl.preimage hTc).inter
        (hA.isOpen_compl.preimage (he.contMDiff.continuous.comp continuous_fst)))
  have hQO : Q ×ˢ Icc (-δ) (ε / 2) ⊆ O := by
    rintro ⟨-, z⟩ ⟨⟨u, hu, rfl⟩, hz⟩
    refine ⟨show z < ε by linarith [hz.2], ?_, ?_⟩
    · rintro ⟨h1, w, hw, h2⟩
      rw [hTz, het u (hI1 u hu)] at h2 h1
      have hz0 : z ≤ 0 := (h.bicollar_mem_range_left_iff _).1 ⟨w, h2⟩
      rw [IsGluing.bicollar_of_nonpos hz0] at h2 h1
      obtain rfl := h.injective_left h2
      exact hw (hLU.ge ⟨hJL _ h1, (-z, u), ⟨⟨neg_nonneg.2 hz0, by linarith [hz.1]⟩, hu⟩, rfl⟩).2
    · intro h1
      obtain ⟨⟨l, hl⟩, t, ht, h2⟩ := mem_iUnion.1 h1
      exact (eq_or_eq_of_cable_eq hk ht hu (h2.trans (het u (hI1 u hu)))).elim hl.1 hl.2
  have hcable : ∀ y ∈ P.cableSet, y ∉ A → ∃ u ∈ I, P.interval i u = y := by
    rintro y ⟨l, t, ht, rfl⟩ hy
    have h1 : l = finSigmaFinEquiv ⟨i, k⟩ ∨ l = finSigmaFinEquiv ⟨i, k'⟩ := by
      by_contra! h1
      exact hy (mem_iUnion.2 ⟨⟨l, h1⟩, t, ht, rfl⟩)
    have h2 : ∀ a : Fin (P.colour i), P.cable (finSigmaFinEquiv ⟨i, a⟩) t =
        P.interval i (cableStrand _ a t) := fun a => congrArg
      (fun p : Σ i, Fin (P.colour i) => P.interval p.1 (cableStrand _ p.2 t))
      (finSigmaFinEquiv.symm_apply_apply ⟨i, a⟩)
    rcases h1 with rfl | rfl
    · exact ⟨_, cableStrand_mem_of_eq_or_eq hk ht (Or.inl rfl), (h2 k).symm⟩
    · exact ⟨_, cableStrand_mem_of_eq_or_eq hk ht (Or.inr rfl), (h2 k').symm⟩
  have hJO : ∀ v z, (v, z) ∈ O → T (v, z) ∈ (J : Set X.carrier) → v ∈ Q ∧ -δ ≤ z := by
    rintro v z ⟨h1, h2, h3⟩ hJv
    have hv : ∀ u ∈ I, P.interval i u = e v → v ∈ Q := fun u hu h4 =>
      ⟨u, hu, hei ((het u (hI1 u hu)).trans h4)⟩
    rcases le_or_gt z 0 with hz | hz
    · have hJv' := hJv
      rw [hTz, IsGluing.bicollar_of_nonpos hz] at hJv'
      have h4 := hJL _ hJv'
      have h5 : F.2.1.toBordismB.outCollar (halfLineMk (-z), e v) ∈ U := by
        by_contra h5
        exact h2 ⟨hJv, _, h5, by rw [hTz, IsGluing.bicollar_of_nonpos hz]⟩
      obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, h6⟩ := (hLU.le ⟨h4, h5⟩).2
      obtain ⟨h7, h8⟩ := Prod.mk.inj (F.2.1.toBordismB.injective_outCollar h6)
      refine ⟨hv u hu h8, ?_⟩
      have h9 := congrArg halfLineCoord h7
      rw [halfLineCoord_mk_of_nonneg hs.1, halfLineCoord_mk_of_nonneg (neg_nonneg.2 hz)] at h9
      linarith [hs.2]
    · have h1 : z < ε := h1
      rw [hTz] at hJv
      obtain ⟨u, hu, h4⟩ := hcable _ ((hJε z _ (by rwa [abs_of_pos hz])).1 hJv) h3
      exact ⟨hv u hu h4, by linarith⟩
  obtain ⟨C, G, hC, hCO, hfix, hpush, hmove⟩ := exists_push hO
    (hT ▸ isTubes_bicollar h (fun _ => he) (fun _ => hei) (fun i j hij => (hij rfl).elim) O) hQ
    (by linarith : -δ ≤ ε / 2) hQO
  refine ⟨min (ε / 2) δ, C, G, lt_min (half_pos hε) hδ, (hC.image hTc).isClosed, hfix, hmove,
    fun x hx z y hz hG => ?_, fun z l hl hl' t ht => ?_⟩
  · have hz' := lt_min_iff.1 hz
    have hxO : ∀ q ∈ O, T q ≠ x := by
      rintro ⟨v, z'⟩ hq rfl
      obtain ⟨hv, hz'δ⟩ := hJO v z' hq hx
      obtain ⟨z'', h1, h2⟩ := hpush v hv z' hz'δ hq
      rw [hG, hTz] at h2
      have h3 := (Prod.mk.inj (h.injective_bicollar h2)).1
      linarith [le_abs_self z, hz'.1]
    have hxC : x ∉ T '' C := fun ⟨q, hq, hqx⟩ => hxO q (hCO hq) hqx
    refine ⟨hxC, ?_⟩
    rw [hfix x hxC] at hG
    subst hG
    have h1 := (hJε z y (by linarith [hz'.1])).1 hx
    have h2 : y ∈ A := by
      by_contra h2
      obtain ⟨u, hu, rfl⟩ := hcable y h1 h2
      refine hxO (((m + r * u : ℝ) : ℂ), z) (hQO ⟨⟨u, hu, rfl⟩, ?_, ?_⟩) ?_
      · linarith [neg_abs_le z, hz'.2]
      · linarith [le_abs_self z, hz'.1]
      · rw [hTz, het u (hI1 u hu)]
    obtain ⟨⟨l, hl⟩, t, ht, rfl⟩ := mem_iUnion.1 h2
    exact ⟨l, t, ht, hl.1, hl.2, rfl⟩
  · rintro ⟨q, hq, he⟩
    rw [hT] at he
    refine (hCO hq).2.2 (mem_iUnion.2 ⟨⟨l, hl, hl'⟩, t, ht, ?_⟩)
    exact (Prod.mk.inj (h.injective_bicollar he)).2.symm

end FurtherNotions.JointFaithful
