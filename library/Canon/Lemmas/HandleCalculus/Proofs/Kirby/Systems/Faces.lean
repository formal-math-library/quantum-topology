/-
The two faces of a sphere and the sides near it.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Moves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Split

/-!
# Faces and sides

Near a sphere of a family there is nothing but the sphere and its two faces, and a parallel copy of
a sphere has one face alone on one side.

## Main results

* `HandleCalculus.Calculus.IsSphereFamily.union_core_mem_nhds`
* `HandleCalculus.Calculus.exists_level_hasSide`: the parallel copy.
* `HandleCalculus.Calculus.exists_cut_of_isPreconnected`: a sphere which separates nothing with
  the others has one face of the remaining sphere on a side.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The other face has the other sign. -/
theorem faceSign_not (b : Bool) : faceSign (!b) = -faceSign b := by
  cases b <;> simp [faceSign]

variable {N : Type} [TopologicalSpace N] {k : ℕ} {c : Fin k → S2 × ℝ → N} {X U V : Set N}
  {J : Set (Fin k × Bool)}

/-- The sides exchange their places with the faces. -/
theorem IsCut.symm (h : IsCut c X J U V) : IsCut c X Jᶜ V U :=
  ⟨h.isOpen_right, h.isOpen_left, h.disjoint.symm, union_comm U V ▸ h.union_eq, h.faceIn_right,
    fun q hq => h.faceIn_left q (not_not.1 hq)⟩

/-- A first side is off the set and off the spheres. -/
theorem IsCut.left_subset (h : IsCut c X J U V) : U ⊆ (X ∪ ⋃ l, core (c l))ᶜ :=
  subset_union_left.trans h.union_eq.subset

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A set into which a face looks is adherent to the sphere. -/
theorem FaceIn.core_subset_closure (hc : IsSphereFamily c) {q : Fin k × Bool} (h : FaceIn c q U) :
    core (c q.1) ⊆ closure U := by
  rintro _ ⟨v, rfl⟩
  exact mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun t => c q.1 (v, faceSign q.2 * t))
    ((((hc.isSphereChart q.1).isOpenEmbedding.continuous.comp (continuous_const.prodMk
      (continuous_const.mul continuous_id))).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds) (h v)

/-- A set holding bands of both faces holds a neighbourhood of the sphere, with the sphere. -/
theorem IsSphereFamily.union_core_mem_nhds (hc : IsSphereFamily c) {l : Fin k}
    (h : ∀ b, ∃ δ > 0, ∀ v, ∀ t ∈ Ioo 0 δ, c l (v, faceSign b * t) ∈ U) {x : N}
    (hx : x ∈ core (c l)) : U ∪ core (c l) ∈ 𝓝 x := by
  choose δ hδ hband using h
  obtain ⟨v₀, rfl⟩ := hx
  set η := min (δ true) (δ false)
  have hη : 0 < η := lt_min (hδ _) (hδ _)
  refine mem_of_superset (((hc.isSphereChart l).isOpenEmbedding.isOpenMap _
    (isOpen_univ.prod (isOpen_Ioo (a := -η) (b := η)))).mem_nhds
      (mem_image_of_mem _ ⟨mem_univ v₀, neg_lt_zero.2 hη, hη⟩)) ?_
  rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩
  rcases lt_trichotomy t 0 with h | rfl | h
  · have := hband false v (-t) ⟨neg_pos.2 h, by linarith [ht.1, min_le_right (δ true) (δ false)]⟩
    exact Or.inl (by simpa [faceSign] using this)
  · exact Or.inr (mem_core (c l) v)
  · have := hband true v t ⟨h, by linarith [ht.2, min_le_left (δ true) (δ false)]⟩
    exact Or.inl (by simpa [faceSign] using this)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A face on a side has a band there. -/
theorem IsCut.exists_band (hc : IsSphereFamily c) (hX : IsClosed X)
    (hd : ∀ l, Disjoint X (core (c l))) (h : IsCut c X J U V) {q : Fin k × Bool} (hq : q ∈ J) :
    ∃ δ > 0, ∀ v, ∀ t ∈ Ioo 0 δ, c q.1 (v, faceSign q.2 * t) ∈ U := by
  obtain ⟨δ, hδ, -, hb⟩ := (h.faceIn_left q hq).exists_band hc hX hd h.isOpen_left h.isOpen_right
    h.disjoint h.union_eq
  exact ⟨δ, hδ, hb⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- If a sphere is adherent to both sides then exactly one of its faces is on the first. -/
theorem IsCut.exists_one_face (hc : IsSphereFamily c) (hX : IsClosed X)
    (hd : ∀ l, Disjoint X (core (c l))) (h : IsCut c X J U V) {l : Fin k}
    (hU : core (c l) ⊆ closure U) (hV : core (c l) ⊆ closure V) :
    ∃ b, (l, b) ∈ J ∧ (l, !b) ∉ J := by
  have hboth : ∀ {J : Set (Fin k × Bool)} {U V : Set N}, IsCut c X J U V → (∀ b, (l, b) ∈ J) →
      core (c l) ⊆ closure V → False := fun {J U V} h hall hV => by
    obtain ⟨v⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have hx : c l (v, 0) ∈ core (c l) := mem_core _ v
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff_nhds.1 (hV hx) _
      (hc.union_core_mem_nhds (fun b => h.exists_band hc hX hd (hall b)) hx)
    rcases hy with hy | hy
    · exact disjoint_left.1 h.disjoint hy hyV
    · exact h.symm.left_subset hyV (Or.inr (mem_iUnion.2 ⟨l, hy⟩))
  by_cases ht : (l, true) ∈ J <;> by_cases hf : (l, false) ∈ J
  · exact (hboth h (fun b => by cases b <;> assumption) hV).elim
  · exact ⟨true, ht, hf⟩
  · exact ⟨false, hf, ht⟩
  · exact (hboth h.symm (fun b => by cases b <;> assumption) hU).elim

/-- **Separated faces.** A sphere which separates nothing together with all spheres but the `i`th
has sides in the picture, and exactly one face of the `i`th sphere is on the first. -/
theorem exists_cut_of_isPreconnected {o : Canon.ManifoldOrientation (𝓡 3) N}
    {ι : N → SphereThree} {e : Fin k × Bool → E3 → SphereThree} (hc : IsSphereFamily c)
    (hι : IsBallPicture o c ι e) {i : Fin k} {cX : S2 × ℝ → N} (hX : IsSphereChart cX)
    (hd : ∀ l, Disjoint (core cX) (core (c l)))
    (hcon : IsPreconnected (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ) :
    ∃ (P Q : Set SphereThree) (J : Set (Fin k × Bool)) (b : Bool),
      AreSides (ι '' core cX) P Q ∧ IsPreconnected P ∧ IsPreconnected Q ∧ P.Nonempty ∧
      IsCut c (core cX) J ((⋃ l, core (c l))ᶜ ∩ ι ⁻¹' P) ((⋃ l, core (c l))ᶜ ∩ ι ⁻¹' Q) ∧
      (∀ q ∈ J, e q '' closedBall 0 (1 / 2) ⊆ P) ∧ (∀ q ∉ J, e q '' closedBall 0 (1 / 2) ⊆ Q) ∧
      (i, b) ∈ J ∧ (i, !b) ∉ J := by
  classical
  have hXC : core cX ⊆ (⋃ l, core (c l))ᶜ := fun x hx h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd l) hx hl
  obtain ⟨d, hdc, hdX⟩ := exists_isSphereChart_picture hc hι hX hd
  have hp : e (i, true) 0 ∉ core d := by
    rw [hdX]
    rintro ⟨x, hx, hxe⟩
    exact hι.image_eq.subset (mem_image_of_mem ι (hXC hx))
      (mem_iUnion.2 ⟨(i, true), 0, mem_closedBall_self (by norm_num), hxe.symm⟩)
  obtain ⟨ι₀, hι₀, hι₀i, hι₀r⟩ := exists_puncture (e (i, true) 0)
  obtain ⟨H, -, -, hPc, hQc, hPne, hpQ, hsides⟩ := exists_round hdc hp hι₀ hι₀i hι₀r
  set P := H '' (ι₀ '' ball 0 1)
  set Q := H '' (ι₀ '' closedBall 0 1)ᶜ
  rw [hdX] at hsides
  set J : Set (Fin k × Bool) := {q | e q '' closedBall 0 (1 / 2) ⊆ P}
  have hJQ : ∀ q ∉ J, e q '' closedBall 0 (1 / 2) ⊆ Q := fun q hq => by
    refine (((convex_closedBall (0 : E3) _).isPreconnected.image _
      (hι.isLocalDiffeomorph_ball q).contMDiff.continuous.continuousOn).subset_or_subset
        hsides.isOpen_left hsides.isOpen_right hsides.disjoint ?_).resolve_left hq
    rw [hsides.union_eq]
    rintro y hy ⟨x, hx, rfl⟩
    exact hι.image_eq.subset (mem_image_of_mem ι (hXC hx))
      (mem_iUnion.2 ⟨q, hy⟩)
  have hcut := isCut_of_areSides hc hι (hXC) hsides
    (fun q hq => hq) hJQ
  set C := (⋃ l, core (c l))ᶜ
  -- with both faces of `i` on one side the complement would fall apart
  have hsplit : ∀ {J : Set (Fin k × Bool)} {P Q : Set SphereThree},
      AreSides (ι '' core cX) P Q → P.Nonempty → Q.Nonempty →
      IsCut c (core cX) J (C ∩ ι ⁻¹' P) (C ∩ ι ⁻¹' Q) → ¬∀ b, (i, b) ∈ J := by
    intro J P Q hs hPn hQn hcut hall
    have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
      (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    obtain ⟨y, hy, hyQ⟩ : ∃ y ∈ closure Q, y ∉ Q := by
      by_contra hcl
      push Not at hcl
      rcases isClopen_iff.1 ⟨closure_subset_iff_isClosed.1 fun y hy => hcl y hy,
        hs.isOpen_right⟩ with h | h
      · exact hQn.ne_empty h
      · obtain ⟨z, hz⟩ := hPn
        exact disjoint_left.1 hs.disjoint hz (h ▸ mem_univ z)
    have hyX : y ∈ ι '' core cX := by
      by_contra hyX
      rcases hs.union_eq.symm.subset (show y ∈ (ι '' core cX)ᶜ from hyX) with h | h
      · obtain ⟨z, hzP, hzQ⟩ := mem_closure_iff_nhds.1 hy _ (hs.isOpen_left.mem_nhds h)
        exact disjoint_left.1 hs.disjoint hzP hzQ
      · exact hyQ h
    obtain ⟨z, ⟨x, hx, rfl⟩, hzQ⟩ := mem_closure_iff_nhds.1 hy _
      ((isOpen_image_of_isLocalDiffeomorphAt hc.isOpen_compl hι.isLocalDiffeomorphAt).mem_nhds
        (image_mono (hXC) hyX))
    obtain ⟨v⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have hopen : IsOpen (C ∩ ι ⁻¹' P ∪ core (c i)) := isOpen_iff_mem_nhds.2 fun w hw => by
      rcases hw with hw | hw
      · exact mem_of_superset (hcut.isOpen_left.mem_nhds hw) subset_union_left
      · exact hc.union_core_mem_nhds
          (fun b => hcut.exists_band hc hX.isCompact_core.isClosed hd (hall b)) hw
    have hmemΩ : ∀ w, w ∉ core cX → (∀ l, l ≠ i → w ∉ core (c l)) →
        w ∈ (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ := fun w h1 h2 h => by
      rcases h with h | h
      · exact h1 h
      · obtain ⟨l, hl, hwl⟩ := mem_iUnion₂.1 h
        exact h2 l hl hwl
    obtain ⟨w, -, hw1, hw2⟩ := hcon _ _ hopen hcut.isOpen_right (fun w hw => by
        by_cases hwi : w ∈ core (c i)
        · exact Or.inl (Or.inr hwi)
        refine (hcut.union_eq.symm.subset (show w ∈ (core cX ∪ ⋃ l, core (c l))ᶜ from fun h =>
          hw ?_)).imp Or.inl id
        refine h.imp id fun h => ?_
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact mem_biUnion (show l ∈ ({i}ᶜ : Set (Fin k)) from fun hli => hwi (hli ▸ hl)) hl)
      ⟨c i (v, 0), hmemΩ _ (fun h => disjoint_left.1 (hd i) h (mem_core _ v))
        (fun l hl h => disjoint_left.1 (hc.disjoint hl)
          (range_comp_subset_range _ (c l) h) (mem_range_self (v, (0 : ℝ)))),
        Or.inr (mem_core _ v)⟩
      ⟨x, hmemΩ x (fun h => (hs.union_eq.subset (Or.inr hzQ)) (mem_image_of_mem ι h))
        (fun l _ h => hx (mem_iUnion.2 ⟨l, h⟩)), hx, hzQ⟩
    rcases hw1 with hw1 | hw1
    · exact disjoint_left.1 hcut.disjoint hw1 hw2
    · exact hcut.symm.left_subset hw2 (Or.inr (mem_iUnion.2 ⟨i, hw1⟩))
  obtain ⟨b, hb, hb'⟩ : ∃ b, (i, b) ∈ J ∧ (i, !b) ∉ J := by
    by_cases ht : (i, true) ∈ J <;> by_cases hf : (i, false) ∈ J
    · exact (hsplit hsides hPne ⟨_, hpQ⟩ hcut fun b => by cases b <;> assumption).elim
    · exact ⟨true, ht, hf⟩
    · exact ⟨false, hf, ht⟩
    · exact (hsplit hsides.symm ⟨_, hpQ⟩ hPne hcut.symm
        fun b => by cases b <;> assumption).elim
  exact ⟨P, Q, J, b, hsides, hPc, hQc, hPne, hcut, fun q hq => hq, hJQ, hb, hb'⟩

variable [CompactSpace N]

/-- **A parallel copy of a sphere.** It has one face alone on one side, and an isotopy carries the
sphere to it and keeps the other spheres. -/
theorem exists_level_hasSide (hc : IsSphereFamily c) (i : Fin k) (b : Bool) :
    ∃ cY : S2 × ℝ → N, IsSphereChart cY ∧ (∀ l, Disjoint (core cY) (core (c l))) ∧
      HasSide c (core cY) {(i, b)} ∧ ∃ h : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        Canon.IsIsotopicToIdIn (𝓡 3) univ h ∧ h '' core (c i) = core cY ∧
          ∀ l, l ≠ i → h '' core (c l) = core (c l) := by
  set a : ℝ := faceSign b / 4
  set cY : S2 × ℝ → N := c i ∘ lineReparam 1 a one_ne_zero
  have hcore : core cY = range fun v => c i (v, a) := by
    simp [core, cY, comp_def]
  have ha : a ≠ 0 := by cases b <;> simp [a, faceSign]
  have hd : ∀ l, Disjoint (core cY) (core (c l)) := fun l => disjoint_left.2 fun x hx hx' => by
    rw [hcore] at hx
    obtain ⟨v, rfl⟩ := hx
    exact hc.mem_compl i v ha (mem_iUnion.2 ⟨l, hx'⟩)
  set I : Set ℝ := {s | 0 < faceSign b * s ∧ faceSign b * s < 1 / 4}
  set U : Set N := c i '' univ ×ˢ I
  set K : Set N := c i '' univ ×ˢ {s | 0 ≤ faceSign b * s ∧ faceSign b * s ≤ 1 / 4}
  have hK : IsClosed K := by
    refine ((isCompact_univ.prod ?_).image
      (hc.isSphereChart i).isOpenEmbedding.continuous).isClosed
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_Icc.preimage (continuous_const.mul continuous_id) :
        IsClosed ((fun s => faceSign b * s) ⁻¹' Icc 0 (1 / 4)))
      (isBounded_closedBall (x := (0 : ℝ)) (r := 1 / 4) |>.subset fun s hs => ?_)
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    obtain ⟨h1, h2⟩ := hs
    cases b <;> simp only [faceSign, cond] at h1 h2 <;> constructor <;> linarith
  have hinj := (hc.isSphereChart i).injective
  have hUK : U ⊆ K := image_mono (prod_mono subset_rfl fun s hs => ⟨hs.1.le, hs.2.le⟩)
  have hKU : ∀ x ∈ K, x ∈ U ∨ x ∈ core cY ∨ x ∈ core (c i) := by
    rintro _ ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩
    have hs' : ∀ r, faceSign b * s = r → s = faceSign b * r := fun r hr => by
      rw [← hr, ← mul_assoc, faceSign_mul_self, one_mul]
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inr (Or.inr ⟨v, by rw [hs' 0 h.symm, mul_zero]⟩)
    rcases hs.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl (hcore ▸ ⟨v, by rw [hs' _ h', mul_one_div]⟩))
    · exact Or.inl ⟨(v, s), ⟨mem_univ v, h, h'⟩, rfl⟩
  have hU : U ⊆ (core cY ∪ ⋃ l, core (c l))ᶜ := by
    rintro _ ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩ (h | h)
    · rw [hcore] at h
      obtain ⟨w, hw⟩ := h
      obtain rfl : a = s := (Prod.mk.inj (hinj hw)).2
      refine hs.2.ne ?_
      simp [a, ← mul_div_assoc, faceSign_mul_self]
    · exact hc.mem_compl i v (fun h0 => by simp [I, h0] at hs) h
  refine ⟨cY, (hc.isSphereChart i).comp_reparam _, hd,
    ⟨U, (K ∪ ⋃ l, core (c l))ᶜ, (hc.isSphereChart i).isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod (show IsOpen I from (isOpen_Ioo.preimage (continuous_const.mul continuous_id) :
        IsOpen ((fun s => faceSign b * s) ⁻¹' Ioo 0 (1 / 4))))),
      (hK.union (isClosed_iUnion_of_finite fun l =>
        (hc.isSphereChart l).isCompact_core.isClosed)).isOpen_compl,
      disjoint_left.2 fun x hx hx' => hx' (Or.inl (hUK hx)), ?_, ?_, ?_⟩, ?_⟩
  · refine Subset.antisymm (union_subset hU (compl_subset_compl.2 ?_)) fun x hx => ?_
    · rintro x (hx | hx)
      · rw [hcore] at hx
        obtain ⟨v, rfl⟩ := hx
        refine Or.inl ⟨(v, a), ⟨mem_univ v, ?_, ?_⟩, rfl⟩ <;>
          simp [a, ← mul_div_assoc, faceSign_mul_self]
      · exact Or.inr hx
    · by_cases hxK : x ∈ K
      · rcases hKU x hxK with h | h | h
        exacts [Or.inl h, absurd (Or.inl h) hx, absurd (Or.inr (mem_iUnion.2 ⟨i, h⟩)) hx]
      · exact Or.inr fun h => h.elim hxK fun h' => hx (Or.inr h')
  · rintro q rfl
    refine faceIn_of_band (show (0 : ℝ) < 1 / 4 by norm_num) fun v t ht =>
      ⟨(v, faceSign b * t), ⟨mem_univ v, ?_⟩, rfl⟩
    show 0 < faceSign b * (faceSign b * t) ∧ faceSign b * (faceSign b * t) < 1 / 4
    rwa [← mul_assoc, faceSign_mul_self, one_mul]
  · intro q hq
    refine faceIn_of_band zero_lt_one fun v t ht h => ?_
    rcases h with ⟨⟨w, s⟩, ⟨-, hs⟩, hws⟩ | h
    · by_cases hqi : q.1 = i
      · rw [hqi] at hws
        obtain rfl : s = faceSign q.2 * t := (Prod.mk.inj (hinj hws)).2
        have hb : q.2 = !b := Bool.eq_not.2 fun hb => hq (Prod.ext hqi hb)
        have h2 := hs.1
        rw [hb, faceSign_not, ← mul_assoc, mul_neg, faceSign_mul_self] at h2
        linarith [ht.1]
      · exact disjoint_left.1 (hc.disjoint (Ne.symm hqi)) (mem_range_self _) ⟨_, hws.symm⟩
    · exact hc.mem_compl q.1 v (mul_ne_zero (by cases q.2 <;> simp [faceSign]) ht.1.ne') h
  · obtain ⟨h, hh, hhe⟩ := (hc.isSphereChart i).exists_isIsotopicToIdIn_level a
    obtain ⟨H, rfl⟩ := hh.exists_diffeomorph
    refine ⟨H, hh.mono (subset_univ _), ?_, fun l hl => ?_⟩
    · rw [hcore, core, ← range_comp]
      exact congrArg range (funext hhe)
    · refine (image_congr fun x hx => ?_).trans (image_id _)
      obtain ⟨v, rfl⟩ := hx
      exact hh.apply_of_notMem fun hmem => disjoint_left.1 (hc.disjoint hl) (mem_range_self _) hmem

end HandleCalculus.Calculus

end
