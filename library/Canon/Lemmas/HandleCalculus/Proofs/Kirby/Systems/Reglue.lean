/-
A picture cut along a new sphere and glued back along an old one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Shell
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Profile
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Split

/-!
# Re-gluing

Let a sphere of the picture have one face of the `i`th sphere of the family on each side.  When
the first side is carried into the ball of the other face by a crossing, the two sides fit along
the `i`th sphere, and the manifold cut at the new sphere in place of the `i`th is seen as the
three-sphere less new balls.

## Main results

* `HandleCalculus.Calculus.newBall`: the new balls.
* `HandleCalculus.Calculus.exists_reglued`: the new picture of the complement.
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

open Classical in
/-- The new balls: the two of the new sphere, the balls of the carried side moved, the others
kept. -/
def newBall {k : ℕ} (i : Fin k) (J : Set (Fin k × Bool)) (bP bQ : E3 → SphereThree)
    (Φ : SphereThree → SphereThree) (e : Fin k × Bool → E3 → SphereThree) (q : Fin k × Bool) :
    E3 → SphereThree :=
  if q.1 = i then (if q.2 then bP else Φ ∘ bQ) else if q ∈ J then Φ ∘ e q else e q

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {k : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) N} {c : Fin k → S2 × ℝ → N} {ι : N → SphereThree}
  {e : Fin k × Bool → E3 → SphereThree} {i : Fin k} {cX : S2 × ℝ → N} {P Q : Set SphereThree}
  {J : Set (Fin k × Bool)} {b : Bool} {Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {η : ℝ}

variable (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e) (hX : IsSphereChart cX)
  (hd : ∀ l, Disjoint (core cX) (core (c l))) (hs : AreSides (ι '' core cX) P Q)
  (hJ : ∀ q ∈ J, e q '' closedBall 0 (1 / 2) ⊆ P)
  (hJ' : ∀ q ∉ J, e q '' closedBall 0 (1 / 2) ⊆ Q)
  (hb : (i, b) ∈ J) (hb' : (i, !b) ∉ J) (hη : 0 < η)
  (hΦ : ∀ (v : S2) (r : ℝ), |r - 1 / 2| < η →
    Φ (e (i, b) (r • (v : E3))) = e (i, !b) ((1 - r) • (v : E3)))
  (hΦb : Φ '' (e (i, b) '' closedBall 0 (1 / 2)) = (e (i, !b) '' ball 0 (1 / 2))ᶜ)

include hc hι hX hd hs hJ hJ' hb hb' hη hΦ in
/-- About the `i`th sphere the two sides fit, and the crossing preserves the orientation. -/
private theorem exists_band :
    Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3)
      (Canon.ManifoldOrientation.sphere 3) Φ ∧
    ∃ (Z : Set N) (f : N → SphereThree), IsOpen Z ∧ core (c i) ⊆ Z ∧
      ∀ z ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f z ∧
        Canon.PreservesOrientationAt o (Canon.ManifoldOrientation.sphere 3) f z ∧
        ((∃ v, c i (v, 0) = z ∧ f z = e (i, !b) ((1 / 2 : ℝ) • (v : E3))) ∨
          z ∈ (⋃ l, core (c l))ᶜ ∩ ι ⁻¹' P ∧ f z = Φ (ι z) ∨
          z ∈ (⋃ l, core (c l))ᶜ ∩ ι ⁻¹' Q ∧ f z = ι z) := by
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty (S2 × ℝ) := ⟨(v₀, 0)⟩
  have : IsManifold (𝓡 3) 1 SphereThree := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have hcut := isCut_of_areSides hc hι (fun x hx h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd l) hx hl) hs hJ hJ'
  set U := (⋃ l, core (c l))ᶜ ∩ ι ⁻¹' P
  set V := (⋃ l, core (c l))ᶜ ∩ ι ⁻¹' Q
  have hXc := hX.isCompact_core.isClosed
  obtain ⟨δ₁, hδ₁, -, h₁⟩ := (hcut.faceIn_left _ hb).exists_band hc hXc hd hcut.isOpen_left
    hcut.isOpen_right hcut.disjoint hcut.union_eq
  obtain ⟨δ₂, hδ₂, -, h₂⟩ := (hcut.faceIn_right _ hb').exists_band hc hXc hd hcut.isOpen_right
    hcut.isOpen_left hcut.disjoint.symm (union_comm U V ▸ hcut.union_eq)
  set δ := min (min δ₁ δ₂) (min η (1 / 4))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hη (by norm_num))
  set g : ℝ → ℝ := fun s => 1 / 2 - faceSign b * s
  set f : N → SphereThree :=
    e (i, !b) ∘ (fun q : S2 × ℝ => g q.2 • (q.1 : E3)) ∘ invFun (c i)
  have hf : ∀ v s, f (c i (v, s)) = e (i, !b) (g s • (v : E3)) := fun v s => by
    simp only [f, comp_apply, leftInverse_invFun (hc.isSphereChart i).injective (v, s)]
  set Z := c i '' univ ×ˢ Ioo (-δ) δ
  have hZ : IsOpen Z := (hc.isSphereChart i).isOpenEmbedding.isOpenMap _
    (isOpen_univ.prod isOpen_Ioo)
  have hZc : IsPreconnected Z := (isPreconnected_univ.prod isPreconnected_Ioo).image _
    (hc.isSphereChart i).isOpenEmbedding.continuous.continuousOn
  have hloc : ∀ z ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f z := by
    rintro _ ⟨⟨v, s⟩, ⟨-, hsδ⟩, rfl⟩
    have hs4 : |s| < 1 / 4 :=
      (abs_lt.2 hsδ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine IsLocalDiffeomorphAt.comp _ _ ?_ (hι.isLocalDiffeomorph_ball _ _)
    refine IsLocalDiffeomorphAt.comp _ _ ((hc.isSphereChart i).isLocalDiffeomorphAt_invFun (v, s))
      ?_
    rw [leftInverse_invFun (hc.isSphereChart i).injective (v, s)]
    refine isLocalDiffeomorphAt_radial v (contDiff_const.sub (contDiff_const.mul contDiff_id)) ?_ ?_
    · cases b <;> simp only [g, faceSign, cond] <;> linarith [abs_lt.1 hs4]
    · rw [show deriv g s = -(faceSign b * 1) from
        (((hasDerivAt_id s).const_mul (faceSign b)).const_sub (1 / 2)).deriv]
      cases b <;> simp [faceSign]
  have hside : ∀ v, ∀ t ∈ Ioo 0 δ, (c i (v, faceSign b * t) ∈ U ∧
      f (c i (v, faceSign b * t)) = Φ (ι (c i (v, faceSign b * t)))) ∧
      c i (v, -(faceSign b * t)) ∈ V ∧
      f (c i (v, -(faceSign b * t))) = ι (c i (v, -(faceSign b * t))) := by
    intro v t ht
    have hs2 : -(faceSign b * t) = faceSign (!b) * t := by cases b <;> simp [faceSign]
    obtain ⟨ht1, ht2, ht3, ht4⟩ : t < δ₁ ∧ t < δ₂ ∧ t < η ∧ t < 1 / 4 :=
      ⟨ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
        ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hface : ∀ b', ι (c i (v, faceSign b' * t)) = e (i, b') ((1 / 2 + t) • (v : E3)) :=
      fun b' => by
        have := hι.apply_face i b' v (1 / 2 + t) (by linarith [ht.1]) (by linarith)
        rwa [add_sub_cancel_left] at this
    refine ⟨⟨h₁ v t ⟨ht.1, ht1⟩, ?_⟩, hs2 ▸ h₂ v t ⟨ht.1, ht2⟩, ?_⟩
    · rw [hf, hface, hΦ v _ (by rw [add_sub_cancel_left, abs_of_pos ht.1]; exact ht3)]
      congr 2
      simp only [g, ← mul_assoc, faceSign_mul_self]
      ring
    · rw [hf, hs2, hface]
      congr 2
      simp only [g, ← hs2, mul_neg, ← mul_assoc, faceSign_mul_self]
      ring
  have hdiv : ∀ z ∈ Z, (∃ v, c i (v, 0) = z ∧ f z = e (i, !b) ((1 / 2 : ℝ) • (v : E3))) ∨
      z ∈ U ∧ f z = Φ (ι z) ∨ z ∈ V ∧ f z = ι z := by
    rintro _ ⟨⟨v, s⟩, ⟨-, hsδ⟩, rfl⟩
    have hs' : s = faceSign b * (faceSign b * s) := by rw [← mul_assoc, faceSign_mul_self, one_mul]
    rcases lt_trichotomy 0 (faceSign b * s) with h | h | h
    · have := (hside v _ ⟨h, by cases b <;> simp only [faceSign, cond] at h ⊢ <;>
        linarith [hsδ.1, hsδ.2]⟩).1
      exact Or.inr (Or.inl (hs'.symm ▸ this))
    · obtain rfl : s = 0 := by rw [hs', ← h, mul_zero]
      exact Or.inl ⟨v, rfl, by rw [hf]; simp [g]⟩
    · have := (hside v (-(faceSign b * s)) ⟨neg_pos.2 h,
        by cases b <;> simp only [faceSign, cond] at h ⊢ <;> linarith [hsδ.1, hsδ.2]⟩).2
      rw [mul_neg, neg_neg, ← hs'] at this
      exact Or.inr (Or.inr this)
  have hV : ∀ z ∈ Z, z ∈ V → Canon.PreservesOrientationAt o (Canon.ManifoldOrientation.sphere 3)
      f z := fun z hzZ hzV => by
    refine (hι.preserves z hzV.1).congr (eventually_of_mem
      ((hZ.inter hcut.isOpen_right).mem_nhds ⟨hzZ, hzV⟩) fun y hy => ?_)
    rcases hdiv y hy.1 with ⟨v, rfl, -⟩ | ⟨hyU, -⟩ | ⟨-, hye⟩
    · exact absurd (mem_iUnion.2 ⟨i, mem_core _ v⟩) hy.2.1
    · exact absurd hy.2 (disjoint_left.1 hcut.disjoint hyU)
    · exact hye
  set t₀ := δ / 2
  have ht₀ : t₀ ∈ Ioo 0 δ := ⟨by positivity, by simp only [t₀]; linarith⟩
  have hmem : ∀ s : ℝ, |s| = t₀ → c i (v₀, s) ∈ Z := fun s hs => mem_image_of_mem _
    ⟨mem_univ _, abs_lt.1 (hs ▸ ht₀.2)⟩
  have habs : |faceSign b * t₀| = t₀ := by cases b <;> simp [faceSign, abs_of_pos ht₀.1]
  have hz₁ := hmem _ habs
  have hz₂ := hmem _ ((abs_neg _).trans habs)
  have hpres : ∀ z ∈ Z, Canon.PreservesOrientationAt o (Canon.ManifoldOrientation.sphere 3) f z :=
    fun z hz => Canon.PreservesOrientationAt.of_isPreconnected hZc
      (fun y hy => (hloc y hy).contMDiffAt.of_le (by simp))
      (fun y hy => Canon.bijective_differential (hloc y hy) (by simp)) hz₂
      (hV _ hz₂ (hside v₀ _ ht₀).2.1) hz
  refine ⟨?_, Z, f, hZ, fun z ⟨v, hv⟩ => hv ▸ mem_image_of_mem _ ⟨mem_univ v, neg_lt_zero.2 hδ, hδ⟩,
    fun z hz => ⟨hloc z hz, hpres z hz, hdiv z hz⟩⟩
  -- the crossing preserves the orientation
  set z₁ := c i (v₀, faceSign b * t₀)
  have hz₁U : z₁ ∈ U := (hside v₀ _ ht₀).1.1
  have h1 : Canon.PreservesOrientationAt o (Canon.ManifoldOrientation.sphere 3) (Φ ∘ ι) z₁ := by
    refine (hpres z₁ hz₁).congr (eventually_of_mem
      ((hZ.inter hcut.isOpen_left).mem_nhds ⟨hz₁, hz₁U⟩) fun y hy => ?_)
    rcases hdiv y hy.1 with ⟨v, rfl, -⟩ | ⟨-, hye⟩ | ⟨hyV, -⟩
    · exact absurd (mem_iUnion.2 ⟨i, mem_core _ v⟩) hy.2.1
    · exact hye.symm
    · exact absurd hyV (disjoint_left.1 hcut.disjoint hy.2)
  have h2 := (hι.preserves z₁ hz₁U.1).of_comp_right h1 (Φ.mdifferentiable (by simp) _)
    ((hι.isLocalDiffeomorphAt z₁ hz₁U.1).mdifferentiableAt (by simp))
  exact fun y => h2.of_isPreconnected isPreconnected_univ
    (fun w _ => (Φ.contMDiff w).of_le (by simp))
    (fun w _ => Canon.bijective_differential (Φ.isLocalDiffeomorph w) (by simp))
    (mem_univ _) (mem_univ y)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The four kinds of new balls. -/
private theorem newBall_cases {bP bQ : E3 → SphereThree} (q : Fin k × Bool) :
    (q = (i, true) ∧ newBall i J bP bQ Φ e q = bP) ∨
    (q = (i, false) ∧ newBall i J bP bQ Φ e q = Φ ∘ bQ) ∨
    (q.1 ≠ i ∧ q ∈ J ∧ newBall i J bP bQ Φ e q = Φ ∘ e q) ∨
    (q.1 ≠ i ∧ q ∉ J ∧ newBall i J bP bQ Φ e q = e q) := by
  obtain ⟨l, b'⟩ := q
  by_cases hl : l = i
  · subst hl
    cases b' <;> simp [newBall]
  · by_cases hq : (l, b') ∈ J <;> simp [newBall, hl, hq]

section Balls

variable {bP bQ : E3 → SphereThree} (hbP : bP '' closedBall 0 (1 / 2) = Qᶜ)
  (hbQ : bQ '' closedBall 0 (1 / 2) = Pᶜ)

omit [T2Space N] in
include hι hJ hJ' hb hb' hΦb hbP hbQ in
/-- The new balls are disjoint. -/
theorem pairwise_disjoint_newBall : Pairwise fun q q' =>
    Disjoint (newBall i J bP bQ Φ e q '' closedBall 0 (1 / 2))
      (newBall i J bP bQ Φ e q' '' closedBall 0 (1 / 2)) := by
  set K := fun q => e q '' closedBall 0 (1 / 2)
  have hdisj : ∀ {q q'}, q ≠ q' → Disjoint (K q) (K q') := fun h =>
    (hι.disjoint_ball h).mono (image_subset_range _ _) (image_subset_range _ _)
  have hout : ∀ {A}, Disjoint A (K (i, b)) → Φ '' A ⊆ K (i, !b) := fun {A} hA => by
    refine ((disjoint_compl_right_iff_subset.1 ?_).trans (image_mono ball_subset_closedBall))
    rw [← hΦb]
    exact disjoint_image_of_injective Φ.injective hA
  have hA : ∀ q, q.1 ≠ i → q ∈ J → Disjoint (K q) (K (i, b)) := fun q hq _ =>
    hdisj fun h => hq (congrArg Prod.fst h)
  have hPc : Disjoint Pᶜ (K (i, b)) := disjoint_compl_left.mono_right (hJ _ hb)
  have hQ : ∀ q ∉ J, Disjoint Qᶜ (K q) := fun q hq => disjoint_compl_left.mono_right (hJ' q hq)
  have hne : ∀ q : Fin k × Bool, q.1 ≠ i → q ≠ (i, !b) := fun q hq h => hq (congrArg Prod.fst h)
  intro q q' hqq
  show Disjoint (_ '' _) (_ '' _)
  rcases newBall_cases (i := i) (J := J) (bP := bP) (bQ := bQ) (Φ := Φ) (e := e) q with
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hq, hqJ, h⟩ | ⟨hq, hqJ, h⟩ <;>
  rcases newBall_cases (i := i) (J := J) (bP := bP) (bQ := bQ) (Φ := Φ) (e := e) q' with
    ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨hq', hqJ', h'⟩ | ⟨hq', hqJ', h'⟩ <;>
  simp only [h, h', image_comp, hbP, hbQ]
  · exact absurd rfl hqq
  · exact (hQ _ hb').mono_right (hout hPc)
  · exact (hQ _ hb').mono_right (hout (hA _ hq' hqJ'))
  · exact hQ _ hqJ'
  · exact ((hQ _ hb').mono_right (hout hPc)).symm
  · exact absurd rfl hqq
  · exact disjoint_image_of_injective Φ.injective (disjoint_compl_left.mono_right (hJ _ hqJ'))
  · exact (hdisj (hne _ hq').symm).mono_left (hout hPc)
  · exact ((hQ _ hb').mono_right (hout (hA _ hq hqJ))).symm
  · exact disjoint_image_of_injective Φ.injective (disjoint_compl_left.mono_right (hJ _ hqJ)).symm
  · exact disjoint_image_of_injective Φ.injective (hdisj hqq)
  · exact (hdisj (hne _ hq').symm).mono_left (hout (hA _ hq hqJ))
  · exact (hQ _ hqJ).symm
  · exact ((hdisj (hne _ hq).symm).mono_left (hout hPc)).symm
  · exact ((hdisj (hne _ hq).symm).mono_left (hout (hA _ hq' hqJ'))).symm
  · exact hdisj hqq

include hc hι hX hd hs hJ hJ' hb hb' hη hΦ hΦb hbP hbQ in
/-- **The re-glued picture.** The complement of the new sphere and the other spheres is carried
onto the complement of the new balls, by the picture on the second side and by the picture
crossed on the first. -/
theorem exists_reglued :
    ∃ ι' : N → SphereThree,
      (∀ x ∈ (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι' x ∧
          Canon.PreservesOrientationAt o (Canon.ManifoldOrientation.sphere 3) ι' x) ∧
      InjOn ι' (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ ∧
      ι' '' (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ =
        (⋃ q, newBall i J bP bQ Φ e q '' closedBall 0 (1 / 2))ᶜ ∧
      (∀ x ∈ (⋃ l, core (c l))ᶜ ∩ ι ⁻¹' P, ι' x = Φ (ι x)) ∧
      ∀ x ∈ (⋃ l, core (c l))ᶜ ∩ ι ⁻¹' Q, ι' x = ι x := by
  classical
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty (S2 × ℝ) := ⟨(v₀, 0)⟩
  have : IsManifold (𝓡 3) 1 SphereThree := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨hΦo, Z, f, hZ, hcZ, hZf⟩ := exists_band hc hι hX hd hs hJ hJ' hb hb' hη hΦ
  have hXC : core cX ⊆ (⋃ l, core (c l))ᶜ := fun x hx h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd l) hx hl
  have hcut := isCut_of_areSides hc hι hXC hs hJ hJ'
  set C := (⋃ l, core (c l))ᶜ
  set U := C ∩ ι ⁻¹' P
  set V := C ∩ ι ⁻¹' Q
  set Ω := (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ
  have hΩ : ∀ x ∈ Ω, x ∈ core (c i) ∨ x ∈ U ∨ x ∈ V := fun x hx => by
    by_cases hxi : x ∈ core (c i)
    · exact Or.inl hxi
    refine Or.inr (hcut.union_eq.symm.subset fun h => hx (h.imp id fun h => ?_))
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact mem_biUnion (show l ∈ ({i}ᶜ : Set (Fin k)) from fun hli => hxi (hli ▸ hl)) hl
  have hsub : ∀ x, (x ∈ U ∨ x ∈ V) → x ∈ Ω := fun x hx h => hcut.union_eq.subset hx
    (h.imp id fun h => by obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h; exact mem_iUnion.2 ⟨l, hl⟩)
  have hcoreΩ : ∀ v, c i (v, 0) ∈ Ω := fun v h => h.elim
    (fun h => disjoint_left.1 (hd i) h (mem_core _ v)) fun h => by
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hc.disjoint hl) (range_comp_subset_range _ (c l) hxl) (mem_range_self _)
  let ι' : N → SphereThree := fun x =>
    if x ∈ core (c i) then e (i, !b) ((1 / 2 : ℝ) • ((invFun (c i) x).1 : E3))
    else if x ∈ U then Φ (ι x) else ι x
  have hcore : ∀ v, ι' (c i (v, 0)) = e (i, !b) ((1 / 2 : ℝ) • (v : E3)) := fun v => by
    simp only [ι', if_pos (mem_core _ v), leftInverse_invFun (hc.isSphereChart i).injective (v, 0)]
  have hnot : ∀ x, (x ∈ U ∨ x ∈ V) → x ∉ core (c i) := fun x hx h =>
    hcut.union_eq.subset hx (Or.inr (mem_iUnion.2 ⟨i, h⟩))
  have hU : ∀ x ∈ U, ι' x = Φ (ι x) := fun x hx => by
    simp only [ι', if_neg (hnot x (Or.inl hx)), if_pos hx]
  have hV : ∀ x ∈ V, ι' x = ι x := fun x hx => by
    simp only [ι', if_neg (hnot x (Or.inr hx)),
      if_neg fun h => disjoint_left.1 hcut.disjoint h hx]
  have hball : ∀ x ∈ U, ι' x ∈ e (i, !b) '' ball 0 (1 / 2) := fun x hx => by
    rw [hU x hx]
    refine not_not.1 fun h => ?_
    obtain ⟨y, hy, hye⟩ := hΦb.symm.subset h
    exact hι.image_eq.subset (mem_image_of_mem ι hx.1)
      (mem_iUnion.2 ⟨(i, b), Φ.injective hye ▸ hy⟩)
  have hVoff : ∀ x ∈ V, ι' x ∉ e (i, !b) '' closedBall 0 (1 / 2) := fun x hx h =>
    hι.image_eq.subset (mem_image_of_mem ι hx.1) (mem_iUnion.2 ⟨(i, !b), hV x hx ▸ h⟩)
  have hsphere : ∀ v, ι' (c i (v, 0)) ∈ e (i, !b) '' closedBall 0 (1 / 2) ∧
      ι' (c i (v, 0)) ∉ e (i, !b) '' ball 0 (1 / 2) := fun v => by
    have hn : ‖(1 / 2 : ℝ) • (v : E3)‖ = 1 / 2 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2]; norm_num
    rw [hcore]
    refine ⟨mem_image_of_mem _ (mem_closedBall_zero_iff.2 hn.le), fun ⟨u, hu, hue⟩ => ?_⟩
    rw [hι.injective_ball _ hue, mem_ball_zero_iff, hn] at hu
    exact lt_irrefl _ hu
  have hloc : ∀ x ∈ Ω, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι' x ∧
      Canon.PreservesOrientationAt o (Canon.ManifoldOrientation.sphere 3) ι' x := fun x hx => by
    rcases hΩ x hx with hxi | hxU | hxV
    · obtain ⟨hl, hp, -⟩ := hZf x (hcZ hxi)
      have hev : ι' =ᶠ[𝓝 x] f := eventually_of_mem (hZ.mem_nhds (hcZ hxi)) fun z hz => by
        rcases (hZf z hz).2.2 with ⟨v, rfl, h⟩ | ⟨hzU, h⟩ | ⟨hzV, h⟩
        exacts [(hcore v).trans h.symm, (hU z hzU).trans h.symm, (hV z hzV).trans h.symm]
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl hev.symm, hp.congr hev⟩
    · have hev : ι' =ᶠ[𝓝 x] Φ ∘ ι := eventually_of_mem (hcut.isOpen_left.mem_nhds hxU) hU
      have hd := hι.isLocalDiffeomorphAt x hxU.1
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp _ _ hd (Φ.isLocalDiffeomorph _)) hev.symm,
        (Canon.PreservesOrientationAt.comp (hΦo (ι x)) (hι.preserves x hxU.1)
          (Φ.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))).congr hev⟩
    · have hev : ι' =ᶠ[𝓝 x] ι := eventually_of_mem (hcut.isOpen_right.mem_nhds hxV) hV
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (hι.isLocalDiffeomorphAt x hxV.1) hev.symm, (hι.preserves x hxV.1).congr hev⟩
  refine ⟨ι', hloc, fun x hx y hy hxy => ?_, ?_, hU, hV⟩
  · rcases hΩ x hx with hxi | hxU | hxV <;> rcases hΩ y hy with hyi | hyU | hyV
    · obtain ⟨v, rfl⟩ := hxi
      obtain ⟨w, rfl⟩ := hyi
      rw [hcore, hcore] at hxy
      obtain rfl : v = w := Subtype.ext (smul_right_injective E3 (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (hι.injective_ball _ hxy))
      rfl
    · obtain ⟨v, rfl⟩ := hxi
      exact absurd (hxy ▸ hball y hyU) (hsphere v).2
    · obtain ⟨v, rfl⟩ := hxi
      exact absurd (hxy ▸ (hsphere v).1) (hVoff y hyV)
    · obtain ⟨v, rfl⟩ := hyi
      exact absurd (hxy ▸ hball x hxU) (hsphere v).2
    · rw [hU x hxU, hU y hyU] at hxy
      exact hι.injOn hxU.1 hyU.1 (Φ.injective hxy)
    · exact absurd (hxy ▸ image_mono ball_subset_closedBall (hball x hxU)) (hVoff y hyV)
    · obtain ⟨v, rfl⟩ := hyi
      exact absurd (hxy ▸ (hsphere v).1) (hVoff x hxV)
    · exact absurd (hxy ▸ image_mono ball_subset_closedBall (hball y hyU)) (hVoff x hxV)
    · rw [hV x hxV, hV y hyV] at hxy
      exact hι.injOn hxV.1 hyV.1 hxy
  set K := fun q => e q '' closedBall 0 (1 / 2)
  have hK : ∀ {q q' y}, y ∈ K q → y ∈ K q' → q = q' := fun {q q' y} hy hy' => by
    by_contra hne
    exact disjoint_left.1 ((hι.disjoint_ball hne).mono (image_subset_range _ _)
      (image_subset_range _ _)) hy hy'
  have hoffK : ∀ x ∈ C, ∀ q, ι x ∉ K q := fun x hx q h =>
    hι.image_eq.subset (mem_image_of_mem ι hx) (mem_iUnion.2 ⟨q, h⟩)
  have hQτ : K (i, !b) ⊆ Q := hJ' _ hb'
  have hPQ : ∀ {y}, y ∈ P → y ∈ Q → False := fun h h' => disjoint_left.1 hs.disjoint h h'
  have hin : ∀ {z}, z ∉ K (i, b) → Φ z ∈ e (i, !b) '' ball 0 (1 / 2) := fun {z} hz => by
    refine not_not.1 fun h => hz ?_
    obtain ⟨y, hy, hye⟩ := hΦb.symm.subset h
    exact Φ.injective hye ▸ hy
  have hinK : ∀ {z}, z ∉ K (i, b) → Φ z ∈ K (i, !b) := fun hz =>
    image_mono ball_subset_closedBall (hin hz)
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩ hmem
    obtain ⟨q, hq⟩ := mem_iUnion.1 hmem
    rcases newBall_cases (i := i) (J := J) (bP := bP) (bQ := bQ) (Φ := Φ) (e := e) q with
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hqi, hqJ, h⟩ | ⟨hqi, hqJ, h⟩ <;>
      simp only [h, image_comp, hbP, hbQ] at hq
    · rcases hΩ x hx with hxi | hxU | hxV
      · obtain ⟨v, rfl⟩ := hxi
        exact hq (hQτ (hsphere v).1)
      · exact hq (hQτ (image_mono ball_subset_closedBall (hball x hxU)))
      · exact hq (hV x hxV ▸ hxV.2)
    · obtain ⟨z, hz, hze⟩ := hq
      have hzτ : z ∉ K (i, b) := fun h => hz (hJ _ hb h)
      rcases hΩ x hx with hxi | hxU | hxV
      · obtain ⟨v, rfl⟩ := hxi
        exact (hsphere v).2 (hze ▸ hin hzτ)
      · rw [hU x hxU] at hze
        exact hz (Φ.injective hze ▸ hxU.2)
      · exact hVoff x hxV (hze ▸ hinK hzτ)
    · obtain ⟨z, hz, hze⟩ := hq
      have hzτ : z ∉ K (i, b) := fun h => hqi (congrArg Prod.fst (hK hz h))
      rcases hΩ x hx with hxi | hxU | hxV
      · obtain ⟨v, rfl⟩ := hxi
        exact (hsphere v).2 (hze ▸ hin hzτ)
      · rw [hU x hxU] at hze
        exact hoffK x hxU.1 q (Φ.injective hze ▸ hz)
      · exact hVoff x hxV (hze ▸ hinK hzτ)
    · rcases hΩ x hx with hxi | hxU | hxV
      · obtain ⟨v, rfl⟩ := hxi
        exact hqi (congrArg Prod.fst (hK hq (hsphere v).1))
      · exact hqi (congrArg Prod.fst (hK hq (image_mono ball_subset_closedBall (hball x hxU))))
      · exact hoffK x hxV.1 q (hV x hxV ▸ hq)
  · have hT : ∀ q, y ∉ newBall i J bP bQ Φ e q '' closedBall 0 (1 / 2) := fun q h =>
      hy (mem_iUnion.2 ⟨q, h⟩)
    have hyQ : y ∈ Q := not_not.1 fun h => hT (i, true) (by
      rw [show newBall i J bP bQ Φ e (i, true) = bP by simp [newBall], hbP]
      exact h)
    by_cases hτ : y ∈ K (i, !b)
    · obtain ⟨u, hu, rfl⟩ := hτ
      rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with hu' | hu'
      · have hmem : e (i, !b) u ∉ (e (i, !b) '' ball 0 (1 / 2))ᶜ :=
          not_not.2 (mem_image_of_mem _ (mem_ball_zero_iff.2 hu'))
        obtain ⟨z, hz⟩ := Φ.surjective (e (i, !b) u)
        have hzP : z ∈ P := not_not.1 fun h =>
          hT (i, false) (by
            rw [show newBall i J bP bQ Φ e (i, false) = Φ ∘ bQ by simp [newBall], image_comp, hbQ]
            exact ⟨z, h, hz⟩)
        have hzC : z ∈ ι '' C := by
          rw [hι.image_eq]
          intro h
          obtain ⟨q, hq⟩ := mem_iUnion.1 h
          by_cases hqJ : q ∈ J
          · by_cases hqi : q.1 = i
            · have hq' : q = (i, b) := Prod.ext hqi (not_not.1 fun hne => hb'
                ((Prod.ext hqi (Bool.eq_not.2 hne) : q = (i, !b)) ▸ hqJ))
              rw [hq'] at hq
              exact hmem (hΦb.subset ⟨z, hq, hz⟩)
            · exact hT q (by
                rw [show newBall i J bP bQ Φ e q = Φ ∘ e q by simp [newBall, hqi, hqJ], image_comp]
                exact ⟨z, hq, hz⟩)
          · exact hPQ hzP (hJ' q hqJ hq)
        obtain ⟨x, hx, rfl⟩ := hzC
        exact ⟨x, hsub x (Or.inl ⟨hx, hzP⟩), (hU x ⟨hx, hzP⟩).trans hz⟩
      · refine ⟨c i (⟨(2 : ℝ) • u, by
          rw [mem_sphere_zero_iff_norm, norm_smul, hu']; norm_num⟩, 0), hcoreΩ _, ?_⟩
        rw [hcore]
        exact congrArg _ (by module)
    · have hyC : y ∈ ι '' C := by
        rw [hι.image_eq]
        intro h
        obtain ⟨q, hq⟩ := mem_iUnion.1 h
        by_cases hqJ : q ∈ J
        · exact hPQ (hJ q hqJ hq) hyQ
        · by_cases hqi : q.1 = i
          · have hq' : q = (i, !b) := Prod.ext hqi (not_not.1 fun hne => hqJ
              ((Prod.ext hqi (not_not.1 fun h' => hne (Bool.eq_not.2 h')) : q = (i, b)) ▸ hb))
            exact hτ (hq' ▸ hq)
          · exact hT q (by simpa [newBall, hqi, hqJ] using hq)
      obtain ⟨x, hx, rfl⟩ := hyC
      exact ⟨x, hsub x (Or.inr ⟨hx, hyQ⟩), hV x ⟨hx, hyQ⟩⟩

end Balls

end HandleCalculus.Calculus

end
