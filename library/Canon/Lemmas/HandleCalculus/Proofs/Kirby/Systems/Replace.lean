/-
Exchanging a sphere by a diffeomorphism.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Carry
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Faces
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Reglue
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Room

/-!
# Replacing a sphere

A sphere which separates nothing with all spheres of a family but one takes the place of that one
in a family with a ball picture again, so a diffeomorphism preserving the orientation carries the
one family to the other.

## Main results

* `HandleCalculus.Calculus.exists_replaced_picture`: the new family and its picture.
* `HandleCalculus.Calculus.exists_orientationPreserving_exchange`: the diffeomorphism.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff Pointwise
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {k : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) N} {c : Fin k → S2 × ℝ → N} {ι : N → SphereThree}
  {e : Fin k × Bool → E3 → SphereThree}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] in
/-- The spheres of a family with one of them replaced. -/
private theorem iUnion_core_replaced {i : Fin k} {f : Fin k → S2 × ℝ → N} {A : Set N}
    (hi : core (f i) = A) (h : ∀ l, l ≠ i → core (f l) = core (c l)) :
    ⋃ l, core (f l) = A ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l) := by
  ext x
  simp only [mem_iUnion, mem_union, mem_compl_iff, mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨l, hl⟩
    by_cases hli : l = i
    · subst hli; exact Or.inl (hi ▸ hl)
    · exact Or.inr ⟨l, hli, h l hli ▸ hl⟩
  · rintro (hx | ⟨l, hli, hl⟩)
    · exact ⟨i, hi.symm ▸ hx⟩
    · exact ⟨l, (h l hli).symm ▸ hl⟩

/-- The collar of a sphere of the picture which is radial in a ball. -/
private theorem exists_radialCollar [Nonempty N] (hc : IsSphereFamily c)
    (hι : IsBallPicture o c ι e) {cX : S2 × ℝ → N}
    (hd : ∀ l, Disjoint (core cX) (core (c l))) {β : E3 → SphereThree}
    (hβ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ β) (hβi : Injective β)
    (hcore : β '' sphere 0 (1 / 2) = ι '' core cX) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 16)
    (himg : ∀ (v : S2) (u : ℝ), |u| ≤ 2 * ε →
      β ((1 / 2 + u) • (v : E3)) ∈ ι '' (⋃ l, core (c l))ᶜ) :
    ∃ d : S2 × ℝ → N, IsSphereChart d ∧ core d = core cX ∧ ∀ v t,
      d (v, t) ∈ (⋃ l, core (c l))ᶜ ∧
        ι (d (v, t)) = β ((1 / 2 + squeezeHeight ε t) • (v : E3)) := by
  set C := (⋃ l, core (c l))ᶜ
  have hpos : ∀ t, 0 < 1 / 2 + squeezeHeight ε t := fun t => by
    linarith [(abs_le.1 (abs_squeezeHeight_le hε.le t)).1]
  set a : S2 × ℝ → E3 := fun q => (1 / 2 + squeezeHeight ε q.2) • (q.1 : E3)
  have hn : ∀ q : S2 × ℝ, ‖a q‖ = 1 / 2 + squeezeHeight ε q.2 := fun q => by
    simp only [a, norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
      Real.norm_of_nonneg (hpos q.2).le]
  have ha : IsSphereChart a :=
    ⟨fun q => isLocalDiffeomorphAt_radial q.1 (contDiff_const.add (contDiff_squeezeHeight ε))
      (hpos q.2) (by rw [deriv_const_add]; exact (deriv_squeezeHeight_pos hε q.2).ne'),
      fun q q' h => by
        have h2 : q.2 = q'.2 := injective_squeezeHeight hε (by
          have := congrArg norm h
          rw [hn, hn] at this
          linarith)
        refine Prod.ext (Subtype.ext (smul_right_injective E3 (hpos q.2).ne' ?_)) h2
        simpa only [a, ← h2] using h⟩
  have hin : ∀ q, β (a q) ∈ ι '' C := fun q => himg q.1 _ (abs_squeezeHeight_le hε.le q.2)
  set d : S2 × ℝ → N := fun q => invFunOn ι C (β (a q))
  have hdv : ∀ q, d q ∈ C ∧ ι (d q) = β (a q) := fun q =>
    ⟨invFunOn_mem (hin q), invFunOn_eq (hin q)⟩
  refine ⟨d, ha.comp (f := invFunOn ι C ∘ β) (U := β ⁻¹' (ι '' C))
    (fun x hx y hy h => hβi ((invFunOn_eq hx).symm.trans ((congrArg ι h).trans (invFunOn_eq hy))))
    (fun w hw => by obtain ⟨q, rfl⟩ := hw; exact hin q) (fun w hw => by
      obtain ⟨x, hx, hxw⟩ := hw
      refine IsLocalDiffeomorphAt.comp _ _ (hβ w) ?_
      rw [← hxw]
      exact isLocalDiffeomorphAt_invFunOn hc.isOpen_compl hι.injOn hx
        (hι.isLocalDiffeomorphAt x hx)), ?_, fun v t => hdv (v, t)⟩
  have hXC : core cX ⊆ C := fun x hx h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd l) hx hl
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hcore.subset (mem_image_of_mem β (show a (v, 0) ∈ sphere (0 : E3) (1 / 2)
      by rw [mem_sphere_zero_iff_norm, hn]; simp [squeezeHeight]))
    have := hι.injOn (hdv (v, 0)).1 (hXC hx) ((hdv _).2.trans hxe.symm)
    show d (v, 0) ∈ _
    rw [this]
    exact hx
  · obtain ⟨u, hu, hue⟩ := hcore.symm.subset (mem_image_of_mem ι hx)
    have hu' : (2 : ℝ) • u ∈ sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 hu]; norm_num
    refine ⟨⟨(2 : ℝ) • u, hu'⟩, hι.injOn (hdv _).1 (hXC hx) ?_⟩
    rw [(hdv _).2, ← hue]
    congr 1
    simp only [a, squeezeHeight, Real.arctan_zero, mul_zero, add_zero]
    module

/-- **A sphere in place of another.** The family with the new sphere in place of the `i`th is a
family with a ball picture. -/
theorem exists_replaced_picture (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e) {i : Fin k}
    {cX : S2 × ℝ → N} (hX : IsSphereChart cX) (hd : ∀ l, Disjoint (core cX) (core (c l)))
    (hXc : IsPreconnected (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ) :
    ∃ (c' : Fin k → S2 × ℝ → N) (ι' : N → SphereThree) (e' : Fin k × Bool → E3 → SphereThree),
      IsSphereFamily c' ∧ IsBallPicture o c' ι' e' ∧ core (c' i) = core cX ∧
      ∀ l, l ≠ i → core (c' l) = core (c l) := by
  classical
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty N := ⟨c i (v₀, 0)⟩
  obtain ⟨P, Q, J, b, hs, hPc, hQc, hPne, -, hJ, hJ', hb, hb'⟩ :=
    exists_cut_of_isPreconnected hc hι hX hd hXc
  set C := (⋃ l, core (c l))ᶜ
  have hXC : core cX ⊆ C := fun x hx h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd l) hx hl
  -- a round chart of the new sphere with the far point in the ball of the other face
  set p := e (i, !b) 0
  have hpQ : p ∈ Q := hJ' _ hb' (mem_image_of_mem _ (mem_closedBall_self (by norm_num)))
  obtain ⟨S, hS, hSi, hSr, Ψ, -, η₀, hη₀, hΨ, hΨb, -⟩ := exists_inversion p
  obtain ⟨d, hdc, hdX⟩ := exists_isSphereChart_picture hc hι hX hd
  let two : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num))).toDiffeomorph
  have htwo : ∀ X : Set E3, (S ∘ two) '' X = S '' ((1 / 2 : ℝ) • X) := fun X => by
    rw [image_comp, ← image_smul]
    rfl
  obtain ⟨H, -, himg, hAc, hBc, -, hpB, hsides⟩ := exists_round hdc
    (hdX ▸ hs.union_eq.subset (Or.inr hpQ))
    (ι := S ∘ two) (fun u => IsLocalDiffeomorphAt.comp _ _ (two.isLocalDiffeomorph u) (hS _))
    (hSi.comp two.injective) (by
      rw [range_comp, (show Surjective two from two.surjective).range_eq, image_univ, hSr])
  rw [hdX, htwo, smul_sphere' (by norm_num : (1 / 2 : ℝ) ≠ 0)] at himg
  simp only [smul_zero, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    at himg
  rw [htwo, htwo, _root_.smul_ball (by norm_num : (1 / 2 : ℝ) ≠ 0),
    smul_closedBall' (by norm_num : (1 / 2 : ℝ) ≠ 0), hdX] at hsides
  rw [htwo, _root_.smul_ball (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hAc
  rw [htwo, smul_closedBall' (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hBc hpB
  simp only [smul_zero, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    at hsides hAc hBc hpB
  obtain ⟨hPeq, hQeq⟩ := hs.eq_of_isPreconnected hsides hAc hBc hPne hpQ hpB
  set bP : E3 → SphereThree := H ∘ S
  set bQ : E3 → SphereThree := H ∘ Ψ ∘ S
  have hbP : bP '' closedBall 0 (1 / 2) = Qᶜ := by
    rw [hQeq, ← image_compl_eq (f := H) H.bijective, compl_compl, image_comp]
  have hbQ : bQ '' closedBall 0 (1 / 2) = Pᶜ := by
    rw [hPeq, image_comp, image_comp, hΨb, image_compl_eq (f := H) H.bijective]
  have hbPl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ bP := fun u =>
    IsLocalDiffeomorphAt.comp _ _ (hS u) (H.isLocalDiffeomorph _)
  have hbQl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ bQ := fun u =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hS u) (Ψ.isLocalDiffeomorph _))
      (H.isLocalDiffeomorph _)
  -- the crossing
  obtain ⟨Φ, η, hη, hΦ, hΦb⟩ := exists_crossing (hι.isLocalDiffeomorph_ball (i, b))
    (hι.injective_ball _) (hι.isLocalDiffeomorph_ball (i, !b)) (hι.injective_ball _)
  obtain ⟨ι', hloc, hinj, himage, hU, hV⟩ :=
    exists_reglued hc hι hX hd hs hJ hJ' hb hb' hη hΦ hΦb hbP hbQ
  set nb := newBall i J bP bQ Φ e
  have hnb : ∀ q, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (nb q) ∧ Injective (nb q) := fun q => by
    simp only [nb, newBall]
    split_ifs
    · exact ⟨hbPl, H.injective.comp hSi⟩
    · exact ⟨fun u => IsLocalDiffeomorphAt.comp _ _ (hbQl u) (Φ.isLocalDiffeomorph _),
        Φ.injective.comp (H.injective.comp (Ψ.injective.comp hSi))⟩
    · exact ⟨fun u => IsLocalDiffeomorphAt.comp _ _ (hι.isLocalDiffeomorph_ball q u)
        (Φ.isLocalDiffeomorph _), Φ.injective.comp (hι.injective_ball q)⟩
    · exact ⟨hι.isLocalDiffeomorph_ball q, hι.injective_ball q⟩
  -- the room
  obtain ⟨R₁, hR₁, -, hsep⟩ := exists_radius_pairwise
    (fun q => (hnb q).1.contMDiff.continuous)
    (pairwise_disjoint_newBall hι hJ hJ' hb hb' hΦb hbP hbQ)
  obtain ⟨R₂, hR₂, hR₂', hside⟩ := exists_radius_subset (f := e)
    (fun q => (hι.isLocalDiffeomorph_ball q).contMDiff.continuous)
    (O := fun q => if q ∈ J then P else Q)
    (fun q => by split_ifs; exacts [hs.isOpen_left, hs.isOpen_right])
    (fun q => by split_ifs with h; exacts [hJ q h, hJ' q h])
  have hK : IsClosed (⋃ q, e q '' closedBall 0 R₂) := isClosed_iUnion_of_finite fun q =>
    ((isCompact_closedBall _ _).image
      (hι.isLocalDiffeomorph_ball q).contMDiff.continuous).isClosed
  have hCo : IsOpen (ι '' C) :=
    isOpen_image_of_isLocalDiffeomorphAt hc.isOpen_compl hι.isLocalDiffeomorphAt
  have hYin : bP '' sphere 0 (1 / 2) ⊆ ι '' C \ ⋃ q, e q '' closedBall 0 R₂ := by
    rw [image_comp, himg]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem ι (hXC hx), fun h => ?_⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 h
    have hmem := hside q hq
    refine hs.union_eq.subset (show ι x ∈ P ∪ Q from ?_) (mem_image_of_mem ι hx)
    split_ifs at hmem
    exacts [Or.inl hmem, Or.inr hmem]
  obtain ⟨δ, hδ, hshell⟩ :=
    exists_shell_subset hbPl.contMDiff.continuous (hCo.sdiff hK) hYin
  set ε := min (min (1 / 16) (δ / 2)) (min (η₀ / 3) (min ((R₁ - 1 / 2) / 2) ((R₂ - 1 / 2) / 2)))
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by linarith))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨hε16, hεδ, hεη, hεR₁, hεR₂⟩ : ε ≤ 1 / 16 ∧ ε ≤ δ / 2 ∧ ε ≤ η₀ / 3 ∧
      ε ≤ (R₁ - 1 / 2) / 2 ∧ ε ≤ (R₂ - 1 / 2) / 2 := by
    refine ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨F, hF, hFi, hFr, hFb, hFv⟩ := exists_squeezeMap hε hε16
  obtain ⟨dX, hdXc, hdXcore, hdXι⟩ := exists_radialCollar hc hι hd hbPl (H.injective.comp hSi)
    (by rw [image_comp]; exact himg) hε hε16
    (fun v u hu => (hshell v u (hu.trans (by linarith))).1)
  set c' : Fin k → S2 × ℝ → N := fun l => if l = i then dX else squeezeCollar ε (c l)
  have hci : c' i = dX := if_pos rfl
  have hcl : ∀ l, l ≠ i → c' l = squeezeCollar ε (c l) := fun l hl => if_neg hl
  have hcores : ∀ l, l ≠ i → core (c' l) = core (c l) := fun l hl => by
    rw [hcl l hl, core_squeezeCollar]
  have hunion := iUnion_core_replaced (by rw [hci, hdXcore]) hcores
  have hdisjX : ∀ l, l ≠ i → Disjoint (range dX) (range (squeezeCollar ε (c l))) :=
    fun l _ => disjoint_left.2 fun x ⟨⟨v, t⟩, hvt⟩ ⟨⟨w, s⟩, hws⟩ => by
      obtain ⟨hxC, hxι⟩ := hdXι v t
      rw [hvt] at hxC hxι
      change c l (w, squeezeHeight ε s) = x at hws
      have hne : squeezeHeight ε s ≠ 0 := fun h0 => hxC (mem_iUnion.2
        ⟨l, hws ▸ h0.symm ▸ mem_core (c l) w⟩)
      have hsmall := abs_squeezeHeight_le hε.le s
      obtain ⟨b', -, -, hye⟩ := exists_apply_collar hc hι l w hne (by linarith)
      rw [hws, hxι] at hye
      refine (hshell v _ ((abs_squeezeHeight_le hε.le t).trans (by linarith))).2
        (mem_iUnion.2 ⟨(l, b'), ?_⟩)
      show bP _ ∈ _
      rw [hye]
      refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
      rw [norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
  have hfam : IsSphereFamily c' := by
    refine ⟨fun l => ?_, fun l l' hll => ?_, by rw [hunion]; exact hXc⟩
    · by_cases hl : l = i
      · rw [hl, hci]; exact hdXc
      · rw [hcl l hl]; exact isSphereChart_squeezeCollar (hc.isSphereChart l) hε
    · by_cases hl : l = i
      · subst hl
        show Disjoint (range (c' l)) (range (c' l'))
        rw [hci, hcl l' hll.symm]
        exact hdisjX l' hll.symm
      · by_cases hl' : l' = i
        · subst hl'
          show Disjoint (range (c' l)) (range (c' l'))
          rw [hci, hcl l hl]
          exact (hdisjX l hl).symm
        · show Disjoint (range (c' l)) (range (c' l'))
          rw [hcl l hl, hcl l' hl']
          exact (hc.disjoint hll).mono (range_squeezeCollar _ _) (range_squeezeCollar _ _)
  refine ⟨c', ι', fun q => nb q ∘ F, hfam, ?_, by rw [hci, hdXcore], hcores⟩
  refine
    { isLocalDiffeomorphAt := fun x hx => (hloc x (hunion ▸ hx)).1
      injOn := hunion ▸ hinj
      preserves := fun x hx => (hloc x (hunion ▸ hx)).2
      isLocalDiffeomorph_ball := fun q u => IsLocalDiffeomorphAt.comp _ _ (hF u) ((hnb q).1 _)
      injective_ball := fun q => (hnb q).2.comp hFi
      disjoint_ball := fun q q' hqq => (hsep hqq).mono ?_ ?_
      image_eq := ?_
      apply_face := ?_ }
  iterate 2
    rintro _ ⟨u, rfl⟩
    exact mem_image_of_mem _ (closedBall_subset_closedBall (by linarith) (hFr (mem_range_self u)))
  · rw [hunion]
    simp only [image_comp, hFb]
    exact himage
  intro l b' v r hr hr'
  have hs0 : 0 < squeezeHeight ε (r - 1 / 2) := squeezeHeight_pos hε (by linarith)
  have hsle := (abs_le.1 (abs_squeezeHeight_le hε.le (r - 1 / 2))).2
  show ι' (c' l (v, _)) = nb (l, b') (F _)
  rw [hFv v r (by linarith)]
  set u := squeezeHeight ε (r - 1 / 2) with hu
  by_cases hl : l = i
  · subst hl
    rw [hci]
    obtain ⟨hxC, hxι⟩ := hdXι v (faceSign b' * (r - 1 / 2))
    rw [squeezeHeight_faceSign, ← hu] at hxι
    have hnorm : ∀ a : ℝ, 0 ≤ a → ‖a • (v : E3)‖ = a := fun a ha => by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg ha]
    cases b'
    · have hmem : dX (v, faceSign false * (r - 1 / 2)) ∈ C ∩ ι ⁻¹' P := by
        refine ⟨hxC, ?_⟩
        show ι _ ∈ P
        rw [hxι, hPeq, ← image_comp]
        refine mem_image_of_mem bP (mem_ball_zero_iff.2 ?_)
        rw [hnorm _ (by simp only [faceSign, cond]; linarith)]
        simp only [faceSign, cond]; linarith
      rw [hU _ hmem, hxι, show nb (l, false) = Φ ∘ bQ by simp [nb, newBall], comp_apply]
      congr 1
      show H (S _) = H (Ψ (S _))
      rw [hΨ v _ (by rw [add_sub_cancel_left, abs_of_pos hs0]; linarith)]
      congr 3
      simp only [faceSign, cond]
      ring
    · have hmem : dX (v, faceSign true * (r - 1 / 2)) ∈ C ∩ ι ⁻¹' Q := by
        refine ⟨hxC, not_not.1 fun h => ?_⟩
        obtain ⟨w, hw, hwe⟩ := hbP.symm.subset h
        rw [hxι] at hwe
        rw [show w = _ from hSi (H.injective hwe), mem_closedBall_zero_iff,
          hnorm _ (by simp only [faceSign, cond]; linarith)] at hw
        simp only [faceSign, cond] at hw
        linarith
      rw [hV _ hmem, hxι, show nb (l, true) = bP by simp [nb, newBall]]
      simp [faceSign]
  · rw [hcl l hl]
    show ι' (c l (v, squeezeHeight ε (faceSign b' * (r - 1 / 2)))) = _
    rw [squeezeHeight_faceSign, ← hu]
    have hface := hι.apply_face l b' v (1 / 2 + u) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at hface
    have hin : (1 / 2 + u) • (v : E3) ∈ closedBall (0 : E3) R₂ := by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hxC := hc.mem_compl l v (t := faceSign b' * u)
      (mul_ne_zero (by cases b' <;> simp [faceSign]) hs0.ne')
    have hmem := hside (l, b') (mem_image_of_mem (e (l, b')) hin)
    rw [← hface] at hmem
    by_cases hq : (l, b') ∈ J
    · rw [if_pos hq] at hmem
      rw [hU _ ⟨hxC, hmem⟩, hface, show nb (l, b') = Φ ∘ e (l, b') by simp [nb, newBall, hl, hq]]
      rfl
    · rw [if_neg hq] at hmem
      rw [hV _ ⟨hxC, hmem⟩, hface, show nb (l, b') = e (l, b') by simp [nb, newBall, hl, hq]]

/-- **The exchange.** A sphere which separates nothing together with all spheres of the family
but the `i`th is the image of the `i`th under a diffeomorphism which preserves the orientation and
keeps the others. -/
theorem exists_orientationPreserving_exchange (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
    (i : Fin k) {cX : S2 × ℝ → N} (hX : IsSphereChart cX)
    (hd : ∀ l, Disjoint (core cX) (core (c l)))
    (hXc : IsPreconnected (core cX ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (c l))ᶜ) :
    ∃ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Canon.IsOrientationPreserving o o g ∧
      g '' core (c i) = core cX ∧ ∀ l, l ≠ i → g '' core (c l) = core (c l) := by
  obtain ⟨c', ι', e', hc', hι', hi, hl⟩ := exists_replaced_picture hc hι hX hd hXc
  obtain ⟨g, hg, hgc⟩ := exists_realise hc hι hc' hι' (Equiv.refl _) fun _ => false
  exact ⟨g, hg, (hgc i).trans hi, fun l h => (hgc l).trans (hl l h)⟩

end HandleCalculus.Calculus

end
