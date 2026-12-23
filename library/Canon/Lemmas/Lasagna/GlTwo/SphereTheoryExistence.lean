/-
The link homology of the three-sphere of a link homology of space.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.DiffeoFamily
import Canon.Lemmas.Lasagna.GlTwo.SpaceFunctor
import Canon.Lemmas.Lasagna.GlTwo.SphereTheory
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Every link homology of space extends to the sphere

Each link of the sphere gets the homology of a chosen view of it in space, and a diffeomorphism
the morphism between views that it gives.

## Main results

* `Lasagna.GlTwo.nonempty_sphereTheory`.
-/

open scoped Manifold ContDiff
open Metric Knot CategoryTheory

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {k : Type} [Field k]

/-- Two morphisms inverse to one another give a linear equivalence in every degree. -/
def QuantumSpace.linearEquiv {X Y : QuantumSpace k} (e : X ≅ Y) (h : ℤ) :
    X.space h ≃ₗ[k] Y.space h :=
  LinearEquiv.ofLinearMap (e.hom.1 h) (e.inv.1 h)
    (congrFun (congrArg Subtype.val e.inv_hom_id) h)
    (congrFun (congrArg Subtype.val e.hom_inv_id) h)

theorem QuantumSpace.map_linearEquiv {X Y : QuantumSpace k} (e : X ≅ Y) (h j : ℤ) :
    (X.part h j).map (linearEquiv e h).toLinearMap = Y.part h j :=
  le_antisymm (e.hom.2 h j) fun y hy => ⟨e.inv.1 h y, e.inv.2 h j ⟨y, hy, rfl⟩,
    (linearEquiv e h).apply_symm_apply y⟩

theorem RoundLink.IsImage.components_eq {g : S3 → S3} {K K' : RoundLink}
    (h : RoundLink.IsImage g K K') : K.1 = K'.1 := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

theorem RoundLink.IsImage.isReparametrization {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {n : ℕ}
    {L L' : Link (𝓡 3) S3 n} (h : RoundLink.IsImage g ⟨n, L⟩ ⟨n, L'⟩) :
    L'.IsReparametrization (L.mapDiffeo g) := by
  obtain ⟨e, θ, hθ⟩ := h
  exact ⟨e, θ, hθ⟩

theorem RoundLink.IsImage.symm {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' : RoundLink}
    (h : RoundLink.IsImage g K K') : RoundLink.IsImage g.symm K' K := by
  obtain ⟨n, L⟩ := K
  obtain ⟨n', L'⟩ := K'
  obtain rfl : n = n' := h.components_eq
  obtain ⟨σ, θ, hσ⟩ := h.isReparametrization.symm
  exact ⟨σ, θ, fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.1, fun t => by
    show g.symm (L' i t) = _
    rw [(hσ i).2.2.2]
    exact g.symm_apply_apply _⟩⟩

theorem RoundLink.isImage_refl {g : S3 → S3} (hg : ∀ x, g x = x) (K : RoundLink) :
    RoundLink.IsImage g K K :=
  ⟨Equiv.refl _, fun _ => id, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl,
    fun t => hg _⟩⟩

/-- The parameter of the pole from which a link of the sphere is seen. -/
def viewPole (K : RoundLink) : R3 := (exists_poleOff K.2 Set.finite_empty).choose

/-- The chosen view of a link of the sphere. -/
def viewLink (K : RoundLink) : Link (𝓡 3) R3 K.1 :=
  (exists_view (exists_poleOff K.2 Set.finite_empty).choose_spec).choose

theorem isView_viewLink (K : RoundLink) : IsView K.2 (viewPole K) (viewLink K) :=
  (exists_view (exists_poleOff K.2 Set.finite_empty).choose_spec).choose_spec

theorem isView_zero_iff {n : ℕ} {L : Link (𝓡 3) S3 n} {M : Link (𝓡 3) R3 n} :
    IsView L 0 M ↔ M.toSphere = L := by
  have e : L.rotate (poleTurn 0).symm = L := Link.ext fun i t => Subtype.ext (by
    rw [Link.coe_rotate_apply, poleTurn_zero]
    rfl)
  rw [IsView, e]

/-- A link of space is the view of its link of the sphere from the pole. -/
theorem isView_associatedSphereLink {n : ℕ} (M : Link (𝓡 3) R3 n) :
    IsView M.associatedSphereLink 0 M :=
  isView_zero_iff.2 (associatedSphereLink_eq M).symm

variable (A : SpaceTheory k)

/-- The homology of a link of the sphere: that of its view. -/
def roundObj (K : RoundLink) : QuantumSpace k := (spaceFunctor A).obj (viewLink K)

/-- The morphism of a diffeomorphism. -/
def imageHom (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) :
    ∀ K K', RoundLink.IsImage g K K' → (roundObj A K ⟶ roundObj A K')
  | ⟨n, L⟩, ⟨n', L'⟩, h => by
    obtain rfl : n = n' := h.components_eq
    exact diffeoValue (spaceFunctor A) hg h.isReparametrization (isView_viewLink ⟨n, L⟩)
      (isView_viewLink ⟨n, L'⟩)

theorem imageHom_eq {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) {n : ℕ}
    {L L' : Link (𝓡 3) S3 n} (h : RoundLink.IsImage g ⟨n, L⟩ ⟨n, L'⟩) :
    imageHom A g hg ⟨n, L⟩ ⟨n, L'⟩ h = diffeoValue (spaceFunctor A) hg h.isReparametrization
      (isView_viewLink ⟨n, L⟩) (isView_viewLink ⟨n, L'⟩) :=
  rfl

theorem imageHom_trans {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    (hgg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g.trans g'))
    {K K' K'' : RoundLink} (h : RoundLink.IsImage g K K') (h' : RoundLink.IsImage g' K' K'')
    (h'' : RoundLink.IsImage (g.trans g') K K'') :
    imageHom A g hg K K' h ≫ imageHom A g' hg' K' K'' h' =
      imageHom A (g.trans g') hgg' K K'' h'' := by
  obtain ⟨n, L⟩ := K
  obtain ⟨n', L'⟩ := K'
  obtain rfl : n = n' := h.components_eq
  obtain ⟨n'', L''⟩ := K''
  obtain rfl : n = n'' := h'.components_eq
  exact diffeoValue_trans (sphereBlind_spaceFunctor A) (forgetsTurns_spaceFunctor A) hg hg' hgg'
    _ _ _ _ _ _

theorem imageHom_of_eq_id {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (e : ∀ x, g x = x) (K : RoundLink) (h : RoundLink.IsImage g K K) :
    imageHom A g hg K K h = 𝟙 _ := by
  obtain ⟨n, L⟩ := K
  rw [imageHom_eq, diffeoValue_congr hg
      (g' := Diffeomorph.refl (𝓡 3) S3 ∞) (Manifold.Orientation.preserves_diffeomorph_refl _) e _
      (by rw [mapDiffeo_refl]; exact Link.IsReparametrization.refl _) _ _,
    diffeoValue_refl (sphereBlind_spaceFunctor A) (forgetsTurns_spaceFunctor A) _ _ _
      (isView_viewLink ⟨n, L⟩), Link.IsotopyFunctor.map_atRest_self,
    changeView_self (sphereBlind_spaceFunctor A), Category.id_comp]
  rfl

/-- The isomorphism of a diffeomorphism. -/
def imageIso (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (K K' : RoundLink) (h : RoundLink.IsImage g K K') : roundObj A K ≅ roundObj A K' where
  hom := imageHom A g hg K K' h
  inv := imageHom A g.symm hg.diffeomorph_symm K' K h.symm
  hom_inv_id := by
    have hgg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
        (g.trans g.symm) := by
      rw [Diffeomorph.self_trans_symm]
      exact Manifold.Orientation.preserves_diffeomorph_refl _
    have e : ∀ x, (g.trans g.symm) x = x := fun x => g.symm_apply_apply x
    rw [imageHom_trans A hg _ hgg h h.symm (RoundLink.isImage_refl e K),
      imageHom_of_eq_id A hgg e]
  inv_hom_id := by
    have hgg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
        (g.symm.trans g) := by
      rw [Diffeomorph.symm_trans_self]
      exact Manifold.Orientation.preserves_diffeomorph_refl _
    have e : ∀ x, (g.symm.trans g) x = x := fun x => g.apply_symm_apply x
    rw [imageHom_trans A hg.diffeomorph_symm hg hgg h.symm h (RoundLink.isImage_refl e K'),
      imageHom_of_eq_id A hgg e]

/-- The homology of the link of the sphere of a link of space is the homology of that link. -/
def chartIso (L : SpaceLink) :
    roundObj A ⟨L.1, L.2.associatedSphereLink⟩ ≅ (spaceFunctor A).obj L.2 where
  hom := changeView (spaceFunctor A) (isView_viewLink ⟨L.1, L.2.associatedSphereLink⟩)
    (isView_associatedSphereLink L.2)
  inv := changeView (spaceFunctor A) (isView_associatedSphereLink L.2)
    (isView_viewLink ⟨L.1, L.2.associatedSphereLink⟩)
  hom_inv_id := (changeView_comp (sphereBlind_spaceFunctor A) _ _ _).trans
    (changeView_self (sphereBlind_spaceFunctor A) _ _)
  inv_hom_id := (changeView_comp (sphereBlind_spaceFunctor A) _ _ _).trans
    (changeView_self (sphereBlind_spaceFunctor A) _ _)

/-- A change of time that rests near the ends and moves no time out of the collars. -/
theorem exists_rest_clock {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t ≤ ε / 3, σ t = 0) ∧ (∀ t, 1 - ε / 3 ≤ t → σ t = 1) ∧
      (∀ t, σ t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ t, σ t = t ∨ t < ε ∧ σ t < ε ∨ 1 - ε < t ∧ 1 - ε < σ t := by
  let a : ℝ → ℝ := fun t => Real.smoothTransition (3 * t / ε - 1)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (3 * (1 - t) / ε - 1)
  have ha0 : ∀ t ≤ ε / 3, a t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hε]; linarith)
  have ha1 : ∀ t, 2 * ε / 3 ≤ t → a t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith)
  have hb0 : ∀ t, 1 - ε / 3 ≤ t → b t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hε]; linarith)
  have hb1 : ∀ t ≤ 1 - 2 * ε / 3, b t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith)
  have hI : ∀ x, Real.smoothTransition x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  refine ⟨fun t => a t * (b t * t + (1 - b t)), ?_, fun t ht => by simp [ha0 t ht],
    fun t ht => by simp [ha1 t (by linarith), hb0 t ht], fun t => ?_, fun t => ?_⟩
  all_goals beta_reduce
  · have d : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ fun t => Real.smoothTransition (u t) :=
      fun u hu => Real.smoothTransition.contDiff.comp hu
    exact (d _ (by fun_prop)).mul (((d _ (by fun_prop)).mul contDiff_id).add
      (contDiff_const.sub (d _ (by fun_prop))))
  · rcases le_total t (2 * ε / 3) with h | h
    · rcases le_or_gt t (ε / 3) with h' | h'
      · simp [ha0 t h']
      · rw [hb1 t (by linarith)]
        constructor <;> nlinarith [(hI (3 * t / ε - 1)).1, (hI (3 * t / ε - 1)).2]
    · rw [ha1 t h]
      rcases le_or_gt (1 - ε / 3) t with h' | h'
      · simp [hb0 t h']
      · constructor <;>
          nlinarith [(hI (3 * (1 - t) / ε - 1)).1, (hI (3 * (1 - t) / ε - 1)).2]
  · rcases le_total t (2 * ε / 3) with h | h
    · refine Or.inr (Or.inl ⟨by linarith, ?_⟩)
      rw [hb1 t (by linarith)]
      rcases le_or_gt t (ε / 3) with h' | h'
      · simp [ha0 t h', hε]
      · nlinarith [(hI (3 * t / ε - 1)).1, (hI (3 * t / ε - 1)).2]
    · rcases le_or_gt t (1 - 2 * ε / 3) with h' | h'
      · exact Or.inl (by simp [ha1 t h, hb1 t h'])
      · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
        rw [ha1 t h]
        rcases le_or_gt (1 - ε / 3) t with h'' | h''
        · simp [hb0 t h'', hε]
        · nlinarith [(hI (3 * (1 - t) / ε - 1)).1, (hI (3 * (1 - t) / ε - 1)).2]

/-- The image of a link whose levels fill a cobordism misses the point at infinity. -/
theorem apply_ne_spherePole_of_levels {L M : SpaceLink} (S : LinkCobordism L.2 M.2)
    (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hlev : ∀ x, (x, t) ∈ S.carrier ↔ stereoInv x ∈ g '' (stereoInv '' L.2.carrier))
    (i : Fin L.1) (s₀ : ℝ) : g (stereoInv (L.2 i s₀)) ≠ spherePole := by
  intro hp
  let C : Set S3 := stereoInv '' (Prod.fst '' S.surface)
  have hC : IsClosed C :=
    ((S.isCompact'.image continuous_fst).image contMDiff_stereoInv.continuous).isClosed
  let p : ℝ → S3 := fun s => g (stereoInv (L.2 i s))
  have hpc : Continuous p :=
    g.continuous.comp (contMDiff_stereoInv.continuous.comp (L.2.contMDiff i).continuous)
  have hsub : Set.Ioo s₀ (s₀ + Real.pi) ⊆ p ⁻¹' C := by
    intro s hs
    have hne : p s ≠ spherePole := fun e => by
      obtain ⟨-, m, hm⟩ := L.2.injective (stereoInv_injective (g.injective (e.trans hp.symm)))
      have hpi := Real.pi_pos
      rcases le_or_gt m 0 with h | h
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith [hs.1, hs.2]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith [hs.1, hs.2]
    have hst := stereoInv_stereoProj_of_ne_spherePole hne
    refine ⟨stereoProj (p s : EuclideanSpace ℝ (Fin 4)), ⟨(_, t), ⟨(hlev _).2 ?_, ht⟩, rfl⟩, hst⟩
    show stereoInv (stereoProj (p s : EuclideanSpace ℝ (Fin 4))) ∈ _
    rw [hst]
    exact ⟨_, ⟨_, Link.apply_mem_carrier L.2 i s, rfl⟩, rfl⟩
  have hmem : s₀ ∈ p ⁻¹' C :=
    (hC.preimage hpc).closure_subset_iff.2 hsub (by
      rw [closure_Ioo (by linarith [Real.pi_pos])]
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩)
  obtain ⟨x, -, hx⟩ := hmem
  exact stereoInv_ne_spherePole x (hx.trans hp)

/-- A family of links through the levels of a cobordism gives an isotopy that it is the track of,
with the value of the family and a change of parameters. -/
theorem exists_isotopy_of_levels {n : ℕ} {L M : Link (𝓡 3) R3 n}
    (S : LinkCobordism (⟨n, L⟩ : SpaceLink).2 (⟨n, M⟩ : SpaceLink).2)
    {Q : ℝ → Link (𝓡 3) R3 n} (hQ : Link.IsLinkFamily Q) (h₀ : Q 0 = L)
    (h₁ : M.IsReparametrization (Q 1))
    (hlev : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Q t).carrier) :
    ∃ f : L.Isotopy M, S.IsTrackOf f ∧ (spaceFunctor A).map f =
      (spaceFunctor A).segTo hQ 0 1 h₀ rfl ≫
        (spaceFunctor A).map (Link.Isotopy.atRest h₁) := by
  obtain ⟨ε₀, hε₀, hbot⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := S.top'
  set ε := min (min ε₀ ε₁) (1 / 2)
  have hεp : 0 < ε := by positivity
  obtain ⟨σ, hσ, hσ0, hσ1, hσI, hσc⟩ := exists_rest_clock hεp (min_le_right _ _)
  have hε0' : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1' : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hall : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Q (σ t)).carrier := fun t x => by
    rcases hσc t with e | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [← hlev _ (hσI t), e]
    · rw [← hlev _ (hσI t), (hbot t (by linarith)).1, (hbot (σ t) (by linarith)).1]
    · rw [← hlev _ (hσI t), (htop t (by linarith)).1, (htop (σ t) (by linarith)).1]
  let f : L.Isotopy M :=
    { toFun := fun t => Q (σ t)
      contMDiff' := hQ.comp hσ
      start' := ⟨ε / 3, by positivity, fun t ht => by rw [hσ0 t ht.le, h₀]⟩
      finish' := ⟨ε / 3, by positivity, fun t ht => by rw [hσ1 t ht.le, hσ1 1 (by linarith)]⟩
      isReparametrization' := by rw [hσ1 1 (by linarith)]; exact h₁ }
  refine ⟨f, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, hall⟩, ?_⟩
  rw [Link.IsotopyFunctor.segTo_eq_map, ← Link.IsotopyFunctor.map_trans]
  refine (spaceFunctor A).map_eq (Link.Isotopy.isIsotopic_of_paths hQ (a := 0) (b := 1)
    (η := min (ε / 3) (1 / 6)) (by positivity) hσ
    (Link.Isotopy.contDiff_profile.comp (contDiff_const.mul contDiff_id))
    (fun t ht => hσ0 t (ht.trans (min_le_left _ _)))
    (fun t ht => Link.Isotopy.profile_of_le (by
      show 2 * t ≤ 1 / 3
      linarith [ht.trans (min_le_right (ε / 3) (1 / 6))]))
    (fun t ht => hσ1 t (by linarith [min_le_left (ε / 3) (1 / 6)]))
    (fun t ht => Link.Isotopy.profile_of_ge (by
      show 2 / 3 ≤ 2 * t
      linarith [min_le_right (ε / 3) (1 / 6)]))
    (fun t => rfl) (Link.Isotopy.trans_toFun_eq (Link.Isotopy.alongTo_apply_one _ _ _)
      (fun t _ => by simp [Link.Isotopy.alongTo_apply])
      (fun t ht => by simp [Link.Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ 2 * t)])))

/-- The morphism at the end of a family from the identity that moves a link through space is the
map of the track, on the views from the pole. -/
theorem imageHom_track (G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ x, G 0 x = x)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G 1)) {n : ℕ}
    (L M : Link (𝓡 3) R3 n)
    (hK : RoundLink.IsImage (G 1) ⟨n, L.associatedSphereLink⟩ ⟨n, M.associatedSphereLink⟩)
    (S : LinkCobordism (⟨n, L⟩ : SpaceLink).2 (⟨n, M⟩ : SpaceLink).2)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔
      stereoInv x ∈ G t '' (stereoInv '' L.carrier)) :
    ∃ f : L.Isotopy M, S.IsTrackOf f ∧
      imageHom A (G 1) hg _ _ hK ≫ (chartIso A ⟨n, M⟩).hom =
        (chartIso A ⟨n, L⟩).hom ≫ (spaceFunctor A).map f := by
  obtain ⟨ε₀, hε₀, hbot⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := S.top'
  set ε := min (min ε₀ ε₁) (1 / 2)
  have hεp : 0 < ε := by positivity
  obtain ⟨σ, hσ, hσ0, hσ1, hσI, hσc⟩ := exists_rest_clock hεp (min_le_right _ _)
  have hε0' : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1' : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  let K := L.associatedSphereLink
  have hKapp : ∀ i s, K i s = stereoInv (L i s) := fun i s =>
    Link.Isotopy.associatedSphereLink_coe L i s
  have hU : Link.IsLinkFamily fun u => K.mapDiffeo (G u) := fun i =>
    hG.comp (contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd))
  obtain ⟨T, hTf, vT⟩ := exists_view_family (hU.comp hσ) (γ := fun _ => (0 : R3))
    contDiff_const fun u i s => by
      show G (σ u) (K i s) ≠ turnedPole 0
      rw [hKapp, turnedPole_zero, ← spherePole_eq_pole]
      exact apply_ne_spherePole_of_levels (L := ⟨n, L⟩) S (G (σ u)) (hσI u) (hS _ (hσI u)) i s
  have hTs : ∀ u i s, stereoInv (T u i s) = G (σ u) (stereoInv (L i s)) := fun u i s => by
    rw [← hKapp]
    exact congrArg (fun N : Link (𝓡 3) S3 n => N i s) (isView_zero_iff.1 (vT u))
  have hlev : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (T t).carrier := by
    intro t _ x
    have hmid : (x, σ t) ∈ S.carrier ↔ x ∈ (T t).carrier := by
      rw [hS _ (hσI t), Link.mem_carrier]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
        obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hy
        exact ⟨i, s, stereoInv_injective ((hTs t i s).trans e)⟩
      · rintro ⟨i, s, rfl⟩
        exact ⟨_, ⟨_, Link.apply_mem_carrier L i s, rfl⟩, (hTs t i s).symm⟩
    rcases hσc t with e | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← hmid, e]
    · rw [← hmid, (hbot t (by linarith)).1, (hbot (σ t) (by linarith)).1]
    · rw [← hmid, (htop t (by linarith)).1, (htop (σ t) (by linarith)).1]
  have hT0 : ∀ t, σ t = 0 → T t = L := fun t ht => Link.ext fun i s =>
    stereoInv_injective (by rw [hTs, ht, h0])
  have hM0 : IsView M.associatedSphereLink 0 M := isView_associatedSphereLink M
  have hend : M.IsReparametrization (T 1) := by
    refine (vT 1).isReparametrization hM0 ?_
    show M.associatedSphereLink.IsReparametrization (K.mapDiffeo (G (σ 1)))
    rw [hσ1 1 (by linarith)]
    exact hK.isReparametrization
  obtain ⟨f, hf, hmap⟩ :=
    exists_isotopy_of_levels A S hTf (hT0 0 (hσ0 0 (by positivity))) hend hlev
  refine ⟨f, hf, ?_⟩
  have hΨ : SphereBlind (spaceFunctor A (n := n)) := sphereBlind_spaceFunctor A
  have hTu := forgetsTurns_spaceFunctor A (n := n)
  have hor : ∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (G (σ u)) := fun u =>
    Manifold.Orientation.preserves_of_diffeomorph_family _ G hG (Diffeomorph.ext h0) (σ u)
  have hL0 : IsView K 0 L := isView_associatedSphereLink L
  have hfam := diffeoValue_family hΨ hTu hL0 (g := fun u => G (σ u))
    (hG.comp ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) hor contDiff_const hTf vT 1
  have hσ00 : σ 0 = 0 := hσ0 0 (by positivity)
  have hU0 : (K.mapDiffeo (G (σ 0))).IsReparametrization
      (K.mapDiffeo (Diffeomorph.refl (𝓡 3) S3 ∞)) := by
    have e : K.mapDiffeo (G (σ 0)) = K.mapDiffeo (Diffeomorph.refl (𝓡 3) S3 ∞) :=
      Link.ext fun i t => by rw [Link.mapDiffeo_apply, hσ00, h0]; rfl
    rw [e]
    exact Link.IsReparametrization.refl _
  rw [diffeoValue_congr (g' := Diffeomorph.refl (𝓡 3) S3 ∞) (hor 0)
      (Manifold.Orientation.preserves_diffeomorph_refl _) (fun x => by rw [hσ00, h0]; rfl) _
      hU0 hL0 (vT 0),
    diffeoValue_refl hΨ hTu _ _ hL0 (vT 0), changeView_self hΨ, Category.comp_id] at hfam
  have hrest : ∀ {N : Link (𝓡 3) R3 n} (ha : T 0 = N) (h : (T 0).IsReparametrization N),
      (spaceFunctor A).map (Link.Isotopy.atRest h) ≫ (spaceFunctor A).segTo hTf 0 1 rfl rfl =
        (spaceFunctor A).segTo hTf 0 1 ha rfl := by
    rintro N rfl h
    rw [Link.IsotopyFunctor.map_atRest_self, Category.id_comp]
  rw [hrest (hT0 0 hσ00)] at hfam
  have hσ11 : σ 1 = 1 := hσ1 1 (by linarith)
  rw [imageHom_eq]
  dsimp only [chartIso]
  refine (diffeoValue_comp_changeView hΨ hg hK.isReparametrization _ _ hM0).trans
    ((changeView_comp_diffeoValue hΨ hg hK.isReparametrization
      (isView_viewLink ⟨n, L.associatedSphereLink⟩) hL0 hM0).symm.trans
      (congrArg (CategoryStruct.comp _) ?_))
  rw [hmap, hfam]
  rw [diffeoValue_congr hg (g' := (G (σ 1)).trans (Diffeomorph.refl (𝓡 3) S3 ∞))
      (by rw [Diffeomorph.trans_refl]; exact hor 1) (fun x => by rw [hσ11]; rfl) _
      (by rw [Diffeomorph.trans_refl, hσ11]; exact hK.isReparametrization) hL0 hM0,
    ← diffeoValue_trans hΨ hTu (hor 1) (Manifold.Orientation.preserves_diffeomorph_refl _) _
      (Link.IsReparametrization.refl _)
      (by rw [mapDiffeo_refl, hσ11]; exact hK.isReparametrization) _ hL0 (vT 1) hM0,
    diffeoValue_refl hΨ hTu _ _ (vT 1) hM0, changeView_self hΨ, Category.comp_id]

/-- The morphism of the last stage of a motion of space that fixes the pole is the map of the
track, on the views from the pole. -/
theorem imageHom_motion (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hp : g Pole.pole = Pole.pole) (G : SpaceMotion ℝ) (h0 : ∀ u, G.toFun 0 u = u)
    (h1 : ∀ u, g (stereoInv u) = stereoInv (G.toFun 1 u)) {n : ℕ} (L M : Link (𝓡 3) R3 n)
    (hK : RoundLink.IsImage g ⟨n, L.associatedSphereLink⟩ ⟨n, M.associatedSphereLink⟩)
    (S : LinkCobordism (⟨n, L⟩ : SpaceLink).2 (⟨n, M⟩ : SpaceLink).2)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ G.toFun t '' L.carrier) :
    ∃ f : L.Isotopy M, S.IsTrackOf f ∧
      imageHom A g hg _ _ hK ≫ (chartIso A ⟨n, M⟩).hom =
        (chartIso A ⟨n, L⟩).hom ≫ (spaceFunctor A).map f := by
  have hc : g (turnedPole 0) = turnedPole 0 := by rw [turnedPole_zero, hp]
  have hturn : ∀ y : S3, Manifold.sphereEquiv (poleTurn 0) y = y := fun y => Subtype.ext (by
    rw [Manifold.coe_sphereEquiv, poleTurn_zero]
    rfl)
  let R : ReadingMotion g 0 0 := ⟨G, h0, fun x => stereoInv_injective (by
    rw [← h1, ← hturn (stereoInv (spaceMap g 0 0 x)), turn_spaceMap hc, hturn]), hc⟩
  have hN : IsView (L.associatedSphereLink.mapDiffeo g) 0 (G.move L 1) := by
    refine isView_zero_iff.2 (Link.ext fun i t => ?_)
    rw [Link.toSphere_apply, Link.mapDiffeo_apply, Link.Isotopy.associatedSphereLink_coe,
      SpaceMotion.move_apply]
    exact (h1 _).symm
  have hL0 := isView_associatedSphereLink L
  have hM0 := isView_associatedSphereLink M
  obtain ⟨f, hf, hmap⟩ := exists_isotopy_of_levels A S (G.isLinkFamily_move L)
    (G.move_eq_self L h0) (hN.isReparametrization hM0 hK.isReparametrization) fun t ht x => by
      rw [hS t ht, Link.mem_carrier, Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hy
        exact ⟨i, s, rfl⟩
      · rintro ⟨i, s, rfl⟩
        exact ⟨_, Link.apply_mem_carrier L i s, rfl⟩
  refine ⟨f, hf, ?_⟩
  have hΨ : SphereBlind (spaceFunctor A (n := n)) := sphereBlind_spaceFunctor A
  rw [imageHom_eq]
  dsimp only [chartIso]
  refine (diffeoValue_comp_changeView hΨ hg hK.isReparametrization _ _ hM0).trans ?_
  rw [diffeoValue_eq hΨ (forgetsTurns_spaceFunctor A) hg ⟨0, 0, R, L, G.move L 1, M, hL0, hN, hM0⟩,
    Route.value, changeView_self hΨ, hmap, Category.comp_id]
  rfl

/-- **Every link homology of space gives one of the sphere.** -/
theorem nonempty_sphereTheory : Nonempty (SphereTheory A) :=
  ⟨{  space := fun K => (roundObj A K).space
      part := fun K => (roundObj A K).part
      chart := fun L => QuantumSpace.linearEquiv (chartIso A L)
      chart_part' := fun L => QuantumSpace.map_linearEquiv (chartIso A L)
      part_isInternal' := fun K => A.part_isInternal' ⟨K.1, viewLink K⟩
      transport := fun g hg K K' h => QuantumSpace.linearEquiv (imageIso A g hg K K' h)
      transport_refl' := fun hg K hK h x => by
        show (imageHom A _ hg K K hK).1 h x = x
        rw [imageHom_of_eq_id A hg (fun _ => rfl) K hK]
        rfl
      transport_trans' := fun g g' hg hg' hgg' K K' K'' hK hK' hK'' h x => by
        show (imageHom A _ hgg' K K'' hK'').1 h x = _
        rw [← imageHom_trans A hg hg' hgg' hK hK' hK'']
        rfl
      transport_part' := fun g hg K K' h => QuantumSpace.map_linearEquiv (imageIso A g hg K K' h)
      transport_track' := by
        rintro G hG h0 hg ⟨n, L⟩ ⟨m, M⟩ hK S hS h x
        obtain rfl : n = m := hK.components_eq
        obtain ⟨f, hf, e⟩ := imageHom_track A G hG h0 hg L M hK S hS
        show (imageHom A (G 1) hg _ _ hK ≫ (chartIso A ⟨n, M⟩).hom).1 h x = _
        rw [e]
        exact LinearMap.congr_fun (spaceFunctor_map_eq A f hf h) _
      transport_motion' := by
        rintro g hg hp G h0 h1 ⟨n, L⟩ ⟨m, M⟩ hK S hS h x
        obtain rfl : n = m := hK.components_eq
        obtain ⟨f, hf, e⟩ := imageHom_motion A g hg hp G h0 h1 L M hK S hS
        show (imageHom A g hg _ _ hK ≫ (chartIso A ⟨n, M⟩).hom).1 h x = _
        rw [e]
        exact LinearMap.congr_fun (spaceFunctor_map_eq A f hf h) _ }⟩

end Lasagna.GlTwo

end
