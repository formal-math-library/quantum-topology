/-
The lasagna machine over a commutative ring: sphere theory existence (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.SphereTheoryExistence
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SpaceFunctor
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SphereTheory

/-!
# Over a commutative ring: sphere theory existence

The statements of
`Canon.Lemmas.Lasagna.GlTwo.SphereTheoryExistence`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `QuantumSpace.linearEquiv`: two morphisms inverse to one another give a linear equivalence in
  every degree.
* `roundObj`: the homology of a link of the sphere: that of its view.
* `imageHom`: the morphism of a diffeomorphism.
* `imageIso`: the isomorphism of a diffeomorphism.
-/

open scoped Manifold ContDiff
open Metric Knot CategoryTheory

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {k : Type} [CommRing k]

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

end KhovanovStudies.RingMachine

end
