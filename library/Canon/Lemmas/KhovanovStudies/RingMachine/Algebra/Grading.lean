/-
The lasagna machine over a commutative ring: grading (gradings and the lasagna algebra).
-/
import Canon.Lemmas.FloerLinks.Algebra.Grading
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SphereTheoryExistence

/-!
# Over a commutative ring: grading

The statements of
`Canon.Lemmas.FloerLinks.Algebra.Grading`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `Grading`: a grading of a link homology of space which cobordisms move by `σ χ`.
* `Grading.Keeps`: a morphism between views of links keeps the grading.
* `Grading.sphereTheory`: the homology of the sphere made of chosen views, as a structure.
* `Grading.spherePart`: the part of a quantum degree of the homology of a link of the sphere.
-/

open scoped Manifold ContDiff
open Metric Knot CategoryTheory Lasagna Lasagna.GlTwo

noncomputable section

open FloerLinks

namespace KhovanovStudies.RingMachine

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A grading of a link homology of space which cobordisms move by `σ χ`. -/
structure Grading {k : Type} [CommRing k] (A : SpaceTheory k) (σ : ℤ) where
  /-- The part of a quantum degree. -/
  part : ∀ L h, ℤ → Submodule k (A.space L h)
  /-- The parts give the whole. -/
  part_isInternal' : ∀ L h, DirectSum.IsInternal (part L h)
  /-- A cobordism moves the degree by `σ χ`. -/
  map_part' : ∀ {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) h j,
    (part L h j).map (A.map S h) ≤
      part M h (j + σ * AlgebraicTopology.eulerCharacteristic S.surface)

namespace Grading

open FloerLinks.Grading

variable {k : Type} [CommRing k] {A : SpaceTheory k} {σ : ℤ} (G : Grading A σ) {n : ℕ}
  {M M' M'' : Link (𝓡 3) R3 n}

/-- A morphism between views of links keeps the grading. -/
def Keeps (f : (spaceFunctor A).obj M ⟶ (spaceFunctor A).obj M') : Prop :=
  ∀ h j, (G.part ⟨n, M⟩ h j).map (f.1 h) ≤ G.part ⟨n, M'⟩ h j

theorem keeps_comp {f : (spaceFunctor A).obj M ⟶ (spaceFunctor A).obj M'}
    {g : (spaceFunctor A).obj M' ⟶ (spaceFunctor A).obj M''} (hf : G.Keeps f) (hg : G.Keeps g) :
    G.Keeps (f ≫ g) := fun h j =>
  (Submodule.map_comp _ _ _).le.trans ((Submodule.map_mono (hf h j)).trans (hg h j))

theorem keeps_map (f : M.Isotopy M') : G.Keeps ((spaceFunctor A).map f) := fun h j => by
  have := G.map_part' (isotopyTrack f) h j
  rwa [eulerCharacteristic_track (isTrackOf_isotopyTrack f), mul_zero, add_zero] at this

theorem keeps_segTo {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : P → Link (𝓡 3) R3 n} (hQ : Link.IsLinkFamily Q) (a b : P) (ha : Q a = M) (hb : Q b = M') :
    G.Keeps ((spaceFunctor A).segTo hQ a b ha hb) := by
  rw [Link.IsotopyFunctor.segTo_eq_map]
  exact G.keeps_map _

theorem keeps_changeView {L : Link (𝓡 3) S3 n} {c c' : R3} (h : IsView L c M)
    (h' : IsView L c' M') : G.Keeps (changeView (spaceFunctor A) h h') :=
  G.keeps_segTo _ _ _ _ _

theorem keeps_diffeoValue {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {L L' : Link (𝓡 3) S3 n} (hL : L'.IsReparametrization (L.mapDiffeo g)) {a b : R3}
    (hM : IsView L a M) (hM' : IsView L' b M') :
    G.Keeps (diffeoValue (spaceFunctor A) hg hL hM hM') :=
  G.keeps_comp (G.keeps_changeView _ _) (G.keeps_comp (G.keeps_segTo _ _ _ _ _)
    (G.keeps_comp (G.keeps_map _) (G.keeps_changeView _ _)))

variable (A) in
/-- The homology of the sphere made of chosen views, as a structure. -/
def sphereTheory : SphereTheory A where
  space K := (roundObj A K).space
  part K := (roundObj A K).part
  chart L := QuantumSpace.linearEquiv (chartIso A L)
  chart_part' L := QuantumSpace.map_linearEquiv (chartIso A L)
  part_isInternal' K := A.part_isInternal' ⟨K.1, viewLink K⟩
  transport g hg K K' h := QuantumSpace.linearEquiv (imageIso A g hg K K' h)
  transport_refl' hg K hK h x := by
    show (imageHom A _ hg K K hK).1 h x = x
    rw [imageHom_of_eq_id A hg (fun _ => rfl) K hK]
    rfl
  transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' h x := by
    show (imageHom A _ hgg' K K'' hK'').1 h x = _
    rw [← imageHom_trans A hg hg' hgg' hK hK' hK'']
    rfl
  transport_part' g hg K K' h := QuantumSpace.map_linearEquiv (imageIso A g hg K K' h)
  transport_track' := by
    rintro F hF h0 hg ⟨n, L⟩ ⟨m, M⟩ hK S hS h x
    obtain rfl : n = m := hK.components_eq
    obtain ⟨f, hf, e⟩ := imageHom_track A F hF h0 hg L M hK S hS
    show (imageHom A (F 1) hg _ _ hK ≫ (chartIso A ⟨n, M⟩).hom).1 h x = _
    rw [e]
    exact LinearMap.congr_fun (spaceFunctor_map_eq A f hf h) _
  transport_motion' := by
    rintro g hg hp F h0 h1 ⟨n, L⟩ ⟨m, M⟩ hK S hS h x
    obtain rfl : n = m := hK.components_eq
    obtain ⟨f, hf, e⟩ := imageHom_motion A g hg hp F h0 h1 L M hK S hS
    show (imageHom A g hg _ _ hK ≫ (chartIso A ⟨n, M⟩).hom).1 h x = _
    rw [e]
    exact LinearMap.congr_fun (spaceFunctor_map_eq A f hf h) _

/-- The part of a quantum degree of the homology of a link of the sphere. -/
def spherePart (K : RoundLink) (h j : ℤ) : Submodule k ((sphereTheory A).space K h) :=
  G.part ⟨K.1, viewLink K⟩ h j

theorem map_eq_of_keeps {X Y : QuantumSpace k} (e : X ≅ Y) {p : ∀ h, ℤ → Submodule k (X.space h)}
    {q : ∀ h, ℤ → Submodule k (Y.space h)} (h₁ : ∀ h j, (p h j).map (e.hom.1 h) ≤ q h j)
    (h₂ : ∀ h j, (q h j).map (e.inv.1 h) ≤ p h j) (h j : ℤ) :
    (p h j).map (QuantumSpace.linearEquiv e h).toLinearMap = q h j :=
  le_antisymm (h₁ h j) fun y hy => ⟨e.inv.1 h y, h₂ h j ⟨y, hy, rfl⟩,
    (QuantumSpace.linearEquiv e h).apply_symm_apply y⟩

theorem imageHom_part_le (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) :
    ∀ (K K' : RoundLink) (hK : RoundLink.IsImage g K K') (h j : ℤ),
      (G.spherePart K h j).map ((imageHom A g hg K K' hK).1 h) ≤ G.spherePart K' h j := by
  rintro ⟨n, L⟩ ⟨n', L'⟩ hK
  obtain rfl : n = n' := hK.components_eq
  exact G.keeps_diffeoValue hg hK.isReparametrization _ _

/-- **Diffeomorphisms keep the grading.** -/
theorem spherePart_transport (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (K K' : RoundLink) (hK : RoundLink.IsImage g K K') (h j : ℤ) :
    (G.spherePart K h j).map ((sphereTheory A).transport g hg K K' hK h).toLinearMap =
      G.spherePart K' h j :=
  map_eq_of_keeps (imageIso A g hg K K' hK) (G.imageHom_part_le g hg K K' hK)
    (G.imageHom_part_le g.symm hg.diffeomorph_symm K' K hK.symm) h j

/-- **The charts keep the grading.** -/
theorem spherePart_chart (L : SpaceLink) (h j : ℤ) :
    (G.spherePart ⟨L.1, L.2.associatedSphereLink⟩ h j).map
      ((sphereTheory A).chart L h).toLinearMap = G.part L h j :=
  map_eq_of_keeps (chartIso A L) (p := G.spherePart ⟨L.1, L.2.associatedSphereLink⟩)
    (q := G.part L) (G.keeps_changeView (isView_viewLink ⟨L.1, L.2.associatedSphereLink⟩)
      (isView_associatedSphereLink L.2))
    (G.keeps_changeView (isView_associatedSphereLink L.2)
      (isView_viewLink ⟨L.1, L.2.associatedSphereLink⟩)) h j

theorem spherePart_isInternal (K : RoundLink) (h : ℤ) :
    DirectSum.IsInternal (G.spherePart K h) :=
  G.part_isInternal' ⟨K.1, viewLink K⟩ h

end Grading

end KhovanovStudies.RingMachine

end
