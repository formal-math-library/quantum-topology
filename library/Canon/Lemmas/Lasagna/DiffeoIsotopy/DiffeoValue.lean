/-
The morphism of a diffeomorphism of the sphere between views of links.
-/
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.Lasagna.DiffeoIsotopy.ReadingMotion

/-!
# The morphism of a diffeomorphism

A diffeomorphism that preserves orientation and carries one oriented link of the sphere to
another gives a morphism between any views of the two: change the view, read the diffeomorphism
by a motion, change the parameters and change the view again.  It does not depend on the pole
used, and is functorial.

## Main definitions and results

* `Lasagna.Route`, `Lasagna.diffeoValue`, `Lasagna.diffeoValue_eq`;
* `Lasagna.diffeoValue_refl`, `Lasagna.diffeoValue_trans`.
-/

open scoped Manifold ContDiff
open Metric Knot CategoryTheory

noncomputable section

namespace Lasagna

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ} {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {L L' L'' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {a b z c d : EuclideanSpace ℝ (Fin 3)} {M M' M'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The south pole, which is no turned pole. -/
def southPole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨-EuclideanSpace.single 3 1, by simp⟩

theorem apply_three_ne_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ -1 ↔ y ≠ southPole := by
  refine not_congr ⟨fun h => Subtype.ext ?_, fun h => by simp [h, southPole]⟩
  have hn := mem_sphere_zero_iff_norm.1 y.2
  have h2 := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin 4))
  rw [hn, one_pow, Fin.sum_univ_four, h] at h2
  ext i
  fin_cases i <;> simp [southPole]
  · nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)]
  · nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)]
  · nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1)]
  · exact h

/-- A pole off the preimage of the south pole goes to a turned pole. -/
theorem apply_turnedPole_eq {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : PoleOff L S c) (hS : g.symm southPole ∈ S) :
    g (turnedPole c) = turnedPole (poleCoord (g (turnedPole c) : EuclideanSpace ℝ (Fin 4))) :=
  (turnedPole_poleCoord ((apply_three_ne_iff _).2 fun e => h.2 (by
    rw [show turnedPole c = g.symm southPole by rw [← e, g.symm_apply_apply]]
    exact hS))).symm

/-- The image of a link misses the image of a pole off it. -/
theorem PoleOff.mapDiffeo {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : PoleOff L S c) (hgc : g (turnedPole c) = turnedPole d) :
    PoleOff (L.mapDiffeo g) ∅ d :=
  ⟨fun i t e => h.1 i t (g.injective (e.trans hgc.symm :)), Set.notMem_empty _⟩

/-- A pole off a link is off its reparametrisations. -/
theorem PoleOff.of_isReparametrization {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : PoleOff L S c) (hL : L'.IsReparametrization L) : PoleOff L' S c := by
  obtain ⟨σ, θ, hσ⟩ := hL.symm
  exact ⟨fun i t e => h.1 (σ i) (θ i t) (((hσ i).2.2.2 t).symm.trans e), h.2⟩

/-- What is needed to read `g` from a pole between views of `L` and of `L'`. -/
structure Route (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) where
  /-- The parameter of the pole. -/
  pole : EuclideanSpace ℝ (Fin 3)
  /-- The parameter of its image. -/
  imagePole : EuclideanSpace ℝ (Fin 3)
  /-- The motion that reads `g`. -/
  reading : ReadingMotion g pole imagePole
  /-- The view of the link. -/
  link : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n
  /-- The view of the image. -/
  image : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n
  /-- The view of the target. -/
  target : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n
  /-- The first is the view of the link. -/
  isView_link : IsView L pole link
  /-- The second is the view of the image. -/
  isView_image : IsView (L.mapDiffeo g) imagePole image
  /-- The third is the view of the target. -/
  isView_target : IsView L' imagePole target

/-- A route from a given pole. -/
theorem exists_route_from (hL : L'.IsReparametrization (L.mapDiffeo g))
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hc : PoleOff L S c)
    (R : ReadingMotion g c d) : ∃ r : Route g L L', r.pole = c ∧ r.imagePole = d := by
  obtain ⟨N, hN⟩ := exists_view hc
  have hd : PoleOff (L.mapDiffeo g) ∅ d := hc.mapDiffeo R.carries
  obtain ⟨N₁, hN₁⟩ := exists_view hd
  obtain ⟨N₂, hN₂⟩ := exists_view (hd.of_isReparametrization hL)
  exact ⟨⟨c, d, R, N, N₁, N₂, hN, hN₁, hN₂⟩, rfl, rfl⟩

theorem nonempty_route
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hL : L'.IsReparametrization (L.mapDiffeo g)) : Nonempty (Route g L L') := by
  obtain ⟨c, hc⟩ := exists_poleOff L (Set.finite_singleton (g.symm southPole))
  obtain ⟨R⟩ := nonempty_readingMotion hg (apply_turnedPole_eq hc rfl)
  obtain ⟨r, -⟩ := exists_route_from hL hc R
  exact ⟨r⟩

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C)

/-- The value along a route. -/
def Route.value (r : Route g L L') (hL : L'.IsReparametrization (L.mapDiffeo g))
    (hM : IsView L a M) (hM' : IsView L' b M') : Ψ.obj M ⟶ Ψ.obj M' :=
  changeView Ψ hM r.isView_link ≫ r.reading.value Ψ r.isView_link r.isView_image ≫
    Ψ.map (Link.Isotopy.atRest (r.isView_image.isReparametrization r.isView_target hL)) ≫
      changeView Ψ r.isView_target hM'

/-- The morphism of an orientation-preserving diffeomorphism between views. -/
def diffeoValue (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hL : L'.IsReparametrization (L.mapDiffeo g))
    (hM : IsView L a M) (hM' : IsView L' b M') : Ψ.obj M ⟶ Ψ.obj M' :=
  (nonempty_route hg hL).some.value Ψ hL hM hM'

variable {Ψ} (hΨ : SphereBlind Ψ) (hT : ForgetsTurns Ψ)

include hΨ hT

/-- **All routes have one value.** -/
theorem Route.value_eq (r r' : Route g L L') (hL : L'.IsReparametrization (L.mapDiffeo g))
    (hM : IsView L a M) (hM' : IsView L' b M') :
    r.value Ψ hL hM hM' = r'.value Ψ hL hM hM' := by
  have hoff : ∀ s : Route g L L', PoleOff L {g.symm southPole} s.pole := fun s =>
    ⟨s.isView_link.poleOff.1, fun e => by
      have e' : g (turnedPole s.pole) = southPole := by
        rw [Set.mem_singleton_iff.1 e, g.apply_symm_apply]
      exact (apply_three_ne_iff _).1 (turnedPole_apply_three_ne s.imagePole)
        (s.reading.carries.symm.trans e')⟩
  obtain ⟨γ, hγ, hγ0, hγ1, hγoff⟩ :=
    exists_path_poleOff (Set.finite_singleton _) (hoff r) (hoff r')
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    poleCoord (g (turnedPole (γ u)) : EuclideanSpace ℝ (Fin 4))
  have hgu : ∀ u, g (turnedPole (γ u)) = turnedPole (δ u) := fun u =>
    apply_turnedPole_eq (hγoff u) rfl
  have hg' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g x.2 :=
    g.contMDiff.comp contMDiff_snd
  have hδ : ContDiff ℝ ∞ δ := contDiff_of_turnedPole_eq (g := fun _ : ℝ => g) hg' hγ hgu
  obtain ⟨A, hA, va⟩ := exists_view_family (P := ℝ) (U := fun _ => L)
    (fun i => (L.contMDiff i).comp contMDiff_snd) hγ fun u => (hγoff u).1
  obtain ⟨B, hB, vb⟩ := exists_view_family (P := ℝ) (U := fun _ => L.mapDiffeo g)
    (fun i => ((L.mapDiffeo g).contMDiff i).comp contMDiff_snd) hδ
    fun u => ((hγoff u).mapDiffeo (hgu u)).1
  obtain ⟨c₀, d₀, R₀, N, N₁, N₂, hN, hN₁, hN₂⟩ := r
  obtain ⟨c₁, d₁, R₁, K, K₁, K₂, hK, hK₁, hK₂⟩ := r'
  obtain rfl : γ 0 = c₀ := hγ0
  obtain rfl : γ 1 = c₁ := hγ1
  obtain rfl : δ 0 = d₀ := turnedPole_injective ((hgu 0).symm.trans R₀.carries)
  obtain rfl : δ 1 = d₁ := turnedPole_injective ((hgu 1).symm.trans R₁.carries)
  obtain rfl : A 0 = N := (va 0).unique hN
  obtain rfl : A 1 = K := (va 1).unique hK
  obtain rfl : B 0 = N₁ := (vb 0).unique hN₁
  obtain rfl : B 1 = K₁ := (vb 1).unique hK₁
  have sq := ReadingMotion.value_square hT (g := fun _ : ℝ => g) hg' hγ hgu hA hB va vb R₀ R₁
  rw [← changeView_eq hΨ hB hδ (fun u _ => vb u) rfl rfl rfl rfl hN₁ hK₁,
    ← changeView_eq hΨ hA hγ (fun u _ => va u) rfl rfl rfl rfl hN hK] at sq
  simp only [Route.value]
  rw [← changeView_comp hΨ hM hN hK, ← changeView_comp hΨ hN₂ hK₂ hM', Category.assoc,
    ← reassoc_of% sq, reassoc_of% (changeView_comp_atRest hΨ hN₁ hK₁ hN₂ hK₂ hL)]

variable (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)

/-- **The morphism of a diffeomorphism is the value along any route.** -/
theorem diffeoValue_eq (r : Route g L L') (hL : L'.IsReparametrization (L.mapDiffeo g))
    (hM : IsView L a M) (hM' : IsView L' b M') :
    diffeoValue Ψ hg hL hM hM' = r.value Ψ hL hM hM' :=
  Route.value_eq hΨ hT _ r hL hM hM'

omit hg in
/-- **The identity gives the change of parameters and of view.** -/
theorem diffeoValue_refl {N : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞))
    (hL : L'.IsReparametrization (L.mapDiffeo (Diffeomorph.refl (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)))
    (hM : IsView L a M) (hN : IsView L' a N) (hM' : IsView L' b M') :
    diffeoValue Ψ hg hL hM hM' =
      Ψ.map (Link.Isotopy.atRest (hM.isReparametrization hN (mapDiffeo_refl L ▸ hL))) ≫
        changeView Ψ hN hM' := by
  let r : Route (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) L L' :=
    ⟨a, a, ReadingMotion.refl a, M, M, N, hM, by rw [mapDiffeo_refl]; exact hM, hN⟩
  rw [diffeoValue_eq hΨ hT hg r, Route.value, changeView_self hΨ, ReadingMotion.value_refl]
  simp only [r]
  rw [Category.id_comp, Category.id_comp]

/-- **A composite gives the composite.** -/
theorem diffeoValue_trans
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    (hgg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g.trans g'))
    (hL : L'.IsReparametrization (L.mapDiffeo g))
    (hL' : L''.IsReparametrization (L'.mapDiffeo g'))
    (hL'' : L''.IsReparametrization (L.mapDiffeo (g.trans g')))
    (hM : IsView L a M) (hM' : IsView L' b M') (hM'' : IsView L'' z M'') :
    diffeoValue Ψ hg hL hM hM' ≫ diffeoValue Ψ hg' hL' hM' hM'' =
      diffeoValue Ψ hgg' hL'' hM hM'' := by
  obtain ⟨c, hc⟩ := exists_poleOff L (S := {g.symm southPole, (g.trans g').symm southPole})
    ((Set.finite_singleton _).insert _)
  have hgc := apply_turnedPole_eq (g := g) hc (by simp)
  set d := poleCoord (g (turnedPole c) : EuclideanSpace ℝ (Fin 4))
  have hgd : g' (turnedPole d) =
      turnedPole (poleCoord (g' (turnedPole d) : EuclideanSpace ℝ (Fin 4))) := by
    rw [← hgc]
    exact apply_turnedPole_eq (g := g.trans g') hc (by simp)
  obtain ⟨R⟩ := nonempty_readingMotion hg hgc
  obtain ⟨R'⟩ := nonempty_readingMotion hg' hgd
  obtain ⟨N, hN⟩ := exists_view hc
  obtain ⟨N₁, hN₁⟩ := exists_view (hc.mapDiffeo hgc)
  have hd' := (hc.mapDiffeo hgc).of_isReparametrization hL
  obtain ⟨N₂, hN₂⟩ := exists_view hd'
  obtain ⟨K₁, hK₁⟩ := exists_view (hd'.mapDiffeo hgd)
  obtain ⟨K₂, hK₂⟩ := exists_view ((hd'.mapDiffeo hgd).of_isReparametrization hL')
  obtain ⟨K₀, hK₀⟩ := exists_view ((hc.mapDiffeo hgc).mapDiffeo hgd)
  have hK₀' : IsView (L.mapDiffeo (g.trans g'))
      (poleCoord (g' (turnedPole d) : EuclideanSpace ℝ (Fin 4))) K₀ := by
    rw [mapDiffeo_trans]; exact hK₀
  rw [diffeoValue_eq hΨ hT hg ⟨c, d, R, N, N₁, N₂, hN, hN₁, hN₂⟩ hL hM hM',
    diffeoValue_eq hΨ hT hg' ⟨d, _, R', N₂, K₁, K₂, hN₂, hK₁, hK₂⟩ hL' hM' hM'',
    diffeoValue_eq hΨ hT hgg' ⟨c, _, R.trans R', N, K₀, K₂, hN, hK₀', hK₂⟩ hL'' hM hM'']
  have hr : K₁.IsReparametrization K₀ := by
    refine hK₀.isReparametrization hK₁ ?_
    obtain ⟨σ, θ, hσ⟩ := hL
    exact ⟨σ, θ, fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.1, fun t => by
      simp only [Link.mapDiffeo_apply]
      exact congrArg g' ((hσ i).2.2.2 t)⟩⟩
  simp only [Route.value, Category.assoc]
  rw [reassoc_of% (changeView_comp hΨ hN₂ hM' hN₂), changeView_self hΨ, Category.id_comp,
    reassoc_of% (R'.atRest_comp_value hN₁ hK₀ hN₂ hK₁
      (hN₁.isReparametrization hN₂ hL) hr),
    reassoc_of% (Ψ.map_atRest_comp hr (hK₁.isReparametrization hK₂ hL')
      (hK₀'.isReparametrization hK₂ hL'')),
    reassoc_of% (R.value_trans hT R' hN hN₁ hK₀ hK₀')]

omit hT in
/-- A change of the view of the target. -/
theorem diffeoValue_comp_changeView (hL : L'.IsReparametrization (L.mapDiffeo g))
    (hM : IsView L a M) (hM' : IsView L' b M') (hM'' : IsView L' z M'') :
    diffeoValue Ψ hg hL hM hM' ≫ changeView Ψ hM' hM'' = diffeoValue Ψ hg hL hM hM'' := by
  simp only [diffeoValue, Route.value, Category.assoc, changeView_comp hΨ]

omit hT in
/-- A change of the view of the source. -/
theorem changeView_comp_diffeoValue (hL : L'.IsReparametrization (L.mapDiffeo g))
    (hM : IsView L a M) (hN : IsView L z M'') (hM' : IsView L' b M') :
    changeView Ψ hM hN ≫ diffeoValue Ψ hg hL hN hM' = diffeoValue Ψ hg hL hM hM' := by
  simp only [diffeoValue, Route.value, reassoc_of% (changeView_comp hΨ hM hN)]

omit hΨ hT in
/-- Equal diffeomorphisms have one morphism. -/
theorem diffeoValue_congr
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    (e : ∀ x, g x = g' x) (hL : L'.IsReparametrization (L.mapDiffeo g))
    (hL' : L'.IsReparametrization (L.mapDiffeo g')) (hM : IsView L a M) (hM' : IsView L' b M') :
    diffeoValue Ψ hg hL hM hM' = diffeoValue Ψ hg' hL' hM hM' := by
  obtain rfl : g = g' := Diffeomorph.ext e
  rfl

end Lasagna

end
