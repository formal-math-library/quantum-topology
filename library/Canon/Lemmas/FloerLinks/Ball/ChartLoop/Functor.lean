/-
The maps of the tracks of isotopies, as a functor on isotopies.
-/
import Canon.Lemmas.FloerLinks.Ball.LinkMaps
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.LevelHomotopy
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The functor on isotopies

Isotopies that are isotopic relative to their ends have isotopic tracks, so with one map for each
link cobordism the maps of tracks form a functor on isotopies of links of space.

## Main definitions and results

* `FloerLinks.Ball.isotopicB_of_isIsotopic`: isotopic isotopies have isotopic tracks.
* `FloerLinks.Ball.linkFunctor`: the functor.
* `FloerLinks.Ball.isKhRMap_linkFunctor_map`: its value is the map of every track.
-/

open FoamCat Knot CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

variable {n n₀ n₁ : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀} {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Isotopies that are isotopic relative to their ends have isotopic tracks. -/
theorem isotopicB_of_isIsotopic {f g : Link.Isotopy L L'} (h : f.IsIsotopic g)
    {S T : LinkCobordism K K'} (hS : S.IsTrackOf f) (hT : T.IsTrackOf g) : S.IsotopicB T := by
  obtain ⟨F, rfl, rfl, hF⟩ := h
  obtain ⟨ε₀, hε₀, h₀⟩ := (F 0).start'
  obtain ⟨ε₁, hε₁, h₁⟩ := (F 0).finish'
  obtain ⟨ε₂, hε₂, h₂⟩ := (F 1).start'
  obtain ⟨ε₃, hε₃, h₃⟩ := (F 1).finish'
  obtain ⟨ε, hε, hle₀, hle₁, hle₂, hle₃, hle⟩ :
      ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ 1 / 2 :=
    ⟨min (min ε₀ ε₁) (min (min ε₂ ε₃) (1 / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨θ, hθ, hθ0, hθ1, hθf⟩ := exists_timeStop hε hle
  have e₀ : ∀ t, (F 0).toFun (θ t) = (F 0).toFun t :=
    hθf _ L _ (fun t ht => h₀ t (by linarith)) fun t ht => h₁ t (by linarith)
  have e₁ : ∀ t, (F 1).toFun (θ t) = (F 1).toFun t :=
    hθf _ L _ (fun t ht => h₂ t (by linarith)) fun t ht => h₃ t (by linarith)
  let β : ℝ → ℝ := fun t => Real.smoothTransition ((t - (1 - ε / 3)) / (ε / 6))
  have hβ0 : ∀ t ≤ 1 - ε / 3, β t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hβ1 : ∀ t, 1 - ε / 6 ≤ t → β t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by positivity)]; linarith)
  let u : ℝ × ℝ → ℝ := fun p => Real.smoothTransition p.1 * (1 - β p.2)
  have hu : ContDiff ℝ ∞ u := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_snd.sub contDiff_const).div_const _)))
  refine LinkCobordism.isotopicB_of_homotopic_levels S T
    (H := fun r t => (F (u (r, t))).toFun (θ t)) (fun i => ?_) (ε := ε / 6) (by linarith) ?_ 0 1
    (fun t x => ?_) (fun t x => ?_) fun t ht i => ?_
  · exact ((hF i).comp ((hu.comp contDiff_fst).contMDiff.prodMk
      ((hθ.comp (contDiff_snd.comp contDiff_fst)).contMDiff.prodMk
        contDiff_snd.contMDiff))).contDiff
  · rintro r r' t (ht | ht)
    · obtain ⟨η, hη, hr⟩ := (F (u (r, t))).start'
      obtain ⟨η', hη', hr'⟩ := (F (u (r', t))).start'
      simp only [hθ0 t (by linarith)]
      rw [hr 0 hη, hr' 0 hη']
    · simp [u, hβ1 t (by linarith)]
  · rw [hS.2, show u (0, t) = 0 by simp [u], e₀]
  · rw [hT.2]
    rcases le_or_gt t (1 - ε / 3) with ht | ht
    · rw [show u (1, t) = 1 by simp [u, hβ0 t ht, Real.smoothTransition.one], e₁]
    · rw [hθ1 t ht.le, h₃ t (by linarith), Link.Isotopy.carrier_toFun_one,
        Link.Isotopy.carrier_toFun_one]
  · obtain ⟨e, he⟩ := hS.1
    refine ⟨e i, fun s => ?_⟩
    obtain ⟨η, hη, hr⟩ := (F (u (0, t))).start'
    simp only [hθ0 t (by linarith)]
    rw [hr 0 hη, he]

variable {N : ℕ} {k : Type} [CommRing k]

/-- The maps of tracks, as a functor on isotopies of links of space. -/
def linkFunctor (hM : HasLinkMaps N k) (n : ℕ) :
    Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n (ModuleCat.{0} k) where
  obj L := ModuleCat.of k (LinkKhR N k L)
  map f := ModuleCat.ofHom (hM.existsUnique (f.track (Equiv.refl _) fun _ _ => rfl)).choose
  map_eq {_ _ f g} h := congrArg ModuleCat.ofHom
    ((hM.existsUnique _).choose_spec.2 _ (hM.isotopic
      (isotopicB_of_isIsotopic h (f.isTrackOf_track _ _) (g.isTrackOf_track _ _))
      (hM.existsUnique _).choose_spec.1))
  map_refl L := congrArg ModuleCat.ofHom
    ((hM.existsUnique _).choose_spec.2 _ (hM.isotopic
      (isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self _)
        (Lasagna.GlTwo.isTrackOf_cylinder L) (Link.Isotopy.isTrackOf_track _ _ _))
      (hM.cylinder L))).symm
  map_trans f g := congrArg ModuleCat.ofHom
    ((hM.existsUnique _).choose_spec.2 _ (hM.isotopic
      (isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self _)
        (Lasagna.GlTwo.isTrackOf_stack (f.isTrackOf_track _ _) (g.isTrackOf_track _ _))
        (Link.Isotopy.isTrackOf_track _ _ _))
      (hM.stack (hM.existsUnique _).choose_spec.1 (hM.existsUnique _).choose_spec.1))).symm

/-- The value of an isotopy is the map of each of its tracks. -/
theorem isKhRMap_linkFunctor_map (hM : HasLinkMaps N k) (f : Link.Isotopy L L')
    {S : LinkCobordism L L'} (hS : S.IsTrackOf f) :
    IsKhRMap N k S ((linkFunctor hM n).map f).hom :=
  hM.isotopic
    (isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self _) (f.isTrackOf_track _ _) hS)
    (hM.existsUnique _).choose_spec.1

end FloerLinks.Ball

end
