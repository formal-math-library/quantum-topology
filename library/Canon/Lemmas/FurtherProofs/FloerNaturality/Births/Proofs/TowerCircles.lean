/-
The circles of a tower of handles on the last surface.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutCocycles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedCurves

/-!
# The circles of a tower

The circles of the handles of a tower, moved off the new points of the later ones, are a system of
circles of the last surface. The births of the tower are along these circles, and a local cocycle
extends over the tower if and only if it has a potential on each of them.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.IsCircleSystem.exists_isTrivial`: circles are moved
  off finitely many points;
* `FurtherProofs.FloerNaturality.Cut.exists_after_eq`: the system before surgery.
-/

noncomputable section

open CategoryTheory Set Function Canon
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F : BasedSurface} {c : Set (Set F)}

/-- A system of circles is moved off finitely many points by an isotopy off the basepoint. -/
theorem BasedSurface.IsCircleSystem.exists_isTrivial (hc : F.IsCircleSystem c) {Z : Set F}
    (hZ : Z.Finite) (hw : F.point ∉ Z) :
    ∃ g : Diffeo F F, g.IsTrivial ∧ ∀ z ∈ Z, ∀ S ∈ c, z ∉ g '' S := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨.refl F, .id _, by simp⟩
  | @insert z Z hz hZ ih =>
    obtain ⟨g, hg, hgZ⟩ := ih fun h => hw (.inr h)
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
    have hO : (insert F.point Z)ᶜ ∈ 𝓝 z := (hZ.insert _).isClosed.isOpen_compl.mem_nhds fun h =>
      h.elim (fun h => hw (.inl h.symm)) hz
    obtain ⟨U, hUO, hU, hzU, hUc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this z _ hO
    have hc' := hc.image g
    obtain ⟨y, hyU, hy⟩ := (dense_compl hc'.finite.countable (P := ∅) countable_empty
      hc'.exists_curve).inter_open_nonempty U hU ⟨z, hzU⟩
    obtain ⟨f, hf, hfy⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hU hUc.isPreconnected hyU hzU
    obtain ⟨k, rfl, hk⟩ := exists_diffeo_of_isIsotopicToIdIn hf fun h => hUO h (.inl rfl)
    refine ⟨g.trans k, hk.comp hg, ?_⟩
    rintro z' (rfl | hz') S hS ⟨x, hx, hxz⟩
    · have h1 : y = g x := k.toDiffeomorph.injective (hfy.trans hxz.symm)
      exact hy (.inl ⟨_, mem_image_of_mem _ hS, h1 ▸ mem_image_of_mem _ hx⟩)
    · have h1 : k z' = z' := hf.apply_of_notMem fun h => hUO h (.inr hz')
      exact hgZ z' hz' S hS ⟨x, hx, k.toDiffeomorph.injective (hxz.trans h1.symm)⟩

/-- **A system of circles before surgery** that gives a system off the new points. -/
theorem Cut.exists_after_eq (K : Cut F) {c' : Set (Set K.base)} (hc' : K.base.IsCircleSystem c')
    (h : ∀ z ∈ K.cap.centres, ∀ S ∈ c', z ∉ S) :
    ∃ c, F.IsCircleSystem c ∧ K.curve.range ∈ c ∧ K.after c = c' := by
  have hoff : ∀ S ∈ c', S ⊆ K.cap.centresᶜ := fun S hS y hy hy' => h y hy' S hS hy
  have hmem : ∀ S ∈ c', ∀ x ∈ K.cap.invFun '' S, x ∉ K.curve.range ∧ K.cap.toFun x ∈ S := by
    rintro S hS _ ⟨y, hy, rfl⟩
    have hy' : y ∉ K.cap.centres := hoff S hS hy
    exact ⟨K.cap.mapsTo_invFun hy', (K.cap.rightInvOn hy').symm ▸ hy⟩
  have himage : ∀ S ∈ c', K.cap.toFun '' (K.cap.invFun '' S) = S := fun S hS =>
    (image_image _ _ _).trans ((image_congr fun y hy => K.cap.rightInvOn (hoff S hS hy)).trans
      (image_id' _))
  have hne : ∀ S ∈ c', K.cap.invFun '' S ≠ K.curve.range := fun S hS h => by
    obtain ⟨γ, rfl⟩ := hc'.exists_curve S hS
    exact (hmem _ hS _ (mem_image_of_mem _ ⟨0, rfl⟩)).1 (h ▸ mem_image_of_mem _ ⟨0, rfl⟩)
  refine ⟨insert K.curve.range ((K.cap.invFun '' ·) '' c'), ⟨(hc'.finite.image _).insert _, ?_, ?_,
    ?_, ?_⟩, .inl rfl, ?_⟩
  · rintro _ (rfl | ⟨S, hS, rfl⟩)
    · exact ⟨K.curve, rfl⟩
    · obtain ⟨δ, rfl⟩ := hc'.exists_curve S hS
      obtain ⟨ε, hε, hεt⟩ := exists_curve_invFun K.cap δ (disjoint_right.2 fun _ h => hoff _ hS h)
      exact ⟨ε, (congrArg range (funext fun t => ((congrArg K.cap.invFun (hεt t)).trans
        (K.cap.leftInvOn (disjoint_left.1 hε ⟨t, rfl⟩))).symm)).trans
          (range_comp K.cap.invFun δ.toFun)⟩
  · have h1 : ∀ S ∈ c', Disjoint K.curve.range (K.cap.invFun '' S) := fun S hS =>
      disjoint_left.2 fun x hx hx' => (hmem S hS x hx').1 hx
    rintro _ (rfl | ⟨S, hS, rfl⟩) _ (rfl | ⟨S', hS', rfl⟩) hSS
    · exact absurd rfl hSS
    · exact h1 S' hS'
    · exact (h1 S hS).symm
    · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (hc'.disjoint hS hS' fun h =>
        hSS (congrArg _ h)) (hmem S hS x hx).2 (hmem S' hS' x hx').2
  · rintro _ (rfl | ⟨S, hS, rfl⟩) hw
    · exact K.notMem hw
    · exact hc'.notMem S hS (hmem S hS _ hw).2
  · have h1 : (⋃₀ insert K.curve.range ((K.cap.invFun '' ·) '' c'))ᶜ =
        K.cap.invFun '' ((⋃₀ c')ᶜ \ K.cap.centres) := by
      ext x
      constructor
      · intro hx
        have hxK : x ∉ K.curve.range := fun h => hx ⟨_, .inl rfl, h⟩
        refine ⟨K.cap.toFun x, ⟨?_, K.cap.mapsTo_toFun hxK⟩, K.cap.leftInvOn hxK⟩
        rintro ⟨S, hS, hxS⟩
        exact hx ⟨_, .inr ⟨S, hS, rfl⟩, K.cap.toFun x, hxS, K.cap.leftInvOn hxK⟩
      · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩ ⟨_, rfl | ⟨S, hS, rfl⟩, hyS⟩
        · exact K.cap.mapsTo_invFun hyc hyS
        · have h2 := (hmem S hS _ hyS).2
          rw [K.cap.rightInvOn hyc] at h2
          exact hy ⟨S, hS, h2⟩
    have hO : IsOpen (⋃₀ c')ᶜ := by
      rw [sUnion_eq_biUnion, isOpen_compl_iff]
      exact hc'.finite.isClosed_biUnion fun S hS => hc'.isClosed hS
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have h2 : IsConnected ((⋃₀ c')ᶜ \ K.cap.centres) :=
      ⟨⟨K.base.point, fun ⟨S, hS, h⟩ => hc'.notMem S hS h, K.cap.mapsTo_toFun K.notMem⟩,
        Manifold.isPreconnected_diff_finite (I := 𝓡 2) hrank hO hc'.isConnected.isPreconnected
          (fun _ _ => BoundarylessManifold.isInteriorPoint)
            SimpleClosedCurve.CutAndCap.finite_centres⟩
    rw [h1]
    exact h2.image _ (K.cap.contMDiffOn_invFun.continuousOn.mono fun y hy => hy.2)
  · have h1 : insert K.curve.range ((K.cap.invFun '' ·) '' c') \ {K.curve.range} =
        (K.cap.invFun '' ·) '' c' := by
      refine insert_sdiff_self_of_notMem ?_
      rintro ⟨S, hS, h⟩
      exact hne S hS h
    exact (congrArg ((K.cap.toFun '' ·) '' ·) h1).trans ((image_image _ _ _).trans
      ((image_congr himage).trans (image_id' _)))

open FloerAnalysis

namespace BendTheory

variable {C : Type u} [Category.{v} C] (T : BendTheory C) {G H : Type*} [Group G] [Group H]
  {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H}

/-- **The circles of a tower**: its births are along them, and a local cocycle off the basepoint
extends over the tower if and only if it has a potential on each of them. -/
theorem exists_isAlong (P : T.Pair F₀) (t : Tower F₀ F) : ∀ {ρ : FundamentalGroup F F.point →* G},
    t.IsOver ι κ ρ → ∃ c, F.IsCircleSystem c ∧
      Arrow.IsAlong ι κ P ρ c ⟨T.towerSum t P, T.towerBirth t P⟩ ∧
        ∀ {G' : Type} [Group G'] {φ : F → F → G'}, F.IsCocycle φ →
          (t.Extends φ ↔ ∀ S ∈ c, Killed φ S) := by
  induction t with
  | refl =>
    rintro ρ (rfl : ρ = ι)
    refine ⟨∅, ⟨finite_empty, by simp, by simp, by simp, ?_⟩, ?_, fun _ => ?_⟩
    · rw [sUnion_empty, compl_empty]
      exact isConnected_univ
    · have h1 := Arrow.IsAlong.move (T := T) (P := P) (κ := κ) (ι := ρ) (Diffeo.refl F₀) (ρ := ρ)
        (by rw [Diffeo.loops_refl, MonoidHom.comp_id])
      rwa [Arrow.move_of_isTrivial (show (Diffeo.refl F₀).IsTrivial from .id _)] at h1
    · simp [Tower.Extends]
  | @move F F' g t ih =>
    intro ρ h
    obtain ⟨c, hc, hx, hφ⟩ := ih h
    refine ⟨_, hc.image g, hx.map hc g rfl, fun {G'} _ φ hψ => ?_⟩
    have h1 : F.IsCocycle fun x y => φ (g x) (g y) := isLocalCocycle_comap hψ
      (g := fun x : ({F.point}ᶜ : Set F) => (⟨g x, fun h => x.2 (g.toDiffeomorph.injective
        (h.trans g.map_point.symm))⟩ : ({F'.point}ᶜ : Set F')))
          ((g.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _)
    refine (hφ h1).trans ⟨?_, fun h S hS => (h _ (mem_image_of_mem _ hS)).comap
      g.toDiffeomorph.continuous⟩
    rintro h _ ⟨S, hS, rfl⟩
    exact (h S hS).map_homeomorph g.toDiffeomorph.toHomeomorph
  | @handle F K e t ih =>
    rintro ρ ⟨ρ', h, hρ, he⟩
    obtain ⟨c', hc', hx, hφ⟩ := ih h
    obtain ⟨g, hg, hgc⟩ := hc'.exists_isTrivial
      (SimpleClosedCurve.CutAndCap.finite_centres (c := K.cap)) (K.cap.mapsTo_toFun K.notMem)
    obtain ⟨c, hc, hK, hcc⟩ := K.exists_after_eq (hc'.image g) (by
      rintro z hz _ ⟨S, hS, rfl⟩
      exact hgc z hz S hS)
    have h1 := hx.map hc' g (ρ₂ := ρ') (by rw [Diffeo.loops_of_isTrivial hg, MonoidHom.comp_id])
    rw [Arrow.move_of_isTrivial hg, ← hcc] at h1
    refine ⟨c, hc, .handle K e hK hρ he h1, fun {G'} _ φ hψ => ?_⟩
    have h2 : ∀ φ' : K.base → K.base → G', K.base.IsCocycle φ' →
        (t.Extends φ' ↔ ∀ S ∈ K.after c, Killed φ' S) := fun φ' hφ' => by
      rw [hφ hφ', hcc, forall_mem_image]
      exact forall₂_congr fun S hS => (hφ'.killed_image_iff hg (hc'.notMem S hS)).symm
    rw [← Cut.exists_cocycle_iff hc hK hψ]
    exact exists₂_congr fun φ' u => and_congr_right fun h => and_congr_right fun _ => h2 φ' h

end BendTheory

end FurtherProofs.FloerNaturality

end
