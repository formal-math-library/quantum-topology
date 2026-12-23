/-
The base of a piece of a graph manifold without maps to the circle.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertProjective.Base
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.Port.Manifold.Surface.Smoothable
import Canon.Lemmas.Surface.ClosedClassification
import Canon.Lemmas.Surface.Homogeneous

/-!
# The base of a piece

A closed surface on which every map to the circle has a logarithm is a sphere or a projective
plane.  This applies to the image of a space with the same property under a map with connected
fibres, since a logarithm is constant on the fibres.

## Main result

* `FurtherProofs.GraphManifold.exists_band_of_forall_log`.
-/

open Topology Metric Set Function

noncomputable section

namespace FurtherProofs.GraphManifold

/-- Logarithms descend along maps with connected fibres. -/
theorem forall_log_of_isPreconnected_fibres {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace X] [T2Space X] {q : Y → X} (hq : Continuous q) (hqs : Surjective q)
    (hconn : ∀ x, IsPreconnected (q ⁻¹' {x}))
    (hlog : ∀ Θ : C(Y, Circle), ∃ f : C(Y, ℝ), ∀ y, Circle.exp (f y) = Θ y) (Θ : C(X, Circle)) :
    ∃ f : C(X, ℝ), ∀ x, Circle.exp (f x) = Θ x := by
  obtain ⟨f, hf⟩ := hlog (Θ.comp ⟨q, hq⟩)
  have hquot : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
  have hfac : FactorsThrough f q := fun y z hyz =>
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (hconn (q z)) f.continuous.continuousOn
      (g₂ := fun _ => f z) continuousOn_const (fun w hw => by
        have : q w = q z := hw
        simp [hf, this]) (show z ∈ q ⁻¹' {q z} from rfl) rfl hyz
  refine ⟨⟨fun x => f (surjInv hqs x), hquot.continuous_iff.2 ?_⟩, fun x => ?_⟩
  · refine f.continuous.congr fun y => hfac (surjInv_eq hqs _).symm
  · simp [hf, surjInv_eq]

/-- A map to the circle with a logarithm kills all loops. -/
theorem fundamentalGroup_map_eq_one_of_log {X : Type*} [TopologicalSpace X] {Θ : C(X, Circle)}
    {f : C(X, ℝ)} (hf : ∀ x, Circle.exp (f x) = Θ x) {x : X} (γ : FundamentalGroup X x) :
    Circle.fundamentalGroupEquiv (Θ x) (FundamentalGroup.map Θ x γ) = 1 := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map Θ.continuous)
    (f.comp ⟨p, p.continuous⟩) (fun t => hf (p t)) 0).2 (by simp)

/-- **The base of a piece.**  A closed surface that is the image, by a map with connected fibres, of
a compact space whose maps to the circle have logarithms is a sphere or a projective plane: a disc,
which contains a given finite set, and a Möbius band. -/
theorem exists_band_of_forall_log {Y X : Type} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X] {q : Y → X}
    (hq : Continuous q) (hqs : Surjective q) (hconn : ∀ x, IsPreconnected (q ⁻¹' {x}))
    (hlog : ∀ Θ : C(Y, Circle), ∃ f : C(Y, ℝ), ∀ y, Circle.exp (f y) = Θ y) {F : Set X}
    (hF : F.Finite) :
    Nonempty (X ≃ₜ OnePoint ℂ) ∨ ∃ (e : ℂ → X) (w : Circle × ℝ → X), IsOpenEmbedding e ∧
      F ⊆ e '' ball 0 1 ∧ Continuous w ∧ (∀ u t, w (-u, -t) = w (u, t)) ∧
      (∀ x y : Circle × ℝ, |x.2| ≤ 1 → |y.2| ≤ 1 → w x = w y → y = x ∨ y = (-x.1, -x.2)) ∧
      w '' {x | |x.2| ≤ 1} = (e '' ball 0 1)ᶜ ∧ ∀ u : Circle, w (u, 1) = e u := by
  have : CompactSpace X := hqs.compactSpace hq
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hplane (x : X) : Surface.IsPlanarAt x :=
    ⟨(chartAt ℂ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph, by simp⟩
  obtain ⟨cs, hcs⟩ := Port.exists_chartedSpace_isManifold_of_surface
    (eq_univ_of_forall (s := Port.manifoldInterior 2 X) hplane)
  rcases Surface.sphere_or_projectivePlane_or_exists_hom (S := X) with ⟨⟨e⟩⟩ | ⟨p, hp, hpp⟩ | h
  · exact .inl ⟨e.trans (onePointEquivSphereOfFinrankEq (by simp)).symm⟩
  · let P : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X) := ⟨p, hp.continuous⟩
    let Q : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Canon.RealProjectivePlane) :=
      ⟨_, Canon.RealProjectivePlane.continuous_mk⟩
    have hQ : IsQuotientMap Q := Canon.RealProjectivePlane.isOpenMap_mk.isQuotientMap Q.continuous
      Canon.RealProjectivePlane.surjective_mk
    have hker : Setoid.ker Q = Setoid.ker P := Setoid.ext fun v w =>
      Canon.RealProjectivePlane.mk_eq_mk_iff.trans (hpp v w).symm
    let g : X ≃ₜ Canon.RealProjectivePlane :=
      (IsQuotientMap.homeomorph (f := P) hp).symm.trans (hker ▸ hQ.homeomorph)
    -- the finite set is moved into the disc
    have := hF.to_subtype
    have : Infinite (ball (0 : ℂ) 1) :=
      (infinite_of_mem_nhds 0 (ball_mem_nhds 0 one_pos)).to_subtype
    let i : F ↪ ball (0 : ℂ) 1 := (Finite.equivFin F).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding _))
    obtain ⟨h, hh⟩ := Surface.exists_homeomorph_map_family hplane F Subtype.val
      (fun x => g.symm (Manifold3.projectiveDisc (i x))) Subtype.val_injective
      (g.symm.injective.comp (Manifold3.isOpenEmbedding_projectiveDisc.injective.comp
        (Subtype.val_injective.comp i.injective)))
    let k := h.trans g
    obtain ⟨w, hw, hneg, hinj, -, hcov, hrim, hcirc⟩ := Manifold3.exists_projective_band one_pos
    have hcirc' (u : Circle) : w (u, 1) = Manifold3.projectiveDisc u := by
      simpa using (hcirc u).symm
    have himg : w '' {x | |x.2| ≤ 1} = (Manifold3.projectiveDisc '' ball 0 1)ᶜ := by
      refine Subset.antisymm ?_ fun b hb => ?_
      · rintro _ ⟨x, hx, rfl⟩ ⟨v, hv, hvx⟩
        rw [mem_ball_zero_iff] at hv
        exact hv.ne (hrim x v hx hv.le hvx.symm).2
      · obtain ⟨x, hx, rfl⟩ | ⟨v, hv, rfl⟩ := hcov b
        · exact ⟨x, hx, rfl⟩
        · have hv1 : ‖v‖ = 1 := hv.antisymm (not_lt.1 fun h => hb ⟨v, by simpa using h, rfl⟩)
          exact ⟨(⟨v, mem_sphere_zero_iff_norm.2 hv1⟩, 1), by simp, hcirc' _⟩
    refine .inr ⟨k.symm ∘ Manifold3.projectiveDisc, k.symm ∘ w,
      k.symm.isOpenEmbedding.comp Manifold3.isOpenEmbedding_projectiveDisc,
      fun x hx => ⟨i ⟨x, hx⟩, (i ⟨x, hx⟩).2, k.symm_apply_eq.2 ?_⟩, k.symm.continuous.comp hw,
      fun u t => congrArg k.symm (hneg u t),
      fun x y hx hy hxy => hinj x y hx hy (k.symm.injective hxy), ?_,
      fun u => congrArg k.symm (hcirc' u)⟩
    · exact ((congrArg g (hh ⟨x, hx⟩)).trans (g.apply_symm_apply _)).symm
    · rw [image_comp, himg, image_comp, image_compl_eq k.symm.bijective]
  · obtain ⟨x⟩ : Nonempty X := inferInstance
    obtain ⟨χ, hχ⟩ := h x
    obtain ⟨Θ, hΘ⟩ := Circle.exists_fundamentalGroupEquiv_map_eq
      (ChartedSpace.semilocallySimplyConnected ℂ X) χ
    obtain ⟨f, hf⟩ := forall_log_of_isPreconnected_fibres hq hqs hconn hlog Θ
    exact (hχ (MonoidHom.ext fun γ =>
      (hΘ γ).symm.trans (fundamentalGroup_map_eq_one_of_log hf γ))).elim

end FurtherProofs.GraphManifold

end
