/-
A homeomorphism of the torus that keeps the class of the meridian extends over the solid torus.
-/
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.HandlebodyCurves
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Topology.UnitInterval

/-!
# Extending a homeomorphism of the torus over the solid torus

If the image of the meridian has degree zero around the core, it is null-homotopic in the solid
torus, as the meridian is.  Both curves bound discs that cut the solid torus into a ball, and
the homeomorphism extends over the disc and over the ball.

## Main result

* `FurtherProofs.exists_solidTorusHomeomorph_of_degree_eq_zero`
-/

noncomputable section

open Set Function Metric Topology SolidTorusExtension Manifold3

namespace FurtherProofs

/-- The boundary torus of the solid torus. -/
private abbrev rim : Set (closedBall (0 : ℂ) 1 × Circle) := {x | ‖(x.1 : ℂ)‖ = 1}

private theorem range_eq_rim : range torusToSolidTorus = rim := range_torusToSolidTorus

/-- The solid torus is cut into a ball along the image of the meridian under a homeomorphism of the
torus, if that image has degree zero around the core. -/
private theorem nonempty_cuttingMap_meridian (g : Circle × Circle ≃ₜ Circle × Circle)
    (h0 : Circle.degree
      (ContinuousMap.snd.comp ((g : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)) = 0) :
    Nonempty (Canon.CuttingMap univ rim
      fun _ : Fin 1 => torusToSolidTorus '' (g '' range Torus.loopFst)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_handlebody_one
  have hT := isEmbedding_torusToSolidTorus
  have hr : ∀ p, torusToSolidTorus p ∈ rim := fun p => p.1.norm_coe
  let γ : C(Circle, closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun u => torusToSolidTorus (g (u, 1)), hT.continuous.comp (by fun_prop)⟩
  have hγi : Injective γ := fun u v h => congrArg Prod.fst (g.injective (hT.injective h))
  have hγr : torusToSolidTorus '' (g '' range Torus.loopFst) = range γ := by
    rw [← range_comp, ← range_comp]; rfl
  refine nonempty_cuttingMap_of_curves (subset_univ _) ((Homeomorph.Set.univ _).trans e.symm)
    (fun x => ?_) (fun _ => ?_) (fun _ => ?_) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    ?_ fun _ => ?_
  · rw [he]
    simp [rim]
  · rw [hγr]
    exact range_subset_iff.2 fun u => hr _
  · convert Surface.isSimpleClosedCurve_range_of_injective
      (⟨fun u => ⟨γ u, hr _⟩, by fun_prop⟩ : C(Circle, rim))
      (fun u v h => hγi (congrArg Subtype.val h)) using 1
    rw [hγr]
    ext x
    exact ⟨fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩, fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩⟩
  · have h : rim \ ⋃ _ : Fin 1, torusToSolidTorus '' (g '' range Torus.loopFst) =
        (fun p => torusToSolidTorus (g p)) '' (univ ×ˢ {v : Circle | v ≠ 1}) := by
      rw [iUnion_const, ← range_eq_rim, ← image_univ, ← image_univ_of_surjective g.surjective,
        ← image_sdiff hT.injective, ← image_sdiff g.injective, image_image]
      congr 1
      ext ⟨u, v⟩
      simp [Torus.loopFst, eq_comm]
    rw [h, Circle.compl_singleton_eq_image]
    exact (isConnected_univ.prod ((isConnected_Ioo (by linarith [Real.pi_pos])).image _
      (by fun_prop))).image _ (hT.continuous.comp g.continuous).continuousOn
  · refine ⟨⟨fun u => ⟨γ u, mem_univ _⟩, by fun_prop⟩, ?_, fun u v h =>
      hγi (congrArg Subtype.val h), hγr.le⟩
    obtain ⟨v, hv⟩ := Circle.degree_eq_zero_iff_nullhomotopic.1 h0
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    obtain ⟨z, hz⟩ := (id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left
      (ContinuousMap.fst.comp γ)
    let i : C(closedBall (0 : ℂ) 1 × Circle, (univ : Set (closedBall (0 : ℂ) 1 × Circle))) :=
      ⟨fun x => ⟨x, mem_univ _⟩, by fun_prop⟩
    exact ⟨⟨(z, v), mem_univ _⟩, (ContinuousMap.Homotopic.refl i).comp (hz.prodMk hv)⟩

/-- **A homeomorphism of the torus extends over the solid torus** if the image of the meridian has
degree zero around the core. -/
theorem exists_solidTorusHomeomorph_of_degree_eq_zero (g : Circle × Circle ≃ₜ Circle × Circle)
    (h0 : Circle.degree
      (ContinuousMap.snd.comp ((g : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)) = 0) :
    ∃ τ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ u v : Circle,
      τ (circleToDisc u, v) = (circleToDisc (g (u, v)).1, (g (u, v)).2) := by
  classical
  obtain ⟨P⟩ := nonempty_cuttingMap_meridian g h0
  obtain ⟨P'⟩ := nonempty_cuttingMap_meridian (Homeomorph.refl _) (Circle.degree_const 1)
  have hT := isEmbedding_torusToSolidTorus
  have hrim : IsClosed rim := isClosed_eq (by fun_prop) continuous_const
  let T := hT.toHomeomorph.trans (Homeomorph.setCongr range_eq_rim)
  let f : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle := fun x =>
    if hx : x ∈ rim then torusToSolidTorus (g (T.symm ⟨x, hx⟩)) else x
  have hTs : ∀ p (hp : torusToSolidTorus p ∈ rim), T.symm ⟨torusToSolidTorus p, hp⟩ = p :=
    fun p hp => T.symm_apply_eq.2 rfl
  have hf : ∀ p, f (torusToSolidTorus p) = torusToSolidTorus (g p) := fun p => by
    simp only [f, dif_pos (show torusToSolidTorus p ∈ rim from p.1.norm_coe), hTs]
  have hfc : ContinuousOn f rim := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hT.continuous.comp (g.continuous.comp T.symm.continuous)).congr fun x => ?_
    simp only [comp_apply, domRestrict_apply, f, dif_pos x.2]
  have hfi : f '' rim = rim := by
    rw [← range_eq_rim, ← range_comp, show f ∘ torusToSolidTorus =
      torusToSolidTorus ∘ g from funext hf, g.surjective.range_comp]
  obtain ⟨Ψ, hΨ, hΨb, hΨf⟩ := P.exists_extend P' hrim hrim hfc
    ⟨mapsTo_iff_image_subset.2 hfi.le, fun x hx y hy h => by
      rw [← range_eq_rim] at hx hy
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      rw [hf, hf] at h
      rw [g.injective (hT.injective h)], hfi.ge⟩
    fun _ => by simp only [image_image, hf, Homeomorph.refl_apply, id]
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Ψ (bijOn_univ.1 hΨb)) (continuousOn_univ.1 hΨ), fun u v => ?_⟩
  exact (hΨf (show torusToSolidTorus (u, v) ∈ rim from u.norm_coe)).trans (hf (u, v))

end FurtherProofs

end
