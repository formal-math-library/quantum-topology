/-
A saddle and the way back in a cube of links with instanton homology.
-/
import Canon.Lemmas.Diagram.KinkCube.Diagrams
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.FurtherProofs.SingularCube.ExistsRealization
import Canon.Lemmas.FurtherProofs.SingularCube.LinkSlices
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.LoopTubes
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.Resolutions
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.TwoCirclesBack
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeOfPlaneDiagram

/-!
# A saddle and the way back

A saddle from two circles to one circle and the way back have a map of instanton homology which is
not zero: it merges the two circles and splits them again.

## Main results

* `FurtherProofs.SingularCube.exists_isMap_ne_zero_of_edges`: in the cube of a diagram with two
  edges.
* `FurtherProofs.SingularCube.exists_isMap_ne_zero`: there is such a cube.
-/

open Set Filter Function Metric Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample Orbifold

/-- **A saddle between two circles and the way back** have a map which is not zero, in the cube of a
diagram with two edges.  The edges lie on two circles for the picture `1` at the crossing `i` and on
one circle for the picture `0`. -/
theorem exists_isMap_ne_zero_of_edges {P : PD} {o : P.Orientation} {k : ℕ} {D : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hM : P.IsMarking o D comp par)
    {u : P.Crossing → Fin 2} {i : P.Crossing} (hu : u i = 0) {e e' : P.mirror.Edge}
    (he : ∀ d, d = e ∨ d = e')
    (hv : P.mirror.circleOf (mirrorState (update u i 1)) e ≠
      P.mirror.circleOf (mirrorState (update u i 1)) e')
    (hw : P.mirror.circleOf (mirrorState u) e = P.mirror.circleOf (mirrorState u) e')
    (Q : SaddleEquations) :
    ∃ (X : SaddleCube P.numCrossings) (R : X.Realization 1) (v : Fin P.numCrossings → Fin 3),
      R.saddles = Q ∧ v i = 1 ∧ ∀ {a b s s' : ℝ}, a < s → s + 1 < s' → s' + 1 < b →
        ∃ (D : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (m : (R.slice v).homology →+ (R.slice v).homology),
          (R.linkSlice v).IsMap (R.linkSlice v) D a b m ∧ m ≠ 0 ∧
          (∀ t ∈ Icc a b, ∀ y ∉ X.ball i '' closedBall 0 1,
            (t, y) ∈ D ↔ y ∈ (X.link v).link.carrier) ∧
          ∀ t ∈ Icc a b, ∀ q, ‖q‖ ≤ 1 →
            ((t, X.ball i q) ∈ D ↔ turnEquation 1 (min (t - s) (s' + 1 - t), q) = 0) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by simp)
  obtain ⟨X, C, hX⟩ := exists_isPlanarAt hM
  obtain ⟨L₁, K, O, hL₁, rfl, hO, hBO, hQ⟩ := hX.exists_planeTubes (p := none) (β := id) (by simp)
  -- the disk across the marked strand
  obtain ⟨_, _, B, hB⟩ := C.exists_meridianDisk u
  have hB' : B '' closedBall 0 1 = Knot.stereoInv ∘ crossDisk C.strand '' closedBall 0 1 :=
    image_congr fun z _ => hB z
  obtain ⟨V, U, hV, -, -, hXV, hUO, hUB, hL, h⟩ := X.exists_linkSlices B (v₀ := raise _ u) (by
      refine Eq.trans ?_ ((hX.carrier_link (raise _ u)).trans (image_id _)).symm
      rw [carrier_arcLink, Knot.Link.carrier_toSphere, image_union, image_image]
      exact congrArg (_ ∪ ·) (image_congr fun z _ => hB z))
    ((image_congr fun s _ => (B.arcLink_arc s).trans (hB s)).trans (hX.image_arc (raise _ u)).symm)
    (fun j => disjoint_left.2 (by
      rintro _ ⟨q, hq, rfl⟩ ⟨z, -, hz⟩
      have h1 := hz.symm.trans (hB z)
      rw [show X.ball j q = _ from hX.ball_apply j q (mem_closedBall_zero_iff.1 hq)] at h1
      exact disjoint_left.1 (C.disjoint_range j) (mem_range_self _)
        ⟨q, Knot.stereoInv_injective h1⟩)) hO (hB' ▸ hBO)
  obtain ⟨R, hRQ, hRV, -, -, hR⟩ := X.exists_realization 1 Q hV hXV
  obtain ⟨O', hO'U, hO', hGO', hL₀, σ, hσ⟩ :=
    h R hRV fun _ hU hRU _ _ _ hF _ _ _ hA hC hΓ => hR hU hRU hF hA hC hΓ
  obtain ⟨H, ε, κ, g, b, o, W, S, hH, hε, hCH, rfl, hκ, hs, ho, hres, -⟩ :=
    hQ (closure U) hUO isClosed_closure
  let T := Ground.linkGroups hO' hGO' hO'U hL₀ σ hσ
  set Ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ ∘ Knot.stereoInv
  have hΨ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ :=
    Manifold.isLocalDiffeomorph_stereoInv
  have hi : Injective Ψ := Knot.stereoInv_injective
  have hκU : IsChartOff U (Ψ ∘ slab H ε) :=
    ⟨hκ.isLocalDiffeomorph, hκ.injective, hκ.disjoint.mono_right subset_closure⟩
  have hsub : crossDisk C.strand '' sphere 0 1 ⊆ crossDisk C.strand '' closedBall 0 1 :=
    image_mono sphere_subset_closedBall
  have hKκ : Disjoint (Ψ '' (L₁ ∪ crossDisk C.strand '' sphere 0 1)) (range (Ψ ∘ slab H ε)) :=
    (isChartOff_slab hΨ hi hH hε fun q hq =>
      hCH q (union_subset_union_right _ hsub (hi.mem_set_image.1 hq))).disjoint.symm
  have ho' : ∀ᶠ z in cocompact ℂ, (fun _ : ℂ => o) z ≠ 0 := .of_forall fun _ => ho
  have hK : IsLink U (X.link (raise _ u)).link.carrier
      (Ψ '' (L₁ ∪ crossDisk C.strand '' sphere 0 1)) := by
    have h1 := (congrArg (IsLink U (X.link (raise _ u)).link.carrier)
      (hs.carrier_eq hκ.injective hKκ u)).mp (hL (raise _ u))
    refine h1.of_planeLink hκU ?_ hKκ ((hres.isPicture u).isCompact ho')
    have h2 : IsCompact L₁ := hL₁ u ▸ Knot.Link.isCompact_range_component _ _
    exact ((h2.union ((isCompact_sphere 0 1).image (C.isStrandChart.isOrientedBall.1.continuous.comp
      (by fun_prop)))).image hΨ.contMDiff.continuous).isClosed
  have hT {f : ℂ → ℝ} (hf : IsPicture (fun _ => o) f) :
      Nontrivial (T.Group (planeLink (Ψ ∘ slab H ε)
        (Ψ '' (L₁ ∪ crossDisk C.strand '' sphere 0 1)) (f ⁻¹' {0}))) := by
    have h1 : C.circle u (Sum.inr (Fin.last _)) = L₁ := hL₁ u
    obtain ⟨e⟩ := hX.nonempty_equiv_planeLink u hH (ε := ε) (fun q hq => sub_pos.1
      ((mul_pos hε Real.pi_div_two_pos).trans_le (hCH q (hq.imp_left fun h => h1.subset h))))
      (fun {_ _ _} hF {_ _ _} hA hC hΓ => (hR hV hRV hF hA hC hΓ).isModelled hA) ho' hf
      ((hσ _ (hκU.isLink_planeLink hK hKκ ho' hf)).trans
        (congrArg (fun A => planeLink _ (Ψ '' (A ∪ _)) _) h1.symm))
    exact e.toEquiv.nontrivial
  refine ⟨X, R, raise _ (update u i 1), hRQ, congrArg Fin.castSucc (update_self i 1 u),
    fun {a b s s'} has hss' hsb => ?_⟩
  obtain ⟨D, n, hn, hn0, hD, hDi⟩ :=
    hs.exists_isMap_ne_zero (T := T) ho' hres hκU hK hKκ hT hu (hUB i) he hv hw has hss' hsb
  obtain ⟨m, hm⟩ := R.exists_isMap hn.1 fun t _ y hy => hD t y fun h => hy (mem_iUnion.2 ⟨i, h⟩)
  refine ⟨D, m, hm, ?_, fun t _ => hD t, fun t _ => hDi t⟩
  rintro rfl
  have h1 := hσ _ (hL (raise _ (update u i 1)))
  obtain ⟨e, he⟩ := Ground.LinkSlice.exists_addEquiv
    (K := (R.linkSlice (raise _ (update u i 1))).restrict hV hRV) h1
  obtain ⟨s, hs⟩ := Ground.LinkSlice.IsMap.comp_prod hO' hGO'
    { hn.1 with mem_iff := fun {p} hp hpO => (hn.1.mem_iff hp (hO'U hpO)).trans (hL₀ _ hpO) }
    h1 h1 he he (hm.restrict hV hRV) hn.2
  refine hn0 (AddMonoidHom.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := e.surjective x
  exact (hs x).trans ((congrArg (s • ·) (map_zero e)).trans (smul_zero s))

/-- **A saddle and the way back** can have a map which is not zero.  In the ball `k` the link of the
cube `X` shows the picture `1`.  It becomes the picture `0` from the time `s` to the time `s + 1`,
and again the picture `1` from the time `s'` to the time `s' + 1`. -/
theorem exists_isMap_ne_zero (Q : SaddleEquations) :
    ∃ (N : ℕ) (X : SaddleCube N) (R : X.Realization 1) (v : Fin N → Fin 3) (k : Fin N),
      R.saddles = Q ∧ v k = 1 ∧ ∀ {a b s s' : ℝ}, a < s → s + 1 < s' → s' + 1 < b →
        ∃ (D : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (m : (R.slice v).homology →+ (R.slice v).homology),
          (R.linkSlice v).IsMap (R.linkSlice v) D a b m ∧ m ≠ 0 ∧
          (∀ t ∈ Icc a b, ∀ y ∉ X.ball k '' closedBall 0 1,
            (t, y) ∈ D ↔ y ∈ (X.link v).link.carrier) ∧
          ∀ t ∈ Icc a b, ∀ q, ‖q‖ ≤ 1 →
            ((t, X.ball k q) ∈ D ↔ turnEquation 1 (min (t - s) (s' + 1 - t), q) = 0) := by
  obtain ⟨_, _, hM⟩ := PD.Presents.mirror ⟨_, _, KinkCube.isMarking_crossPlane⟩
  obtain ⟨X, R, v, h⟩ := exists_isMap_ne_zero_of_edges hM (u := fun _ => 0) (i := (0 : Fin 1)) rfl
    (e := PD.edgeOf _ ((0 : Fin 1), 0)) (e' := PD.edgeOf _ ((0 : Fin 1), 2)) (by decide)
    (by decide) (by decide) Q
  exact ⟨_, X, R, v, _, h⟩

end FurtherProofs.SingularCube
