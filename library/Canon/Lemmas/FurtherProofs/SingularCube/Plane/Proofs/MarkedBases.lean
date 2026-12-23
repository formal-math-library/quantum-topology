/-
The homology of the resolutions of a marked diagram in a cube of links.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Merger
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.Bases
import Canon.Lemmas.FurtherProofs.SingularCube.Proofs.ReducedCube

/-!
# Bases of the homology of the resolutions of a marked diagram

In a cube of links which shows a marked diagram with one more crossing, where the marked circle and
its meridian are joined or not, the homology of the links has bases of labellings and of reduced
labellings.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Shows.exists_bases`: **the homology** with the maps of
  the changes.
-/

open Set Filter Function Manifold Metric Diagram SingularInstanton
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold InstantonFloer.CubeExample

variable {N : ℕ} {X : SaddleCube N} {P : PD} {p : P.mirror.Edge}

/-- **The saddle in a column** is half of the tube there. -/
private theorem SaddleCube.IsShownBy.exists_apply_eq_tube {c : P.Crossing → Fin N}
    {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {U L₀ K L} {g b κ} (hs : X.IsShownBy c w K g b κ)
    {T : LinkGroups U L₀} {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)}
    {V S : P.mirror.Edge → Set ℂ} (𝒯 : PlaneTubes T part K κ V S) {o : ℝ} (ho : o ≠ 0) {W}
    (hres : IsPlaneResolution (fun _ => o) P V S
      (fun v => saddlePicture g b (resolutionTime v)) W) {p : P.mirror.Edge}
    {β : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hβ : Injective β)
    (h : IsSaddleBand β (𝒯.column p)) {v : P.Crossing → Fin 2} {x : Fin N → Fin 3}
    (hx : x = w (raise _ v)) {D a a' m} (ha : a < 1 / 8) (ha' : 7 / 8 < a')
    (hm : T.IsMap D a a' (X.link x).link.carrier L m)
    (hD : ∀ t, ∀ y ∉ β '' closedBall 0 1, (t, y) ∈ D ↔ y ∈ L)
    (hD' : ∀ t q, ‖q‖ ≤ 1 → ((t, β q) ∈ D ↔ turnEquation 1 (t, q) = 0)) :
    ∃ (m' : T.Group L →+ T.Group (X.link x).link.carrier) (s : ℤˣ), ∀ y,
      m' (m y) = s • 𝒯.tube p _ y := by
  subst hx
  revert m
  rw [hs.carrier_eq 𝒯.isChartOff.injective 𝒯.disjoint v]
  intro m hm
  exact (𝒯.exists_apply_eq_tube (.of_forall fun _ => ho) (hres.isPicture v)
    ((hres.areMarked v).inter_eq p) hβ h ha ha' hm hD hD').imp fun _ => And.right

/-- **The homology of the links of a marked diagram** with one more ball at the marked point, and
the maps of the changes. -/
theorem SaddleCube.Shows.exists_bases {X : SaddleCube (P.numCrossings + 1)} (hX : X.Shows p) :
    ∃ V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen V ∧
      (∀ v, (X.link v).arc '' Icc 0 1 ⊆ V) ∧
      ∀ R : X.Realization 5, R.ground.core ⊆ V → R.HasModels →
        ∃ (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+
            vertexHomology (fun v => (R.vertex v).boundary) 1 v)
          (φ' : ∀ v, (ReducedLabelling p v → ℤ) ≃+
            vertexHomology (fun v => (R.vertex v).boundary) 0 v),
          (∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 → ∀ F,
            R.IsEdge (embed (raise _ (Fin.cons 1 (update u i 1)))) (embed (raise _ (Fin.cons 1 u)))
              F → ∃ ε : ℤˣ, ∀ g, F (φ _ g) = (ε : ℤ) • φ u (edgeMap _ u i g)) ∧
          ∀ v F, R.IsEdge (embed (raise _ (Fin.cons 1 v))) (embed (raise _ (Fin.cons 0 v))) F →
            ∃ ε : ℤˣ, ∀ g, F (φ v g) = (ε : ℤ) • φ' v fun y => g y.1 := by
  obtain ⟨C', Φ', β, hX', hβ, h0⟩ := hX.exists_isPlanarAt
  have hB (i) (hi : i ∉ range (Fin.succ : P.Crossing → _)) :
      Disjoint (X.ball i '' closedBall 0 2)
        (Φ' ∘ Knot.stereoInv ∘ crossDisk C'.strand '' closedBall 0 1) := by
    obtain rfl : i = 0 := by_contra fun h => hi (Fin.exists_succ_eq.2 h)
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨z, hz, h1⟩
    have hq := mem_closedBall_zero_iff.1 hq
    rw [h0 q hq] at h1
    refine hβ.vertProj_ne (q := q) (q' := !₂[z.im, 0, z.re])
      ((le_abs_self _).trans ((PiLp.norm_apply_le q 2).trans hq)) (by simp)
      ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)) ?_
    exact congrArg vertProj (Knot.stereoInv_injective (Φ'.injective h1)).symm
  obtain ⟨L₁, K, O, hL₁, rfl, hO, hBO, hQ⟩ := hX'.exists_planeTubes (p := some p) (β := β) (by
    rintro _ ⟨⟩
    exact hβ)
  obtain ⟨C, Φ, hX₀, -⟩ := hX
  obtain ⟨V, U, hV, hXV, hUO, h⟩ := hX'.exists_linkGroups hB hL₁ hO hBO
  refine ⟨V, hV, hXV, fun R hRV hR => ?_⟩
  obtain ⟨L₀, T, part, hT, hL, hc, hM, e, he⟩ := h R hRV hR
  obtain ⟨H, ε, κ, g, b, o, W, S, hH, hε, hCH, rfl, -, hs, ho, hres, h𝒯⟩ :=
    hQ (closure U) hUO isClosed_closure
  obtain ⟨𝒯, h𝒯⟩ := h𝒯 (v := 0) subset_closure (hL _) hc fun ho hf => hM hH hε hCH ho hf rfl
  have hr (i : Fin 2) (v : Fin P.numCrossings → Fin 2) :
      raise (P.numCrossings + 1) (Fin.cons (α := fun _ => Fin 2) i v) =
        Fin.cons (α := fun _ => Fin 3) i.castSucc (raise _ v) := by
    funext k
    induction k using Fin.cases <;> rfl
  obtain ⟨φ, h1, h2⟩ := hs.exists_bases 𝒯 ho hT hres (hr 1) (fun u i hu =>
    ⟨congrArg Fin.castSucc hu, (congrArg (raise _) (Fin.cons_update ..)).trans
      (comp_update Fin.castSucc (Fin.cons (α := fun _ => Fin 2) 1 u) i.succ 1)⟩) he
  have h3 (v) : ∃ φ' : (ReducedLabelling p v → ℤ) ≃+
      vertexHomology (fun v => (R.vertex v).boundary) 0 v,
      ∀ F, R.IsEdge (embed (raise _ (Fin.cons 1 v))) (embed (raise _ (Fin.cons 0 v))) F →
        ∃ ε : ℤˣ, ∀ g, F (φ v g) = (ε : ℤ) • φ' fun y => g y.1 := by
    have h4 (i : Fin 2) : pictures (embed (raise _ (Fin.cons (α := fun _ => Fin 2) i v))) =
        Fin.cons (α := fun _ => Fin 3) i.castSucc (raise _ v) := (pictures_embed _).trans (hr i v)
    have h5 : pictures (embed (raise _ (Fin.cons (α := fun _ => Fin 2) 0 v))) =
        consZero _ _ (raise _ v) := h4 0
    obtain ⟨ψ⟩ := hX₀.nonempty_equiv v (M := R.vertex (raise _ (Fin.cons 0 v)))
      (h5 ▸ Realization.HasModels.isModelled hR _)
    by_cases h : ∃ F, R.IsEdge (embed (raise _ (Fin.cons 1 v))) (embed (raise _ (Fin.cons 0 v))) F
    · obtain ⟨F, hF⟩ := h
      have h6 (k) (hk : k ≠ (0 : Fin (P.numCrossings + 1))) :
          embed (raise _ (Fin.cons (α := fun _ => Fin 2) 1 v)) k =
            embed (raise _ (Fin.cons (α := fun _ => Fin 2) 0 v)) k := by
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hk
        rfl
      obtain ⟨D, n, hn, hD, hD', s, hs'⟩ := he hF (i := 0) (j := 0) rfl rfl h6
      have h7 : X.ball 0 '' closedBall 0 1 = Φ' ∘ Knot.stereoInv ∘ β '' closedBall 0 1 :=
        image_congr fun q hq => h0 q ((mem_closedBall_zero_iff.1 hq).trans one_le_two)
      obtain ⟨m', r, hm'⟩ := hs.exists_apply_eq_tube 𝒯 ho hres
        (Φ'.injective.comp (Knot.stereoInv_injective.comp hβ.injective)) (h𝒯 p rfl) (h4 1)
        (by norm_num) (by norm_num) hn (h7 ▸ hD) fun t q hq => by
          have h8 := hD' t q hq
          rwa [h0 q (hq.trans one_le_two)] at h8
      obtain ⟨t, ht⟩ := h1 v p
      obtain ⟨φ', hφ'⟩ := exists_equiv_of_circleMap ψ (m := F.comp (φ v).toAddMonoidHom)
        (m' := (φ v).symm.toAddMonoidHom.comp ((e _).symm.toAddMonoidHom.comp
          (m'.comp (e _).toAddMonoidHom))) (s := s * r * t) fun g => by
        refine (φ v).symm_apply_eq.2 ((e _).symm_apply_eq.2 ?_)
        have h8 : e _ (F (φ v g)) = s • n (e _ (φ v g)) := by
          rw [hs', smul_smul, Int.units_mul_self, one_smul]
        refine (congrArg m' h8).trans ?_
        rw [map_units_smul, hm', ht, smul_smul, smul_smul]
        exact (map_units_smul ((e _).toAddMonoidHom.comp (φ v).toAddMonoidHom) _ _).symm
      refine ⟨φ', fun F' hF' => ?_⟩
      obtain ⟨u, hu⟩ := he.exists_eq_smul hF hF' (i := 0) (j := 0) rfl rfl h6
      exact ⟨u, fun g => (hu _).trans (congrArg (u • ·) (hφ' g))⟩
    · exact ⟨ψ.symm, fun F hF => (h ⟨F, hF⟩).elim⟩
  choose φ' hφ' using h3
  exact ⟨φ, φ', h2, hφ'⟩

end FurtherProofs.SingularCube
