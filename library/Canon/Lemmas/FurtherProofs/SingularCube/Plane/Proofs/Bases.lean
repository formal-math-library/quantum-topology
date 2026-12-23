/-
The homology of the resolutions of a diagram in a cube of links, with the maps of its changes.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.CubeGroups
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.CubeBases
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.LoopTubes
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.Resolutions
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SmallLoop

/-!
# Bases of the homology of the resolutions

In a cube of links which shows the resolutions of a diagram, the homology of each resolution has a
basis which belongs to its circles.  The maps of the changes are merges and splittings in these
bases, up to sign.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsShownBy.exists_bases`: from tubes to the loop beside
  the resolutions.
* `FurtherProofs.SingularCube.SaddleCube.IsPlanarAt.exists_bases`: **the homology** of the
  resolutions beside a Hopf link.
-/

open Set Filter Function Manifold Metric Diagram SingularInstanton
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold InstantonFloer.CubeExample

variable {N : ℕ} {X : SaddleCube N} {P : PD}

/-- The disk across the marked strand is a meridian disk of the links with their arc. -/
theorem SaddleCube.IsPlanarAt.exists_meridianDisk {p : P.mirror.Edge} {C : PlanarCube P p}
    {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {Φ}
    (hX : X.IsPlanarAt C c w Φ) (v : P.Crossing → Fin 2) :
    ∃ (n : ℕ) (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) (t : ℝ)
      (u : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t u),
      range (K i) = Φ ∘ Knot.stereoInv '' C.circle v p ∧
      D.arcLink.link.carrier = (X.link (w (raise _ v))).link.carrier ∧
      D.arcLink.arc '' Icc 0 1 = (X.link (w (raise _ v))).arc '' Icc 0 1 ∧
      ∀ z, D z = Φ (Knot.stereoInv (crossDisk C.strand z)) := by
  obtain ⟨t, u, D, hD⟩ := C.exists_meridianDisk v
  obtain ⟨u', D', hD'⟩ := exists_meridianDisk_mapDiffeo Φ D
  obtain ⟨h1, h2⟩ := image_arcLink (fun _ _ => rfl) (.inl fun w _ => (hD' w).symm)
  refine ⟨_, _, _, _, _, D', range_comp (Φ ∘ Knot.stereoInv) _, ?_, ?_,
    fun z => (hD' z).trans (congrArg Φ (hD z))⟩
  · rw [← h1, carrier_arcLink, hX.carrier_link, image_union Knot.stereoInv,
      Knot.Link.carrier_toSphere, image_image]
    exact congrArg (fun A => Φ '' (_ ∪ A)) (image_congr fun z _ => hD z)
  · rw [← h2, hX.image_arc, image_image]
    exact image_congr fun s _ => congrArg Φ (hD s)

/-- The balls at the crossings do not meet the disk across the marked strand. -/
theorem SaddleCube.IsPlanarAt.disjoint_ball {p : P.mirror.Edge} {C : PlanarCube P p}
    {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {Φ}
    (hX : X.IsPlanarAt C c w Φ) (i : P.Crossing) : Disjoint (X.ball (c i) '' closedBall 0 2)
      (Φ ∘ Knot.stereoInv ∘ crossDisk C.strand '' closedBall 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨z, -, hz⟩
  rw [hX.ball_apply i q (mem_closedBall_zero_iff.1 hq)] at hz
  exact disjoint_left.1 (C.disjoint_range i) ⟨_, Knot.stereoInv_injective (Φ.injective hz)⟩
    (mem_range_self q)

/-- **The groups of the links of a cube**, with the maps of its changes, and the groups of the loop
beside a diagram with circles on a graph below it. -/
theorem SaddleCube.IsPlanarAt.exists_linkGroups
    {C : PlanarCube P.addLoop (Sum.inr (Fin.last _))}
    {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {Φ}
    (hX : X.IsPlanarAt C c w Φ) (hB : ∀ i ∉ range c, Disjoint (X.ball i '' closedBall 0 2)
      (Φ ∘ Knot.stereoInv ∘ crossDisk C.strand '' closedBall 0 1))
    {L₁ : Set (EuclideanSpace ℝ (Fin 3))} (hL₁ : ∀ v, C.circle v (Sum.inr (Fin.last _)) = L₁)
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hBO : Φ ∘ Knot.stereoInv ∘ crossDisk C.strand '' closedBall 0 1 ⊆ O) :
    ∃ V U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen V ∧
      (∀ v, (X.link v).arc '' Icc 0 1 ⊆ V) ∧ closure U ⊆ O ∧
      ∀ {m : ℕ} (R : X.Realization m), R.ground.core ⊆ V → R.HasModels →
      ∃ (L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T : LinkGroups U L₀)
        (part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)), T.IsGrading part ∧
        (∀ v, IsLink U L₀ (X.link v).link.carrier) ∧
        T.HasTubes part (Φ ∘ Knot.stereoInv '' L₁) ∧
        (∀ {H : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : ℝ}, ContDiff ℝ ∞ H → 0 < ε →
          (∀ q ∈ L₁ ∪ crossDisk C.strand '' closedBall 0 1,
            ε * (Real.pi / 2) ≤ q 2 - H (vertProj q)) →
          ∀ {o f : ℂ → ℝ}, (∀ᶠ z in cocompact ℂ, o z ≠ 0) → IsPicture o f → ∀ {L},
            L = planeLink (Φ ∘ Knot.stereoInv ∘ slab H ε)
              (Φ ∘ Knot.stereoInv '' (L₁ ∪ crossDisk C.strand '' sphere 0 1)) (f ⁻¹' {0}) →
            IsLink U L₀ L →
              Nonempty (T.Group L ≃+ (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ))) ∧
        ∃ e : ∀ v, (R.slice v).homology ≃+ T.Group (X.link v).link.carrier, R.HasEdges T e := by
  obtain ⟨n, K, i, t, u, D, hD0, hD1, hD2, hD⟩ := hX.exists_meridianDisk 0
  have hD3 : D '' closedBall 0 1 = Φ ∘ Knot.stereoInv ∘ crossDisk C.strand '' closedBall 0 1 :=
    image_congr fun z _ => hD z
  have hB' (i) : Disjoint (X.ball i '' closedBall 0 2) (D '' closedBall 0 1) := by
    rw [hD3]
    by_cases hi : i ∈ range c
    · obtain ⟨i, rfl⟩ := hi
      exact hX.disjoint_ball i
    · exact hB i hi
  obtain ⟨V, U, hV, hXV, hUO, h⟩ := X.exists_linkGroups D hD1 hD2 hB' hO (hD3 ▸ hBO)
  refine ⟨V, U, hV, hXV, hUO, fun {m} R hRV hR => ?_⟩
  obtain ⟨T, part, hT, hL, hc, hM, e, he⟩ := h R hRV hR
  refine ⟨_, T, part, hT, hL, hL₁ 0 ▸ hD0 ▸ hc, fun {H ε} hH hε hCH {o f} ho hf {L} hL' hl => ?_,
    e, he⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := hM _ hl
  obtain ⟨e'⟩ := hX.nonempty_equiv_planeLink 0 hH (fun q hq => by
    rw [hL₁] at hq
    exact sub_pos.1 ((mul_pos hε Real.pi_div_two_pos).trans_le (hCH q hq)))
      (fun {_ _ _} hF {_ _ _} hA hC hΓ => (hR hV hRV hF hA hC hΓ).isModelled hA) ho hf
        (hM.trans (by rw [hL', hL₁]))
  exact ⟨e.trans e'⟩

/-- **The homology of the resolutions**, from tubes to the loop beside them. -/
theorem SaddleCube.IsShownBy.exists_bases {c : P.Crossing → Fin N}
    {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {U L₀ K} {g b κ} (hs : X.IsShownBy c w K g b κ)
    {T : LinkGroups U L₀} {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)}
    {V S : P.mirror.Edge → Set ℂ} (𝒯 : PlaneTubes T part K κ V S) {o : ℝ} (ho : o ≠ 0)
    (hT : T.IsGrading part) {W} (hres : IsPlaneResolution (fun _ => o) P V S
      (fun v => saddlePicture g b (resolutionTime v)) W)
    {x : (P.Crossing → Fin 2) → Fin N → Fin 3} (hx : ∀ v, x v = w (raise _ v))
    (hx' : ∀ u i, u i = 0 → x u (c i) = 0 ∧ x (update u i 1) = update (x u) (c i) 1)
    {R : X.Realization 5} {e : ∀ v, (R.slice v).homology ≃+ T.Group (X.link v).link.carrier}
    (he : R.HasEdges T e) :
    ∃ φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ (R.vertex (x v)).homology,
      (∀ v k, ∃ s : ℤˣ, ∀ a, 𝒯.tube k _ (e _ (φ v a)) =
        s • e _ (φ v (circleMap v (P.mirror.circleOf _ k) a))) ∧
      ∀ (u : P.Crossing → Fin 2) i, u i = 0 → ∀ F,
        R.IsEdge (embed (x (update u i 1))) (embed (x u)) F →
          ∃ ε : ℤˣ, ∀ g, F (φ _ g) = ε • φ u (edgeMap _ u i g) := by
  have hx'' (v) : pictures (embed (x v)) = w (raise _ v) := (pictures_embed _).trans (hx v)
  obtain ⟨φ, h1, hφ⟩ := hs.exists_equiv 𝒯 (.of_forall fun _ => ho) hT hres hx''
  refine ⟨fun v => (φ v).trans (e _).symm, fun v k => ?_, fun u i hu F hF => ?_⟩
  · obtain ⟨s, hs⟩ := h1 v k
    refine ⟨s, fun a => ?_⟩
    have h2 (a) : e _ ((φ v).trans (e _).symm a) = φ v a := (e _).apply_symm_apply _
    rw [h2, h2, hs]
  obtain ⟨hu0, hu1⟩ := hx' u i hu
  obtain ⟨D, m, hm, hD, hD', s, hs'⟩ := he (i := c i) (j := 0) hF (by
    rw [embed, hu1, update_self]
    rfl) (by
    rw [embed, hu0]
    rfl) fun k hk => by rw [embed, embed, hu1, update_of_ne hk]
  obtain ⟨r, hr⟩ := hφ u i hu (by norm_num) (by norm_num) hm hD hD'
  refine ⟨s * r, fun g => (e _).injective ?_⟩
  have h1 := hs' ((e _).symm (φ _ g))
  rw [(e _).apply_symm_apply] at h1
  have h2 : s • m (φ _ g) = (s * r) • φ u _ := (congrArg (s • ·) (hr g)).trans (smul_smul s r _)
  rw [h1, smul_smul, Int.units_mul_self, one_smul] at h2
  exact h2.trans ((congrArg ((s * r) • ·) ((e _).apply_symm_apply _).symm).trans
    (map_zsmul (e _) ((s * r : ℤˣ) : ℤ) _).symm)

/-- **The homology of the resolutions** of a diagram beside a Hopf link, with the maps of the
changes. -/
theorem SaddleCube.IsPlanarAt.exists_bases {C : PlanarCube P.addLoop (Sum.inr (Fin.last _))}
    {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {Φ}
    (hX : X.IsPlanarAt C c w Φ) (hB : ∀ i ∉ range c, Disjoint (X.ball i '' closedBall 0 2)
      (Φ ∘ Knot.stereoInv ∘ crossDisk C.strand '' closedBall 0 1))
    {x : (P.Crossing → Fin 2) → Fin N → Fin 3} (hx : ∀ v, x v = w (raise _ v))
    (hx' : ∀ u i, u i = 0 → x u (c i) = 0 ∧ x (update u i 1) = update (x u) (c i) 1) :
    ∃ V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen V ∧
      (∀ v, (X.link v).arc '' Icc 0 1 ⊆ V) ∧
      ∀ R : X.Realization 5, R.ground.core ⊆ V → R.HasModels →
        ∃ φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ (R.vertex (x v)).homology,
          ∀ (u : P.Crossing → Fin 2) i, u i = 0 → ∀ F,
            R.IsEdge (embed (x (update u i 1))) (embed (x u)) F →
              ∃ ε : ℤˣ, ∀ g, F (φ _ g) = ε • φ u (edgeMap _ u i g) := by
  obtain ⟨L₁, K, O, hL₁, rfl, hO, hBO, hQ⟩ := hX.exists_planeTubes (p := none) (β := id) (by simp)
  obtain ⟨V, U, hV, hXV, hUO, h⟩ := hX.exists_linkGroups hB hL₁ hO hBO
  refine ⟨V, hV, hXV, fun R hRV hR => ?_⟩
  obtain ⟨L₀, T, part, hT, hL, hc, hM, e, he⟩ := h R hRV hR
  obtain ⟨H, ε, κ, g, b, o, W, S, hH, hε, hCH, rfl, -, hs, ho, hres, h𝒯⟩ :=
    hQ (closure U) hUO isClosed_closure
  obtain ⟨𝒯, -⟩ := h𝒯 (v := 0) subset_closure (hL _) hc fun ho hf => hM hH hε hCH ho hf rfl
  obtain ⟨φ, -, hφ⟩ := hs.exists_bases 𝒯 ho hT hres hx hx' he
  exact ⟨φ, hφ⟩

/-- The bundles of the links of a cube are those of model connections. -/
theorem SaddleCube.Realization.HasModels.isModelled {m : ℕ} {R : X.Realization m}
    (hR : R.HasModels) (v : Fin N → Fin 3) : (R.slice v).bundle.IsModelled (X.link v) := by
  obtain ⟨A, hA⟩ := X.exists_isSingularModel v
  exact (R.isSlice v).isModelled fun hF => (hR isOpen_univ (subset_univ _)
    (hF.restrict isOpen_univ (subset_univ _)) hA rfl (X.image_arc v)).isModelled hA

end FurtherProofs.SingularCube
