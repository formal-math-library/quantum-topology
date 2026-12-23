/-
The groups of the links of a cube as groups of links on a smaller ground.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkGrading
import Canon.Lemmas.FurtherProofs.SingularCube.LinkSlices
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.HasTubes

/-!
# The groups of the links of a cube

The groups of the links of a cube are those of links on a ground with a smaller region, and the maps
of its changes are those of saddles.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.exists_linkGroups`
-/

open Function Manifold Metric Set SingularInstanton
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample Orbifold

variable {N : ℕ} {X : SaddleCube N}

/-- The maps of the changes of single pictures are those of surfaces, up to sign. -/
def SaddleCube.Realization.HasEdges {m : ℕ} (R : X.Realization m)
    {U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (T : LinkGroups U L₀)
    (e : ∀ v, (R.slice v).homology ≃+ T.Group (X.link v).link.carrier) : Prop :=
  ∀ ⦃v w : Fin N → Fin (m + 1)⦄ ⦃i : Fin N⦄ ⦃j : Fin m⦄ ⦃g⦄, R.IsEdge v w g → v i = j.succ →
    w i = j.castSucc → (∀ k ≠ i, v k = w k) →
      ∃ D n, T.IsMap D (-1) 2 (X.link (pictures v)).link.carrier
          (X.link (pictures w)).link.carrier n ∧
        (∀ t, ∀ y ∉ X.ball i '' closedBall 0 1,
          (t, y) ∈ D ↔ y ∈ (X.link (pictures w)).link.carrier) ∧
        (∀ t q, ‖q‖ ≤ 1 → ((t, X.ball i q) ∈ D ↔ turnEquation (j + 1 : ℕ) (t, q) = 0)) ∧
        ∃ s : ℤˣ, ∀ x, n (e _ x) = s • e _ (g x)

/-- The map of a change of a single picture is unique up to sign. -/
theorem SaddleCube.Realization.HasEdges.exists_eq_smul {m : ℕ} {R : X.Realization m}
    {U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {T : LinkGroups U L₀}
    {e : ∀ v, (R.slice v).homology ≃+ T.Group (X.link v).link.carrier} (he : R.HasEdges T e)
    {v w : Fin N → Fin (m + 1)} {i : Fin N} {j : Fin m} {f g} (hf : R.IsEdge v w f)
    (hg : R.IsEdge v w g) (hv : v i = j.succ) (hw : w i = j.castSucc) (hvw : ∀ k ≠ i, v k = w k) :
    ∃ s : ℤˣ, ∀ x, g x = s • f x := by
  obtain ⟨D, n, hn, hD, hD', s, hs⟩ := he hf hv hw hvw
  obtain ⟨D', n', hn', hD₁, hD₁', s', hs'⟩ := he hg hv hw hvw
  obtain ⟨r, hr⟩ := T.exists_eq_of_diffeomorph (.refl _ _ _) hn hn' (fun _ _ => rfl)
    fun ⟨t, y⟩ _ => by
      by_cases hy : y ∈ X.ball i '' closedBall 0 1
      · obtain ⟨q, hq, rfl⟩ := hy
        have hq := mem_closedBall_zero_iff.1 hq
        exact (hD' t q hq).trans (hD₁' t q hq).symm
      · exact (hD t y hy).trans (hD₁ t y hy).symm
  refine ⟨s' * r * s, fun x => (e _).injective ?_⟩
  have h1 := hs' x
  rw [hr, hs, smul_smul] at h1
  refine Eq.trans ?_ (map_zsmul (e _) ((s' * r * s : ℤˣ) : ℤ) _).symm
  rw [← Units.smul_def, mul_assoc, mul_smul, h1, smul_smul, Int.units_mul_self, one_smul]

/-- **The groups of the links of a cube**, with the maps of its changes. -/
theorem SaddleCube.exists_linkGroups {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v) {v₀ : Fin N → Fin 3}
    (hD : D.arcLink.link.carrier = (X.link v₀).link.carrier)
    (hD' : D.arcLink.arc '' Icc 0 1 = (X.link v₀).arc '' Icc 0 1)
    (hDX : ∀ i, Disjoint (X.ball i '' closedBall 0 2) (D '' closedBall 0 1))
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hDO : D '' closedBall 0 1 ⊆ O) :
    ∃ V U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∃ hV : IsOpen V,
      (∀ v, (X.link v).arc '' Icc 0 1 ⊆ V) ∧ closure U ⊆ O ∧
      ∀ {m : ℕ} (R : X.Realization m) (hRV : R.ground.core ⊆ V), R.HasModels →
      ∃ (T : LinkGroups U (X.link v₀).link.carrier) (part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)),
        T.IsGrading part ∧ (∀ v, IsLink U (X.link v₀).link.carrier (X.link v).link.carrier) ∧
        T.HasTubes part (range (K i)) ∧
        (∀ L, IsLink U (X.link v₀).link.carrier L →
          ∃ M : (R.ground.restrict hV hRV).LinkSlice FloerSlice,
            M.link.zeros = L ∧ Nonempty (T.Group L ≃+ M.slice.homology)) ∧
        ∃ e : ∀ v, (R.slice v).homology ≃+ T.Group (X.link v).link.carrier, R.HasEdges T e := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by simp)
  obtain ⟨V, U, hV, hU, hDU, hXV, hUO, hUB, hL, h⟩ := exists_linkSlices D hD hD' hDX hO hDO
  refine ⟨V, U, hV, hXV, hUO, fun {m} R hRV hR => ?_⟩
  obtain ⟨O', hOU, hO', hGO', hL₀, σ, hσ⟩ := h R hRV hR
  choose δ hδ using fun L => (σ L).slice.datum.exists_isIndexDegree (σ L).slice.isRegular
    (σ L).slice.isLocallyDouble.hasIndexStep dvd_rfl
  let T := Ground.linkGroups hO' hGO' hOU hL₀ σ hσ
  have hσ' (v) : (σ (X.link v).link.carrier).link.zeros =
      ((R.linkSlice v).restrict hV hRV).link.zeros := hσ _ (hL v)
  choose e he using fun v => Ground.LinkSlice.exists_addEquiv (hσ' v)
  refine ⟨T, _, Ground.isGrading_linkGroups hO' hGO' hOU hL₀ hσ hδ, hL,
    Ground.hasTubes_linkGroups hO' hGO' hOU hL₀ hσ hδ D hU hDU (fun _ _ => hD ▸ Iff.rfl)
      R.base_ground fun {_ _ _} hF {_ _ _} hA hC hΓ => hR hV hRV hF hA hC fun v =>
        hΓ.trans (hD'.trans (X.image_arc _ _)), fun L h => ⟨σ L, hσ L h, ⟨.refl _⟩⟩, e,
    fun {v w i j g} hg hv hw hvw => ?_⟩
  obtain ⟨D, hS, hD, hD', hm⟩ := hg.exists_isSurface hv hw hvw (hUB i) fun y => (hL _).mem_iff
  obtain ⟨n, hn⟩ := T.exists_isMap hS
  exact ⟨D, n, hn, hD, hD', Ground.LinkSlice.IsMap.comp_prod hO' hGO'
    { hS with mem_iff := fun {p} hp hpO => (hS.mem_iff hp (hOU hpO)).trans (hL₀ _ hpO) }
    (hσ' _) (hσ' _) (he _) (he _) (hm.restrict hV hRV) hn.2⟩

end FurtherProofs.SingularCube
