/-
Homeomorphisms of a closed surface which act trivially on the groups of the components.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Manifold3.CliffordCurveComplements
import Canon.Lemmas.Surface.SphereType
import Canon.Lemmas.UniversalPairing.Union

/-!
# Inner homeomorphisms of a surface extend over the manifolds which it bounds

Let a homeomorphism of a closed oriented surface, no component of which is a sphere, keep every
component and act on its fundamental group as an inner automorphism.  By the theorem of Dehn,
Nielsen and Baer it is isotopic to the identity on each component, hence on the surface.  Run down
in a collar, the isotopy extends the homeomorphism over every manifold bounded by the surface.

## Main results

* `UniversalPairing.exists_isotopy_of_inner`: the isotopy.
* `UniversalPairing.exists_homeomorph_boundaryMap`: the extension.
-/

open Function Set Topology Manifold BordismB unitInterval Metric
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

open scoped ContDiff

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2}

/-- Homeomorphisms carry components to components. -/
theorem apply_mem_connectedComponent_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (θ : X ≃ₜ Y) {x y : X} : θ y ∈ connectedComponent (θ x) ↔ y ∈ connectedComponent x := by
  refine ⟨fun h => ?_, fun h => θ.continuous.mapsTo_connectedComponent x h⟩
  simpa using θ.symm.continuous.mapsTo_connectedComponent (θ x) h

/-- A homeomorphism of the surface which carries a point into its component and acts on the
fundamental group there as an inner automorphism is isotopic to the identity on the component,
unless this is a sphere. -/
theorem exists_isotopy_component (η : S.carrier ≃ₜ S.carrier) {x : S.carrier}
    (hx : IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (q : Path (η x) x) (h : ∀ c, fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map (η : C(S.carrier, S.carrier)) x c) = c) :
    ∃ F : C(I × connectedComponent x, connectedComponent x),
      (∀ y, (F (0, y) : S.carrier) = η y) ∧ (∀ y, F (1, y) = y) ∧
        ∀ t, Bijective fun y => F (t, y) := by
  classical
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  set U := connectedComponent x with hU
  have hq : ∀ t, q t ∈ U := fun t =>
    (isPreconnected_range q.continuous).subset_connectedComponent ⟨1, q.target⟩ ⟨t, rfl⟩
  have hηx : connectedComponent (η x) = U := (connectedComponent_eq (q.source ▸ hq 0)).symm
  have hmem : ∀ y, y ∈ U ↔ η y ∈ U := fun y =>
    (apply_mem_connectedComponent_iff η).symm.trans (hηx ▸ Iff.rfl)
  let ηU : U ≃ₜ U := η.subtype hmem
  let x₀ : U := ⟨x, mem_connectedComponent⟩
  let i : C(U, S.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hρ : ∀ y, U.piecewise id (fun _ => x) y ∈ U := fun y => by
    by_cases hy : y ∈ U
    · rwa [U.piecewise_eq_of_mem _ _ hy]
    · rw [U.piecewise_eq_of_notMem _ _ hy]
      exact mem_connectedComponent
  let r : C(S.carrier, U) := ⟨fun y => ⟨_, hρ y⟩, Continuous.subtype_mk
    (continuous_id.piecewise (fun y hy => by
      rw [(isClopen_connectedComponent (x := x)).frontier_eq] at hy
      exact hy.elim) continuous_const) _⟩
  have hr : r.comp i = ContinuousMap.id U :=
    ContinuousMap.ext fun y => Subtype.ext (U.piecewise_eq_of_mem id (fun _ => x) y.2)
  let qU : Path (ηU x₀) x₀ :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨g, hg⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent S.orientation x
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.2 fun h0 =>
    not_isEmpty_iff.2 (h0 ▸ hg).nonempty_homeomorph_sphere hx
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (hg.isotopicThrough_one_of_conj hg1 ηU qU 1 fun a => by
      refine FundamentalGroup.map_injective_of_comp_eq_id i r hr x₀ ?_
      rw [map_one, MulAut.one_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      refine Eq.trans ?_ (h (FundamentalGroup.map i x₀ a))
      induction a using Path.Homotopic.Quotient.ind with | mk l => rfl)
  refine ⟨F, fun y => congrArg Subtype.val (h0 y), h1, fun t => ?_⟩
  obtain ⟨k, -, hk⟩ := hF t
  exact (show (fun y => F (t, y)) = k from funext fun y => (hk y).symm) ▸ k.bijective

/-- **Inner homeomorphisms of a surface are isotopic to the identity**: it is enough that one
point of each component is carried into the component, and that the action on the fundamental
group there is inner. -/
theorem exists_isotopy_of_inner (η : S.carrier ≃ₜ S.carrier)
    (hS : ∀ x : S.carrier,
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h : ∀ y : S.carrier, ∃ x, y ∈ connectedComponent x ∧ ∃ q : Path (η x) x,
      ∀ c, fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.map (η : C(S.carrier, S.carrier)) x c) = c) :
    ∃ F : C(I × S.carrier, S.carrier), (∀ y, F (0, y) = η y) ∧ (∀ y, F (1, y) = y) ∧
      ∀ t, Bijective fun y => F (t, y) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  -- a chosen point and the isotopy of each component
  choose x hx q hq using fun c : ConnectedComponents S.carrier => h (Quotient.out c)
  choose F h0 h1 hF using fun c => exists_isotopy_component η (hS (x c)) (q c) (hq c)
  have hmk : ∀ c y, y ∈ connectedComponent (x c) ↔ ConnectedComponents.mk y = c := fun c y => by
    rw [connectedComponent_eq (hx c), ← ConnectedComponents.coe_eq_coe']
    exact Eq.congr_right (Quotient.out_eq c)
  let G : I × S.carrier → S.carrier := fun p => F (.mk p.2) (p.1, ⟨p.2, (hmk _ _).2 rfl⟩)
  have hG : ∀ c t (y : connectedComponent (x c)), G (t, y) = F c (t, y) := by
    rintro c t ⟨y, hy⟩
    obtain rfl := (hmk c y).1 hy
    rfl
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun ⟨t, y⟩ => by
    have ho : IsOpenEmbedding (Prod.map id Subtype.val :
        I × connectedComponent (x (.mk y)) → I × S.carrier) :=
      IsOpenEmbedding.id.prodMap isOpen_connectedComponent.isOpenEmbedding_subtypeVal
    refine (ho.continuousAt_iff (x := (t, ⟨y, (hmk _ _).2 rfl⟩))).1 ?_
    rw [show G ∘ Prod.map id Subtype.val = fun p => (F (.mk y) p : S.carrier) from
      funext fun p => hG _ p.1 p.2]
    fun_prop
  refine ⟨⟨G, hGc⟩, fun y => h0 _ _, fun y => congrArg Subtype.val (h1 _ _), fun t => ⟨?_, ?_⟩⟩
  · intro y z hyz
    have hy : ∀ y, ConnectedComponents.mk (G (t, y)) = ConnectedComponents.mk y := fun y =>
      (hmk _ _).1 (F (.mk y) _).2
    have hz := (hmk _ z).2 ((hy z).symm.trans ((congrArg _ hyz.symm).trans (hy y)))
    exact congrArg Subtype.val ((hF (.mk y) t).1
      (Subtype.ext (hyz.trans (hG (.mk y) t ⟨z, hz⟩))) : (⟨y, _⟩ : connectedComponent _) = ⟨z, hz⟩)
  · intro z
    obtain ⟨y, hy⟩ := (hF (.mk z) t).2 ⟨z, (hmk _ _).2 rfl⟩
    exact ⟨y, (hG _ t y).trans (congrArg Subtype.val hy)⟩

/-- **A homeomorphism of the surface which is isotopic to the identity extends** over every
manifold bounded by the surface. -/
theorem exists_homeomorph_boundaryMap (A : SigmaManifold S) (F : C(I × S.carrier, S.carrier))
    (h1 : ∀ y, F (1, y) = y) (hF : ∀ t, Bijective fun y => F (t, y)) :
    ∃ H : A.carrier ≃ₜ A.carrier, ∀ p, H (A.boundaryMap p) = A.boundaryMap (F (0, p)) := by
  obtain ⟨a, ha⟩ := A.exists_isCollar
  let κ : EuclideanHalfSpace 1 → I := fun r => projIcc 0 1 zero_le_one (halfLineCoord r)
  have hκ : Continuous κ := continuous_projIcc.comp continuous_halfLineCoord
  let g : EuclideanHalfSpace 1 × S.carrier → EuclideanHalfSpace 1 × S.carrier :=
    fun q => (q.1, F (κ q.1, q.2))
  have hg : Continuous g := continuous_fst.prodMk
    (F.continuous.comp ((hκ.comp continuous_fst).prodMk continuous_snd))
  have hgb : Bijective g := by
    refine ⟨fun ⟨r, y⟩ ⟨r', y'⟩ h => ?_, fun ⟨r, y⟩ => ?_⟩
    · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      exact congrArg (Prod.mk r) ((hF _).1 h)
    · obtain ⟨z, hz⟩ := (hF (κ r)).2 y
      exact ⟨(r, z), congrArg (Prod.mk r) hz⟩
  obtain ⟨H, hH⟩ := Manifold3.exists_homeomorph_extend
    (IsOpenEmbedding.of_continuous_injective_isOpenMap ha.1.contMDiff.continuous ha.2.1
      ha.1.isOpenMap) hg hgb ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ)
    (A := (halfLineMk '' Icc 0 1) ×ˢ univ) fun q hq => by
      have h : 1 ≤ halfLineCoord q.1 := le_of_not_ge fun hle =>
        hq ⟨⟨_, ⟨halfLineCoord_nonneg _, hle⟩, halfLineMk_coord _⟩, mem_univ _⟩
      show (q.1, F (projIcc 0 1 zero_le_one (halfLineCoord q.1), q.2)) = q
      rw [projIcc_of_right_le zero_le_one h]
      exact congrArg (Prod.mk q.1) (h1 q.2)
  refine ⟨H, fun p => ?_⟩
  have h0 : κ (halfLineMk 0) = 0 := projIcc_of_le_left zero_le_one
    (halfLineCoord_mk_of_nonneg le_rfl).le
  rw [← ha.2.2, hH, ← ha.2.2, ← h0]

end UniversalPairing
