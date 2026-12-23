/-
A theory of 3-manifolds in which all operators of mapping cylinders are known.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.WRT.HeegaardPairing
import Canon.Surface.MappingClassGroup

/-!
# The theory of flat real connections

The space of a surface `X` consists of the functions on its first real cohomology, the flat real
connections up to gauge.  A 3-manifold with boundary `X` has as vector the indicator function of
the connections that extend over it, and with a link that is not empty the vector zero.  A
homeomorphism moves connections, so the mapping class group acts.

## Main definitions and results

All names lie in `FurtherNotions.IsBHMVRepresentation.FlatTheory`.

* `vector i L`: the vector of a space with boundary `i` and subset `L`.
* `transport f`: the action of a homeomorphism.
* `transport_vector_of_isGluing`: gluing a mapping cylinder.
* `action oF`: the projective action of the mapping class group.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace FurtherNotions.IsBHMVRepresentation.FlatTheory

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The functions on the flat real connections of a space. -/
abbrev Space (X : Type) [TopologicalSpace X] : Type := singularCohomologyB ℝ X ℝ 1 → ℂ

/-- The function which is `1` on the connections of `X` that extend along `i`, and zero if the link
`L` is not empty. -/
def vector (i : C(X, Y)) {M : Type*} (L : Set M) : Space X :=
  indicator {a | L = ∅ ∧ a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i)} 1

/-- The vector of the empty link is `1` exactly on the connections which extend. -/
theorem vector_empty_eq_one_iff {i : C(X, Y)} {M : Type*} {a : singularCohomologyB ℝ X ℝ 1} :
    vector i (∅ : Set M) a = 1 ↔ a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i) := by
  classical
  rw [vector, indicator_apply, Pi.one_apply, ite_eq_left_iff]
  simp

/-- The trivial connection extends over every space. -/
theorem vector_empty_zero (i : C(X, Y)) {M : Type*} : vector i (∅ : Set M) 0 = 1 :=
  vector_empty_eq_one_iff.2 (Submodule.zero_mem _)

/-- The vector of a space with a link that is not empty is zero. -/
theorem vector_of_nonempty (i : C(X, Y)) {M : Type*} {L : Set M} (hL : L.Nonempty) :
    vector i L = 0 :=
  funext fun _ => indicator_of_notMem (fun h => hL.ne_empty h.1) 1

/-- The pull-back of flat connections. -/
abbrev pullback (f : X ≃ₜ Y) : singularCohomologyB ℝ Y ℝ 1 → singularCohomologyB ℝ X ℝ 1 :=
  singularCohomologyB.map ℝ ℝ 1 (f : C(X, Y))

/-- Connections are pulled back along a composite in two steps. -/
theorem pullback_trans (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (a : singularCohomologyB ℝ Z ℝ 1) :
    pullback (f.trans g) a = pullback f (pullback g a) := by
  have h : ((f.trans g : X ≃ₜ Z) : C(X, Z)) = (g : C(Y, Z)).comp (f : C(X, Y)) := rfl
  rw [pullback, h, singularCohomologyB.map_comp, LinearMap.comp_apply]

/-- The pull-back along the identity is the identity. -/
theorem pullback_refl (a : singularCohomologyB ℝ X ℝ 1) :
    pullback (Homeomorph.refl X) a = a := by
  have h : ((Homeomorph.refl X : X ≃ₜ X) : C(X, X)) = ContinuousMap.id X := rfl
  rw [pullback, h, singularCohomologyB.map_id, LinearMap.id_apply]

/-- The vector of a 3-manifold `M` with boundary `S` and a framed link. -/
def filling {E S : ExtendedSurface} (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : Space S.surface.carrier :=
  vector M.toBordismB.outEnd (L : Set M.toBordismB.carrier)

/-- A homeomorphism carries functions on connections along. -/
def transport (f : X ≃ₜ Y) : Space X ≃ₗ[ℂ] Space Y where
  toFun φ a := φ (pullback f a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ a := φ (pullback f.symm a)
  left_inv φ := funext fun a => by
    show φ (pullback f (pullback f.symm a)) = φ a
    rw [← pullback_trans, f.self_trans_symm, pullback_refl]
  right_inv φ := funext fun a => by
    show φ (pullback f.symm (pullback f a)) = φ a
    rw [← pullback_trans, f.symm_trans_self, pullback_refl]

/-- Functions on connections are carried along a composite in two steps. -/
theorem transport_trans (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (φ : Space X) :
    transport (f.trans g) φ = transport g (transport f φ) :=
  funext fun a => congrArg φ (pullback_trans f g a)

/-- A homeomorphism which keeps the vector of a space up to a factor keeps the connections which
extend over it. -/
theorem pullback_mem_range {i : C(X, Y)} {f : X ≃ₜ X} {M : Type*} {c : ℂ}
    (h : transport f (vector i (∅ : Set M)) = c • vector i (∅ : Set M))
    {a : singularCohomologyB ℝ X ℝ 1} (ha : a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i)) :
    pullback f a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i) := by
  have hmem : ∀ a, vector i (∅ : Set M) (pullback f a) = c * vector i (∅ : Set M) a := congrFun h
  have h0 := hmem 0
  rw [show pullback f 0 = 0 from map_zero (singularCohomologyB.map ℝ ℝ 1 _), vector_empty_zero,
    mul_one] at h0
  exact vector_empty_eq_one_iff.1 ((hmem a).trans (by
    rw [← h0, one_mul, vector_empty_eq_one_iff.2 ha]))

/-- Homeomorphisms that correspond under `e` act by maps that correspond. -/
theorem conj_transport {f : X ≃ₜ X} {f' : Y ≃ₜ Y} {e : X ≃ₜ Y} (h : ∀ x, f' (e x) = e (f x)) :
    (transport e).conj (transport f).toLinearMap = (transport f').toLinearMap := by
  refine LinearMap.ext fun φ => ?_
  obtain ⟨ψ, rfl⟩ := (transport e).surjective φ
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (transport_trans f e ψ).symm.trans ((congrArg (transport · ψ)
    (Homeomorph.ext fun x => (h x).symm)).trans (transport_trans e f' ψ))

/-- Homeomorphic pairs of a space and its boundary have the same vector. -/
theorem transport_vector {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] {i : C(X, Y)}
    {i' : C(X', Y')} (e : X ≃ₜ X') (h : Y' ≃ₜ Y) (hi : ∀ x, h (i' (e x)) = i x) {M M' : Type*}
    {L : Set M} {L' : Set M'} (hL : L = ∅ ↔ L' = ∅) :
    transport e (vector i L) = vector i' L' := by
  have hi' : i = (h : C(Y', Y)).comp (i'.comp (e : C(X, X'))) := ContinuousMap.ext fun x =>
    (hi x).symm
  have hinj : ∀ a b, pullback e a = pullback e b → a = b := fun a b hab => by
    rw [← pullback_refl a, ← pullback_refl b, ← e.symm_trans_self, pullback_trans, hab,
      ← pullback_trans]
  refine funext fun a => indicator_const_eq_indicator_const ?_
  rw [mem_ofPred_eq, mem_ofPred_eq, hL]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨singularCohomologyB.map ℝ ℝ 1 (h : C(Y', Y)) c, hinj _ _ ?_⟩
    rw [← hc, hi', singularCohomologyB.map_comp, singularCohomologyB.map_comp]
    rfl
  · rintro ⟨c, rfl⟩
    refine ⟨pullback h.symm c, ?_⟩
    rw [hi', singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
    show pullback e (singularCohomologyB.map ℝ ℝ 1 i' (pullback h (pullback h.symm c))) = _
    rw [← pullback_trans, h.self_trans_symm, pullback_refl]

/-- The classes of the boundary of a 3-manifold that come from an incoming end without points are
those that extend over the 3-manifold. -/
theorem pushLagrangian_of_isEmpty {E S : ClosedOrientedManifold 2} [IsEmpty E.carrier]
    (H : BordismB E S) (L : Submodule ℝ (singularCohomologyB ℝ E.carrier ℝ 1)) :
    H.pushLagrangian L = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 H.outEnd) := by
  rw [pushLagrangian, LinearMap.range_eq_map]
  congr 1
  refine eq_top_iff.2 fun x _ => ?_
  have := subsingleton_singularCohomology_of_isEmpty ℝ ℝ (X := E.carrier) 1
  rw [Submodule.mem_comap, Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1 H.inEnd x) 0]
  exact Submodule.zero_mem _

/-- **Gluing a mapping cylinder.**  The connections that extend over the gluing of a 3-manifold `M`
and the mapping cylinder of `f` are those whose pull-back along `f` extends over `M`. -/
theorem transport_vector_of_isGluing {E S S' : ClosedOrientedManifold 2} {M : BordismB E S}
    {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier} {hf : S.orientation.Preserves S'.orientation f}
    {W : BordismB E S'} {j₁ : M.carrier → W.carrier} {j₂ : (cylinder S').carrier → W.carrier}
    (hg : IsGluing M ((cylinder S').relabelIn f hf) W j₁ j₂) {L : Set M.carrier}
    {K : Set W.carrier} (hK : K = j₁ '' L) :
    transport f.toHomeomorph (vector M.outEnd L) = vector W.outEnd K := by
  have h := hg.pushLagrangian_eq ⊤
  rw [pushLagrangian, pushLagrangian, map_comap_map_inEnd_relabelIn_cylinder, pushLagrangian,
    Submodule.comap_top, Submodule.comap_top, Submodule.map_top, Submodule.map_top] at h
  refine funext fun a => ?_
  have ha : a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.outEnd) ↔
      pullback f.toHomeomorph a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 M.outEnd) := by
    rw [h]
    exact Iff.rfl
  have h1 : pullback f.toHomeomorph a ∈ {a | L = ∅ ∧
      a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 M.outEnd)} ↔
      a ∈ {a | K = ∅ ∧ a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.outEnd)} := by
    rw [mem_ofPred_eq, mem_ofPred_eq, ha, hK, image_eq_empty]
  exact indicator_const_eq_indicator_const h1

section Action

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  (oF : Manifold.Orientation J F)

/-- The mapping class group acts on functions of connections, in particular up to scalars. -/
def action : Surface.Mod oF (∅ : Set F) →*
    (Space F ≃ₗ[ℂ] Space F) ⧸ Subgroup.center (Space F ≃ₗ[ℂ] Space F) :=
  QuotientGroup.lift (Surface.smoothIsotopicToOne oF ∅)
    { toFun f := QuotientGroup.mk (transport (f : F ≃ₜ F))
      map_one' := congrArg QuotientGroup.mk (LinearEquiv.ext fun φ => funext fun a =>
        congrArg φ (pullback_refl a))
      map_mul' f g := congrArg QuotientGroup.mk (LinearEquiv.ext fun φ =>
        transport_trans (g : F ≃ₜ F) (f : F ≃ₜ F) φ) }
    fun f hf => by
      obtain ⟨p⟩ := (Surface.mem_smoothIsotopicToOne.1 hf).isotopicThrough
      have h := singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 ⟨p.toHomotopy⟩
      refine congrArg QuotientGroup.mk (LinearEquiv.ext fun φ => funext fun a => congrArg φ ?_)
      exact (LinearMap.congr_fun h a).trans (pullback_refl a)

variable {oF}

/-- The class of a diffeomorphism acts as the diffeomorphism, up to scalars. -/
theorem action_mk (f : Surface.diffeoGroup oF (∅ : Set F)) :
    action oF (QuotientGroup.mk f) = QuotientGroup.mk (transport (f : F ≃ₜ F)) := rfl

variable [FiniteDimensional ℝ E₀] {g : ℕ} (s : WRT.HeegaardSplitting oF g)

/-- The surface of a splitting of the 3-sphere as the boundary of the closed first handlebody. -/
def side : C(F, ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _)) where
  toFun x := ⟨s.bicollar (x, 0), fun h => lt_irrefl _ ((s.isSplittingCollar.mem_right_iff x 0).1 h)⟩
  continuous_toFun := (s.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)).subtype_mk _

/-- The vector of a framed link of the first handlebody. -/
def handlebody (L : Skein.FramedLink (𝓡 3) s.lower) : Space F :=
  vector (side s) (L : Set s.lower)

/-- The vector of a link of the first handlebody is that of the closed handlebody, as a 3-manifold
with boundary `S`, with this link. -/
theorem transport_vector_side {S : ClosedOrientedManifold 2} {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier}
    {H : BordismB (ClosedOrientedManifold.empty 2) S}
    {j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hj : Continuous j)
    (hi : Function.Injective j)
    (hr : range j = (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)
    (he : ∀ x, j (H.outEnd (e x)) = s.bicollar (x, 0)) {L : Set s.lower} {K : Set H.carrier}
    (hK : j '' K = Subtype.val '' L) :
    transport e.toHomeomorph (vector (side s) L) = vector H.outEnd K := by
  let h : H.carrier ≃ ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _) :=
    (Equiv.ofInjective j hi).trans (Equiv.setCongr hr)
  have hc : Continuous h := hj.subtype_mk _
  refine transport_vector (i := side s) (i' := H.outEnd) e.toHomeomorph hc.homeoOfEquivCompactToT2
    (fun x => Subtype.ext (he x)) ?_
  rw [← image_eq_empty (f := (Subtype.val : s.lower → _)), ← hK, image_eq_empty]

end Action

end FurtherNotions.IsBHMVRepresentation.FlatTheory
