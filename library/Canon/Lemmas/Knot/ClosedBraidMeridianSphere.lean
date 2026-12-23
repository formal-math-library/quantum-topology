/-
The meridians of a closed braid in the 3-sphere.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Braid.ClosedBraidMeridian
import Canon.Lemmas.Knot.SphereComplementGroup

/-!
# The meridians of a closed braid in the 3-sphere

The inverse stereographic projection carries a closed braid of `ℝ³` into the 3-sphere.  It
carries flat charts to flat charts and meridians to meridians, and induces an isomorphism of
the groups of the complements, so the presentation of the group of a closed braid with its
meridians holds in the 3-sphere as well.

* `BranchedCover.FlatChart.image`: the image of a flat chart under an open embedding.
* `Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_flatChart_sphere`: the presentation of
  the group of a closed braid in the 3-sphere, with the meridians of flat charts conjugate to
  the generators or to their inverses.
-/

open Set Topology Metric

open scoped Manifold

noncomputable section

namespace BranchedCover

namespace FlatChart

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {B : Set X}

/-- The image of a flat chart of `(X, B)` under an open embedding `f` of `X` into `Y`: the flat
chart of `(Y, f '' B)` on the image of the domain, with the coordinates of the preimage. -/
def image (c : FlatChart X B) {f : X → Y} (hf : IsOpenEmbedding f) : FlatChart Y (f '' B) where
  source := f '' c.source
  isOpen_source := hf.isOpenMap _ c.isOpen_source
  toHomeomorph := (hf.isEmbedding.homeomorphImage c.source).symm.trans c.toHomeomorph
  mem_iff := by
    intro y
    obtain ⟨v, rfl⟩ := (hf.isEmbedding.homeomorphImage c.source).surjective y
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← c.mem_iff]
    exact ⟨fun ⟨z, hz, hzv⟩ => hf.injective hzv ▸ hz, fun hv => ⟨v, hv, rfl⟩⟩

/-- The points `(exp (i θ), 0)` of the image of a flat chart are the images of those of the
chart. -/
theorem coe_circlePt_image (c : FlatChart X B) {f : X → Y} (hf : IsOpenEmbedding f) (θ : ℝ) :
    ((c.image hf).circlePt θ : Y) = f (c.circlePt θ) :=
  rfl

end FlatChart

end BranchedCover

namespace Braid

open BranchedCover FundamentalGroup

/-- **The meridians of a closed braid in the 3-sphere.**  The image in the 3-sphere, under the
inverse stereographic projection, of the closed braid `L` of a non-empty word `w` on `n` strands
is covered by finitely many flat charts, each attached to a strand `k j`, and the group of its
complement, at any base point, has the presentation by the Artin relators of `w` in which the
meridian of the `j`-th chart, carried to the base point along any path of the complement, is
conjugate to the generator `x_(k j)` or to its inverse. -/
theorem IsClosedBraid.exists_mulEquiv_presentedGroup_flatChart_sphere {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) (x : ↥(Knot.stereoInv '' L.carrier)ᶜ) :
    IsPathConnected (Knot.stereoInv '' L.carrier)ᶜ ∧
      ∃ (e : PresentedGroup (Set.range (artinRelator w)) ≃*
          FundamentalGroup ↥(Knot.stereoInv '' L.carrier)ᶜ x)
        (J : Type) (_ : Finite J) (k : J → Fin n)
        (c : J → FlatChart (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Knot.stereoInv '' L.carrier)),
        Function.Surjective k ∧ Knot.stereoInv '' L.carrier ⊆ ⋃ j, (c j).source ∧
          ∀ (j : J) (γ : Path (c j).base x),
            IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
                (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian)))
              (e (PresentedGroup.of (k j))) ∨
            IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
                (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian)))
              (e (PresentedGroup.of (k j)))⁻¹ := by
  have hC : IsCompact L.carrier := L.isCompact_carrier
  obtain ⟨z₀, hz₀⟩ := (Set.ne_univ_iff_exists_notMem _).mp hC.ne_univ
  obtain ⟨hpc, e₀, J, hJ, k, c₀, hk, hcover, hmer⟩ :=
    hL.exists_mulEquiv_presentedGroup_flatChart hw ⟨z₀, hz₀⟩
  have hconn := Knot.isPathConnected_compl_image_stereoInv hC hpc
  refine ⟨hconn, ?_⟩
  have hA : IsClosed (Knot.stereoInv '' L.carrier) :=
    (hC.image Knot.continuous_stereoInv).isClosed
  have hpole : Knot.spherePole ∉ Knot.stereoInv '' L.carrier := by
    rintro ⟨z, -, hz⟩
    have h1 : Knot.stereoInv z ∈ range Knot.stereoInv := mem_range_self z
    rw [Knot.range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  have hAC : ∀ z, Knot.stereoInv z ∈ Knot.stereoInv '' L.carrier ↔ z ∈ L.carrier := fun z =>
    ⟨fun ⟨z', hz', h⟩ => Knot.stereoInv_injective h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  have : PathConnectedSpace ↥(Knot.stereoInv '' L.carrier)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hconn
  have : PathConnectedSpace ↥L.carrierᶜ := isPathConnected_iff_pathConnectedSpace.1 hpc
  -- the map of complements, an isomorphism of the groups
  let ι : C(↥L.carrierᶜ, ↥(Knot.stereoInv '' L.carrier)ᶜ) :=
    ⟨fun z => ⟨Knot.stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (Knot.continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hbij := Knot.map_bijective_of_coe_eq_stereoInv hA hpole hAC ι (fun _ => rfl) ⟨z₀, hz₀⟩
  let e₁ : FundamentalGroup ↥L.carrierᶜ ⟨z₀, hz₀⟩ ≃*
      FundamentalGroup ↥(Knot.stereoInv '' L.carrier)ᶜ (ι ⟨z₀, hz₀⟩) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι ⟨z₀, hz₀⟩) hbij
  let p : Path (ι ⟨z₀, hz₀⟩) x := PathConnectedSpace.somePath _ _
  have hE : ∀ g, (e₁.trans (fundamentalGroupMulEquivOfPath p)) g =
      fundamentalGroupMulEquivOfPath p (FundamentalGroup.map ι ⟨z₀, hz₀⟩ g) := fun g => rfl
  refine ⟨e₀.trans (e₁.trans (fundamentalGroupMulEquivOfPath p)), J, hJ, k,
    fun j => (c₀ j).image Knot.isOpenEmbedding_stereoInv, hk, ?_, fun j γ => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨j, z, hj, rfl⟩
  · let γ₀ : Path (c₀ j).base ⟨z₀, hz₀⟩ := PathConnectedSpace.somePath _ _
    -- the meridian of the image chart, carried along `γ`, is conjugate to the image of the
    -- meridian of the chart carried along `γ₀`
    have key : IsConj (fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk
          ((c₀ j).image Knot.isOpenEmbedding_stereoInv).meridian)))
        ((e₁.trans (fundamentalGroupMulEquivOfPath p)) (fundamentalGroupMulEquivOfPath γ₀
          (fromPath (Path.Homotopic.Quotient.mk (c₀ j).meridian)))) := by
      have h1 : (e₁.trans (fundamentalGroupMulEquivOfPath p)) (fundamentalGroupMulEquivOfPath γ₀
            (fromPath (Path.Homotopic.Quotient.mk (c₀ j).meridian))) =
          fundamentalGroupMulEquivOfPath ((γ₀.map ι.continuous).trans p)
            (fromPath (Path.Homotopic.Quotient.mk ((c₀ j).meridian.map ι.continuous))) := by
        rw [hE, map_fundamentalGroupMulEquivOfPath, fundamentalGroupMulEquivOfPath_trans]
        rfl
      rw [h1]
      exact isConj_fundamentalGroupMulEquivOfPath _ _ (fun t => Subtype.ext rfl) γ _
    rcases hmer j γ₀ with h | h
    · left
      exact key.trans ((e₁.trans (fundamentalGroupMulEquivOfPath p)).toMonoidHom.map_isConj h)
    · right
      have h2 := (e₁.trans (fundamentalGroupMulEquivOfPath p)).toMonoidHom.map_isConj h
      rw [map_inv] at h2
      exact key.trans h2

end Braid
