/-
Surgeries of cubes and of the closed manifolds which cap them.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.Congr
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.Exists
import Canon.Lemmas.FiniteTypeFoundations.Capping.Unique
import Canon.Lemmas.FurtherTheory.NullMove.Existence
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.CapSurgery
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.MovedClasper
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# From cubes to closed manifolds

A surgery along a clasper in the interior of a cobordism between discs is a surgery of the closed
manifold which caps it, so `Y_k`-equivalent cobordisms have `Y_k`-equivalent caps.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.exists_isYSurgery_of_isYkSurgery`: a single surgery.
* `FurtherTheorems.FiniteTypeHomologySphere.yEquivalent_of_ykEquivalent`.
-/

open Set Topology TopManifold TopologicalSpace Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

open FiniteTypeFoundations FiniteTypeFoundations.Cobordism

variable {C C' : Cobordism 0 0} {N N' : BordismB.ClosedOrientedManifold 3}

/-- **A surgery of a cube is a surgery of its cap**: if `N` caps `C` and `C'` is the result of
surgery on `C` along a clasper, then some clasper of `N` has a surgery result which caps `C'`. -/
theorem exists_isYSurgery_of_isYkSurgery {k : ℕ} (hN : C.IsCappedBy N) (h : C.IsYkSurgery k C') :
    ∃ N₁ : BordismB.ClosedOrientedManifold 3, IsYSurgery k N N₁ ∧ C'.IsCappedBy N₁ := by
  obtain ⟨P, G, hc, ha, rfl, U, κ, hκ, hs⟩ := h
  obtain ⟨i, j, hi, hj, hu, hb, hs', hp⟩ := hN
  obtain ⟨J, hJ⟩ := C.exists_isSeamGluing_of_capping hi hj hu hb hs'
  have : IsManifold (𝓡 3) 1 N.carrier := IsManifold.of_le (n := ∞) (by simp)
  -- the clasper in the interior of the cobordism as an open part of the cap
  let V : Opens N.carrier := ⟨i '' manifoldInterior 3 C.carrier, isOpen_image_interior hi.injective⟩
  choose e heI he using fun v : V => v.2
  let R : C.InteriorPiece :=
    capPiece hi.injective (keepsPositive_of_isPositiveAlong hi.injective hp) V he
  have hR : P.map '' G.carrier ⊆ range R.map := by
    rintro _ ⟨w, -, rfl⟩
    refine ⟨⟨i (P.map w), _, P.map_mem_interior w, rfl⟩, hi.injective ?_⟩
    exact he _
  obtain ⟨G₁, hc₁, ha₁, hn₁, U₁, κ₁, hκ₁, hs₁⟩ := exists_clasper_of_subset_range hc ha hκ hR
  -- the clasper in the cap
  have hor : R.space.orientation.Preserves N.orientation (Subtype.val : V → N.carrier) :=
    N.orientation.restrictOpens_preserves V
  have hint : ∀ x : V, (x : N.carrier) ∈ (𝓡 3).interior N.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    trivial
  let G₂ : GraphClasper N.orientation (∅ : Set N.carrier) := G₁.map N.orientation ∅
    (Subtype.val : V → N.carrier) contMDiff_subtype_val Subtype.val_injective hor hint
    fun _ => Iff.rfl
  have hκ₂ := GraphClasper.IsSurgeryTube.map (o' := N.orientation) (γ' := ∅)
    contMDiff_subtype_val Subtype.val_injective hor hint (fun _ => Iff.rfl) hκ₁
  have hcar : G₂.carrier = Subtype.val '' G₁.carrier := GraphClasper.carrier_map _ _ _ _ _ _
  have hc₂ : IsConnected G₂.carrier := hcar ▸ hc₁.image _ continuous_subtype_val.continuousOn
  obtain ⟨N₁, f, ν, hf⟩ := FurtherTheory.NullMove.exists_isFramedSurgery N (ι := Unit)
    (fun _ => hκ₂) fun _ _ h => (h rfl).elim
  have hf' : IsFramedSurgery N.orientation (fun x => i ∘ R.map ∘ κ₁ x) N₁.orientation f
      fun x => ν ⟨(), x⟩ := by
    have hi' : ∀ x, (i ∘ R.map ∘ κ₁ x : ℝ × ℂ → N.carrier) = Subtype.val ∘ κ₁ x := fun x =>
      funext fun q => he (κ₁ x q)
    simp only [hi']
    exact hf.reindex (Equiv.uniqueSigma fun _ : Unit => Fin G₂.numEdges × Bool).symm
  exact ⟨N₁, ⟨G₂, hc₂, (GraphClasper.isAllowable_iff_of_isConnected hc₂).2
    ((GraphClasper.isAllowable_iff_of_isConnected hc₁).1 ha₁), hn₁,
    hκ₂.isSurgeryResult_of_isTubeRegluing (hf.reindex
      (Equiv.uniqueSigma fun _ : Unit => Fin G₂.numEdges × Bool).symm).2⟩,
    isCappedBy_of_isFramedSurgery hJ hp hκ₁.isFramedTubes (hs₁ _ hs) hf'⟩

/-- A closed manifold which caps a cobordism is connected. -/
theorem connectedSpace_of_isCappedBy (h : C.IsCappedBy N) : ConnectedSpace N.carrier := by
  obtain ⟨i, j, hi, hj, hu, hb, hs, -⟩ := h
  obtain ⟨J, hJ⟩ := C.exists_isSeamGluing_of_capping hi hj hu hb hs
  have := C.connectedSpace
  have : PathConnectedSpace (modelSurface 0 0) := pathConnectedSpace_modelSurface_zero
  exact hJ.connectedSpace

/-- **The cap is unique** up to orientation-preserving diffeomorphism, and the same for equivalent
cobordisms. -/
theorem diffeomorphic_of_isCappedBy (hN : C.IsCappedBy N) (hN' : C'.IsCappedBy N')
    (h : (Quot.mk _ C : CobordismClass 0 0) = Quot.mk _ C') :
    N.orientation.Diffeomorphic N'.orientation := by
  have : ConnectedSpace N.carrier := connectedSpace_of_isCappedBy hN
  obtain ⟨F, hF⟩ := (hN.congr (Cobordism.equivalent_of_mk_eq h)).exists_homeomorph hN'
  exact Manifold3.diffeomorphic_of_homeomorphPreserves hF

/-- **`Y_k`-equivalent cubes have `Y_k`-equivalent caps.** -/
theorem yEquivalent_of_ykEquivalent {k : ℕ} (hN : C.IsCappedBy N) (hN' : C'.IsCappedBy N')
    (h : YkEquivalent k (Quot.mk _ C) (Quot.mk _ C')) : YEquivalent k N N' := by
  suffices key : ∀ a b : CobordismClass 0 0, YkEquivalent k a b →
      ∀ (C C' : Cobordism 0 0) (N N' : BordismB.ClosedOrientedManifold 3), Quot.mk _ C = a →
        Quot.mk _ C' = b → C.IsCappedBy N → C'.IsCappedBy N' → YEquivalent k N N' from
    key _ _ h C C' N N' rfl rfl hN hN'
  intro a b hab
  induction hab with
  | rel a b h =>
    obtain ⟨A, B, rfl, rfl, hAB⟩ := h
    intro C C' N N' hC hC' hN hN'
    obtain ⟨N₀, hN₀⟩ := A.exists_isCappedBy
    obtain ⟨N₁, hY, hN₁⟩ := exists_isYSurgery_of_isYkSurgery hN₀ hAB
    exact ((YEquivalent.of_diffeomorphic k (diffeomorphic_of_isCappedBy hN hN₀ hC)).trans
      (.of_isYSurgery hY)).trans
        (.of_diffeomorphic k (diffeomorphic_of_isCappedBy hN₁ hN' hC'.symm))
  | refl a =>
    intro C C' N N' hC hC' hN hN'
    exact .of_diffeomorphic k (diffeomorphic_of_isCappedBy hN hN' (hC.trans hC'.symm))
  | symm a b _ ih => exact fun C C' N N' hC hC' hN hN' => (ih C' C N' N hC' hC hN' hN).symm
  | trans a b c _ _ ih ih' =>
    intro C C' N N' hC hC' hN hN'
    obtain ⟨B, rfl⟩ := Quot.exists_rep b
    obtain ⟨N₀, hN₀⟩ := B.exists_isCappedBy
    exact (ih C B N N₀ hC rfl hN hN₀).trans (ih' B C' N₀ N' rfl hC' hN₀ hN')

end FurtherTheorems.FiniteTypeHomologySphere

end
