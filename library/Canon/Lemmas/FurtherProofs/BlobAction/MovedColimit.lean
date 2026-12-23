/-
Families of homeomorphisms do not matter in homotopy colimits over moved regions.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.HomotopyColimit
import Canon.Lemmas.FurtherProofs.BlobAction.MovedParts

/-!
# The homotopy colimit over moved regions

## Main definitions

* `FurtherProofs.BlobAction.Coefficients.overHom`: monotone maps induce maps of pullbacks.

## Main results

* `FurtherProofs.BlobAction.homotopy_movedLike`: on the homotopy colimit of a functor over moved
  regions, the map that brings all regions to rest is homotopic to the identity.
-/

open CategoryTheory OrderChains PLFamily Set Topology

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction

section Over

variable {k : Type u} [CommRing k] {K P₁ P₂ : Type v} [Preorder K] [Preorder P₁] [Preorder P₂]
  (L : Coefficients.{u, v, w} k K) {π₁ : P₁ →o K} {π₂ : P₂ →o K} {S₁ : Set P₁} {S₂ : Set P₂}
  {V₁ : P₁} {V₂ : P₂}

/-- The map of the pullbacks of a functor given by a monotone map. -/
def Coefficients.overHom (f : P₁ →o P₂) (hf : ∀ a, π₁ a ≤ π₂ (f a)) :
    CoefficientsHom (L.comp π₁) (L.comp π₂) f where
  app n a := L.res n (hf a)
  res_app n _ _ _ x := (L.res_res n _ _ x).trans (L.res_res n _ _ x).symm
  d_app n a x := L.d_res n (hf a) x

variable {L} {f : P₁ →o P₂} (hf : ∀ a, π₁ a ≤ π₂ (f a)) (hS : ∀ a ∈ S₁, f a ∈ S₂)

theorem chains_overHom_label (n : ℕ) {w₀ : K} (hw : w₀ ≤ π₁ V₁) {m : ℕ} {l : List P₁}
    (hl : l ∈ listsOver π₁ S₁ w₀ V₁ m) (x : ∀ i, L.X i w₀) :
    (L.overHom f hf).chains hS n V₁ (label L π₁ S₁ w₀ n l V₁ x) =
      label L π₂ S₂ w₀ n (l.map f) (f V₁) x := by
  induction l generalizing n V₁ m with
  | nil =>
    rw [label_nil n hw, List.map_nil, label_nil n (hw.trans (hf V₁)), CoefficientsHom.chains_coeff]
    exact congrArg _ (L.res_res n _ _ _)
  | cons q l ih =>
    obtain rfl : l.length + 1 = m := hl.2.1
    obtain ⟨hq, hqV, hwq, hl'⟩ := cons_mem_listsOver.1 hl
    cases n with
    | zero => exact map_zero _
    | succ n =>
      rw [label_cons n hq hqV, List.map_cons, label_cons n (hS q hq) (f.monotone hqV),
        CoefficientsHom.chains_cons, ih n hwq hl']

theorem mapChains_eq_chainsAt (hV : f V₁ ≤ V₂) (n : ℕ) (y : (L.comp π₁).chains S₁ n V₁) :
    mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f n y = (L.overHom f hf).chainsAt hS hV n y := by
  refine LinearMap.congr_fun (f := mapChains L π₁ π₂ S₁ S₂ V₁ V₂ f n)
    (g := (L.overHom f hf).chainsAt hS hV n) (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
  rw [mapChains_label hf hS hV n hw hl, CoefficientsHom.chainsAt, LinearMap.comp_apply,
    chains_overHom_label hf hS n hw hl, resChains_label n hV (hw.trans (hf V₁)) fun b hb => ?_]
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact ⟨hS a (hl.2.2 a ha).1, f.monotone (hl.2.2 a ha).2.1⟩

end Over

variable {X V J K : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype J] [DecidableEq J] [Preorder K] {O : K →o Set X} {ι : X → V} {j₀ : J} {A : Set X}
  {k : Type u} [CommRing k] (L : Coefficients.{u, 0, w} k K) {U : Set K}

/-- The map of moved regions that moves all of them like `b`. -/
def likeHom (b : MovedRegion O ι j₀ A) : CoefficientsHom (L.comp (MovedRegion.regionHom O ι j₀ A))
    (L.comp (MovedRegion.regionHom O ι j₀ A))
    ((movedLike b).comp (MovedRegion.regionHom O ι j₀ A)) :=
  L.overHom _ fun _ => le_rfl

theorem movedLike_mem (b : MovedRegion O ι j₀ A) :
    ∀ a ∈ MovedRegion.regionHom O ι j₀ A ⁻¹' U, (movedLike b).comp
      (MovedRegion.regionHom O ι j₀ A) a ∈ MovedRegion.regionHom O ι j₀ A ⁻¹' U :=
  fun _ h => h

theorem movedLike_self_le (b : MovedRegion O ι j₀ A) :
    (movedLike b).comp (MovedRegion.regionHom O ι j₀ A) b ≤ b :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

variable [CompactSpace X] [FiniteDimensional ℝ V] (hι : IsEmbedding ι) {𝒮 : Set (Set K)}
  (h𝒮 : 𝒮.Nonempty) (hH : ∀ v, ∀ S ∈ 𝒮, ∃ S' ∈ 𝒮, S' ⊆ S ∧ Enlarges O A v S' S)
  (hU : ∀ S ∈ 𝒮, S ⊆ U) (hL : ∀ S ∈ 𝒮, ∀ v ∈ U, ContractsBelow (L.resolution S) v ⊤)

include hι h𝒮 hH hU hL in
/-- **Families of homeomorphisms do not matter.**  Over the whole space, the map that brings all
regions to rest is homotopic to the identity of the homotopy colimit over moved regions. -/
theorem homotopy_movedLike (b : MovedRegion O ι j₀ A) [∀ n, Subsingleton (L.X n b.region)] :
    Nonempty (Homotopy (𝟙 ((L.comp (MovedRegion.regionHom O ι j₀ A)).hocolim
      (MovedRegion.regionHom O ι j₀ A ⁻¹' U) b))
      ((likeHom L b).hocolim (movedLike_mem b) (movedLike_self_le b))) := by
  obtain ⟨S₀, hS₀⟩ := h𝒮
  obtain ⟨h, -, h1⟩ := exists_homotopy_movedRegion L hι (𝒮 := insert U 𝒮) (U := U) (S := U)
    (fun v S hS => by
      rcases hS with rfl | hS
      · obtain ⟨S', hS', hS'S, hE⟩ := hH v S₀ hS₀
        refine ⟨S', .inr hS', hS'S.trans (hU S₀ hS₀), fun F _ _ r hr p => ?_⟩
        obtain ⟨D, hD, e, he⟩ := hE F r hr p
        exact ⟨D, hD, e, fun a => ⟨(he a).1, hU S₀ hS₀ (he a).2.1, (he a).2.2⟩⟩
      · obtain ⟨S', hS', h⟩ := hH v S hS
        exact ⟨S', .inr hS', h⟩)
    (fun S hS => hS.elim (fun h => h.subset) (hU S))
    (fun S hS v hv => by
      rcases hS with rfl | hS
      exacts [contractsBelow_of_mem L hv _, hL S hS v hv]) (.inl rfl) b
  refine ⟨(Homotopy.ofEq (CoefficientsHom.hocolim_id (fun _ h => h) le_rfl).symm).trans
    (homotopy_hocolimHom _ _ _ _ (K := h) (fun n x => ?_) fun n y => ?_).some⟩
  · have : x = 0 := Subsingleton.elim (α := L.X n b.region) _ _
    rw [this, map_zero, map_zero, map_zero]
  · exact (h1 n y).trans (congrArg₂ (· - ·)
      ((Coefficients.resChains_self _ _ _ _).trans (CoefficientsHom.chains_id _ _ _ y)).symm
      (mapChains_eq_chainsAt _ (movedLike_mem b) (movedLike_self_le b) (n + 1) y))

end FurtherProofs.BlobAction

end
