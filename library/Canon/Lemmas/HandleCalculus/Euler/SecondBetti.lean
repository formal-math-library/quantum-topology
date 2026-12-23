/-
The second Betti number of a space cut into three one-handlebodies.
-/
import Canon.Lemmas.HandleCalculus.Euler.Pieces
import Canon.Lemmas.HandleCalculus.Model.Halves
import Canon.Lemmas.Manifold3.HandlebodyHomology
import Canon.Lemmas.Manifold3.HeegaardRank
import Canon.Lemmas.SingularHomology.CoverSquare
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The second Betti number of a space cut into three pieces

The first homology of the boundary of a one-handlebody injects into the first homology of the
handlebody.  So in a space cut into three one-handlebodies all second homology comes from two of
the pieces, and there the Mayer–Vietoris sequence embeds it in the first homology of the common
handlebody of genus `g`.  Hence the second Betti number is at most `g`.

## Main results

* `HandleCalculus.injective_map_frontier_model`.
* `HandleCalculus.IsCutInThree.bettiNumber_two_le`.
-/

open Set Topology AlgebraicTopology Manifold3 SingularHomology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus

private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

section Cover

variable {Y : Type} [TopologicalSpace Y] {U V : Set Y}

/-- The homology of the whole space as a subspace. -/
theorem bettiNumber_eq_rank_univ (n : ℕ) :
    bettiNumber n Y = Module.rank ℤ (subspaceHomology Zc (univ : Set Y) n) := by
  rw [bettiNumber_eq_rank]
  exact (singularHomologyLinearEquivOfHomeomorph Zc n (Homeomorph.Set.univ Y)).rank_eq.symm

/-- If two open sets have no homology in a degree, the homology of their union in this degree
embeds in that of their intersection in the degree below. -/
theorem bettiNumber_succ_le_inter (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ)
    [Subsingleton (subspaceHomology Zc U (n + 1))] [Subsingleton (subspaceHomology Zc V (n + 1))] :
    bettiNumber (n + 1) Y ≤ bettiNumber n ↥(U ∩ V) := by
  rw [bettiNumber_eq_rank_univ, bettiNumber_eq_rank]
  exact LinearMap.rank_le_of_injective _
    (IsCoverSquare.bd_injective Zc ⟨hU, hV, rfl, hUV⟩ n)

/-- If an open set has no homology in a degree and the intersection with another injects in the
degree below, the homology of their union in this degree comes from the other. -/
theorem bettiNumber_succ_le_left (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ)
    [Subsingleton (subspaceHomology Zc V (n + 1))]
    (hi : Function.Injective (subspaceHomologyIncl Zc (inter_subset_right : U ∩ V ⊆ V) n)) :
    bettiNumber (n + 1) Y ≤ bettiNumber (n + 1) U := by
  have s : IsCoverSquare (U ∩ V) U V univ := ⟨hU, hV, rfl, hUV⟩
  rw [bettiNumber_eq_rank_univ, bettiNumber_eq_rank]
  refine LinearMap.rank_le_of_surjective (subspaceHomologyIncl Zc s.left_subset (n + 1)) fun x => ?_
  obtain ⟨u, v, rfl⟩ := (s.bd_eq_zero_iff Zc n x).1
    (hi ((s.incl_right_bd Zc n x).trans (map_zero _).symm))
  exact ⟨u, by rw [Subsingleton.elim v 0, map_zero, sub_zero]⟩

end Cover

/-- A space of the homotopy type of a handlebody has no second homology. -/
theorem subsingleton_homology_two {S : Type} [TopologicalSpace S] {g : ℕ}
    (e : ContinuousMap.HomotopyEquiv S (handlebody g)) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zc).obj (TopCat.of S)) := by
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zc).obj
      (TopCat.of (handlebody g))) :=
    subsingleton_homology_of_homeomorph_handlebody le_rfl (Homeomorph.refl _)
  exact (singularHomologyLinearEquivOfHomotopyEquiv Zc 2 e).toEquiv.subsingleton

/-- The first Betti number of a handlebody is its genus. -/
theorem bettiNumber_one_of_homeomorph_handlebody {S : Type} [TopologicalSpace S] {g : ℕ}
    (e : S ≃ₜ handlebody g) : bettiNumber 1 S = g := by
  obtain ⟨N, hN, hχ⟩ := hasFiniteEuler_of_homeomorph_handlebody e
  have : PathConnectedSpace (handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  have : PathConnectedSpace S := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have h2 : ∀ n, 2 ≤ n → bettiNumber n S = 0 := fun n hn => by
    rw [bettiNumber_eq_of_homotopyEquiv n e.toHomotopyEquiv]
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Zc).obj
        (TopCat.of (handlebody g))) :=
      subsingleton_homology_of_homeomorph_handlebody hn (Homeomorph.refl _)
    exact bettiNumber_eq_zero_of_subsingleton n _
  rw [eulerCharacteristic_eq_sum_range 2 h2, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_zero_of_pathConnectedSpace] at hχ
  have := hN.1 1
  have hfin : bettiNumber 1 S < Cardinal.aleph0 := by
    rw [bettiNumber_eq_rank]
    exact Module.rank_lt_aleph0 ℤ _
  rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin]
  have : ((bettiNumber 1 S).toNat : ℤ) = g := by
    simp at hχ
    linarith
  exact_mod_cast this

/-- **The first homology of the boundary of a one-handlebody injects** into that of the
handlebody.  One half of the boundary is a section of the projection to the handlebody of
dimension three, and every loop of the boundary moves into this half. -/
theorem injective_map_frontier_model (k : ℕ) :
    Function.Injective (integralH1.map (X := frontier (Trisection.model k))
      (Y := Trisection.model k) ⟨inclusion (Model.isClosed_model k).frontier_subset,
        continuous_inclusion _⟩) := by
  set i : C(frontier (Trisection.model k), Trisection.model k) :=
    ⟨inclusion (Model.isClosed_model k).frontier_subset, continuous_inclusion _⟩
  obtain ⟨e, he, -⟩ := Model.exists_homeomorph_half k (one_pow 2)
  let s : C(smoothHandlebody k, frontier (Trisection.model k)) :=
    ⟨fun y => (e.symm y : frontier (Trisection.model k)),
      continuous_subtype_val.comp e.symm.continuous⟩
  have hs : IsEmbedding s := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hr : range s = Model.half k 1 := by
    rw [show (s : smoothHandlebody k → _) = Subtype.val ∘ e.symm from rfl, range_comp,
      e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hrs : ((OneHandlebody.forget k).comp i).comp s = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => Subtype.ext
      ((he (e.symm y)).symm.trans (congrArg Subtype.val (e.apply_symm_apply y)))
  have : PathConnectedSpace (frontier (Trisection.model k)) :=
    isPathConnected_iff_pathConnectedSpace.1 (Model.isPathConnected_frontier k)
  obtain ⟨y⟩ : Nonempty (smoothHandlebody k) :=
    (isPathConnected_smoothHandlebody k).nonempty.to_subtype
  have hsurj : Function.Surjective (integralH1.map s) := fun x => by
    obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (ψ := ULift.moduleEquiv) (s y) x
    induction p using Additive.rec with | ofMul p =>
    induction p using Path.Homotopic.Quotient.ind with | _ γ =>
    obtain ⟨q, hq, hqγ⟩ := (Model.isHeegaardSplitting_halves k).1.exists_path_fst_homotopic γ
      (hr ▸ mem_range_self y) (hr ▸ mem_range_self y)
    have := integralH1.loopClass_mem_range_map hs q fun t => hr ▸ hq t
    rwa [show Path.Homotopic.Quotient.mk q = Path.Homotopic.Quotient.mk γ from
      Path.Homotopic.Quotient.eq.2 hqγ] at this
  have hinj : Function.Injective (integralH1.map ((OneHandlebody.forget k).comp i)) := by
    refine hsurj.forall₂.2 fun a b hab => ?_
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, hrs, integralH1.map_id] at hab
    exact congrArg _ hab
  rw [integralH1.map_comp] at hinj
  exact Function.Injective.of_comp hinj

namespace IsCutInThree

variable {X : Type} [TopologicalSpace X] {g : ℕ} {k : Fin 3 → ℕ} {P : Fin 3 → Set X}

/-- The first homology of the boundary of a piece injects into that of the piece. -/
theorem injective_map_rim (h : IsCutInThree g k P) (c : Fin 3) :
    Function.Injective (integralH1.map (X := ↥(P c ∩ (P (c + 1) ∪ P (c + 2)))) (Y := P c)
      ⟨inclusion inter_subset_left, continuous_inclusion _⟩) := by
  obtain ⟨e, he⟩ := h.piece c
  set j : C(↥(P c ∩ (P (c + 1) ∪ P (c + 2))), P c) :=
    ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  have hsub := (Model.isClosed_model (k c)).frontier_subset
  let u : C(↥(P c ∩ (P (c + 1) ∪ P (c + 2))), frontier (Trisection.model (k c))) :=
    ⟨fun x => ⟨e.symm (j x), (he _).1 (by rw [e.apply_symm_apply]; exact x.2.2)⟩, by fun_prop⟩
  let v : C(frontier (Trisection.model (k c)), ↥(P c ∩ (P (c + 1) ∪ P (c + 2)))) :=
    ⟨fun y => ⟨e ⟨y, hsub y.2⟩, (e _).2, (he _).2 y.2⟩, by fun_prop⟩
  have hvu : v.comp u = ContinuousMap.id _ :=
    ContinuousMap.ext fun x =>
      Subtype.ext (congrArg (fun y : P c => (y : X)) (e.apply_symm_apply (j x)))
  have hu : Function.Injective (integralH1.map u) := fun a b hab => by
    have := congrArg (integralH1.map v) hab
    rwa [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, hvu, integralH1.map_id] at this
  have hcomp := (injective_map_frontier_model (k c)).comp hu
  rw [← LinearMap.coe_comp, ← integralH1.map_comp] at hcomp
  have : (⟨inclusion hsub, continuous_inclusion hsub⟩ :
      C(frontier (Trisection.model (k c)), Trisection.model (k c))).comp u =
        (e.symm : C(P c, Trisection.model (k c))).comp j := rfl
  rw [this, integralH1.map_comp] at hcomp
  exact Function.Injective.of_comp hcomp

/-- **The second Betti number is at most the genus.** -/
theorem bettiNumber_two_le [T2Space X] (h : IsCutInThree g k P) : bettiNumber 2 X ≤ g := by
  obtain ⟨U, hU, hUV, ⟨eU⟩, ⟨eV⟩, eI, j, hj⟩ := h.exists_cover
  have := subsingleton_homology_two eV
  have hinj : Function.Injective (subspaceHomologyIncl Zc
      (inter_subset_right : U ∩ (P 1 ∪ P 2)ᶜ ⊆ (P 1 ∪ P 2)ᶜ) 1) := by
    set i : C(↥(U ∩ (P 1 ∪ P 2)ᶜ), ↥(P 1 ∪ P 2)ᶜ) :=
      ⟨inclusion inter_subset_right, continuous_inclusion _⟩
    have he : Function.Surjective (integralH1.map eI.toFun) :=
      integralH1.surjective_map_of_comp_homotopic_id eI.right_inv
    have hr := h.injective_map_rim 0
    refine he.forall₂.2 fun a b hab => congrArg _ (hr ?_)
    have h' := congrArg (integralH1.map j) (show integralH1.map i _ = integralH1.map i _ from hab)
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply, integralH1.map_eq_of_homotopic hj] at h'
    exact h'
  obtain ⟨U₁, U₂, hU₁, hU₂, hU₁₂, ⟨e₁⟩, ⟨e₂⟩, ⟨e₁₂⟩⟩ := h.exists_cover_pieces
  obtain ⟨p₁⟩ := h.nonempty_homotopyEquiv_piece 1
  obtain ⟨p₂⟩ := h.nonempty_homotopyEquiv_piece 2
  have := subsingleton_homology_two (e₁.trans p₁)
  have := subsingleton_homology_two (e₂.trans p₂)
  obtain ⟨f, -⟩ := h.face 2
  calc bettiNumber 2 X ≤ bettiNumber 2 U := bettiNumber_succ_le_left hU
        ((h.isClosed_piece 1).union (h.isClosed_piece 2)).isOpen_compl hUV 1 hinj
    _ = bettiNumber 2 ↥(P 1 ∪ P 2) := bettiNumber_eq_of_homotopyEquiv 2 eU
    _ ≤ bettiNumber 1 ↥(U₁ ∩ U₂) := bettiNumber_succ_le_inter hU₁ hU₂ hU₁₂ 1
    _ = bettiNumber 1 ↥(P 1 ∩ P 2) := bettiNumber_eq_of_homotopyEquiv 1 e₁₂
    _ = g := bettiNumber_one_of_homeomorph_handlebody f

end IsCutInThree

end HandleCalculus

end
