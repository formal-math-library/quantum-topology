/-
Systems of meridian discs, in the proofs and officially.
-/
import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Published3.HeegaardDiagram.MeridianDiscs

/-!
# Systems of meridian discs

In the proofs each of the curves bounds a disc with a product neighbourhood of its own, and the
neighbourhoods are disjoint.  Officially there is one embedding of all the neighbourhoods.  In a
handlebody that is a Hausdorff space the two conditions are equivalent.

## Main results

* `Published3.Links.boundsDiscSystem_iff`: the equivalence.
-/

open Set Metric Topology Function

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M]

/-- The component of a point of a part of a subspace is its component in the whole space. -/
theorem nonempty_connectedComponent_homeomorph {H A : Set M} {B : Set H}
    (hA : A = Subtype.val '' B) (x : B) :
    Nonempty (connectedComponent x ≃ₜ connectedComponentIn A (x.1 : M)) := by
  subst hA
  let h : B ≃ₜ (Subtype.val '' B : Set M) := IsEmbedding.subtypeVal.homeomorphImage B
  have hx : (x.1 : M) ∈ Subtype.val '' B := ⟨x.1, x.2, rfl⟩
  have h1 : connectedComponentIn (Subtype.val '' B) (x.1 : M) =
      Subtype.val '' (h '' connectedComponent x) := by
    rw [connectedComponentIn_eq_image hx, ← connectedComponentIn_univ x,
      h.image_connectedComponentIn (mem_univ x), image_univ, h.range_coe, connectedComponentIn_univ]
    rfl
  rw [h1]
  exact ⟨(h.isEmbedding.homeomorphImage _).trans (IsEmbedding.subtypeVal.homeomorphImage _)⟩

/-- **The curves on the boundary of a Hausdorff handlebody** which bound a system of discs in the
proofs are those which do so officially. -/
theorem boundsDiscSystem_iff {n : ℕ} {U F : Set M} [T2Space U] {c : Fin n → Set M} :
    Canon.Floer.Heegaard.BoundsDiscSystem U F c ↔ HeegaardDiagram.BoundMeridianDiscs U F c := by
  let φ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let ψ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    φ.toHomeomorph.subtype fun z => by simp
  have hψ (z) : ‖(ψ z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ := φ.norm_map z
  -- the middle circles and the rest of the handlebody, for matching thickenings
  have hc (e : Fin n → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → M)
      (G : Fin n × closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → U)
      (h : ∀ i z t, (G (i, z, t) : M) = e i (ψ z, t)) (i : Fin n) :
      (fun p => (G p : M)) '' {p | p.1 = i ∧ ‖(p.2.1 : ℂ)‖ = 1 ∧ (p.2.2 : ℝ) = 0} =
        e i '' {z | ‖(z.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (z.2 : ℝ) = 0} := by
    ext x
    constructor
    · rintro ⟨⟨_, z, t⟩, ⟨rfl, hz, ht⟩, rfl⟩
      exact ⟨(ψ z, t), ⟨(hψ z).trans hz, ht⟩, (h _ z t).symm⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      refine ⟨(i, ψ.symm z, t), ⟨rfl, ?_, ht⟩, (h i _ t).trans (by rw [ψ.apply_symm_apply])⟩
      rw [← hψ, ψ.apply_symm_apply]
      exact hz
  have hA (e : Fin n → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → M)
      (G : Fin n × closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → U)
      (h : ∀ i z t, (G (i, z, t) : M) = e i (ψ z, t)) :
      U \ ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1} =
        Subtype.val '' (G '' {p | |(p.2.2 : ℝ)| < 1})ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxe⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rintro ⟨⟨i, z, t⟩, ht, hp⟩
      exact hxe (mem_iUnion.2 ⟨i, (ψ z, t), ht, (h i z t).symm.trans (congrArg Subtype.val hp)⟩)
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, fun hye => ?_⟩
      obtain ⟨i, ⟨z, t⟩, ht, hp⟩ := mem_iUnion.1 hye
      exact hy ⟨(i, ψ.symm z, t), ht,
        Subtype.ext ((h i _ t).trans (by rw [ψ.apply_symm_apply, hp]))⟩
  constructor
  · rintro ⟨e, he, hd, hb⟩
    let G (p : Fin n × closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) : U :=
      ⟨e p.1 (ψ p.2.1, p.2.2), (he p.1).2.1 (mem_range_self _)⟩
    have hG : IsEmbedding G := by
      refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
      · exact continuous_prod_of_discrete_left.2 fun i => ((he i).1.continuous.comp
          ((ψ.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
      · rintro ⟨i, z, t⟩ ⟨j, w, s⟩ h
        have h' : e i (ψ z, t) = e j (ψ w, s) := congrArg Subtype.val h
        obtain rfl : i = j := by_contra fun hij =>
          (hd hij).le_bot ⟨mem_range_self (ψ z, t), h' ▸ mem_range_self (ψ w, s)⟩
        obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 ((he i).1.injective h')
        rw [ψ.injective h1]
    refine ⟨G, hG, fun p => ((he p.1).2.2.1 _).trans (by rw [hψ]), fun i =>
      ((hc e G (fun _ _ _ => rfl) i).trans (he i).2.2.2).symm, fun x => ?_⟩
    have hAG := hA e G fun _ _ _ => rfl
    obtain ⟨h⟩ := nonempty_connectedComponent_homeomorph hAG x
    obtain ⟨h'⟩ := hb x.1 (hAG ▸ ⟨x.1, x.2, rfl⟩)
    exact ⟨h.trans h'⟩
  · rintro ⟨G, hG, hS, hcG, hb⟩
    let e (i : Fin n) (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) : M :=
      G (i, ψ.symm z.1, z.2)
    have he (i z t) : (G (i, z, t) : M) = e i (ψ z, t) := by simp [e]
    refine ⟨e, fun i => ⟨?_, ?_, fun z => ?_, (hc e G he i).symm.trans (hcG i).symm⟩,
      fun i j hij => ?_, fun z hz => ?_⟩
    · exact IsEmbedding.subtypeVal.comp (hG.comp ((isEmbedding_prodMkRight i).comp
        (ψ.symm.prodCongr (Homeomorph.refl _)).isEmbedding))
    · rintro _ ⟨z, rfl⟩
      exact Subtype.prop _
    · refine (hS _).trans ?_
      rw [← hψ, ψ.apply_symm_apply]
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact hij (congrArg Prod.fst (hG.injective (Subtype.ext hw))).symm
    · rw [hA e G he] at hz ⊢
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨h⟩ := nonempty_connectedComponent_homeomorph rfl ⟨y, hy⟩
      obtain ⟨h'⟩ := hb ⟨y, hy⟩
      exact ⟨h.symm.trans h'⟩

end Published3.Links
