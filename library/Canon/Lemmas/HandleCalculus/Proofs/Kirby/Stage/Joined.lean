/-
Tubes joined by isotopies read related diagrams.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Invisible

/-!
# Tubes joined in a glued manifold

Tubes joined by an isotopy stay so after any diffeomorphism and after diffeomorphisms isotopic to
the identity at both ends.  Through general position two isotopies in a row relate the diagrams
read.

## Main definitions

* `HandleCalculus.Calculus.AreTubeJoined`

## Main results

* `HandleCalculus.Calculus.AreTubeJoined.areReadRelated_trans`
* `HandleCalculus.Calculus.areReadRelated_of_coreBand_eq`: the diagram depends on the framed cores
  only.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)
open HandleCalculus.Cerf (IsTubes)

namespace HandleCalculus.Calculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y Y' : ClosedOrientedManifold 3} {m : ℕ} {T T' T'' : Fin m → ℝ × ℂ → Y.carrier}

/-- A smooth family of tubes leads from `T` to `T'`. -/
def AreTubeJoined (T T' : Fin m → ℝ × ℂ → Y.carrier) : Prop :=
  ∃ H : ℝ → Fin m → ℝ × ℂ → Y.carrier,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
    (∀ u, IsTubes (H u)) ∧ H 0 = T ∧ H 1 = T'

/-- Tubes are joined to themselves. -/
theorem AreTubeJoined.refl (hT : IsTubes T) : AreTubeJoined T T :=
  ⟨fun _ => T, fun i => (hT.contMDiff i).comp contMDiff_snd, fun _ => hT, rfl, rfl⟩

/-- Diffeomorphisms keep tubes joined. -/
theorem AreTubeJoined.comp_diffeomorph (h : AreTubeJoined T T')
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier) :
    AreTubeJoined (fun i => φ ∘ T i) fun i => φ ∘ T' i := by
  obtain ⟨H, hH, hHt, rfl, rfl⟩ := h
  exact ⟨fun u i => φ ∘ H u i, fun i => φ.contMDiff.comp (hH i),
    fun u => isTubes_comp_diffeomorph (hHt u) φ, rfl, rfl⟩

/-- Diffeomorphisms isotopic to the identity at both ends keep tubes joined. -/
theorem AreTubeJoined.comp_isotopic (h : AreTubeJoined T T') {f f' : Y.carrier → Y.carrier}
    {U U' : Set Y.carrier} (hf : Canon.IsIsotopicToIdIn (𝓡 3) U f)
    (hf' : Canon.IsIsotopicToIdIn (𝓡 3) U' f') :
    AreTubeJoined (fun i => f ∘ T i) fun i => f' ∘ T' i := by
  obtain ⟨H, hH, hHt, h0, h1⟩ := h
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hf
  obtain ⟨Φ', hΦ', -, hΦ'0, hΦ'1, -⟩ := hf'
  refine ⟨fun u i => ((Φ' u).trans (Φ (1 - u))) ∘ H u i, fun i => ?_,
    fun u => isTubes_comp_diffeomorph (hHt u) _, funext fun i => funext fun p => ?_,
    funext fun i => funext fun p => ?_⟩
  · exact hΦ.comp (((contMDiff_const.sub contMDiff_id).comp contMDiff_fst).prodMk
      (hΦ'.comp (contMDiff_fst.prodMk (hH i))))
  · show Φ (1 - 0) (Φ' 0 (H 0 i p)) = f (T i p)
    rw [hΦ'0, sub_zero, h0, hΦ1]
  · show Φ (1 - 1) (Φ' 1 (H 1 i p)) = f' (T' i p)
    rw [sub_self, hΦ0, h1, hΦ'1]

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → Y.carrier} {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}
  (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)

/-- The diagram read depends on the framed cores only. -/
theorem areReadRelated_of_coreBand_eq (hb : ∀ i t, coreBand T i t = coreBand T' i t) :
    AreReadRelated g T T' := fun h h' => by
  have hd : Disjoint (readLink g h).toFramedLink.image F.toFramedLink.image :=
    disjoint_left.2 fun x hx hx' => by
      rw [image_toFramedLink] at hx hx'
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact (spaceLift_mem (h.mem i _)).1 hx'
  have key := readLink_eq_of_band g h' (G := readLink g h) (Equiv.refl _) hd fun i t =>
    (tangentMap_readLink g h i t).trans (hb i t)
  exact areMoveRelated_of_isIsotopicVia (e := Equiv.refl (Fin (F.numComponents + m)))
    (isIsotopicVia_of_curve_eq (U := readPair g h) (U' := readPair g h') (Equiv.refl _)
      (fun l => by
        change Fin (F.numComponents + m) at l
        induction l using Fin.addCases with
        | left b =>
          exact (SpatialFramedLink.join_curve_left (isApart_readLink g h') b).trans
            (SpatialFramedLink.join_curve_left (isApart_readLink g h) b).symm
        | right l =>
          exact ((SpatialFramedLink.join_curve_right (isApart_readLink g h') l).trans
            (key l).1.symm).trans
            (SpatialFramedLink.join_curve_right (isApart_readLink g h) l).symm)
      fun l => by
        change Fin (F.numComponents + m) at l
        induction l using Fin.addCases with
        | left b =>
          exact (SpatialFramedLink.join_framing_left (isApart_readLink g h') b).trans
            (SpatialFramedLink.join_framing_left (isApart_readLink g h) b).symm
        | right l =>
          exact ((SpatialFramedLink.join_framing_right (isApart_readLink g h') l).trans
            (key l).2.symm).trans
            (SpatialFramedLink.join_framing_right (isApart_readLink g h) l).symm)
    fun _ => Iff.rfl

variable (hτ : F.toLink.HasTubeFramings τ F.framingNumber)

include hτ

/-- Joined tubes read related diagrams. -/
theorem AreTubeJoined.areReadRelated (h : AreTubeJoined T T') : AreReadRelated g T T' := by
  obtain ⟨H, hH, hHt, rfl, rfl⟩ := h
  exact areReadRelated_of_isotopy g hτ hH hHt

/-- **Two isotopies in a row relate the diagrams read.** -/
theorem AreTubeJoined.areReadRelated_trans (h : AreTubeJoined T T') (h' : AreTubeJoined T' T'') :
    AreReadRelated g T T'' := by
  have hT' : IsTubes T' := by
    obtain ⟨H, -, hHt, -, rfl⟩ := h
    exact hHt 1
  obtain ⟨f, hf, hr⟩ := exists_isotopic_isReadable g (ι := Unit) isOpen_univ
    (fun _ => Diffeomorph.refl (𝓡 3) Y.carrier ∞) (T := fun _ => T') (fun _ => hT')
    fun _ _ _ _ _ => mem_univ _
  have h1 := h.comp_isotopic (U := univ) Canon.IsIsotopicToIdIn.id hf
  have h2 := h'.comp_isotopic hf (U' := univ) Canon.IsIsotopicToIdIn.id
  simp only [id_comp] at h1 h2
  exact (h1.areReadRelated g hτ).trans g (hr ()) (h2.areReadRelated g hτ)

end HandleCalculus.Calculus

end
