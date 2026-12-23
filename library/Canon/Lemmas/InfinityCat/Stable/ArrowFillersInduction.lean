import Canon.Lemmas.InfinityCat.Filtered.Cells
import Canon.Lemmas.InfinityCat.Stable.ArrowFillersLift
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Spheres of arrows into loop objects fill

Let `v` be an object of a quasicategory and `N` a class of objects with at most one homotopy
class of arrows from `v`, each of which is the corner of a final cone on a cospan with final
sources and apex again in `N`.  Then all spheres of arrows from `v` to a member of `N` fill: the
mapping space is connected, and its loop space is the mapping space to the apex.  This is how
orthogonality in a homotopy category gives contractible mapping spaces (compare Lurie, *Higher
algebra*, §1.2.1).

## Main results

* `InfinityCat.arrowsFill_add_two`: spheres fill when families of smaller dimension lift to arms.
* `InfinityCat.arrowsFill_of_loops`: the induction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C : SSet.{u}} {v : C _⦋0⦌} {e : Δ[1] ⟶ C}

/-- A simplex outside a simplicial subset whose proper faces lie in it is nondegenerate. -/
theorem mem_nonDegenerate_of_preimage_eq_boundary {W : SSet.{u}} {S : W.Subcomplex} {d : ℕ}
    {x : W _⦋d⦌} (h : S.preimage (SSet.yonedaEquiv.symm x) = ∂Δ[d]) : x ∈ W.nonDegenerate d := by
  have hx : x ∉ S.obj (op ⦋d⦌) := fun hx => by
    have hmem : stdSimplex.objEquiv.symm (𝟙 (⦋d⦌ : SimplexCategory)) ∈
        (S.preimage (SSet.yonedaEquiv.symm x)).obj (op ⦋d⦌) := by
      change (SSet.yonedaEquiv.symm x).app _ _ ∈ S.obj (op ⦋d⦌)
      rw [show (SSet.yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (𝟙 (⦋d⦌ : SimplexCategory)))
        = x from SSet.yonedaEquiv.apply_symm_apply x]
      exact hx
    rw [h] at hmem
    exact hmem fun j => ⟨j, rfl⟩
  intro hdeg
  obtain _ | m := d
  · simp at hdeg
  rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg
  obtain ⟨i, y, rfl⟩ := hdeg
  refine hx ?_
  have hy : y = W.δ i.castSucc (W.σ i y) := (SSet.δ_comp_σ_self_apply (S := W) (i := i) y).symm
  have hmem : W.δ i.castSucc (W.σ i y) ∈ S.obj _ := by
    have hb : stdSimplex.objEquiv.symm (SimplexCategory.δ i.castSucc) ∈
        (∂Δ[m + 1] : Subcomplex.{u} _).obj (op ⦋m⦌) := fun hs => by
      have := Fintype.card_le_of_surjective _ hs
      simp at this
    rw [← h] at hb
    exact hb
  rw [← hy] at hmem
  exact S.map _ hmem

/-- Spheres of arrows of dimension at least one fill when families of arrows of smaller dimension
lift to arms over an edge with final source. -/
theorem arrowsFill_add_two [Quasicategory C]
    (hz : IsStronglyFinal (e.app _ (stdSimplex.obj₀Equiv.symm 0))) {n : ℕ}
    (hlift : ∀ d < n + 2, HasArmLift v e d) :
    ArrowsFill v (e.app _ (stdSimplex.obj₀Equiv.symm 1)) (n + 2) := by
  intro R R₀ R₁
  let W : SSet.{u} := (∂Δ[n + 2] : SSet.{u})
  let P : W.Subcomplex → Prop := fun S => ∀ G : ((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
    IsArm v e G → ι₁ ≫ G = S.ι ▷ Δ[1] ≫ R →
    ∃ A : (W ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, IsArm v e A ∧ ι₁ ≫ A = R ∧ (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ A = G
  have htop : P ⊤ := fun G hG hGR => by
    refine ⟨((Subcomplex.topIso W).inv ▷ Δ[1]) ▷ Δ[1] ≫ G, hG.comp _, ?_, ?_⟩
    · rw [ι₁_comp_assoc, hGR]
      rfl
    · rfl
  have hP : P ⊥ := by
    refine Subcomplex.induction_cells htop ?_ ⊥
    intro S d x hpre hinj hstep G hG hGR
    have hd : d < n + 2 :=
      dim_lt_of_nonDegenerate W ⟨x, mem_nonDegenerate_of_preimage_eq_boundary hpre⟩ (n + 2)
    let φ : Δ[d] ⟶ W := SSet.yonedaEquiv.symm x
    let f : (∂Δ[d] : SSet.{u}) ⟶ (S : SSet.{u}) :=
      Subcomplex.homOfLE hpre.ge ≫ Subcomplex.fromPreimage' S φ
    obtain ⟨A, hA, hAR, hAf⟩ := hlift d hd (φ ▷ Δ[1] ≫ R)
      (by rw [ι₀_comp_assoc, R₀, comp_const]) (by rw [ι₁_comp_assoc, R₁, comp_const])
      ((f ▷ Δ[1]) ▷ Δ[1] ≫ G) (hG.comp f)
      (by
        rw [ι₁_comp_assoc, hGR, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
        rfl)
    let sq := ((Subcomplex.isPushout_preimage_sup_range S φ hinj).map
      (tensorRight (Δ[1] : SSet.{u})))
    let sq₂ := sq.map (tensorRight (Δ[1] : SSet.{u}))
    obtain ⟨G', hG'S, hG'x⟩ : ∃ G', (Subcomplex.homOfLE le_sup_left ▷ Δ[1]) ▷ Δ[1] ≫ G' = G ∧
        (Subcomplex.toSupRange S φ ▷ Δ[1]) ▷ Δ[1] ≫ G' = A := by
      refine ⟨sq₂.desc G A ?_, sq₂.inl_desc _ _ _, sq₂.inr_desc _ _ _⟩
      ext k ⟨⟨⟨a, ha⟩, t⟩, l⟩
      exact (congrArg (fun ψ : ((∂Δ[d] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C =>
        ψ.app k ((⟨a, hpre ▸ ha⟩, t), l)) hAf).symm
    obtain ⟨B, hB, hBR, hBS⟩ := hstep G'
      ⟨sq.hom_ext
          (by
            change (Subcomplex.homOfLE _ ▷ _) ≫ ι₀ ▷ Δ[1] ≫ G' = (Subcomplex.homOfLE _ ▷ _) ≫ SSet.const v
            rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, hG'S, hG.1,
              comp_const])
          (by
            change (Subcomplex.toSupRange S φ ▷ _) ≫ ι₀ ▷ Δ[1] ≫ G' =
              (Subcomplex.toSupRange S φ ▷ _) ≫ SSet.const v
            rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, hG'x, hA.1,
              comp_const]),
        sq.hom_ext
          (by
            change (Subcomplex.homOfLE _ ▷ _) ≫ ι₁ ▷ Δ[1] ≫ G' = (Subcomplex.homOfLE _ ▷ _) ≫ snd _ _ ≫ e
            rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hG'S, hG.2,
              whiskerRight_snd_assoc])
          (by
            change (Subcomplex.toSupRange S φ ▷ _) ≫ ι₁ ▷ Δ[1] ≫ G' =
              (Subcomplex.toSupRange S φ ▷ _) ≫ snd _ _ ≫ e
            rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hG'x, hA.2,
              whiskerRight_snd_assoc])⟩
      (sq.hom_ext
        (by
          change (Subcomplex.homOfLE _ ▷ _) ≫ ι₁ ≫ G' = (Subcomplex.homOfLE _ ▷ _) ≫ _
          rw [← ι₁_comp_assoc, hG'S, hGR]
          rfl)
        (by
          change (Subcomplex.toSupRange S φ ▷ _) ≫ ι₁ ≫ G' = (Subcomplex.toSupRange S φ ▷ _) ≫ _
          rw [← ι₁_comp_assoc, hG'x, hAR]
          rfl))
    refine ⟨B, hB, hBR, ?_⟩
    rw [← hG'S, ← hBS]
    rfl
  obtain ⟨A, hA, hAR, -⟩ := hP
    { app := fun d => ↾fun z => z.1.1.2.elim
      naturality := fun d d' φ => by ext z; exact z.1.1.2.elim }
    ⟨by ext d z; exact z.1.2.elim, by ext d z; exact z.1.2.elim⟩
    (by ext d z; exact z.1.2.elim)
  obtain ⟨B, hB, hBA⟩ := exists_arm_filler hz (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex) A hA
  refine ⟨ι₁ ≫ B, ?_, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hB.1, comp_const]
  · rw [← ι₁_comp_assoc, hB.2, ι₁_snd_assoc, const_comp]
  · rw [← ι₁_comp_assoc, hBA, hAR]

/-- **Spheres of arrows into loop objects fill**: if all members of `N` receive at most one
homotopy class of arrows from `v` and are corners of final cones on cospans with final sources
and apex in `N`, spheres of arrows from `v` to members of `N` fill. -/
theorem arrowsFill_of_loops [Quasicategory C] (N : Set (C _⦋0⦌))
    (hsub : ∀ y ∈ N, ∀ a b : Edge v y,
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated)
    (hloop : ∀ y ∈ N, ∃ (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (w : C _⦋0⦌),
      ι₀ ≫ h = SSet.const w ∧ IsFinalCone h w ∧ w ∈ N ∧
      (cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1) = y ∧
      IsStronglyFinal ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 0)) ∧
      IsStronglyFinal ((cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 0))) :
    ∀ (n : ℕ) (y : C _⦋0⦌), y ∈ N → ArrowsFill v y n := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro y hy
  obtain ⟨h, w, h₀, hh, hw, rfl, hz, hz'⟩ := hloop y hy
  obtain _ | _ | n := n
  · exact arrowsFill_zero hz
  · exact arrowsFill_one (hsub _ hy)
  · refine arrowsFill_add_two hz fun d hd => ?_
    obtain _ | d := d
    · exact hasArmLift_zero hz (hsub _ hy)
    · exact hasArmLift_succ h h₀ hh hz' (hsub _ hy) (ih (d + 1) hd w hw)

end InfinityCat
