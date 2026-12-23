import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.SmallModelHomotopy

/-!
# Fillers of families of arrows between two objects

A family of arrows from `v` to `y` over the boundary of a simplex is a sphere in the mapping
space.  A final cone turns spheres of cones with apex `v` into spheres of arrows to its apex
(the mapping space into a limit is the limit of the mapping spaces, Lurie, *Higher topos theory*,
Proposition 5.1.3.2).  An *arm* over an edge `e : z ⟶ y` is a family of cones over `e`, read as a
homotopy of families of arrows; arms fill when `z` is final, and they are moved along homotopies
of their images in the arrows to `y`.

## Main definitions and results

* `InfinityCat.ArrowsFill`: spheres of arrows from `v` to `y` fill.
* `InfinityCat.exists_cone_filler`: spheres of cones fill when spheres of arrows to the apex do.
* `InfinityCat.exists_arm_filler`: arms extend when the source of the edge is final.
* `InfinityCat.exists_arm_transport_zero`, `InfinityCat.exists_arm_transport_one`: transports.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C B L : SSet.{u}}

/-- Every family of arrows from `v` to `y` over the boundary of `Δ[n]` extends to `Δ[n]`. -/
def ArrowsFill (v y : C _⦋0⦌) (n : ℕ) : Prop :=
  ∀ R : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C, ι₀ ≫ R = SSet.const v → ι₁ ≫ R = SSet.const y →
    ∃ F : Δ[n] ⊗ Δ[1] ⟶ C, ι₀ ≫ F = SSet.const v ∧ ι₁ ≫ F = SSet.const y ∧
      ∂Δ[n].ι ▷ Δ[1] ≫ F = R

/-- **Spheres of cones fill when spheres of arrows to the apex of a final cone do.** -/
theorem exists_cone_filler [Quasicategory C] (h : L ⊗ Δ[1] ⟶ C) {w v : C _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const w) (hh : IsFinalCone h w) {n : ℕ} (hfill : ArrowsFill v w n)
    (G : (L ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C) (G₀ : ι₀ ≫ G = SSet.const v)
    (G₁ : ι₁ ≫ G = fst _ _ ≫ ι₁ ≫ h) :
    ∃ F : (L ⊗ Δ[n]) ⊗ Δ[1] ⟶ C, ι₀ ≫ F = SSet.const v ∧ ι₁ ≫ F = fst _ _ ≫ ι₁ ≫ h ∧
      (L ◁ ∂Δ[n].ι) ▷ Δ[1] ≫ F = G := by
  obtain ⟨c, hc, hcw⟩ := exists_coneCylinder_eq (p := ι₁ ≫ h) h w h₀ rfl
  have hfinal : IsStronglyFinal c := (isStronglyFinal_iff_isFinalCone c).2 (by rw [hc, hcw]; exact hh)
  obtain ⟨f, hf, hfv⟩ := exists_coneSpaceCylinder_eq (p := ι₁ ≫ h) G (SSet.const v)
    (by rw [G₀, comp_const]) G₁
  let E : (∂Δ[n] : SSet.{u}).Subcomplex := ⊥
  let Ge : (E : SSet.{u}) ⊗ Δ[1] ⟶ coneSpace (ι₁ ≫ h) :=
    { app := fun d => ↾fun x : ((E : SSet.{u}) ⊗ Δ[1]).obj d => x.1.2.elim
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim }
  have hE : ∀ φ ψ : (E : SSet.{u}) ⟶ coneSpace (ι₁ ≫ h), φ = ψ := fun φ ψ =>
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.elim
  obtain ⟨Φ, hΦ₀, hΦ₁, -⟩ := hfinal.exists_extension_ends Ge f (SSet.const c) (hE _ _) (hE _ _)
    fun m b _ => SSet.const_app_vertex _ _
  obtain ⟨F₀, F₀₀, F₀₁, hF₀⟩ := hfill (Φ ≫ pullback.snd _ _)
    (by rw [← Category.assoc, hΦ₀, hfv])
    (by rw [← Category.assoc, hΦ₁, const_comp]; exact congrArg SSet.const hcw)
  let A : (L ⊗ Δ[n] : SSet.{u}).Subcomplex :=
    (∂Δ[n] : Subcomplex.{u} _).preimage (snd L Δ[n])
  let sb : (A : SSet.{u}) ⟶ (∂Δ[n] : SSet.{u}) := Subcomplex.lift (A.ι ≫ snd _ _) (by
    rintro d _ ⟨q, rfl⟩
    exact q.2)
  let GA : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (lift (fst _ _ ≫ fst _ _ ≫ A.ι ≫ fst _ _)
      (lift (fst _ _ ≫ fst _ _ ≫ sb) (snd _ _))) (fst _ _ ≫ snd _ _) ≫ coneSpaceCylinder Φ
  have hend : coneSpaceCylinder (SSet.const c : (∂Δ[n] : SSet.{u}) ⟶ coneSpace (ι₁ ≫ h)) =
      fst L (∂Δ[n] : SSet.{u}) ▷ Δ[1] ≫ h := by
    have e : (SSet.const c : (∂Δ[n] : SSet.{u}) ⟶ _) =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm c := by
      rw [SSet.yonedaEquiv_symm_zero, comp_const]
    rw [e, coneSpaceCylinder_comp]
    refine Eq.trans ?_ (congrArg (fst L (∂Δ[n] : SSet.{u}) ▷ Δ[1] ≫ ·) hc)
    rw [coneCylinder, ← comp_whiskerRight_assoc]
    congr 2
  obtain ⟨W, hWA, hW₀, hW₁, -⟩ := exists_square_one A GA
    (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ F₀) (fst _ _ ≫ fst _ _ ≫ ι₁ ≫ h)
    (fst _ _ ▷ Δ[1] ≫ h)
    (by
      ext d ⟨⟨⟨l, b⟩, hb⟩, s⟩
      refine (congrArg (fun φ : L ⊗ ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ C =>
        φ.app d (l, (⟨b, hb⟩, s))) (ι₀_coneSpaceCylinder Φ)).trans ?_
      exact (congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (⟨b, hb⟩, s)) hF₀).symm)
    (by
      ext d ⟨⟨⟨l, b⟩, hb⟩, s⟩
      exact congrArg (fun φ : L ⊗ ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ C => φ.app d (l, (⟨b, hb⟩, s)))
        (ι₁_coneSpaceCylinder Φ))
    (by
      ext d ⟨⟨⟨l, b⟩, hb⟩, t⟩
      refine (congrArg (fun φ : (L ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C =>
        φ.app d ((l, ⟨b, hb⟩), t)) ((coneSpaceCylinder_comp ι₁ Φ).symm.trans
          ((congrArg coneSpaceCylinder hΦ₁).trans hend))))
    (by
      rw [ι₀_comp_assoc, h₀, comp_const, ← Category.assoc, comp_lift]
      rw [ι₁_fst_assoc, ι₁_snd]
      ext d ⟨l, b⟩
      exact (congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ C => φ.app d b) F₀₁).symm)
    (by rw [ι₁_comp_assoc, ι₁_fst_assoc])
    fun m b _ => nonempty_invStruct_of_eq (homotopyTrace_fst _ _)
  refine ⟨ι₀ ≫ W, ?_, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hW₀]
    ext d ⟨l, b⟩
    exact congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ C => φ.app d b) F₀₀
  · rw [← ι₀_comp_assoc, hW₁, ι₀_fst_assoc]
  · ext d ⟨⟨l, b⟩, t⟩
    refine (congrArg (fun φ : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C =>
      φ.app d ((⟨(l, b.1), b.2⟩, t), endSimplex d 0)) hWA).trans ?_
    exact congrArg (fun φ : (L ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app d ((l, b), t))
      ((coneSpaceCylinder_comp ι₀ Φ).symm.trans ((congrArg coneSpaceCylinder hΦ₀).trans hf))

/-- Cubes on a side and squares on the two ends that agree glue. -/
theorem exists_sideAndEnds_square {S : B.Subcomplex}
    (H : (((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (f₀ f₁ : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (h₀ : (ι₀ ▷ Δ[1]) ▷ Δ[1] ≫ H = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ f₀)
    (h₁ : (ι₁ ▷ Δ[1]) ▷ Δ[1] ≫ H = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ f₁) :
    ∃ G : ((sideAndEnds S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
      (toSide S ▷ Δ[1]) ▷ Δ[1] ≫ G = H ∧ (toEnd S 0 ▷ Δ[1]) ▷ Δ[1] ≫ G = f₀ ∧
        (toEnd S 1 ▷ Δ[1]) ▷ Δ[1] ≫ G = f₁ := by
  obtain ⟨G, hS, hG₀, hG₁⟩ := exists_sideAndEnds_cylinder (pathsOf H) (pathsOf f₀) (pathsOf f₁)
    (by rw [comp_pathsOf, comp_pathsOf, h₀]) (by rw [comp_pathsOf, comp_pathsOf, h₁])
  exact ⟨cylinderOf G, by rw [whiskerRight_comp_cylinderOf, hS, cylinderOf_pathsOf],
    by rw [whiskerRight_comp_cylinderOf, hG₀, cylinderOf_pathsOf],
    by rw [whiskerRight_comp_cylinderOf, hG₁, cylinderOf_pathsOf]⟩

variable {v : C _⦋0⦌} {e : Δ[1] ⟶ C}

/-- An arm over the edge `e`: a homotopy of families of arrows out of `v` that is constant at
the sources and is `e` at the targets. -/
def IsArm (v : C _⦋0⦌) (e : Δ[1] ⟶ C) (W : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : Prop :=
  ι₀ ▷ Δ[1] ≫ W = SSet.const v ∧ ι₁ ▷ Δ[1] ≫ W = snd _ _ ≫ e

/-- The restriction of an arm is an arm. -/
theorem IsArm.comp {W : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (hW : IsArm v e W) {B' : SSet.{u}}
    (i : B' ⟶ B) : IsArm v e ((i ▷ Δ[1]) ▷ Δ[1] ≫ W) := by
  refine ⟨?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc, hW.1, comp_const]
  · rw [← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, hW.2, whiskerRight_snd_assoc]

/-- **Arms extend** when the source of the edge is strongly final. -/
theorem exists_arm_filler [Quasicategory C]
    (hz : IsStronglyFinal (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (S : B.Subcomplex)
    (G : ((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (hG : IsArm v e G) :
    ∃ W : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, IsArm v e W ∧ (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ W = G := by
  let z := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨R, R₀, R₁, hR⟩ := hz.exists_extension_ends (S := S) (ι₀ ≫ G) (SSet.const v)
    (SSet.const z)
    (by rw [← ι₀_comp_assoc, hG.1, comp_const, comp_const])
    (by
      rw [← ι₀_comp_assoc, hG.2, ι₀_snd_assoc, const_comp, comp_const])
    fun n b _ => SSet.const_app_vertex _ _
  obtain ⟨W, hWS, hW₀, hW₁, -⟩ := exists_square_zero S G
    (fst _ _ ≫ SSet.const v) (snd _ _ ≫ e) R
    (by rw [hG.1, comp_const, comp_const])
    (by rw [hG.2, whiskerRight_snd_assoc])
    hR.symm (by rw [R₀, ι₀_fst_assoc]) (by rw [R₁, ι₀_snd_assoc, const_comp])
    fun n b _ => ⟨_, homotopyTrace_fst _ _⟩
  exact ⟨W, ⟨hW₀.trans (comp_const _ _), hW₁⟩, hWS⟩

/-- A homotopy of arms that is constant on the families of arrows to the source of the edge,
equal to `R`. -/
def IsArmHomotopy (v : C _⦋0⦌) (e : Δ[1] ⟶ C) (R : B ⊗ Δ[1] ⟶ C)
    (Q : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : Prop :=
  (ι₀ ▷ Δ[1]) ▷ Δ[1] ≫ Q = SSet.const v ∧
    (ι₁ ▷ Δ[1]) ▷ Δ[1] ≫ Q = fst _ _ ≫ snd _ _ ≫ e ∧ ι₀ ▷ Δ[1] ≫ Q = fst _ _ ≫ R

/-- The start of a homotopy of arms is an arm. -/
theorem IsArmHomotopy.isArm_zero {R : B ⊗ Δ[1] ⟶ C} {Q : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hQ : IsArmHomotopy v e R Q) : IsArm v e (ι₀ ≫ Q) :=
  ⟨by rw [← ι₀_comp_assoc, hQ.1, comp_const],
    by rw [← ι₀_comp_assoc, hQ.2.1, ι₀_fst_assoc]⟩

/-- The end of a homotopy of arms is an arm. -/
theorem IsArmHomotopy.isArm_one {R : B ⊗ Δ[1] ⟶ C} {Q : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hQ : IsArmHomotopy v e R Q) : IsArm v e (ι₁ ≫ Q) :=
  ⟨by rw [← ι₁_comp_assoc, hQ.1, comp_const],
    by rw [← ι₁_comp_assoc, hQ.2.1, ι₁_fst_assoc]⟩

/-- The data of a transport on the side and on the two ends glue. -/
theorem exists_transport_data {S : B.Subcomplex}
    {GS : (((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} {W : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    {K : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (hW : IsArm v e W)
    (hK₀ : ι₀ ▷ Δ[1] ≫ K = SSet.const v)
    (hK₁ : ι₁ ▷ Δ[1] ≫ K = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hG : IsArmHomotopy v e ((S.ι ▷ Δ[1]) ≫ ι₀ ≫ W) GS)
    (hGK : ι₁ ▷ Δ[1] ≫ GS = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ K) :
    ∃ GA : ((sideAndEnds S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
      (toSide S ▷ Δ[1]) ▷ Δ[1] ≫ GA = GS ∧ (toEnd S 0 ▷ Δ[1]) ▷ Δ[1] ≫ GA = SSet.const v ∧
      (toEnd S 1 ▷ Δ[1]) ▷ Δ[1] ≫ GA = fst _ _ ≫ snd _ _ ≫ e ∧
      ι₀ ▷ Δ[1] ≫ GA = (sideAndEnds S).ι ▷ Δ[1] ≫ fst _ _ ≫ ι₀ ≫ W ∧
      ι₁ ▷ Δ[1] ≫ GA = (sideAndEnds S).ι ▷ Δ[1] ≫ K := by
  obtain ⟨GA, hGAS, hGA₀, hGA₁⟩ := exists_sideAndEnds_square GS
    (SSet.const v) (fst _ _ ≫ snd _ _ ≫ e) (by rw [hG.1, comp_const])
    (by rw [hG.2.1, whiskerRight_fst_assoc, whiskerRight_snd_assoc])
  refine ⟨GA, hGAS, hGA₀, hGA₁, sideAndEnds_cylinder_ext ?_ ?_ ?_, sideAndEnds_cylinder_ext ?_ ?_ ?_⟩
  · rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, hGAS, hG.2.2,
      ← comp_whiskerRight_assoc, toSide_ι, whiskerRight_fst_assoc]
  · rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, hGA₀, comp_const,
      ← comp_whiskerRight_assoc, toEnd_zero_ι, whiskerRight_fst_assoc,
      ← ι₀_comp_assoc (ι₀ : B ⟶ B ⊗ Δ[1]) W, hW.1, comp_const, comp_const]
  · rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, hGA₁,
      whiskerRight_fst_assoc, ι₀_snd_assoc, const_comp, comp_const,
      ← comp_whiskerRight_assoc, toEnd_one_ι, whiskerRight_fst_assoc,
      ← ι₀_comp_assoc (ι₁ : B ⟶ B ⊗ Δ[1]) W, hW.2, ι₀_snd_assoc, const_comp, comp_const]
  · rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hGAS, hGK,
      ← comp_whiskerRight_assoc, toSide_ι]
  · rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hGA₀, comp_const,
      ← comp_whiskerRight_assoc, toEnd_zero_ι, hK₀]
  · rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hGA₁,
      whiskerRight_fst_assoc, ι₁_snd_assoc, const_comp, comp_const,
      ← comp_whiskerRight_assoc, toEnd_one_ι, hK₁]

/-- A filler of the data of a transport is a homotopy of arms. -/
theorem isArmHomotopy_of_data {S : B.Subcomplex}
    {GA : ((sideAndEnds S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hGA₀ : (toEnd S 0 ▷ Δ[1]) ▷ Δ[1] ≫ GA = SSet.const v)
    (hGA₁ : (toEnd S 1 ▷ Δ[1]) ▷ Δ[1] ≫ GA = fst _ _ ≫ snd _ _ ≫ e) {R : B ⊗ Δ[1] ⟶ C}
    {Q : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hQ : ((sideAndEnds S).ι ▷ Δ[1]) ▷ Δ[1] ≫ Q = GA) (hR : ι₀ ▷ Δ[1] ≫ Q = fst _ _ ≫ R) :
    IsArmHomotopy v e R Q := by
  refine ⟨?_, ?_, hR⟩
  · have h := congrArg ((toEnd S 0 ▷ Δ[1]) ▷ Δ[1] ≫ ·) hQ
    simp only [← comp_whiskerRight_assoc, ← comp_whiskerRight, toEnd_zero_ι, hGA₀] at h
    exact h
  · have h := congrArg ((toEnd S 1 ▷ Δ[1]) ▷ Δ[1] ≫ ·) hQ
    simp only [← comp_whiskerRight_assoc, ← comp_whiskerRight, toEnd_one_ι, hGA₁] at h
    exact h

/-- **Arms are transported forwards** along a homotopy of their images in the arrows to the
target, relative to a simplicial subset on which a transport is given. -/
theorem exists_arm_transport_zero [Quasicategory C] (S : B.Subcomplex)
    (GS : (((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (W : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (K : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (hW : IsArm v e W)
    (hK₀ : ι₀ ▷ Δ[1] ≫ K = SSet.const v)
    (hK₁ : ι₁ ▷ Δ[1] ≫ K = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hG : IsArmHomotopy v e ((S.ι ▷ Δ[1]) ≫ ι₀ ≫ W) GS)
    (hGK : ι₁ ▷ Δ[1] ≫ GS = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ K)
    (hKW : ι₀ ≫ K = ι₁ ≫ W) (hGW : ι₀ ≫ GS = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ W) :
    ∃ Q : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, IsArmHomotopy v e (ι₀ ≫ W) Q ∧
      ι₁ ▷ Δ[1] ≫ Q = K ∧ ι₀ ≫ Q = W ∧ ((S.ι ▷ Δ[1]) ▷ Δ[1]) ▷ Δ[1] ≫ Q = GS := by
  obtain ⟨GA, hGAS, hGA₀, hGA₁, h₀, h₁⟩ := exists_transport_data hW hK₀ hK₁ hG hGK
  obtain ⟨Q, hQA, hQ₀, hQ₁, hQW⟩ := exists_square_zero (sideAndEnds S) GA
    (fst _ _ ≫ ι₀ ≫ W) K W h₀ h₁
    (sideAndEnds_cylinder_ext
      (by rw [← ι₀_comp_assoc, hGAS, hGW, ← comp_whiskerRight_assoc, toSide_ι])
      (by rw [← ι₀_comp_assoc, hGA₀, comp_const, ← comp_whiskerRight_assoc, toEnd_zero_ι, hW.1])
      (by
        rw [← ι₀_comp_assoc, hGA₁, ι₀_fst_assoc, ← comp_whiskerRight_assoc, toEnd_one_ι, hW.2]))
    (by rw [ι₀_fst_assoc]) hKW.symm
    fun n b _ => ⟨_, homotopyTrace_fst _ _⟩
  refine ⟨Q, isArmHomotopy_of_data hGA₀ hGA₁ hQA hQ₀, hQ₁, hQW, ?_⟩
  have h := congrArg ((toSide S ▷ Δ[1]) ▷ Δ[1] ≫ ·) hQA
  simp only [← comp_whiskerRight_assoc, ← comp_whiskerRight, toSide_ι, hGAS] at h
  exact h

/-- **Arms are transported backwards** along a homotopy of their images in the arrows to the
target, relative to a simplicial subset on which a transport is given. -/
theorem exists_arm_transport_one [Quasicategory C] (S : B.Subcomplex)
    (GS : (((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (W : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (K : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (hW : IsArm v e W)
    (hK₀ : ι₀ ▷ Δ[1] ≫ K = SSet.const v)
    (hK₁ : ι₁ ▷ Δ[1] ≫ K = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hG : IsArmHomotopy v e ((S.ι ▷ Δ[1]) ≫ ι₀ ≫ W) GS)
    (hGK : ι₁ ▷ Δ[1] ≫ GS = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ K)
    (hKW : ι₁ ≫ K = ι₁ ≫ W) (hGW : ι₁ ≫ GS = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ W) :
    ∃ Q : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, IsArmHomotopy v e (ι₀ ≫ W) Q ∧
      ι₁ ▷ Δ[1] ≫ Q = K ∧ ι₁ ≫ Q = W ∧ ((S.ι ▷ Δ[1]) ▷ Δ[1]) ▷ Δ[1] ≫ Q = GS := by
  obtain ⟨GA, hGAS, hGA₀, hGA₁, h₀, h₁⟩ := exists_transport_data hW hK₀ hK₁ hG hGK
  have hvert : ∀ b : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌, ∃ z, homotopyTrace K b = C.σ 0 z := by
    rintro ⟨b, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · refine ⟨v, ?_⟩
      have h := (homotopyTrace_whiskerRight (ι₀ : B ⟶ B ⊗ Δ[1]) K b).symm
      rw [hK₀, ← comp_const (fst B Δ[1]) v, homotopyTrace_fst] at h
      refine Eq.trans ?_ (h.trans (congrArg (C.σ 0) (SSet.const_app_vertex _ _)))
      exact congrArg (homotopyTrace K) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
    · refine ⟨e.app _ (stdSimplex.obj₀Equiv.symm 1), ?_⟩
      have h := (homotopyTrace_whiskerRight (ι₁ : B ⟶ B ⊗ Δ[1]) K b).symm
      rw [hK₁, ← comp_const (fst B Δ[1]) (e.app _ (stdSimplex.obj₀Equiv.symm 1)),
        homotopyTrace_fst] at h
      refine Eq.trans ?_ (h.trans (congrArg (C.σ 0) (SSet.const_app_vertex _ _)))
      exact congrArg (homotopyTrace K) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  obtain ⟨Q, hQA, hQ₀, hQ₁, hQW⟩ := exists_square_one (sideAndEnds S) GA
    (fst _ _ ≫ ι₀ ≫ W) K W h₀ h₁
    (sideAndEnds_cylinder_ext
      (by rw [← ι₁_comp_assoc, hGAS, hGW, ← comp_whiskerRight_assoc, toSide_ι])
      (by rw [← ι₁_comp_assoc, hGA₀, comp_const, ← comp_whiskerRight_assoc, toEnd_zero_ι, hW.1])
      (by
        rw [← ι₁_comp_assoc, hGA₁, ι₁_fst_assoc, ← comp_whiskerRight_assoc, toEnd_one_ι, hW.2]))
    (by rw [ι₁_fst_assoc]) hKW.symm
    fun n b _ => nonempty_invStruct_of_eq (hvert _).choose_spec
  refine ⟨Q, isArmHomotopy_of_data hGA₀ hGA₁ hQA hQ₀, hQ₁, hQW, ?_⟩
  have h := congrArg ((toSide S ▷ Δ[1]) ▷ Δ[1] ≫ ·) hQA
  simp only [← comp_whiskerRight_assoc, ← comp_whiskerRight, toSide_ι, hGAS] at h
  exact h

end InfinityCat
