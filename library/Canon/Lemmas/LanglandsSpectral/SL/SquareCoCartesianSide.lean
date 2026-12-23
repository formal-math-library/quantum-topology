import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.LanglandsSpectral.SL.CompositesAlongEdges

/-!
# The fourth side of a square with Cartesian verticals

Suppose that over pushout squares a square with coCartesian horizontal sides takes Cartesian
edges to Cartesian edges.  Then a square over a pushout square with Cartesian vertical sides and
one coCartesian horizontal side has its other horizontal side coCartesian: it differs from the
coCartesian one by an invertible edge.  So a family with a structure map whose composites are
Cartesian at initial points is coCartesian.

## Main results

* `LanglandsSpectral.isCoCartesianEdge_side_of_square`: squares.
* `LanglandsSpectral.StructureArrows.isCoCartesianEdge_of_hasCartesianComposites`: families.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {E D : SSet.{u}} {p : E ⟶ D}

/-- The sides of the two halves of a square. -/
theorem unitSquareTriangle_sides {X : SSet.{u}} (zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    (X.δ 2 (zz.app _ (unitSquareTriangle 0 1).simplex) = SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz) ∧
      X.δ 0 (zz.app _ (unitSquareTriangle 0 1).simplex) = SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ zz)) ∧
    (X.δ 2 (zz.app _ (unitSquareTriangle 1 0).simplex) = SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ zz) ∧
      X.δ 0 (zz.app _ (unitSquareTriangle 1 0).simplex) = SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz)) ∧
    X.δ 1 (zz.app _ (unitSquareTriangle 0 1).simplex) =
      X.δ 1 (zz.app _ (unitSquareTriangle 1 0).simplex) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  iterate 4
    rw [← δ_naturality_apply, SSet.yonedaEquiv_comp]
    refine congrArg (zz.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  exact (((unitSquareTriangle 0 1).map zz).d₁).trans ((unitSquareTriangle 1 0).map zz).d₁.symm

/-- **The fourth side is coCartesian.** -/
theorem isCoCartesianEdge_side_of_square [Quasicategory D] (hp : IsCoCartesianFibration p)
    (hsq : ∀ zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E,
      IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ p))
        ((unitSquareTriangle 1 0).map (zz ≫ p)) →
      (∀ t : Fin 2, IsCoCartesianEdge p (SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz))) →
      SSet.IsCartesianEdge p (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz)) →
      SSet.IsCartesianEdge p (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz)))
    (zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (hzz : IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ p))
      ((unitSquareTriangle 1 0).map (zz ≫ p)))
    (htop : IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ zz)))
    (h₀ : SSet.IsCartesianEdge p (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz)))
    (h₁ : SSet.IsCartesianEdge p (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz))) :
    IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ zz)) := by
  have := hp.1
  have : Quasicategory E := quasicategory_of_innerFibration p
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  let sw := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
  -- the square with both horizontal sides coCartesian and the same left and top sides
  obtain ⟨G, hGp, hGi, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy_of_mono i
    (ι₀ ≫ sw ≫ zz) (sw ≫ zz ≫ p) (i ▷ Δ[1] ≫ sw ≫ zz) (by simp only [Category.assoc])
    (by simp only [Category.assoc]) (by rw [ι₀_comp_assoc]) fun k => by
      convert htop using 2
      simp [i, sw]
  let zz' := sw ≫ G
  have hzz' : zz' ≫ p = zz ≫ p := by
    simp only [zz', sw, Category.assoc, hGp, SymmetricCategory.symmetry_assoc]
  have hside : ∀ t : Fin 2, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz' =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm t)) (𝟙 Δ[1]) ≫ G := fun t => by
    simp [zz', sw]
  have hleft : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz' =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz := by
    rw [← Category.assoc, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ sw =
        (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) by simp [sw]; rfl, hG₀]
    simp [sw, ι₀]
  have htop' : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ zz' =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ zz := by
    rw [hside, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫ i ▷ Δ[1] by simp [i], Category.assoc,
      hGi]
    simp [i, sw]
  have hf' := hsq zz' (by rw [hzz']; exact hzz) (fun t => by rw [hside]; exact hGc _)
    (by rw [hleft]; exact h₀)
  have hL : IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ zz')) := by
    rw [hside]; exact hGc _
  -- the triangles of the two squares
  obtain ⟨⟨hA₂, hA₀⟩, ⟨hT₂, hT₀⟩, hAT⟩ := unitSquareTriangle_sides zz
  obtain ⟨⟨hA₂', hA₀'⟩, ⟨hT₂', hT₀'⟩, hAT'⟩ := unitSquareTriangle_sides zz'
  have hproj : ∀ x, p.app _ (zz'.app (op ⦋2⦌) x) = p.app _ (zz.app _ x) := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hzz' (op ⦋2⦌)) x
  rw [← hT₂]
  rw [← hT₀] at h₁
  rw [← hT₀'] at hf'
  rw [← hT₂'] at hL
  rw [← hleft, ← hA₂'] at hA₂
  rw [← htop', ← hA₀'] at hA₀
  let A := zz.app _ (unitSquareTriangle 0 1).simplex
  let A' := zz'.app _ (unitSquareTriangle 0 1).simplex
  let T := zz.app _ (unitSquareTriangle 1 0).simplex
  let T' := zz'.app _ (unitSquareTriangle 1 0).simplex
  have hpA : p.app _ A' = p.app _ A := hproj _
  have hpT : p.app _ T' = p.app _ T := hproj _
  have e₁ : ∀ t : E _⦋2⦌, E.δ 1 (E.δ 1 t) = E.δ 1 (E.δ 2 t) := fun t =>
    δ_comp_δ_self_apply (i := (1 : Fin 2)) t
  have hsrc : E.δ 1 (E.δ 2 T) = E.δ 1 (E.δ 2 T') := by
    rw [← e₁, ← e₁, ← hAT, ← hAT', e₁, e₁, hA₂]
  -- the diagonals differ by a degenerate edge
  obtain ⟨Z, hZ₀, hZ₂, hZ₃, hZp⟩ := exists_tetrahedron_over₁ p (E.σ 1 (E.δ 0 A)) A' A
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hA₀) hA₂.symm
    (D.σ 2 (p.app _ A))
    (by
      refine (δ_comp_σ_of_le_apply (n := 1) (i := 0) (j := 1) (by decide) _).trans ?_
      rw [← δ_naturality_apply, σ_naturality_apply])
    ((δ_comp_σ_self_apply 2 _).trans hpA.symm) (δ_comp_σ_succ_apply 2 _)
  have hU₂ : E.δ 2 (E.δ 1 Z) = E.δ 1 T :=
    (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) Z).symm.trans
      ((congrArg _ hZ₃).trans hAT)
  have hU₁ : E.δ 1 (E.δ 1 Z) = E.δ 1 T' :=
    (δ_comp_δ_self_apply (i := (1 : Fin 3)) Z).trans ((congrArg _ hZ₂).trans hAT')
  have hU₀ : E.δ 0 (E.δ 1 Z) = E.σ 0 (E.δ 0 (E.δ 0 A)) :=
    (δ_comp_δ_self_apply (i := (0 : Fin 3)) Z).symm.trans ((congrArg _ hZ₀).trans
      (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _))
  have hUp : p.app _ (E.δ 1 Z) = D.σ 1 (D.δ 1 (p.app _ T)) := by
    rw [δ_naturality_apply, hZp]
    refine (δ_comp_σ_of_le_apply (n := 1) (i := 1) (j := 1) le_rfl _).trans ?_
    rw [← δ_naturality_apply, hAT, δ_naturality_apply]
  -- the edge out of the coCartesian side is Cartesian
  obtain ⟨S, hS₂, hS₁, hSp⟩ := hL.exists_two_simplex (E.δ 1 T) (by rw [e₁, hsrc]) (p.app _ T)
    (by rw [← hpT, δ_naturality_apply]) (δ_naturality_apply p 1 T).symm
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, -⟩ := hL.exists_three_simplex (E.δ 1 Z) T' S hS₂ hS₂.symm
    (hU₂.trans hS₁.symm) hU₁ (D.σ 2 (p.app _ T))
    ((δ_comp_σ_of_le_apply (n := 1) (i := 1) (j := 1) le_rfl _).trans hUp.symm)
    ((δ_comp_σ_self_apply 2 _).trans hpT.symm) ((δ_comp_σ_succ_apply 2 _).trans hSp.symm)
  have hf : ∀ (r : E _⦋3⦌) (j : Fin 3) (t : E _⦋2⦌), E.δ j.succ r = t →
      E.δ j (E.δ 0 r) = E.δ 0 t := fun r j t ht =>
    (δ_comp_δ_apply (i := (0 : Fin 3)) (Fin.zero_le j) r).symm.trans (congrArg _ ht)
  have hS₀ : SSet.IsCartesianEdge p (E.δ 0 S) := by
    refine hf ρ 2 S hρ₃ ▸ IsCartesianEdge.first_of_triangle hp.1 (E.δ 0 ρ) ?_
      ((hf ρ 1 T' hρ₂).symm ▸ hf')
    rw [hf ρ 0 _ hρ₁, hU₀]
    exact isCartesianEdge_of_isInvertibleEdge hp.1 (Edge.id _) (isInvertibleEdge_id _)
  -- the given side is the coCartesian one followed by an invertible edge
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := hL.exists_two_simplex (E.δ 2 T) hsrc
    (D.σ 1 (p.app _ (E.δ 2 T)))
    ((δ_comp_σ_succ_apply 1 _).trans (by rw [δ_naturality_apply, δ_naturality_apply, hpT]))
    (δ_comp_σ_self_apply 1 _)
  obtain ⟨ρ', hρ₁', hρ₂', hρ₃', -⟩ := hL.exists_three_simplex T S σ hσ₂ (hS₂.trans hσ₂.symm)
    hσ₁.symm hS₁.symm (D.σ 1 (p.app _ T)) (δ_comp_σ_self_apply 1 _)
    ((δ_comp_σ_succ_apply 1 _).trans hSp.symm)
    (by
      refine (δ_comp_σ_of_gt_apply (n := 1) (i := 2) (j := 1) (by decide) _).trans ?_
      rw [hσp, δ_naturality_apply])
  have hw : SSet.IsCartesianEdge p (E.δ 0 σ) :=
    hf ρ' 2 σ hρ₃' ▸ IsCartesianEdge.first_of_triangle hp.1 (E.δ 0 ρ')
      ((hf ρ' 0 T hρ₁').symm ▸ h₁) ((hf ρ' 1 S hρ₂').symm ▸ hS₀)
  rw [← hσ₁]
  refine IsCoCartesianEdge.long_of_triangle hp.1 σ (hσ₂.symm ▸ hL)
    (isCoCartesianEdge_of_isInvertibleEdge hp.1 (Edge.mk' (E.δ 0 σ))
      ((isInvertibleEdge_iff_edge _).1 ?_))
  refine IsCartesianEdge.isInvertibleEdge_of_degenerate hp.1 (Edge.mk' (E.δ 0 σ)) hw
    (s := D.δ 0 (p.app _ (E.δ 2 T))) ?_
  exact (δ_naturality_apply p 0 σ).trans ((congrArg _ hσp).trans
    (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _))

namespace StructureArrows

variable {K T : SSet.{u}} {s : D ⟶ E} {v : K ⟶ D} {C : K ⟶ E} {h : T ⟶ K}

/-- **A family with Cartesian composites at initial points is coCartesian.** -/
theorem isCoCartesianEdge_of_hasCartesianComposites [Quasicategory D] [Quasicategory K]
    (hp : IsCoCartesianFibration p)
    (hsq : ∀ zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E,
      IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ p))
        ((unitSquareTriangle 1 0).map (zz ≫ p)) →
      (∀ t : Fin 2, IsCoCartesianEdge p (SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz))) →
      SSet.IsCartesianEdge p (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz)) →
      SSet.IsCartesianEdge p (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz)))
    (hsc : ∀ e : D _⦋1⦌, IsCoCartesianEdge p (s.app _ e)) (hC : C ≫ p = v)
    (hv : SSet.leftFibrations v) (hh : SSet.leftFibrations h)
    {mC : T ⟶ sectionArrows p C (v ≫ s)} {hmC : mC ≫ sectionArrows.proj p C (v ≫ s) = h}
    (hy : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects h y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasCartesianComposites (u ≫ structureUnder mC hmC y))
    (e : K _⦋1⦌) : IsCoCartesianEdge p (C.app _ e) := by
  have := hp.1
  obtain ⟨u, hu, huc⟩ := hy (K.δ 1 e)
  obtain ⟨u', hu', huc'⟩ := hy (K.δ 0 e)
  obtain ⟨zz, hzz, hbot, htop, hleft, hright⟩ :=
    exists_square_of_edge hsc hC hv hh (Edge.mk e rfl rfl) (mC := mC) (hmC := hmC) hu hu'
  rw [show C.app _ e = _ from hbot.symm]
  exact isCoCartesianEdge_side_of_square hp hsq zz hzz htop (hleft.1 huc) (hright.1 huc')

end StructureArrows

end LanglandsSpectral

end
