/-
The developing holonomy of lifted tetrahedra.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Holonomy

/-!
# Developing holonomy of lifted tetrahedra

A complete structure on an ideally triangulated space with a lift of every open tetrahedron has a
holonomy, and it is the developing holonomy of shapes whose ideal tetrahedra are glued by the same
elements as the lifts.  The lifts need not be straight.
-/

noncomputable section

open Set Topology
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping Hyperbolic
open Hyperbolic.UpperHalfSpace
open scoped MatrixGroups unitInterval

namespace FurtherProofs.StokesIntegrality

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}

/-- **The holonomy of a structure with lifted tetrahedra** is the developing holonomy of shapes
that are glued in the same way. -/
theorem exists_hasDevelopingHolonomy_of_lifts (hΓ : S.Γ ≤ orientationPreserving)
    {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} (hstr : ∀ t, Continuous (str t))
    (hG : ∀ t x, S.proj (str t x) = interiorPoint hI t x) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    {g : T.Tet → SL(2, ℂ)}
    (hface : ∀ f, ∃ A : SL(2, ℂ), moebius A ∈ S.Γ ∧
      (∀ x : OpenTruncated, x.1 (T.side (f, false)).2 = 0 →
        moebius A (str (T.side (f, false)).1 x) =
          str (T.side (f, true)).1 (permTruncated (T.perm f) x)) ∧
      ∀ b ≠ (T.side (f, false)).2,
        moebiusAtInfinity (A * g (T.side (f, false)).1)
            (idealVertices (z (T.side (f, false)).1) b) =
          moebiusAtInfinity (g (T.side (f, true)).1)
            (idealVertices (z (T.side (f, true)).1) (T.perm f b))) :
    ∃ (x₀ : InteriorSpace T)
      (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsHolonomy (ρ.comp (FundamentalGroup.map (inclusion T) x₀)) ∧
        T.HasDevelopingHolonomy z ρ := by
  obtain ⟨t₀, -, -⟩ := exists_interiorPoint_eq hI (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1
      one_pos))
  have hcont := S.proj_isQuotientCoveringMap.isCoveringMap.continuous
  have hproj : ∀ t, S.proj (str t middle) = centrePoint hI t := fun t =>
    (hG t middle).trans (Subtype.ext (spacePoint_middle t))
  set x₀ := centrePoint hI t₀
  set q₀ := str t₀ middle
  -- paths to the centres
  let P : ∀ t, Path q₀ (str t middle) := fun t => PathConnectedSpace.somePath _ _
  let γM : ∀ t, Path x₀.1 (T.centre t) := fun t =>
    (((P t).map hcont).cast (hproj t₀).symm (hproj t).symm).map (inclusion T).continuous
  -- the holonomy of the structure
  obtain ⟨r, hr⟩ := S.exists_loopHom hΓ (hproj t₀)
  let ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    r.comp (FundamentalGroup.mapOfEq (retract hI) (retract_eq hI x₀ (t₀ := t₀) rfl))
  have hρ : ∀ p, ρ (FundamentalGroup.map (inclusion T) x₀ p) = r p := fun p =>
    congrArg r (map_retract_comp_inclusion hI x₀ (t₀ := t₀) rfl p)
  refine ⟨x₀, ρ, ⟨q₀, hproj t₀, fun γ =>
    (hρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).symm ▸ hr γ⟩, hz,
    fun t => Path.Homotopic.Quotient.mk (γM t), g, fun f => ?_⟩
  obtain ⟨B, hB, hmap, hvert⟩ := hface f
  set γ := moebius B
  set t := (T.side (f, false)).1
  set a := (T.side (f, false)).2
  set t' := (T.side (f, true)).1
  set a' := (T.side (f, true)).2
  -- the lift of the loop through the face
  let seg : ∀ t a, Path (str t middle) (str t (sidePoint a 1)) := fun t a =>
    { toFun := fun s => str t (sidePoint a s)
      continuous_toFun := (hstr t).comp (continuous_sidePoint a)
      source' := by rw [sidePoint_zero]
      target' := rfl }
  have hend : str t (sidePoint a 1) = γ⁻¹ (str t' (sidePoint a' 1)) := by
    rw [← permTruncated_sidePoint_one f, ← hmap _ (by simp [sidePoint, towardsSide, a]),
      IsometryEquiv.inv_apply_self]
  let cross : Path (str t middle) (γ⁻¹ (str t' middle)) :=
    (seg t a).trans ((((seg t' a').map (γ⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace).continuous).symm).cast hend rfl)
  let L : Path q₀ (γ⁻¹ q₀) :=
    ((P t).trans cross).trans ((P t').map (γ⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace).continuous).symm
  let loop : Path x₀ x₀ := (L.map hcont).cast (hproj t₀).symm
    ((S.proj_apply_of_mem (S.Γ.inv_mem hB) q₀).trans (hproj t₀)).symm
  have hloop : FundamentalGroup.map (inclusion T) x₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)) =
      T.crossingLoop (fun t => Path.Homotopic.Quotient.mk (γM t)) f := by
    have e : loop.map (inclusion T).continuous =
        ((γM t).trans (T.crossingPath f)).trans (γM t').symm := by
      refine Path.ext (funext fun s => ?_)
      refine apply_trans_eq (fun Y => (S.proj Y).1) ?_ ?_ s
      · intro v
        refine apply_trans_eq (fun Y => (S.proj Y).1) (fun u => rfl)
          (fun w => apply_trans_eq (fun Y => (S.proj Y).1) (fun u => ?_) (fun u => ?_) w) v
        · exact congrArg Subtype.val (hG t (sidePoint a u))
        · exact congrArg Subtype.val
            ((S.proj_apply_of_mem (S.Γ.inv_mem hB) _).trans (hG t' (sidePoint a' (σ u))))
      · exact fun u => congrArg Subtype.val (S.proj_apply_of_mem (S.Γ.inv_mem hB) _)
    show Path.Homotopic.Quotient.mk (loop.map (inclusion T).continuous) = _
    rw [e]
    rfl
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective
    (ρ (T.crossingLoop (fun t => Path.Homotopic.Quotient.mk (γM t)) f))
  refine ⟨A, hA, fun b hb => ?_⟩
  have hAγ : moebius A = γ := by
    obtain ⟨hmem, hlift⟩ := hr loop
    have hL : L 1 = _ := hlift ⟨L, L.continuous⟩ L.source fun u => rfl
    rw [L.target, ← hρ, hloop, ← hA] at hL
    rw [← hρ, hloop, ← hA] at hmem
    change moebius A ∈ S.Γ at hmem
    change γ⁻¹ q₀ = (moebius A)⁻¹ q₀ at hL
    refine inv_injective (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem (S.Γ.inv_mem hB)
      (S.Γ.inv_mem (S.Γ.inv_mem hmem))) ((moebius A)⁻¹ q₀) ?_)).symm
    rw [inv_inv, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self, hL]
  rw [← hvert b hb]
  exact SiteCells.moebiusAtInfinity_eq_of_moebius_eq (by rw [map_mul, map_mul, hAγ]) _

end FurtherProofs.StokesIntegrality

end
