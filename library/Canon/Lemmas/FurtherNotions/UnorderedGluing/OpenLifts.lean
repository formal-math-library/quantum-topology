/-
Lifts of the open tetrahedra of an ideal triangulation with developing holonomy.
-/
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Holonomy
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Transfer

/-!
# Lifts of open tetrahedra

If shapes develop with the holonomy of a complete hyperbolic structure of the triangulated manifold,
the open tetrahedra lift to hyperbolic space so that the elements of the group that glue the lifts
also glue the vertices of the developed ideal tetrahedra. The lifts are those of the topological
tetrahedra, not straight ones.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.IsLifted`: lifts with points at infinity.
* `FurtherNotions.UnorderedGluing.exists_isLifted`: the developed ideal vertices are such points.
-/

noncomputable section

open Set Topology TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping Hyperbolic
open Hyperbolic.UpperHalfSpace
open scoped MatrixGroups unitInterval

namespace FurtherNotions.UnorderedGluing

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}

/-- Every class of paths of the space between points of the interior has a path of the interior. -/
theorem exists_path_interior (hI : ∀ t a, T.ideal t a) (S : CompleteStructure (InteriorSpace T))
    {x y : InteriorSpace T} (γ : Path.Homotopic.Quotient x.1 y.1) :
    ∃ δ : Path x y, Path.Homotopic.Quotient.mk (δ.map (inclusion T).continuous) = γ := by
  have hc := S.proj_isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨q, rfl⟩ := S.proj_surj y
  set β : Path (S.proj p) (S.proj q) := (PathConnectedSpace.somePath p q).map hc
  let B : Path.Homotopic.Quotient (S.proj p).1 (S.proj q).1 :=
    Path.Homotopic.Quotient.mk (β.map (inclusion T).continuous)
  obtain ⟨ℓ, hℓ⟩ := SpineCalculus.InfinitesimalRigidity.surjective_map_of_deformation
    (U := (⋃ h, T.cuspTorus h)ᶜ) ⟨fun q => deform hI q.1 q.2, continuous_deform hI⟩
    (fun z => deform_zero hI z) (fun s z h => deform_mem_interior hI (h.imp (fun h => by
      rw [h]; exact one_pos) id)) (S.proj p)
    (FundamentalGroup.fromPath (γ.trans B.symm))
  induction ℓ using Path.Homotopic.Quotient.ind with
  | mk ℓ =>
    refine ⟨ℓ.trans β, ?_⟩
    have h : Path.Homotopic.Quotient.mk (ℓ.map (inclusion T).continuous) = γ.trans B.symm := hℓ
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, h]
    show (γ.trans B.symm).trans B = γ
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]

variable (hI S) in
/-- Lifts `str` of the open tetrahedra, glued across the faces by elements of the group that also
glue the points `q` at infinity. -/
structure IsLifted (str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace)
    (q : T.Tet → Fin 4 → OnePoint ℂ) : Prop where
  /-- The lifts are continuous. -/
  continuous : ∀ t, Continuous (str t)
  /-- They lie over the open tetrahedra. -/
  proj : ∀ t x, S.proj (str t x) = interiorPoint hI t x
  /-- An element of the group glues them at a face, together with the points. -/
  face : ∀ f, ∃ A : SL(2, ℂ), moebius A ∈ S.Γ ∧
    (∀ x : OpenTruncated, x.1 (T.side (f, false)).2 = 0 →
      moebius A (str (T.side (f, false)).1 x) =
        str (T.side (f, true)).1 (permTruncated (T.perm f) x)) ∧
    ∀ b ≠ (T.side (f, false)).2, moebiusAtInfinity A (q (T.side (f, false)).1 b) =
      q (T.side (f, true)).1 (T.perm f b)

/-- **The developing map of shapes with the holonomy of the structure** gives lifts of the open
tetrahedra that are glued as the developed tetrahedra are. -/
theorem exists_isLifted {x₀ : InteriorSpace T}
    {ρ : FundamentalGroup N x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hS : S.IsHolonomy (ρ.comp (FundamentalGroup.map (inclusion T) x₀)))
    (hz : T.HasDevelopingHolonomy z ρ) :
    ∃ (str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace) (g : T.Tet → SL(2, ℂ)),
      IsLifted hI S str fun t b => moebiusAtInfinity (g t) (idealVertices (z t) b) := by
  obtain ⟨q₀, hq₀, hr⟩ := hS
  obtain ⟨-, γ, g, hg⟩ := hz
  have cov := S.proj_isQuotientCoveringMap.isCoveringMap
  have hcont := cov.continuous
  have : ContractibleSpace OpenTruncated :=
    convex_openTruncated.contractibleSpace ⟨middle.1, middle.2⟩
  have : LocallyPathConnectedSpace OpenTruncated := convex_openTruncated.locallyPathConnectedSpace
  -- paths to the centres
  choose δ hδ using fun t => exists_path_interior hI S (y := centrePoint hI t) (γ t)
  have hP : ∀ t, ∃ (e : Hyperbolic.UpperHalfSpace) (P : Path q₀ e), ∀ s, S.proj (P s) = δ t s :=
    fun t => by
    have h0 : (δ t) 0 = S.proj q₀ := (δ t).source.trans hq₀.symm
    let P := cov.liftPath (δ t).toContinuousMap q₀ h0
    exact ⟨P 1, ⟨P, cov.liftPath_zero _ _ _, rfl⟩,
      fun s => congrFun (cov.liftPath_lifts (δ t).toContinuousMap q₀ h0) s⟩
  choose e P hP using hP
  have he : ∀ t, S.proj (e t) = interiorPoint hI t middle := fun t => by
    rw [← (P t).target, hP, (δ t).target]
    exact Subtype.ext (spacePoint_middle t).symm
  -- the lifts
  choose str hstr using fun t => (cov.existsUnique_continuousMap_lifts
    ⟨interiorPoint hI t, continuous_interiorPoint hI t⟩ middle (e t) (he t)).exists
  have hG : ∀ t x, S.proj (str t x) = interiorPoint hI t x := fun t x => congrFun (hstr t).2 x
  refine ⟨fun t => str t, g, fun t => (str t).continuous, hG, fun f => ?_⟩
  obtain ⟨A, hA, hvert⟩ := hg f
  set t := (T.side (f, false)).1
  set a := (T.side (f, false)).2
  set t' := (T.side (f, true)).1
  set a' := (T.side (f, true)).2
  have hglue : ∀ x : OpenTruncated, x.1 a = 0 →
      interiorPoint hI t x = interiorPoint hI t' (permTruncated (T.perm f) x) := fun x hx =>
    (interiorPoint_eq_iff hI).2 (.rel _ _ ⟨f, rfl, hx, rfl, rfl⟩)
  have ha1 : (sidePoint a 1).1 a = 0 := by simp [sidePoint, towardsSide]
  obtain ⟨κ, hκ, hκe⟩ := S.proj_eq_iff_exists_mem.1
    (show S.proj (str t (sidePoint a 1)) = S.proj (str t' (sidePoint a' 1)) by
      rw [hG, hG, hglue _ ha1, permTruncated_sidePoint_one])
  -- the lift of the loop through the face
  let seg : ∀ t a, Path (e t) (str t (sidePoint a 1)) := fun t a =>
    { toFun := fun s => str t (sidePoint a s)
      continuous_toFun := (str t).continuous.comp (continuous_sidePoint a)
      source' := by rw [sidePoint_zero]; exact (hstr t).1
      target' := rfl }
  have hend : str t (sidePoint a 1) = κ⁻¹ (str t' (sidePoint a' 1)) := by
    rw [← hκe, IsometryEquiv.inv_apply_self]
  let cross : Path (e t) (κ⁻¹ (e t')) :=
    (seg t a).trans ((((seg t' a').map (κ⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace).continuous).symm).cast hend rfl)
  let L : Path q₀ (κ⁻¹ q₀) :=
    ((P t).trans cross).trans ((P t').map (κ⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace).continuous).symm
  let loop : Path x₀ x₀ := (L.map hcont).cast hq₀.symm
    ((S.proj_apply_of_mem (S.Γ.inv_mem hκ) q₀).trans hq₀).symm
  have hloop : FundamentalGroup.map (inclusion T) x₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)) = T.crossingLoop γ f := by
    have e : loop.map (inclusion T).continuous =
        (((δ t).map (inclusion T).continuous).trans (T.crossingPath f)).trans
          ((δ t').map (inclusion T).continuous).symm := by
      refine Path.ext (funext fun s => ?_)
      refine apply_trans_eq (fun Y => (S.proj Y).1) ?_ ?_ s
      · intro v
        refine apply_trans_eq (fun Y => (S.proj Y).1) (fun u => congrArg Subtype.val (hP t u))
          (fun w => apply_trans_eq (fun Y => (S.proj Y).1) (fun u => ?_) (fun u => ?_) w) v
        · exact congrArg Subtype.val (hG t (sidePoint a u))
        · exact congrArg Subtype.val
            ((S.proj_apply_of_mem (S.Γ.inv_mem hκ) _).trans (hG t' (sidePoint a' (σ u))))
      · exact fun u => congrArg Subtype.val
          ((S.proj_apply_of_mem (S.Γ.inv_mem hκ) _).trans (hP t' (σ u)))
    show Path.Homotopic.Quotient.mk (loop.map (inclusion T).continuous) = _
    rw [e, crossingLoop, ← hδ t, ← hδ t']
    rfl
  have hAκ : moebius A = κ := by
    obtain ⟨hmem, hlift⟩ := hr loop
    have hL : L 1 = _ := hlift ⟨L, L.continuous⟩ L.source fun u => rfl
    have e : ρ.comp (FundamentalGroup.map (inclusion T) x₀)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)) = A :=
      (congrArg ρ hloop).trans hA.symm
    rw [L.target, e] at hL
    rw [e] at hmem
    change moebius A ∈ S.Γ at hmem
    change κ⁻¹ q₀ = (moebius A)⁻¹ q₀ at hL
    refine inv_injective (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem (S.Γ.inv_mem hκ)
      (S.Γ.inv_mem (S.Γ.inv_mem hmem))) ((moebius A)⁻¹ q₀) ?_)).symm
    rw [inv_inv, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self, hL]
  refine ⟨A, hAκ ▸ hκ, fun x hx => ?_, fun b hb => ?_⟩
  · rw [hAκ]
    refine cov.eqOn_of_comp_eqOn (isPreconnected_side a)
      (κ.continuous.comp (str t).continuous).continuousOn
      ((str t').continuous.comp (continuous_permTruncated (T.perm f))).continuousOn
      (fun y hy => ?_) ha1 ?_ hx
    · show S.proj (κ (str t y)) = S.proj (str t' (permTruncated (T.perm f) y))
      rw [S.proj_apply_of_mem hκ, hG, hG, hglue y hy]
    · show κ (str t (sidePoint a 1)) = str t' (permTruncated (T.perm f) (sidePoint a 1))
      rw [permTruncated_sidePoint_one, hκe]
  · rw [← hvert b hb, moebiusAtInfinity_mul]

end FurtherNotions.UnorderedGluing
