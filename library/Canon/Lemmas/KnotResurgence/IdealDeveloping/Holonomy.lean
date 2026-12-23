/-
The holonomy of a development of an ideal triangulation.
-/
import Canon.Hyperbolic.StructureHolonomy
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Develop

/-!
# Holonomy of a development

The centres of the straightened tetrahedra are joined to one of them in hyperbolic space.  The
lift of the loop through a face then ends at the inverse translate by the group element of the
face, so a development gives the holonomy of the structure and a developing map of the shapes
with this holonomy.

## Main results

* `TuraevViro.IdealDeveloping.IsDevelopment.exists_hasDevelopingHolonomy`.
-/

noncomputable section

open Set Topology
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups unitInterval

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

/-- A map that carries two paths to two others carries their composition to the composition. -/
theorem apply_trans_eq {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {a b c : Y}
    {a' b' c' : Z} (φ : Y → Z) {p : Path a b} {q : Path b c} {p' : Path a' b'} {q' : Path b' c'}
    (hp : ∀ s, φ (p s) = p' s) (hq : ∀ s, φ (q s) = q' s) (s : I) :
    φ ((p.trans q) s) = (p'.trans q') s := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- The points of the segments to the centres of the sides, as points of the open tetrahedron. -/
def sidePoint (a : Fin 4) (s : I) : OpenTruncated :=
  ⟨towardsSide a s, (towardsSide_mem a s fun _ => True).1, fun b => by
    have := s.2.1
    have := s.2.2
    simp only [towardsSide]
    split_ifs <;> linarith⟩

theorem continuous_sidePoint (a : Fin 4) : Continuous (sidePoint a) := by
  refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
  simp only [towardsSide]
  split_ifs <;> fun_prop

theorem sidePoint_zero (a : Fin 4) : sidePoint a 0 = middle :=
  Subtype.ext (funext fun b => by simp [sidePoint, middle, towardsSide])

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a}

theorem permTruncated_sidePoint_one (f : T.Face) :
    permTruncated (T.perm f) (sidePoint (T.side (f, false)).2 1) =
      sidePoint (T.side (f, true)).2 1 := by
  refine Subtype.ext (funext fun b => ?_)
  have h : b = (T.side (f, true)).2 ↔ (T.perm f).symm b = (T.side (f, false)).2 := by
    rw [← T.perm_apex f, Equiv.symm_apply_eq]
  simp only [permTruncated_apply, sidePoint, towardsSide, h]

variable (hI) in
/-- The centre of a tetrahedron in the interior. -/
def centrePoint (t : T.Tet) : InteriorSpace T :=
  ⟨T.centre t, spacePoint_middle t ▸ spacePoint_notMem hI t middle⟩

variable {F : FittedDecoration T z} {S : CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- **A development gives a developing holonomy of the shapes.** -/
theorem IsDevelopment.exists_hasDevelopingHolonomy (hD : IsDevelopment hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) :
    ∃ (x₀ : InteriorSpace T)
      (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsHolonomy (ρ.comp (FundamentalGroup.map (inclusion T) x₀)) ∧
        T.HasDevelopingHolonomy z ρ := by
  obtain ⟨t₀, -, -⟩ := exists_interiorPoint_eq hI (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1
      one_pos))
  have hG := hD.isPlacement
  have hcont := S.proj_isQuotientCoveringMap.isCoveringMap.continuous
  set str : ∀ t, OpenTruncated → Hyperbolic.UpperHalfSpace := fun t x => G t (straighten
      (F.isDecoration t) x)
    with hstr
  have hproj : ∀ t, S.proj (str t middle) = centrePoint hI t := fun t =>
    (hG t middle).trans (Subtype.ext (spacePoint_middle t))
  set x₀ := centrePoint hI t₀
  set q₀ := str t₀ middle
  -- paths to the centres
  let P : ∀ t, Path q₀ (str t middle) := fun t => PathConnectedSpace.somePath _ _
  let γM : ∀ t, Path x₀.1 (T.centre t) := fun t =>
    (((P t).map hcont).cast (hproj t₀).symm (hproj t).symm).map (inclusion T).continuous
  -- the holonomy of the structure
  obtain ⟨r, hr⟩ := S.exists_loopHom hD.group_le (hproj t₀)
  let ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    r.comp (FundamentalGroup.mapOfEq (retract hI) (retract_eq hI x₀ (t₀ := t₀) rfl))
  have hρ : ∀ p, ρ (FundamentalGroup.map (inclusion T) x₀ p) = r p := fun p =>
    congrArg r (map_retract_comp_inclusion hI x₀ (t₀ := t₀) rfl p)
  have hhol : S.IsHolonomy (ρ.comp (FundamentalGroup.map (inclusion T) x₀)) :=
    ⟨q₀, hproj t₀, fun γ => 
      (hρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).symm ▸ hr γ⟩
  refine ⟨x₀, ρ, hhol, fun t => ⟨F.ne_zero t, F.ne_one t⟩,
    fun t => Path.Homotopic.Quotient.mk (γM t), ?_⟩
  choose g hg using fun t => hD.mem t
  refine ⟨g, fun f => ?_⟩
  obtain ⟨γ, hγ, -, hmap⟩ := hG.exists_crossing f (hsign f)
  set t := (T.side (f, false)).1
  set a := (T.side (f, false)).2
  set t' := (T.side (f, true)).1
  set a' := (T.side (f, true)).2
  -- the lift of the loop through the face
  let seg : ∀ t a, Path (str t middle) (str t (sidePoint a 1)) := fun t a =>
    { toFun := fun s => str t (sidePoint a s)
      continuous_toFun :=
        (G t).continuous.comp ((continuous_straighten _).comp (continuous_sidePoint a))
      source' := by rw [sidePoint_zero]
      target' := rfl }
  have hend : str t (sidePoint a 1) = γ⁻¹ (str t' (sidePoint a' 1)) := by
    have h : γ (str t (sidePoint a 1)) = str t' (sidePoint a' 1) := by
      rw [← permTruncated_sidePoint_one f]
      refine apply_straighten_eq (f := γ * G t) _ _ fun b hb => hmap b fun h => hb ?_
      subst h
      simp [sidePoint, towardsSide, a]
    rw [← h, IsometryEquiv.inv_apply_self]
  let cross : Path (str t middle) (γ⁻¹ (str t' middle)) :=
    (seg t a).trans ((((seg t' a').map (γ⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace).continuous).symm).cast
      hend rfl)
  let L : Path q₀ (γ⁻¹ q₀) :=
    ((P t).trans cross).trans ((P t').map (γ⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace).continuous).symm
  let loop : Path x₀ x₀ := (L.map hcont).cast (hproj t₀).symm
    ((S.proj_apply_of_mem (S.Γ.inv_mem hγ) q₀).trans (hproj t₀)).symm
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
            ((S.proj_apply_of_mem (S.Γ.inv_mem hγ) _).trans (hG t' (sidePoint a' (σ u))))
      · exact fun u => congrArg Subtype.val (S.proj_apply_of_mem (S.Γ.inv_mem hγ) _)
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
    refine inv_injective (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem (S.Γ.inv_mem hγ)
      (S.Γ.inv_mem (S.Γ.inv_mem hmem))) ((moebius A)⁻¹ q₀) ?_)).symm
    rw [inv_inv, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self, hL]
  have h := hmap b hb
  rw [← hAγ, ← hg t, ← hg t', ← map_mul, linearOf_moebius, linearOf_moebius] at h
  exact F.point_eq_of_vec_eq h

end TuraevViro.IdealDeveloping
