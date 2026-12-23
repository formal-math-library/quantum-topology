/-
The loops through the faces around a point of an ideal triangulation.
-/
import Canon.Lemmas.KnotResurgence.PotentialHolonomy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops around a point

A tetrahedron is convex, so the path through a face is homotopic to the one that detours through
any point of the face.  Hence the loops through the faces at one point of the space, an inner point
of an edge for example, compose to nothing around it.

## Main result

* `TuraevViro.GluedTetrahedra.EdgeLoops.exists_values`: a homomorphism of the fundamental group
  takes the loop through a face at the point to the quotient of values on its two sides.
-/

noncomputable section

open scoped unitInterval

namespace TuraevViro.GluedTetrahedra.EdgeLoops

open PotentialHolonomy

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A truncated tetrahedron is convex. -/
theorem convex_truncatedTetrahedron (J : Fin 4 → Prop) : Convex ℝ (truncatedTetrahedron J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ (Fin 4) hx.1 hy.1 ha hb hab, fun k hk => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hx.2 k hk) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2 k hk) hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : a * (2 / 3) + b * (2 / 3) = 2 / 3 := by rw [← add_mul, hab, one_mul]
  linarith

/-- A truncated tetrahedron is simply connected. -/
theorem simplyConnected (t : T.Tet) :
    SimplyConnectedSpace (truncatedTetrahedron (T.ideal t)) :=
  have := (convex_truncatedTetrahedron (T.ideal t)).contractibleSpace
    ⟨_, towardsSide_mem 0 0 _⟩
  inferInstance

/-- The map of a tetrahedron into the space. -/
def inclusion (t : T.Tet) : C(truncatedTetrahedron (T.ideal t), M) :=
  ⟨fun y => T.homeo (cls ⟨t, y⟩),
    T.homeo.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)⟩

/-- The centre of a tetrahedron in its own coordinates. -/
abbrev middle (t : T.Tet) : truncatedTetrahedron (T.ideal t) :=
  ⟨towardsSide 0 0, towardsSide_mem 0 0 _⟩

/-- The class of the paths inside a tetrahedron from its centre to one of its points. -/
def toPoint (p : Point T) {x : M} (h : T.homeo (cls p) = x) :
    Path.Homotopic.Quotient (T.centre p.1) x :=
  have := simplyConnected (T := T) p.1
  Path.Homotopic.Quotient.mk
    (((PathConnectedSpace.somePath (middle p.1) p.2).map (inclusion p.1).continuous).cast rfl
        h.symm)

/-- The inverse of a composite. -/
theorem symm_trans' {a b c : M} (A : Path.Homotopic.Quotient a b)
    (B : Path.Homotopic.Quotient b c) : (A.trans B).symm = B.symm.trans A.symm := by
  induction A using Quotient.ind with | _ A => ?_
  induction B using Quotient.ind with | _ B => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm A B)

/-- The inverse of an inverse. -/
theorem symm_symm' {a b : M} (A : Path.Homotopic.Quotient a b) : A.symm.symm = A := by
  induction A using Quotient.ind with | _ A => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm A)

/-- Through a face one passes by any of its points. -/
theorem trans_symm_toPoint {f : T.Face} {p q : Point T} (hs : Step f p q) {x : M}
    (hp : T.homeo (cls p) = x) :
    (toPoint p hp).trans (toPoint q ((congrArg T.homeo hs.cls_eq.symm).trans hp)).symm =
      (Path.Homotopic.Quotient.mk (T.crossingPath f)).cast (by rw [hs.1]) (by rw [hs.2.2.1]) := by
  obtain ⟨t, y, hy⟩ := p
  obtain ⟨t', y', hy'⟩ := q
  obtain rfl : t = (T.side (f, false)).1 := hs.1
  obtain rfl : t' = (T.side (f, true)).1 := hs.2.2.1
  have hy0 : y (T.side (f, false)).2 = 0 := hs.2.1
  obtain rfl : y' = y ∘ (T.perm f).symm := hs.2.2.2
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  have hm : (T.perm f (T.side (f, false)).2) = (T.side (f, true)).2 := T.perm_apex f
  have hsrc : ∀ (t : T.Tet) (a : Fin 4),
      (⟨towardsSide a 0, towardsSide_mem a 0 _⟩ : truncatedTetrahedron (T.ideal t)) = middle t :=
    fun t a => Subtype.ext (funext fun b => by simp [towardsSide])
  let U (t : T.Tet) (a : Fin 4) : Path (middle t)
      (⟨towardsSide a 1, towardsSide_mem a 1 _⟩ : truncatedTetrahedron (T.ideal t)) :=
    { toFun := fun s => ⟨towardsSide a s, towardsSide_mem a s _⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun b => by
        simp only [towardsSide]
        split_ifs <;> fun_prop) _
      source' := hsrc t a
      target' := rfl }
  set a := (T.side (f, false)).2
  set a' := (T.side (f, true)).2
  let u : Path (⟨towardsSide a 1, towardsSide_mem a 1 _⟩ :
      truncatedTetrahedron (T.ideal (T.side (f, false)).1)) ⟨y, hy⟩ :=
    { toFun := fun s => ⟨(1 - (s : ℝ)) • towardsSide a 1 + (s : ℝ) • y,
        convex_truncatedTetrahedron _ (towardsSide_mem a 1 _) hy (by linarith [s.2.2]) s.2.1
          (by ring)⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hside : towardsSide a' 1 = towardsSide a 1 ∘ (T.perm f).symm := by
    funext b
    have h : b = a' ↔ (T.perm f).symm b = a := by rw [← hm, Equiv.symm_apply_eq]
    simp only [towardsSide, Function.comp_apply, h]
  let u' : Path (⟨towardsSide a' 1, towardsSide_mem a' 1 _⟩ :
      truncatedTetrahedron (T.ideal (T.side (f, true)).1)) ⟨y ∘ (T.perm f).symm, hy'⟩ :=
    { toFun := fun s => ⟨(1 - (s : ℝ)) • towardsSide a' 1 + (s : ℝ) • y ∘ (T.perm f).symm,
        convex_truncatedTetrahedron _ (towardsSide_mem a' 1 _) hy' (by linarith [s.2.2]) s.2.1
          (by ring)⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have huv : ∀ s, inclusion _ (u s) = inclusion _ (u' s) := fun s => by
    refine congrArg T.homeo (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩)
    · show (1 - (s : ℝ)) * towardsSide a 1 a + (s : ℝ) * y a = 0
      simp [towardsSide, hy0]
    · funext b
      show ((1 - (s : ℝ)) • towardsSide a' 1 + (s : ℝ) • y ∘ (T.perm f).symm) b = _
      rw [hside]
      rfl
  have : SimplyConnectedSpace (truncatedTetrahedron (T.ideal (T.side (f, false)).1)) :=
    simplyConnected _
  have : SimplyConnectedSpace (truncatedTetrahedron (T.ideal (T.side (f, true)).1)) :=
    simplyConnected _
  have k := ((SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath (middle _) (⟨y, hy⟩ : truncatedTetrahedron _))
    ((U _ a).trans u))).map (inclusion (T.side (f, false)).1)
  have k' := ((SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath (middle _) (⟨_, hy'⟩ : truncatedTetrahedron _))
    ((U _ a').trans u'))).map (inclusion (T.side (f, true)).1)
  simp only [Path.map_trans] at k k'
  let P : Path (T.centre (T.side (f, false)).1)
      (T.towardsSideMap (T.side (f, false)).1 a 1) :=
    { toContinuousMap := T.towardsSideMap (T.side (f, false)).1 a
      source' := T.towardsSideMap_zero _ _
      target' := rfl }
  let Q : Path (T.centre (T.side (f, true)).1)
      (T.towardsSideMap (T.side (f, false)).1 a 1) :=
    { toContinuousMap := T.towardsSideMap (T.side (f, true)).1 a'
      source' := T.towardsSideMap_zero _ _
      target' := (T.towardsSideMap_one f).symm }
  let W : Path (T.towardsSideMap (T.side (f, false)).1 a 1) x :=
    (u.map (inclusion (T.side (f, false)).1).continuous).cast rfl hp.symm
  have e1 : toPoint ⟨_, y, hy⟩ hp = Path.Homotopic.Quotient.mk (P.trans W) :=
    Quotient.sound (k.pathCast rfl hp.symm)
  have e2 : ∀ h, toPoint ⟨(T.side (f, true)).1, _, hy'⟩ h =
      Path.Homotopic.Quotient.mk (Q.trans W) := fun h => by
    refine Eq.trans (Quotient.sound (k'.pathCast rfl h.symm)) (congrArg _ (Path.ext (funext fun s =>
        ?_)))
    show ((U _ a').map _).trans (u'.map _) s = Q.trans W s
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h
    · rfl
    · exact (huv _).symm
  rw [e1, e2, show T.crossingPath f = P.trans Q.symm from rfl]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [show ∀ (A : Path.Homotopic.Quotient (T.centre (T.side (f, true)).1) _)
      (V : Path.Homotopic.Quotient (T.towardsSideMap (T.side (f, false)).1 a 1) x),
      V.trans (A.trans V).symm = A.symm from fun A V => by
    rw [symm_trans', ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]]

variable {H : Type*} [Group H] {x₀ : M}

open Classical in
/-- A homomorphism takes the loop through a face at a point of the space to the quotient of values
on the two sides. -/
theorem exists_values (ρ : FundamentalGroup M x₀ →* H)
    (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (p₀ : Point T) :
    ∃ D : Point T → H, ∀ f p q, Step f p q → cls p = cls p₀ →
      ρ (T.crossingLoop γ f) = (D q)⁻¹ * D p := by
  let x := T.homeo (cls p₀)
  let E : ∀ p : Point T, T.homeo (cls p) = x → Path.Homotopic.Quotient x₀ x := fun p h =>
    (γ p.1).trans (toPoint p h)
  refine ⟨fun p => if h : T.homeo (cls p) = x then
    ρ (FundamentalGroup.fromPath ((E p h).trans (E p₀ rfl).symm)) else 1, fun f p q hs hx => ?_⟩
  have hp : T.homeo (cls p) = x := congrArg T.homeo hx
  have hq : T.homeo (cls q) = x := (congrArg T.homeo hs.cls_eq.symm).trans hp
  dsimp only
  rw [dif_pos hq, dif_pos hp, ← map_inv, ← map_mul]
  refine congrArg ρ ?_
  have key : T.crossingLoop γ f = FundamentalGroup.fromPath ((E p hp).trans (E q hq).symm) := by
    obtain ⟨t, y⟩ := p
    obtain ⟨t', y'⟩ := q
    obtain rfl : t = (T.side (f, false)).1 := hs.1
    obtain rfl : t' = (T.side (f, true)).1 := hs.2.2.1
    have := trans_symm_toPoint hs hp
    rw [Path.Homotopic.Quotient.cast_rfl_rfl] at this
    simp only [crossingLoop, E, ← this, symm_trans',
      Path.Homotopic.Quotient.trans_assoc]
  rw [key]
  show _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans
    ((E p hp).trans (E p₀ rfl).symm) ((E q hq).trans (E p₀ rfl).symm).symm)
  generalize E p hp = A, E q hq = B, E p₀ rfl = C
  simp only [symm_trans', symm_symm',
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc C.symm C, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end TuraevViro.GluedTetrahedra.EdgeLoops

end
