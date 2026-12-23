import Canon.Lemmas.HigherFusion.Ribbon.Bun.Charts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Resolution

/-!
# Charts of constructible bundles over the `0`-simplex

A constructible bundle over the `0`-simplex is a family of manifolds with walls.  So it has charts
by standard manifolds with walls.

## Main results

* `HigherFusion.WalledBundle.exists_isChart`
* `HigherFusion.SmoothSpace.IsConstructibleBundle.exists_isChart`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Place (position position_mk)
open SmoothSpace

variable {P : ParameterSpace}

/-- The parameter under a place over the `0`-simplex. -/
def under (x : P.Places 0) : (P.prod (cube 0)).Point := (x.1.1, 0)

theorem under_point {k : ℕ} {c : Plot P 0 k} (v : Fin k → ℝ) :
    under (c.point (n := 0) (j := 0) v) = (c.base v).1 :=
  Prod.ext rfl (funext fun i => i.elim0)

theorem overSimplex_under (x : P.Places 0) :
    overSimplex (n := 0) 0 ⟨under x, fun i => i.elim0⟩ = x.1 :=
  Prod.ext rfl (Subsingleton.elim _ _)

namespace WalledBundle

variable {B : WalledBundle P 0} {x : P.Places 0}

/-- The points of the total space over the `0`-simplex are those of the family. -/
theorem mem_smoothSpace_zero_iff : x ∈ B.smoothSpace.space ↔
    x.2 = ⟨(B.unzip 0).dim, position _ x.2⟩ ∧ (position _ x.2, under x) ∈ (B.unzip 0).space := by
  have := mem_smoothSpace_iff (B := B) (j := 0) (b := ⟨under x, fun i => i.elim0⟩) (y := x.2)
    fun i => i.elim0
  rw [overSimplex_under] at this
  refine this.trans ⟨fun ⟨p, hp, e⟩ => ?_, fun ⟨e, h⟩ => ⟨_, h, e.symm⟩⟩
  rw [← e, position_mk]
  exact ⟨rfl, hp⟩

/-- The walls of the total space over the `0`-simplex are those of the family. -/
theorem mem_wall_smoothSpace_zero_iff (hx : x ∈ B.smoothSpace.space) :
    x ∈ B.smoothSpace.wall ↔ (position _ x.2, under x) ∈ (B.unzip 0).wall := by
  have := mem_wall_smoothSpace_iff (B := B) (j := 0) (b := ⟨under x, fun i => i.elim0⟩)
    (p := position _ x.2) fun i => i.elim0
  rwa [overSimplex_under, ← (mem_smoothSpace_zero_iff.1 hx).1] at this

/-- The smooth maps to the total space over the `0`-simplex. -/
theorem mem_smooth_zero_iff {k : ℕ} {c : Plot P 0 k}
    (hc : ∀ v ∈ c.domain, c.point (n := 0) (j := 0) v ∈ B.smoothSpace.space) :
    c ∈ B.smoothSpace.smooth 0 k ↔
      ContDiffOn ℝ ∞ (fun v => position (B.unzip 0).dim (c.place v)) c.domain := by
  have h v (hv : v ∈ c.domain) := mem_smoothSpace_zero_iff.1 (hc v hv)
  refine (mem_smooth_iff fun _ _ i => i.elim0).trans ⟨fun ⟨p, hp, H⟩ => hp.congr fun v hv => ?_,
    fun hp => ⟨_, hp, fun v hv => ⟨?_, (h v hv).1.symm⟩⟩⟩
  · rw [← (H v hv).2, position_mk]
  · exact (congrArg (fun b => (position _ (c.place v), b) ∈ _) (under_point v)).mp (h v hv).2

/-- A family of manifolds with walls has coordinates. -/
theorem exists_isChart (hx : x ∈ B.smoothSpace.space) :
    ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ B.smoothSpace.IsChart False m O t κ := by
  obtain ⟨hx₁, hx₂⟩ := mem_smoothSpace_zero_iff.1 hx
  obtain ⟨m, φ, ψ, h⟩ := (B.isManifold 0).exists_isChartAt _ hx₂
  let Q := P.prod (cube 0)
  let N := (B.unzip 0).dim
  let A : Set ((Fin 3 → ℝ) × Q.Vec) := interior {y | ContDiffAt ℝ ∞ ψ y ∧ φ (ψ y, y.2) = y.1}
  let Φ (w : Q.Points N) : (Fin 3 → ℝ) × Q.Vec := (φ (Q.toVec w), Q.vec w.2)
  let S₁ : Set (Q.Points N) := interior {w | ContDiffAt ℝ ∞ φ (Q.toVec w) ∧
    (w ∈ (B.unzip 0).space ↔ w.2 ∈ overCube P 0 ∧ φ (Q.toVec w) 2 ∈ m.1 ∧ ψ (Φ w) = w.1) ∧
      (w ∈ (B.unzip 0).wall ↔ w ∈ (B.unzip 0).space ∧ φ (Q.toVec w) 2 ∈ m.2)}
  let S := S₁ ∩ Φ ⁻¹' A
  let K (y : Q.Points 3) : Q.Points N := (ψ (Q.toVec y), y.2)
  have htv {N} : Continuous (Q.toVec : Q.Points N → _) := ParameterSpace.continuous_toVec
  have hv : Continuous Q.vec := Q.continuous_vec
  have hΦ : ContinuousOn Φ S₁ := fun w hw => ContinuousAt.continuousWithinAt
    (((interior_subset hw).1.continuousAt.comp htv.continuousAt).prodMk (by fun_prop))
  have hS : IsOpen S := hΦ.isOpen_inter_preimage isOpen_interior isOpen_interior
  have hK : ContinuousOn K (Q.toVec ⁻¹' A) := fun y hy => ContinuousAt.continuousWithinAt
    (((interior_subset hy).1.continuousAt.comp htv.continuousAt).prodMk (by fun_prop))
  have hT : IsOpen (Q.toVec ⁻¹' A ∩ K ⁻¹' S) :=
    hK.isOpen_inter_preimage (isOpen_interior.preimage htv) hS
  have hSw {w} (hw : w ∈ S) := interior_subset hw.1
  let w (x : P.Places 0) : Q.Points N := (position N x.2, under x)
  have hp {k} (c : Plot P 0 k) (v : Fin k → ℝ) : w (c.point (n := 0) (j := 0) v) =
      (position N (c.place v), (c.base v).1) := Prod.ext rfl (under_point v)
  refine ⟨m, h.mem_wallModels, {x ∈ B.smoothSpace.space | w x ∈ S}, fun x => φ (Q.toVec (w x)),
    fun z => ((z.2, default), ⟨N, ψ (Q.toVec (z.1, (z.2, 0)))⟩), ⟨hx, ?_, ?_⟩,
    fun j k c hc v hv hvO => ?_, fun x hx => hx.1, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun k c hc => ?_⟩
  · refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [htv.continuousAt.eventually h.contDiffAt, h.mem_space, h.mem_wall]
      with z h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  · refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [h.contDiffAt_symm, h.left_inv] with y h₁ h₂ using ⟨h₁, h₂⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have hc' := (mem_smooth_zero_iff (B.smoothSpace.mem_space 0 k c hc)).1 hc
    have hcw : ContinuousOn (fun v => (position N (c.place v), (c.base v).1)) c.domain :=
      hc'.continuousOn.prodMk (continuous_subtype_val.comp_continuousOn c.continuousOn_base)
    filter_upwards [hcw v hv (hS.mem_nhds ((congrArg (· ∈ S) (hp c v)).mp hvO.2)),
      self_mem_nhdsWithin] with u hu huc
    exact ⟨B.smoothSpace.mem_space 0 k c hc u huc, (congrArg (· ∈ S) (hp c u)).mpr hu⟩
  · obtain ⟨h₁, h₂⟩ := mem_smoothSpace_zero_iff.1 hx.1
    obtain ⟨-, h₃, h₄⟩ := (hSw hx.2).2.1.1 h₂
    exact ⟨h₃, Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
      ((congrArg (Sigma.mk N) h₄).trans h₁.symm)⟩
  · obtain ⟨-, -, h₄⟩ := (hSw hx.2).2.1.1 (mem_smoothSpace_zero_iff.1 hx.1).2
    have hc : Continuous fun z : (Fin 3 → ℝ) × P.Point => ((z.1, (z.2, 0)) : Q.Points 3) := by
      fun_prop
    have hxT : ((φ (Q.toVec (w x)), under x) : Q.Points 3) ∈ Q.toVec ⁻¹' A ∩ K ⁻¹' S :=
      ⟨hx.2.2, (congrArg (· ∈ S) (Prod.ext h₄ rfl : K (φ (Q.toVec (w x)), under x) = w x)).mpr hx.2⟩
    filter_upwards [hc.continuousAt.eventually (hT.mem_nhds hxT)] with z ⟨hzA, hzS⟩ hz
    have h₁ : φ (Q.toVec (K (z.1, (z.2, 0)))) = z.1 := (interior_subset hzA).2
    have h₂ := (hSw hzS).2.1.2 ⟨fun i => i.elim0, h₁.symm ▸ hz,
      congrArg (fun y => ψ (y, Q.vec (z.2, 0))) h₁⟩
    have h₃ : w ((z.2, default), ⟨N, ψ (Q.toVec (z.1, (z.2, 0)))⟩) = K (z.1, (z.2, 0)) :=
      Prod.ext (position_mk _) rfl
    exact ⟨⟨mem_smoothSpace_zero_iff.2 ⟨(congrArg (Sigma.mk N) (position_mk _)).symm,
      (congrArg (· ∈ (B.unzip 0).space) h₃).mpr h₂⟩, (congrArg (· ∈ S) h₃).mpr hzS⟩,
        (congrArg (fun y => φ (Q.toVec y)) h₃).trans h₁, rfl⟩
  · exact (mem_wall_smoothSpace_zero_iff hx.1).trans ((hSw hx.2).2.2.trans
      (and_iff_right (mem_smoothSpace_zero_iff.1 hx.1).2))
  · refine (mem_smooth_zero_iff fun v hv => (hc v hv).1).trans ⟨fun H => ⟨fun v hv => ?_,
      False.elim⟩, fun ⟨H, _⟩ v hv => ?_⟩
    · have hb := c.contDiffOn.congr fun v _ => congrArg Q.vec (under_point v)
      exact (hSw (hc v hv).2).1.comp_contDiffWithinAt v (f := fun v => Q.toVec (w (c.point v)))
        ((H v hv).prodMk (hb v hv))
    · have hb := c.contDiffOn.congr fun v _ => congrArg Q.vec (under_point v)
      refine ((interior_subset (hc v hv).2.2).1.comp_contDiffWithinAt v
        (f := fun v => Φ (w (c.point v))) ((H v hv).prodMk (hb v hv))).congr (fun u hu => ?_) ?_
      · exact ((hSw (hc u hu).2).2.1.1 (mem_smoothSpace_zero_iff.1 (hc u hu).1).2).2.2.symm
      · exact ((hSw (hc v hv).2).2.1.1 (mem_smoothSpace_zero_iff.1 (hc v hv).1).2).2.2.symm

end WalledBundle

namespace SmoothSpace

variable {X : SmoothSpace P 0} {x : P.Places 0} {m : Set ℝ × Set ℝ} {O : Set (P.Places 0)}
  {t : P.Places 0 → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × P.Point → P.Places 0}

theorem inter_univ (X : SmoothSpace P 0) : X.inter univ = X :=
  SmoothSpace.ext (Set.inter_univ _) (Set.inter_univ _) (funext₂ fun _ _ =>
    Set.ext fun _ => and_iff_left fun _ _ => mem_univ _)

/-- **Constructible bundles over the `0`-simplex have coordinates.** -/
theorem IsConstructibleBundle.exists_isChart [FiniteDimensional ℝ P.Vec]
    (hX : X.IsConstructibleBundle) (hx : x ∈ X.space) :
    ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ X.IsChart False m O t κ := by
  obtain ⟨B, -, f, g, hf, hg, hgf, hfg⟩ := hX.exists_resolution
  obtain ⟨m, hm, O, t, κ, hxO, h⟩ := B.exists_isChart (hf.mapsTo x hx)
  rw [← X.inter_univ, ← B.smoothSpace.inter_univ] at hf hg
  refine ⟨m, hm, _, _, _, ?_, h.comp (fun _ _ _ _ _ _ _ => univ_mem) (fun _ _ _ _ _ _ _ => univ_mem)
    hf hg (fun y hy => hgf y hy.1) fun y hy => hfg y hy.1⟩
  exact ⟨⟨hx, mem_univ x⟩, hxO⟩

end SmoothSpace

end HigherFusion

end
