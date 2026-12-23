/-
The positively oriented bases of the tangent planes of an oriented surface.
-/
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lemmas.FoamCategories.Ball.ShellTwist

/-!
# Frames of an oriented surface

The positive frames of an oriented surface at a point are known from one of them, so two surfaces
with the same points and the same edge are equal as soon as they share a frame at every point.

## Main results

* `FurtherTheorems.LinksInSpheres.mem_frames_iff`: all frames at a point from one.
* `FurtherTheorems.LinksInSpheres.frames_eq`: equality of the frames of two surfaces.
-/

open scoped Manifold ContDiff
open Module Set Function FoamCat

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- The two vectors of a frame sit at one point of the surface. -/
theorem proj_of_mem_frames {S : OrientedSurface I W} {p : TangentBundle I W × TangentBundle I W}
    (hp : p ∈ S.frames) : p.1.proj ∈ S.carrier ∧ p.1.proj = p.2.proj := by
  obtain ⟨T, _, _, _, _, _, o, i, -, -, -, hc, -, hf⟩ := S.exists_parametrization'
  rw [hf] at hp
  obtain ⟨s, b, -, rfl⟩ := hp
  exact ⟨hc ▸ mem_range_self s, rfl⟩

/-- At every point of a surface there is a frame. -/
theorem exists_mem_frames (S : OrientedSurface I W) {x : W} (hx : x ∈ S.carrier) :
    ∃ u v : TangentSpace I x,
      ((⟨x, u⟩, ⟨x, v⟩) : TangentBundle I W × TangentBundle I W) ∈ S.frames := by
  obtain ⟨T, _, _, _, _, _, o, i, -, -, -, hc, -, hf⟩ := S.exists_parametrization'
  rw [hc] at hx
  obtain ⟨s, rfl⟩ := hx
  rw [hf]
  exact ⟨_, _, s, Basis.adjustToOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _,
    Basis.orientation_adjustToOrientation _ _, rfl⟩

/-- The determinant of a pair of vectors in a basis of a plane. -/
theorem det_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 2) ℝ V) (w : Fin 2 → V) :
    b.det w = b.repr (w 0) 0 * b.repr (w 1) 1 - b.repr (w 0) 1 * b.repr (w 1) 0 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply]
  ring

/-- The positive frames at a point from one of them. -/
theorem mem_frames_iff {S : OrientedSurface I W} {x : W} {u v u' v' : TangentSpace I x}
    (h : ((⟨x, u⟩, ⟨x, v⟩) : TangentBundle I W × TangentBundle I W) ∈ S.frames) :
    ((⟨x, u'⟩, ⟨x, v'⟩) : TangentBundle I W × TangentBundle I W) ∈ S.frames ↔
      ∃ a b c d : ℝ, 0 < a * d - b * c ∧ u' = a • u + b • v ∧ v' = c • u + d • v := by
  obtain ⟨T, _, _, _, _, _, o, i, -, hinj, hd, hc, -, hf⟩ := S.exists_parametrization'
  rw [hf] at h ⊢
  obtain ⟨s, b, hb, hp⟩ := h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
  obtain rfl : x = i s := congrArg Bundle.TotalSpace.proj h1
  obtain rfl : u = mfderiv (𝓡∂ 2) I i s (b 0) := eq_of_heq (Bundle.TotalSpace.mk.inj h1).2
  obtain rfl : v = mfderiv (𝓡∂ 2) I i s (b 1) := eq_of_heq (Bundle.TotalSpace.mk.inj h2).2
  constructor
  · rintro ⟨s', b', hb', hp'⟩
    obtain ⟨h1', h2'⟩ := Prod.ext_iff.1 hp'
    obtain rfl : s = s' := hinj (congrArg Bundle.TotalSpace.proj h1')
    obtain rfl : u' = mfderiv (𝓡∂ 2) I i s (b' 0) := eq_of_heq (Bundle.TotalSpace.mk.inj h1').2
    obtain rfl : v' = mfderiv (𝓡∂ 2) I i s (b' 1) := eq_of_heq (Bundle.TotalSpace.mk.inj h2').2
    have hdet := (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)
    rw [det_pair] at hdet
    refine ⟨_, _, _, _, hdet, ?_, ?_⟩
    · conv_lhs => rw [← b.sum_repr (b' 0), Fin.sum_univ_two, map_add, map_smul, map_smul]
    · conv_lhs => rw [← b.sum_repr (b' 1), Fin.sum_univ_two, map_add, map_smul, map_smul]
  · rintro ⟨a, e, c, d, hpos, rfl, rfl⟩
    set w : Fin 2 → TangentSpace (𝓡∂ 2) s := ![a • b 0 + e • b 1, c • b 0 + d • b 1] with hw
    have hdet : b.det w = a * d - e * c := by
      rw [det_pair]
      simp [hw]
    have hu : IsUnit (b.det w) := by
      rw [hdet]
      exact isUnit_iff_ne_zero.2 hpos.ne'
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det b).2 hu
    refine ⟨s, Basis.mk hli hsp.ge, ?_, ?_⟩
    · rw [← hb]
      refine ((b.orientation_eq_iff_det_pos _).2 ?_).symm
      rw [Basis.coe_mk, hdet]
      exact hpos
    · rw [Basis.coe_mk]
      simp [hw]

/-- Two surfaces with the same points which share a frame at every point have the same frames. -/
theorem frames_eq {S S' : OrientedSurface I W} (hc : S.carrier = S'.carrier)
    (h : ∀ x ∈ S.carrier, ∃ u v : TangentSpace I x,
      ((⟨x, u⟩, ⟨x, v⟩) : TangentBundle I W × TangentBundle I W) ∈ S.frames ∩ S'.frames) :
    S.frames = S'.frames := by
  ext ⟨⟨x, u'⟩, ⟨y, v'⟩⟩
  constructor
  · intro hp
    obtain ⟨hx, hy⟩ := proj_of_mem_frames hp
    obtain rfl : x = y := hy
    obtain ⟨u, v, h1, h2⟩ := h x hx
    exact (mem_frames_iff h2).2 ((mem_frames_iff h1).1 hp)
  · intro hp
    obtain ⟨hx, hy⟩ := proj_of_mem_frames hp
    obtain rfl : x = y := hy
    obtain ⟨u, v, h1, h2⟩ := h x (hc ▸ hx)
    exact (mem_frames_iff h1).2 ((mem_frames_iff h2).1 hp)

end FurtherTheorems.LinksInSpheres

end
