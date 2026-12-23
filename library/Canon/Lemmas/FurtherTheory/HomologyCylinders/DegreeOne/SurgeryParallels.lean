/-
The parallels of the solid tori of a surgery and the path transports of its result.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.SurgeryTransport

/-!
# Parallels of the solid tori of a surgery

The parallels of the solid tori of a surgery run in the complement of their cores.  In the result
they bound the meridian discs of the new solid tori, so its path transports are trivial on them.

## Main definitions

* `FiniteTypeFoundations.Cobordism.InteriorPiece.coreComplement P κ`: the complement of the cores.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.toFun_parallel`: the values on the parallels.
* `FiniteTypeFoundations.Cobordism.InteriorPiece.exists_parallels`: the parallels as loops.
-/

open Set Metric Topology FundamentalGroup Clasper
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- **The parallels bound discs in the reglued solid tori**, so the path transports of the result of
a surgery are trivial on them. -/
theorem IsTopologicalRegluing.toFun_parallel {ι M R : Type} [TopologicalSpace M]
    [TopologicalSpace R] {H : Type*} [Group H] {a : ι → ℝ × ℂ → M} {φ : M → R}
    {ν : ι → ℝ × ℂ → R} (h : IsTopologicalRegluing a φ ν)
    (hac : ∀ x, ContinuousOn (a x) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1))
    (hainj : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, a x q = a x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    (t : PathTransport R H) (φ' : C(↥(GraphClasper.tubeCores a)ᶜ, R)) (hφ : ∀ p, φ' p = φ p)
    {x : ι} {l : C(Circle, ↥(GraphClasper.tubeCores a)ᶜ)}
    (hl : ∀ z : Circle, (l z : M) = a x ((z : ℂ).arg, 1)) :
    t.toFun ((circleLoop l).map φ'.continuous) = 1 := by
  obtain ⟨-, ⟨hc, -⟩, -, -, hglue⟩ := h
  obtain ⟨b, hb⟩ := exists_closedTubeMap (hac x) fun t t' v hv e =>
    (hainj x x _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩ _
      ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).2 ⟨rfl, rfl, e⟩
  have hrad : ∀ r : I, 0 < 1 - r * (1 / 2 : ℝ) ∧ 1 - r * (1 / 2 : ℝ) ≤ 1 := fun r => by
    constructor <;> linarith [r.2.1, r.2.2]
  have hball : ∀ r : I, ((1 - r * (1 / 2) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun r => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hrad r).1.le]
    exact (hrad r).2
  have hF : ∀ (r : I) (s : ℝ), b (Circle.exp s, ⟨_, hball r⟩) =
      a x (s, ((1 - r * (1 / 2) : ℝ) : ℂ)) := fun r s => hb _ _
  have hFE : ∀ y : I × Circle, b (y.2, ⟨_, hball y.1⟩) ∈ (GraphClasper.tubeCores a)ᶜ := by
    intro y hy
    rw [← Circle.exp_arg y.2, hF] at hy
    obtain ⟨x', s, e⟩ := mem_iUnion.1 hy
    exact Complex.ofReal_ne_zero.2 (hrad y.1).1.ne' ((hainj x' x _
      ⟨trivial, mem_closedBall_self zero_le_one⟩ _ ⟨trivial, hball y.1⟩).1 e).2.1.symm
  let F : C(I × Circle, ↥(GraphClasper.tubeCores a)ᶜ) := ⟨fun y => ⟨_, hFE y⟩,
    (b.continuous.comp (continuous_snd.prodMk
      (Continuous.subtype_mk (by fun_prop) fun y => hball y.1))).subtype_mk hFE⟩
  let m : I → C(Circle, ↥(GraphClasper.tubeCores a)ᶜ) := fun r => ⟨fun z => F (r, z), by fun_prop⟩
  have h0 : m 0 = l := ContinuousMap.ext fun z => Subtype.ext (by
    have h := hF 0 (z : ℂ).arg
    rw [Circle.exp_arg] at h
    exact (h.trans (by simp)).trans (hl z).symm)
  have hmem : ∀ s : ℝ, (1 / 2 : ℂ) * Complex.exp ((s : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
    fun s => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num
  let D : C(ball (0 : ℂ) 1, R) := ⟨fun w => ν x (0, w), (hc x).1.comp_continuous (by fun_prop)
    fun w => ⟨trivial, w.2⟩⟩
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let p : Path (⟨_, hmem 0⟩ : ball (0 : ℂ) 1) ⟨_, hmem 0⟩ :=
    { toFun := fun s => ⟨_, hmem (2 * Real.pi * s)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp [Complex.exp_two_pi_mul_I]) }
  have h1 : (t.comap φ').toFun (circleLoop (m 1)) = 1 := by
    have e : (t.comap φ').toFun (circleLoop (m 1)) = (t.comap D).toFun p :=
      t.toFun_congr _ _ fun s => by
        have h2 := hglue x (2 * Real.pi * s) 0 (1 / 2) ⟨by norm_num, by norm_num⟩
        refine (hφ _).trans (Eq.trans (congrArg φ ((hF 1 (2 * Real.pi * s)).trans ?_))
          (h2.trans ?_))
        · norm_num
        · refine congrArg (ν x) (Prod.ext neg_zero ?_)
          show ((1 / 2 : ℝ) : ℂ) * _ = (1 / 2 : ℂ) * _
          rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [e, (t.comap D).map_homotopic (SimplyConnectedSpace.paths_homotopic p (Path.refl _)),
      PathTransport.map_refl]
  exact h0 ▸ (t.comap φ').toFun_circleLoop_eq_one (f := m 1) (g := m 0)
    (ContinuousMap.Homotopic.symm ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩) h1

namespace Cobordism.InteriorPiece

variable {g f : ℕ} {M : Cobordism g f} {P : M.InteriorPiece} {ι : Type}
  {κ : ι → ℝ × ℂ → P.space.carrier}

/-- The complement of the cores of the solid tori `κ` of a piece of a cobordism. -/
abbrev coreComplement (P : M.InteriorPiece) (κ : ι → ℝ × ℂ → P.space.carrier) : Set M.carrier :=
  (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ

/-- The solid tori of a framed link in a piece, seen in the cobordism, are continuous. -/
theorem continuousOn_comp (hκ : IsFramedTubes P.space.orientation κ) (i : ι) :
    ContinuousOn (P.map ∘ κ i) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) :=
  P.isOrientedPiece.1.continuous.comp_continuousOn (hκ.2.1 i).continuousOn

/-- The solid tori of a framed link in a piece, seen in the cobordism, are embedded and disjoint. -/
theorem comp_eq_iff (hκ : IsFramedTubes P.space.orientation κ) (i i' : ι) :
    ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      (P.map ∘ κ i) q = (P.map ∘ κ i') q' ↔ i = i' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) :=
  fun q hq q' hq' => (P.isOrientedPiece.1.injective.eq_iff).trans (hκ.2.2.2 i i' q hq q' hq')

/-- **The parallels** of a framed link in a piece, as loops in the complement of the link. -/
theorem exists_parallels (hκ : IsFramedTubes P.space.orientation κ) :
    ∃ par : ι → C(Circle, P.coreComplement κ),
      ∀ i (z : Circle), (par i z : M.carrier) = P.map (κ i ((z : ℂ).arg, 1)) := by
  choose b hb using fun x => exists_closedTubeMap (continuousOn_comp hκ x)
    fun t t' v hv e => (comp_eq_iff hκ x x _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩ _
      ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).2 ⟨rfl, rfl, e⟩
  have hpt : ∀ i (z : Circle), b i (z, ⟨1, by simp⟩) = P.map (κ i ((z : ℂ).arg, 1)) :=
    fun i z => by
      rw [← Function.comp_apply (f := P.map), ← hb i (z : ℂ).arg ⟨1, by simp⟩, Circle.exp_arg]
  have hmem : ∀ i (z : Circle), b i (z, ⟨1, by simp⟩) ∈ P.coreComplement κ := by
    intro i z hz
    rw [hpt] at hz
    obtain ⟨y, s, e⟩ := mem_iUnion.1 hz
    exact one_ne_zero ((comp_eq_iff hκ y i _ ⟨trivial, mem_closedBall_self zero_le_one⟩ _
      ⟨trivial, by simp⟩).1 e).2.1.symm
  exact ⟨fun i => ⟨fun z => ⟨_, hmem i z⟩,
    ((b _).continuous.comp (by fun_prop)).subtype_mk (hmem i)⟩, hpt⟩

/-- The boundary of a cobordism lies off the pieces. -/
theorem param_notMem_image (P : M.InteriorPiece) (L : Set P.space.carrier) (y : modelSurface g f) :
    M.param y ∉ P.map '' L := fun ⟨w, _, hw⟩ =>
  (P.isOrientedPiece.2 w).choose_spec.choose (hw ▸ M.range_param.le (mem_range_self y))

end Cobordism.InteriorPiece

end FiniteTypeFoundations

end
