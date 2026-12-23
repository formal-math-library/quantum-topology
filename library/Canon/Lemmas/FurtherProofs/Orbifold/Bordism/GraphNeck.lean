/-
Necks along graphs over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Region
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree

/-!
# Necks along graphs

A neck in a space which looks like the product of the line with an orbifold may run along the graph
of a smooth function.  Bundles which agree with a cylinder near the graph agree with it along the
neck.

## Main definitions

* `FurtherProofs.InstantonKnot.Join.graphLine`: the line over each point, read from a graph.
* `FurtherProofs.InstantonKnot.Join.graphNeck`: the neck along a graph.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.AgreesAlong.graphNeck`: bundles along the neck.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Join

variable {M : Type*} [TopologicalSpace M] {Y : Type*} [TopologicalSpace Y] {K : Type*}
  [TopologicalSpace K]

/-- The product of the line with a space, read from the graph of `h` with speed `ε`. -/
def graphLine (h : C(Y, ℝ)) {ε : ℝ} (hε : 0 < ε) : ℝ × Y ≃ₜ ℝ × Y where
  toFun p := (h p.2 + ε * p.1, p.2)
  invFun p := ((p.1 - h p.2) / ε, p.2)
  left_inv p := by
    ext
    · simp [hε.ne']
    · rfl
  right_inv p := by
    ext
    · simp [mul_div_cancel₀ _ hε.ne']
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The neck along the graph of `h`. -/
def graphNeck (q : M ≃ₜ ℝ × Y) (a : K ≃ₜ Y) (h : C(Y, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    OpenPartialHomeomorph (ℝ × K) M :=
  (((Homeomorph.refl ℝ).prodCongr a).trans
    ((graphLine h hε).trans q.symm)).toOpenPartialHomeomorph.restrOpen (Ioo (-1) 1 ×ˢ univ)
      (isOpen_Ioo.prod isOpen_univ)

theorem isGraphNeck_graphNeck (q : M ≃ₜ ℝ × Y) (a : K ≃ₜ Y) (h : C(Y, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    IsGraphNeck q a h ε (graphNeck q a h hε) where
  source_eq := univ_inter _
  apply_eq _ _ := q.apply_symm_apply _

end Join

open Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Lines read from a smooth graph have the same orientation. -/
private theorem MetricFrame.isPositive_graphLine (T : MetricFrame I M n) {h : C(M, ℝ)}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {ε : ℝ} (hε : 0 < ε) :
    T.cylinder.IsPositive T.cylinder (graphLine h hε).toOpenPartialHomeomorph where
  contMDiffOn := ContMDiff.contMDiffOn
    (((hh.comp contMDiff_snd).add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd)
  contMDiffOn_symm := ContMDiff.contMDiffOn
    (((contMDiff_fst.sub (hh.comp contMDiff_snd)).div₀ contMDiff_const fun _ => hε.ne').prodMk
      contMDiff_snd)
  exists_matrix p _ := by
    let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h p.2
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (Fin.cons (Fin.cons ε 0)
      fun i => Fin.cons (L (T.frame i p.2)) ((1 : Matrix _ _ ℝ) i))
    refine ⟨C, ?_, fun i => ?_⟩
    · have h0 : C.submatrix Fin.succ (Fin.succAbove 0) = 1 := rfl
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h0]
      simpa [C] using hε
    have h1 := (((((hh.mdifferentiable (by simp)) p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd p)).add
      ((hasMFDerivAt_fst p).const_smul ε)).prodMk (hasMFDerivAt_snd p)).mfderiv
    refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (cylinderFrame T.frame i p)) h1).trans ?_
    refine Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · show L 0 + ε * 1 = ε
      simp
    · show (0 : E) = ∑ l, (0 : ℝ) • (T.frame l p.2 : E)
      exact (Finset.sum_eq_zero fun l _ => zero_smul ℝ (T.frame l p.2 : E)).symm
    · show L (T.frame i p.2) + ε * 0 = L (T.frame i p.2)
      simp
    · show (T.frame i p.2 : E) = ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • (T.frame l p.2 : E)
      simp [Matrix.one_apply]

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot.Join OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {K : Type*}
  [TopologicalSpace K] [OrbifoldSpace J K] {n : ℕ} {T : MetricFrame I X (n + 1)}
  {S : MetricFrame J K n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {Y : Type*} [TopologicalSpace Y]

/-- **The cylinder agrees with itself from the graph of a smooth function.** -/
theorem agreesAlong_graphLine (F : MetricBundle S V) {h : C(K, ℝ)} (hh : IsSmoothFunction J h)
    {ε : ℝ} (hε : 0 < ε) :
    F.cylinder.AgreesAlong F.cylinder (graphLine h hε).toOpenPartialHomeomorph := by
  let g : C(Cover J K, ℝ) := h.comp ⟨proj, continuous_proj⟩
  have h1 := S.cover.isPositive_graphLine (h := g) hh hε
  have h2 (p : ℝ × K) : OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓘(ℝ, ℝ).prod J)
      (graphLine h hε).toOpenPartialHomeomorph p (graphLine g hε).toOpenPartialHomeomorph :=
    ⟨h1.contMDiffOn, h1.contMDiffOn_symm, mem_univ _,
      Prod.ext (congrArg (fun x => h x + ε * p.1) (proj_lift p.2)) rfl, fun _ => mem_univ _,
      fun _ => rfl, fun _ => Iff.rfl⟩
  have h3 (k l) (q : ℝ × Cover J K) (hk : q.2 ∈ S.cover.source k) (hl : q.2 ∈ S.cover.source l) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun q => F.cover.change k l q.2) q :=
    (F.cover.contMDiffAt_change hk hl).comp q contMDiffAt_snd
  exact ⟨fun p _ => ⟨_, h2 p, h1⟩, fun p _ => ⟨_, fun _ => .refl ℝ V, h2 p, fun k l q _ => h3 k l q,
    fun _ _ => rfl⟩⟩

/-- **The neck along a graph.**  If the bundle `F` agrees near the graph of `h` with the cylinder
over `F'`, then it does so along the neck. -/
theorem AgreesAlong.graphNeck {F : MetricBundle T V} {F' : MetricBundle S V} {q : X ≃ₜ ℝ × Y}
    {a : K ≃ₜ Y} {h : C(Y, ℝ)} (hh : IsSmoothFunction J (h ∘ a)) {ε : ℝ} (hε : 0 < ε)
    {j : OpenPartialHomeomorph (ℝ × K) X} (hj : F'.cylinder.AgreesAlong F j)
    (hjq : ∀ p ∈ j.source, q (j p) = (p.1, a p.2))
    (hs : ∀ p : ℝ × K, |p.1 - h (a p.2)| < ε → p ∈ j.source) :
    F'.cylinder.AgreesAlong F (graphNeck q a h hε) := by
  have h1 (p) (hp : p ∈ (InstantonKnot.Join.graphNeck q a h hε).source) :
      graphLine (h.comp ⟨a, a.continuous⟩) hε p ∈ j.source := by
    refine hs _ ?_
    have h2 : p.1 ∈ Ioo (-1 : ℝ) 1 := hp.2.1
    show |h (a p.2) + ε * p.1 - h (a p.2)| < ε
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (abs_lt.2 h2)
  refine ((F'.agreesAlong_graphLine (h := h.comp ⟨a, a.continuous⟩) hh hε).trans hj).of_eqOn
    (fun p hp => ⟨mem_univ _, h1 p hp⟩) fun p hp => q.injective ?_
  exact (q.apply_symm_apply _).trans (hjq _ (h1 p hp)).symm

end FurtherProofs.Orbifold.MetricBundle
