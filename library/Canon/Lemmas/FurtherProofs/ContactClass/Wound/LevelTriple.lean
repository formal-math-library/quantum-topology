/-
Lemmas only: wound plain circles make an admissible triple that leads to the least generator.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.Face
import Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelFamily
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.ThirdFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily

/-!
# Triples of level circles

When the middle family of a triple has tips beside the basepoints, off the other two, the triple is
admissible as soon as these two are.  For level circles on the surface of a frame its triangles lead
from generators in the lower half of the circle to the least generator only.

## Main results

* `FurtherProofs.ContactClass.IsThirdFamily.isAdmissible`: admissibility.
* `FurtherProofs.ContactClass.IsFrameAngle.leadsOnlyTo`: the triangles.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Admissibility** of a triple whose middle family has tips. -/
theorem isAdmissible_of_hasTips {T : MultiDiagram 3}
    (ht : HasTips (range T.w) (circleSet (T.curve 0) ∪ circleSet (T.curve 2)) (T.curve 1))
    (hadm : IsAdmissibleDiagram univ (T.curve 0) (T.curve 2) (range T.w)) : T.IsAdmissible := by
  let M : MultiDiagram 2 := T.face ![0, 2] (by decide) le_rfl
  have hne : ∀ i : Fin 2, (![0, 2] i : Fin 3) ≠ 1 := by decide
  have hM : M.IsFurtherFamily (T.curve 1) :=
    { isSmoothEmbedding := T.curve_isSmoothEmbedding 1
      disjoint := T.curve_disjoint 1
      w_notMem := fun m => T.w_notMem m 1
      component := T.component 1
      crosses := fun i => T.transverse _ _ (hne i)
      no_triple := fun i j hij => eq_empty_of_forall_notMem fun x ⟨⟨h1, h2⟩, h3⟩ => by
        obtain ⟨m, h1⟩ := mem_iUnion.1 h1
        obtain ⟨m', h2⟩ := mem_iUnion.1 h2
        obtain ⟨m'', h3⟩ := mem_iUnion.1 h3
        have hinj : Injective (![0, 2] : Fin 2 → Fin 3) := by decide
        exact (T.no_triple_point _ _ _ (hinj.ne hij) (hne j) (hne i) m m' m'').le
          ⟨⟨h1, h2⟩, h3⟩ }
  have hcurves : ⋃ i, ⋃ c, range (M.curve i c) = circleSet (T.curve 0) ∪ circleSet (T.curve 2) := by
    ext x
    simp [M, circleSet, Fin.exists_fin_two]
  have hadm' : M.IsAdmissible := isAdmissible_of_nonneg fun φ hφ hpos => by
    have h0 := hφ 0
    have e : (⋃ j ∈ {j : Fin 2 | j ≠ 0}, ⋃ c, range (M.curve j c)) = circleSet (T.curve 2) := by
      ext x
      simp [M, circleSet, Fin.exists_fin_two]
    rw [e] at h0
    rw [hcurves] at hpos ⊢
    exact fun x hx => hadm φ h0 (fun y hy => hpos y hy.2) x ⟨mem_univ x, hx⟩
  have hall := (hcurves ▸ ht : HasTips (range M.w) _ _).isAdmissible (h := hM) hadm'
  -- the other order of the families
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have he : ∀ i, (M.addFamily hM).curve i = T.curve (e i) := fun i => by
    fin_cases i <;> rfl
  have hset : ∀ i, circleSet ((M.addFamily hM).curve i) = circleSet (T.curve (e i)) := fun i =>
    congrArg circleSet (he i)
  have hU : ⋃ i, circleSet ((M.addFamily hM).curve i) = ⋃ i, circleSet (T.curve i) :=
    (iUnion_congr hset).trans (e.surjective.iUnion_comp fun i => circleSet (T.curve i))
  refine isAdmissible_of_nonneg fun φ hφ hpos x hx => hall.eq_zero_of_nonneg (fun i => ?_)
    (fun p hp => hpos p (hU.ge.trans subset_rfl |> fun h hp' => hp (h hp'))) fun h => hx (hU.le h)
  have hi := hφ (e i)
  have h2 : (⋃ j ∈ {j | j ≠ i}, circleSet ((M.addFamily hM).curve j)) =
      ⋃ j ∈ {j | j ≠ e i}, circleSet (T.curve j) := by
    ext x
    simp only [mem_iUnion₂, hset]
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨e j, e.injective.ne hj, hx⟩, fun ⟨j, hj, hx⟩ => ⟨e.symm j,
      fun h => hj (by rw [← h, e.apply_symm_apply]), by rwa [e.apply_symm_apply]⟩⟩
  change IsPeriodicDomain univ (circleSet ((M.addFamily hM).curve i)) _ _ φ
  rw [hset]
  exact h2 ▸ hi

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {k : ℝ → ℝ} {V : Fin d → Circle → S}

/-- **Triangles of level circles** lead from generators in the lower half of the circle to the least
generator only. -/
theorem IsFrameAngle.leadsOnlyTo (h : IsFrameAngle F i₀ A) (hs₀ : F.s₀ < π)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) {c : Fin d → Circle}
    (hc : IsLeastTuple F A c) (hV : IsLevelFamily F A k V) (hk : k F.s₀ ≠ 0) {t : ℝ}
    (ht : |k F.s₀| < t) (ht1 : t < 1) : LeadsOnlyTo F.lower V F.core (F.band F.μ (F.s₀, t))
      {x | ∀ j, j ≠ F.μ → ∃ p ∈ SymmetricProductSpace.points x, p ∈ range (V j) ∧ (A p : ℂ).im < 0}
      (SymmetricProductSpace.mk fun j => F.core j (c j)) := by
  intro x y v ψ hxG hx _ hv h0 hpos
  have : Nonempty S := ⟨F.band F.μ 0⟩
  have hmk := mk_torusParam hx.2
  refine h.eq_of_triangle hs₀ hE hc hV hk ht ht1 (τ := torusParam V x)
    (mk_mem_torus_iff.1 (hmk.symm ▸ hx.1)) (fun j hj => ?_) hmk hv ψ hpos h0
  obtain ⟨p, hp, hpj, hpA⟩ := hxG j hj
  rw [← hmk] at hp
  obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (hV.isCurveFamily.disjoint hij) ⟨_, rfl⟩ hpj
  exact hpA

/-- The triple of a third family with tips at the basepoint is admissible. -/
theorem IsThirdFamily.isAdmissible [Nonempty S] {n : ℕ} (h : IsThirdFamily F n V)
    {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪
      circleSet F.core}
    (ht : HasTips {F.bumpPoint n 1} (circleSet F.lower ∪ circleSet F.core) V)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1}) :
    (h.triple hw).IsAdmissible := by
  have hr : range (h.triple hw).w = {F.bumpPoint n 1} := range_const (ι := Fin 1)
  refine isAdmissible_of_hasTips (hr ▸ ht) (hr ▸ hadm)

end FurtherProofs.ContactClass

end
